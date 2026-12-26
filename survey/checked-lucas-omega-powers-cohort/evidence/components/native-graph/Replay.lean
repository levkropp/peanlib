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
v n14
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
v n15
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
* 135 13
+ 134 136
v n16
* 138 24
+ 137 139
* 138 3
+ 5 141
= 140 142
imp 143 9
all 144
imp 145 9
imp 146 9
all 147
imp 148 9
* 2 13
+ 41 150
+ 151 139
+ 31 141
= 152 153
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
imp 149 161
imp 162 9
imp 163 9
imp 133 164
imp 165 9
imp 121 166
imp 104 167
imp 86 168
imp 67 169
imp 48 170
all 171
all 172
all 173
all 174
all 175
s 51
+ 177 3
s 58
* 179 5
s 180
= 178 181
imp 182 9
all 183
imp 184 9
* 3 181
+ 186 51
= 13 187
imp 188 9
all 189
imp 190 9
imp 191 9
imp 185 192
imp 193 9
s 77
+ 195 3
* 179 24
s 197
= 196 198
imp 199 9
all 200
imp 201 9
* 3 198
+ 203 77
= 31 204
imp 205 9
all 206
imp 207 9
imp 208 9
imp 202 209
imp 210 9
imp 211 9
imp 194 212
imp 213 9
imp 214 9
imp 176 215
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
s 70
+ 236 3
= 237 181
imp 238 9
all 239
imp 240 9
+ 186 70
= 13 242
imp 243 9
all 244
imp 245 9
imp 246 9
imp 241 247
imp 248 9
= 43 198
imp 250 9
all 251
imp 252 9
+ 203 41
= 31 254
imp 255 9
all 256
imp 257 9
imp 258 9
imp 253 259
imp 260 9
imp 261 9
imp 249 262
imp 263 9
imp 264 9
imp 176 265
imp 266 9
imp 267 9
imp 40 268
imp 269 9
imp 270 9
imp 22 271
imp 272 9
imp 273 9
all 274
imp 275 9
imp 276 9
all 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 282 9
all 283
imp 284 9
= 5 24
= 31 3
imp 287 9
imp 286 288
imp 289 9
imp 285 290
imp 235 291
all 292
all 293
all 294
all 295
all 296
all 297
v n12
= 299 0
= 58 1
imp 300 301
v n13
= 23 303
imp 304 9
all 305
imp 306 9
v n10
s 308
+ 309 3
= 310 303
imp 311 9
all 312
imp 313 9
* 303 3
+ 315 308
= 316 1
imp 317 9
all 318
imp 319 9
imp 320 9
imp 314 321
imp 322 9
imp 307 323
imp 324 9
imp 302 325
imp 326 9
= 51 2
imp 300 328
+ 179 3
= 330 303
imp 331 9
all 332
imp 333 9
+ 315 58
= 335 2
imp 336 9
all 337
imp 338 9
imp 339 9
imp 334 340
imp 341 9
imp 307 342
imp 343 9
imp 329 344
imp 345 9
= 77 135
imp 300 347
= 178 303
imp 349 9
all 350
imp 351 9
+ 315 51
= 353 135
imp 354 9
all 355
imp 356 9
imp 357 9
imp 352 358
imp 359 9
imp 307 360
imp 361 9
imp 348 362
imp 363 9
v n11
* 365 51
= 70 366
imp 300 367
= 196 303
imp 369 9
all 370
imp 371 9
+ 315 77
* 299 58
= 373 374
imp 375 9
all 376
imp 377 9
imp 378 9
imp 372 379
imp 380 9
imp 307 381
imp 382 9
imp 368 383
imp 384 9
* 77 308
= 41 386
imp 300 387
= 237 303
imp 389 9
all 390
imp 391 9
+ 315 70
* 51 365
= 393 394
imp 395 9
all 396
imp 397 9
imp 398 9
imp 392 399
imp 400 9
imp 307 401
imp 402 9
imp 388 403
imp 404 9
* 41 58
= 13 406
imp 300 407
= 43 303
imp 409 9
all 410
imp 411 9
+ 315 41
* 70 308
= 413 414
imp 415 9
all 416
imp 417 9
imp 418 9
imp 412 419
imp 420 9
imp 307 421
imp 422 9
imp 408 423
imp 424 9
+ 70 13
= 24 426
imp 300 427
= 88 303
imp 429 9
all 430
imp 431 9
+ 315 31
+ 77 41
= 433 434
imp 435 9
all 436
imp 437 9
imp 438 9
imp 432 439
imp 440 9
imp 307 441
imp 442 9
imp 428 443
imp 444 9
* 365 58
= 5 446
imp 300 447
= 50 303
imp 449 9
all 450
imp 451 9
+ 315 13
* 299 308
= 453 454
imp 455 9
all 456
imp 457 9
imp 458 9
imp 452 459
imp 460 9
imp 307 461
imp 462 9
imp 448 463
imp 464 9
* 308 51
= 31 466
imp 300 467
= 69 303
imp 469 9
all 470
imp 471 9
+ 315 5
= 473 446
imp 474 9
all 475
imp 476 9
imp 477 9
imp 472 478
imp 479 9
imp 307 480
imp 481 9
imp 468 482
imp 483 9
+ 5 31
= 3 485
imp 300 486
= 106 303
imp 488 9
all 489
imp 490 9
+ 315 24
+ 13 5
= 492 493
imp 494 9
all 495
imp 496 9
imp 497 9
imp 491 498
imp 499 9
imp 307 500
imp 501 9
imp 487 502
imp 503 9
* 2 303
* 135 299
+ 505 506
* 44 24
+ 507 508
* 44 3
+ 5 510
= 509 511
imp 512 9
all 513
imp 514 9
imp 515 9
all 516
imp 517 9
* 2 299
+ 303 519
+ 520 508
+ 31 510
= 521 522
imp 523 9
all 524
imp 525 9
imp 526 9
all 527
imp 528 9
imp 529 9
imp 518 530
imp 531 9
imp 504 532
imp 484 533
imp 465 534
imp 445 535
imp 425 536
imp 405 537
imp 385 538
imp 364 539
imp 346 540
imp 327 541
all 542
all 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
= 23 31
imp 556 9
all 557
imp 558 9
= 24 0
= 3 24
imp 560 561
= 106 31
imp 563 9
all 564
imp 565 9
* 31 3
+ 567 24
= 568 31
imp 569 9
all 570
imp 571 9
imp 572 9
imp 566 573
imp 574 9
imp 559 575
imp 576 9
imp 562 577
imp 578 9
= 3 0
imp 579 580
imp 559 581
all 582
all 583
imp 584 9
imp 555 585
imp 586 9
imp 587 9
imp 298 588
imp 589 9"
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
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
s 132
+ 228 1
v n5
s 230
= 229 231
imp 232 89
all 233
imp 234 89
* 228 5
+ 236 117
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 209
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 117
= 174 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 17
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
= 7 251
imp 265 89
all 266
imp 267 89
+ 256 5
= 269 132
imp 270 89
all 271
imp 272 89
imp 273 89
imp 268 274
imp 275 89
imp 276 109
imp 264 277
all 278
all 279
all 280
all 281
* 173 117
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 132 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
* 284 1
+ 298 5
= 299 132
imp 300 89
all 301
imp 302 89
imp 303 89
imp 288 304
imp 305 89
imp 297 306
all 307
all 308
all 309
all 310
* 251 132
s 312
= 174 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 17
= 230 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
= 7 313
imp 327 89
all 328
imp 329 89
+ 318 5
= 230 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 338 109
imp 326 339
all 340
all 341
all 342
all 343
all 344
s 51
+ 346 1
* 51 117
s 348
= 347 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 51
= 132 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
+ 51 1
* 51 5
s 364
= 363 365
imp 366 89
all 367
imp 368 89
* 1 365
+ 370 0
= 17 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 369 376
imp 377 89
+ 231 1
= 379 0
imp 380 89
all 381
imp 382 89
v n8
* 231 384
s 385
= 229 386
imp 387 89
all 388
imp 389 89
v n9
* 1 386
+ 392 132
= 391 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 390 398
imp 399 89
+ 251 1
v n6
* 231 402
s 403
= 401 404
imp 405 89
all 406
imp 407 89
v n7
* 1 404
+ 410 117
= 409 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 408 416
imp 417 89
s 231
* 419 384
s 420
= 174 421
imp 422 89
all 423
imp 424 89
* 1 421
+ 426 17
= 391 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
* 419 402
s 435
= 7 436
imp 437 89
all 438
imp 439 89
* 1 436
+ 441 5
= 409 442
imp 443 89
all 444
imp 445 89
imp 446 89
imp 440 447
imp 448 89
v n12
= 174 450
imp 451 89
all 452
imp 453 89
= 7 450
imp 455 89
all 456
imp 457 89
imp 458 89
imp 454 459
imp 460 89
* 346 230
s 346
* 463 132
+ 462 464
v n13
* 466 5
+ 465 467
* 466 1
+ 117 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
* 346 132
+ 230 478
+ 479 467
+ 17 469
= 480 481
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 488 89
imp 477 489
imp 490 89
imp 491 89
imp 461 492
imp 493 89
imp 449 494
imp 434 495
imp 418 496
imp 400 497
imp 383 498
all 499
all 500
all 501
all 502
all 503
s 402
+ 505 1
= 506 349
imp 507 89
all 508
imp 509 89
+ 354 402
= 132 511
imp 512 89
all 513
imp 514 89
imp 515 89
imp 510 516
imp 517 89
= 379 365
imp 519 89
all 520
imp 521 89
+ 370 230
= 17 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 522 528
imp 529 89
imp 530 89
imp 518 531
imp 532 89
imp 533 89
imp 504 534
imp 535 89
imp 536 89
imp 378 537
imp 538 89
imp 539 89
imp 362 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
= 5 51
imp 555 197
imp 556 89
imp 554 557
all 558
all 559
all 560
= 363 6
imp 562 89
all 563
imp 564 89
all 565
= 269 17
imp 567 89
all 568
imp 569 89
imp 570 89
imp 268 571
imp 572 89
imp 573 89
all 574
imp 575 89
all 576
all 577
imp 306 297
all 579
all 580
all 581
all 582
imp 297 89
all 584
imp 585 89
all 586
all 587
all 588
s 450
= 379 590
imp 591 89
all 592
imp 593 89
= 174 466
imp 595 89
all 596
imp 597 89
= 7 466
imp 599 89
all 600
imp 601 89
imp 602 89
imp 598 603
imp 604 89
v n14
* 606 5
+ 465 607
* 606 1
+ 117 609
= 608 610
imp 611 89
all 612
imp 613 89
imp 614 89
all 615
imp 616 89
+ 479 607
+ 17 609
= 618 619
imp 620 89
all 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 626 89
imp 617 627
imp 628 89
imp 629 89
imp 605 630
imp 631 89
imp 449 632
imp 434 633
imp 418 634
imp 400 635
imp 594 636
all 637
all 638
all 639
all 640
all 641
s 409
s 643
* 644 117
s 645
= 506 646
imp 647 89
all 648
imp 649 89
* 1 646
+ 651 402
= 132 652
imp 653 89
all 654
imp 655 89
imp 656 89
imp 650 657
imp 658 89
* 644 5
s 660
= 379 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 230
= 17 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
imp 674 89
imp 659 675
imp 676 89
imp 677 89
imp 642 678
imp 679 89
imp 680 89
imp 378 681
imp 682 89
imp 683 89
imp 362 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
= 379 606
imp 699 89
all 700
imp 701 89
v n15
= 174 703
imp 704 89
all 705
imp 706 89
= 7 703
imp 708 89
all 709
imp 710 89
imp 711 89
imp 707 712
imp 713 89
v n16
* 715 5
+ 465 716
* 715 1
+ 117 718
= 717 719
imp 720 89
all 721
imp 722 89
imp 723 89
all 724
imp 725 89
+ 479 716
+ 17 718
= 727 728
imp 729 89
all 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
imp 726 736
imp 737 89
imp 738 89
imp 714 739
imp 740 89
imp 449 741
imp 434 742
imp 418 743
imp 400 744
imp 702 745
all 746
all 747
all 748
all 749
all 750
s 391
* 752 117
s 753
= 506 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 402
= 132 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
* 752 5
s 768
= 379 769
imp 770 89
all 771
imp 772 89
* 1 769
+ 774 230
= 17 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 773 780
imp 781 89
imp 782 89
imp 767 783
imp 784 89
imp 785 89
imp 751 786
imp 787 89
imp 788 89
imp 378 789
imp 790 89
imp 791 89
imp 362 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
all 804
imp 805 89
= 229 402
imp 807 89
all 808
imp 809 89
= 401 402
imp 811 89
all 812
imp 813 89
imp 814 89
imp 810 815
imp 816 89
* 346 117
* 463 17
+ 818 819
* 409 5
+ 820 821
* 409 1
+ 230 823
= 822 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
* 346 17
+ 117 832
+ 833 821
+ 132 823
= 834 835
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
imp 831 843
imp 844 89
imp 845 89
imp 817 846
imp 847 89
imp 848 89
imp 806 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 698 857
all 858
all 859
all 860
all 861
= 363 5
imp 863 89
all 864
imp 865 89
= 25 69
imp 867 89
all 868
imp 869 89
imp 866 870
all 871
all 872
= 70 5
imp 874 89
all 875
imp 876 89
imp 197 113
imp 877 878
all 879
all 880
= 8 0
imp 882 89
all 883
imp 884 89
imp 885 196
all 886
* 117 1
= 888 17
imp 889 89
all 890
imp 891 89
= 888 18
imp 893 89
all 894
imp 895 89
= 888 5
imp 897 89
all 898
imp 899 89
imp 896 900
imp 892 901
all 902
all 903
all 904
imp 896 892
imp 900 906
all 907
all 908
all 909
+ 17 153
+ 0 888
= 911 912
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 877
all 920
all 921
+ 17 132
* 230 5
+ 923 924
+ 17 117
* 230 1
+ 926 927
= 925 928
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
+ 132 924
+ 117 927
= 936 937
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 935 944
all 945
all 946
all 947
all 948
* 132 5
+ 117 950
* 132 1
+ 17 952
= 951 953
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
+ 17 950
+ 117 952
= 961 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 960 969
all 970
all 971
all 972
imp 944 935
all 974
all 975
all 976
all 977
imp 877 919
all 979
all 980
+ 117 17
+ 982 952
= 951 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 900
imp 900 990
imp 992 89
imp 991 993
imp 994 89
all 995
all 996
all 997
+ 926 1
= 999 5
imp 1000 89
all 1001
imp 1002 89
imp 191 1003
imp 960 1004
all 1005
all 1006
all 1007
+ 5 117
= 174 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 113
imp 960 1014
all 1015
all 1016
all 1017
= 174 117
imp 1019 89
all 1020
imp 1021 89
= 7 117
imp 1023 89
all 1024
imp 1025 89
imp 1026 109
imp 1022 1027
imp 960 1028
all 1029
all 1030
all 1031
+ 117 924
+ 17 927
= 1033 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 936 1034
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1041 1048
imp 944 1049
all 1050
all 1051
all 1052
all 1053
= 229 409
imp 1055 89
all 1056
imp 1057 89
= 401 409
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1058 1063
imp 1064 89
= 174 409
imp 1066 89
all 1067
imp 1068 89
= 7 409
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1069 1074
imp 1075 89
* 346 409
* 463 402
+ 1077 1078
* 384 5
+ 1079 1080
* 384 1
+ 230 1082
= 1081 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
* 346 402
+ 409 1091
+ 1092 1080
+ 132 1082
= 1093 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1090 1102
imp 1103 89
+ 117 1082
= 1081 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
+ 17 1082
= 1093 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1112 1121
imp 1122 89
= 117 5
= 17 1
imp 1125 89
imp 1124 1126
imp 1127 89
imp 1123 1128
imp 1104 1129
imp 1076 1130
imp 1065 1131
all 1132
all 1133
all 1134
all 1135
all 1136
all 1137
all 1138
s 384
+ 1140 1
= 1141 754
imp 1142 89
all 1143
imp 1144 89
+ 759 384
= 132 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
+ 643 1
= 1154 769
imp 1155 89
all 1156
imp 1157 89
+ 774 409
= 17 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 1166 89
imp 1153 1167
imp 1168 89
imp 1169 89
imp 751 1170
imp 1171 89
imp 1172 89
imp 378 1173
imp 1174 89
imp 1175 89
imp 362 1176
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
imp 806 1128
imp 1190 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
imp 866 202
all 1199
+ 69 1
= 1201 117
imp 1202 89
imp 1026 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 866 1211
all 1212
all 1213
= 17 0
= 5 0
imp 1215 1216
= 363 117
imp 1218 89
all 1219
imp 1220 89
= 7 132
imp 1222 89
all 1223
imp 1224 89
* 117 17
+ 1226 1
= 1227 132
imp 1228 89
imp 1225 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1221 1234
imp 1235 89
imp 1217 1236
imp 1237 89
imp 1205 1238
all 1239
all 1240
all 1241
all 1242
imp 1216 196
= 363 17
imp 1245 89
all 1246
imp 1247 89
imp 1248 1208
imp 1249 89
imp 1244 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
all 1255
all 1256
= 401 230
imp 1258 89
all 1259
imp 1260 89
* 132 117
+ 1262 17
= 1263 230
imp 1264 89
imp 1261 1265
imp 1266 89
= 7 230
imp 1268 89
all 1269
imp 1270 89
+ 950 1
= 1272 230
imp 1273 89
imp 1271 1274
imp 1275 89
imp 1276 1128
imp 1267 1277
all 1278
all 1279
all 1280
all 1281
all 1282
all 1283
= 1 117
imp 1215 1285
+ 888 5
= 1287 132
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1026 1292
imp 1293 89
imp 1221 1294
imp 1295 89
imp 1286 1296
imp 1297 89
imp 1298 1205
imp 1238 1299
imp 1221 1300
all 1301
all 1302
all 1303
all 1304
imp 1298 1202
imp 1238 1306
all 1307
all 1308
all 1309
all 1310
= 1 17
imp 1216 1312
+ 70 5
= 1314 117
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 224 1319
imp 1320 89
imp 1248 1321
imp 1322 89
imp 1313 1323
imp 1324 89
+ 132 888
= 911 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1325 1333
all 1334
all 1335
all 1336
+ 138 924
+ 982 927
= 1338 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 944 1346
all 1347
all 1348
all 1349
all 1350
* 402 5
+ 230 1352
* 402 1
+ 132 1354
= 1353 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
+ 117 1352
+ 17 1354
= 1363 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
+ 230 117
+ 1372 1352
+ 138 1354
= 1373 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1371 1381
imp 1362 1382
all 1383
all 1384
all 1385
all 1386
all 1387
+ 151 924
+ 1226 927
= 1389 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 944 1397
all 1398
all 1399
all 1400
all 1401
* 17 132
+ 1403 924
* 17 117
+ 1405 927
= 1404 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 944 1413
all 1414
all 1415
all 1416
all 1417
* 230 117
+ 1419 1352
+ 151 1354
= 1420 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1371 1428
imp 1362 1429
all 1430
all 1431
all 1432
all 1433
all 1434
+ 17 888
= 911 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
all 1443
all 1444
= 450 0
= 391 51
imp 1446 1447
= 363 466
imp 1449 89
all 1450
imp 1451 89
v n10
s 1453
+ 1454 1
= 1455 466
imp 1456 89
all 1457
imp 1458 89
+ 469 1453
= 1460 51
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
imp 1452 1467
imp 1468 89
imp 1448 1469
imp 1470 89
= 384 346
imp 1446 1472
+ 752 1
= 1474 466
imp 1475 89
all 1476
imp 1477 89
+ 469 391
= 1479 346
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1478 1484
imp 1485 89
imp 1452 1486
imp 1487 89
imp 1473 1488
imp 1489 89
= 409 463
imp 1446 1491
= 1141 466
imp 1493 89
all 1494
imp 1495 89
+ 469 384
= 1497 463
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1496 1502
imp 1503 89
imp 1452 1504
imp 1505 89
imp 1492 1506
imp 1507 89
v n11
* 1509 384
= 402 1510
imp 1446 1511
= 1154 466
imp 1513 89
all 1514
imp 1515 89
+ 469 409
* 450 391
= 1517 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
imp 1452 1525
imp 1526 89
imp 1512 1527
imp 1528 89
* 409 1453
= 230 1530
imp 1446 1531
= 506 466
imp 1533 89
all 1534
imp 1535 89
+ 469 402
* 384 1509
= 1537 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
imp 1452 1545
imp 1546 89
imp 1532 1547
imp 1548 89
* 230 391
= 132 1550
imp 1446 1551
= 379 466
imp 1553 89
all 1554
imp 1555 89
+ 469 230
* 402 1453
= 1557 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1452 1565
imp 1566 89
imp 1552 1567
imp 1568 89
+ 402 132
= 5 1570
imp 1446 1571
+ 469 17
+ 409 230
= 1573 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 598 1579
imp 1580 89
imp 1452 1581
imp 1582 89
imp 1572 1583
imp 1584 89
* 1509 391
= 117 1586
imp 1446 1587
= 229 466
imp 1589 89
all 1590
imp 1591 89
+ 469 132
* 450 1453
= 1593 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1452 1601
imp 1602 89
imp 1588 1603
imp 1604 89
* 1453 384
= 17 1606
imp 1446 1607
= 401 466
imp 1609 89
all 1610
imp 1611 89
+ 469 117
= 1613 1586
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 1452 1620
imp 1621 89
imp 1608 1622
imp 1623 89
= 1 982
imp 1446 1625
+ 469 5
+ 132 117
= 1627 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 602 1633
imp 1634 89
imp 1452 1635
imp 1636 89
imp 1626 1637
imp 1638 89
* 346 466
* 463 450
+ 1640 1641
+ 1642 607
= 1643 610
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
* 346 450
+ 466 1651
+ 1652 607
= 1653 619
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1650 1661
imp 1662 89
imp 1639 1663
imp 1624 1664
imp 1605 1665
imp 1585 1666
imp 1569 1667
imp 1549 1668
imp 1529 1669
imp 1508 1670
imp 1490 1671
imp 1471 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
all 1679
all 1680
all 1681
all 1682
all 1683
all 1684
all 1685
= 1 5
imp 1216 1687
= 1314 17
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 224 1693
imp 1694 89
imp 1248 1695
imp 1696 89
imp 1688 1697
imp 1698 89
imp 1699 196
imp 1248 1700
all 1701
all 1702
imp 1703 89
imp 1686 1704
imp 1705 89
hyp
mp 1198 1707 1707
mp 1686 1707 1707
mp 1703 1709 1707
intro 1710
mp 1706 1708 1711
intro 1712
intro 1713
= 174 132
imp 1715 89
all 1716
imp 1717 89
imp 1225 109
imp 1718 1719
imp 1041 1720
all 1721
spec 1031 5 1707
spec 1722 1 1723
spec 1029 0 1724
+ 117 153
= 1726 912
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
+ 117 888
= 911 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
+ 132 952
= 951 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
+ 132 950
= 1750 953
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 960
imp 1749 1758
+ 132 1352
+ 117 1354
= 1760 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
= 1760 1364
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1371 1775
imp 1768 1776
all 1777
all 1778
spec 1053 5 1707
spec 1779 1 1780
spec 1051 5 1781
spec 1759 0 1782
imp 1215 1312
= 1287 117
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1026 1789
imp 1790 89
imp 1221 1791
imp 1792 89
imp 1784 1793
imp 1794 89
= 961 1742
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1795 1802
imp 1216 1285
= 1314 132
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 224 1809
imp 1810 89
imp 1248 1811
imp 1812 89
imp 1804 1813
imp 1814 89
+ 230 888
= 911 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1815 1823
all 1824
spec 1336 5 1707
spec 1825 5 1826
spec 1803 1 1827
mp 1699 1828 1707
mp 1741 1783 1829
refl 0
law 1831
+ 0 952
= 961 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
refl 5
law 1841
* 17 0
+ 17 1843
+ 0 70
= 1844 1845
imp 1846 89
all 1847
imp 1848 89
spec 1731 0 1707
* 5 0
+ 5 1851
* 5 51
+ 0 1853
= 1852 1854
spec 1847 51 1707
= 1844 1
* 17 51
+ 0 1858
= 1 1859
= 1859 1
+ 0 5
spec 3 5 1707
= 1859 2
spec 53 5 1707
refl 1854
law 1866
subst 1864 1853 5 1865 1867
subst 1861 1862 5 1863 1868
subst 1860 1854 5 1869 1867
+ 5 0
add0 5
law 1872
= 1844 25
mul0 5
law 1875
refl 1852
law 1877
subst 1874 1851 0 1876 1878
subst 1857 1871 5 1873 1879
subst 1857 5 1854 1870 1880
mp 1855 1856 1881
intro 1882
mp 1849 1850 1883
intro 1884
subst 1840 5 5 1842 1885
subst 1757 0 0 1832 1886
mp 1733 1830 1887
mp 919 1725 1888
mp 1696 1707 1707
intro 1890
intro 1891
mp 1698 1707 1892
intro 1893
dne 1894
mp 1248 1895 1707
mp 224 1707 1707
intro 1897
intro 1898
mp 1694 1896 1899
intro 1900
dne 1901
mp 224 1889 1902
mp 1248 1903 1707
intro 1904
intro 1905
gen 1906
gen 1907
mp 1703 1714 1908
intro 1909
* 346 606
* 463 466
+ 1911 1912
* 703 5
+ 1913 1914
* 703 1
+ 17 1916
= 1915 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
+ 17 1914
+ 132 1916
= 1925 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
* 1509 346
* 463 1453
* 1935 51
+ 1934 1936
* 346 1509
+ 1938 1935
* 450 346
* 463 1509
* 1941 51
+ 1940 1942
= 1943 1
+ 1509 1509
+ 1453 1945
+ 1453 1946
+ 1453 1947
+ 1651 1941
= 1 1949
= 1949 1
+ 1453 1453
+ 1453 1952
+ 1945 1953
+ 450 450
+ 1509 1945
+ 1955 1956
= 1957 1
+ 1453 1509
+ 1453 1959
+ 1453 1960
+ 1509 1961
+ 1509 450
+ 1509 1963
+ 1509 1964
+ 450 1965
= 1966 1
+ 1509 1960
+ 1453 1968
+ 450 1964
+ 1509 1970
+ 1509 1
= 1971 1972
= 1970 1
+ 1509 1959
+ 1453 1975
+ 450 1963
+ 1509 1977
= 1978 1972
+ 450 1972
+ 450 1
+ 1509 1981
= 1980 1982
+ 466 8
+ 466 1
+ 5 1985
= 1984 1986
all 1987
spec 34 1509 1707
spec 1988 1453 1989
spec 1983 1509 1990
refl 1976
law 1992
subst 1979 1975 1946 1991 1993
spec 1983 1959 1990
subst 1974 1976 1947 1994 1995
refl 1969
law 1997
subst 1973 1968 1947 1996 1998
spec 1983 1960 1990
subst 1967 1969 1948 1999 2000
+ 1509 1953
+ 1509 2002
+ 450 1956
+ 450 2004
= 2005 1981
= 2004 1
+ 1509 1952
+ 1453 2008
+ 450 1945
+ 1509 2010
= 2011 1972
= 2010 1
+ 1509 1453
+ 1453 2014
+ 450 1509
+ 1509 2016
= 2017 1972
+ 1 450
= 1981 2019
spec 15 1509 1707
spec 2020 1453 2021
refl 2015
law 2023
subst 2018 2014 1959 2022 2024
spec 1983 1453 1990
subst 2013 2015 1960 2025 2026
refl 2009
law 2028
subst 2012 2008 1960 2027 2029
spec 1983 1952 1990
subst 2007 2009 1961 2030 2031
refl 2003
law 2033
subst 2006 2002 1961 2032 2034
+ 1955 1
+ 450 1981
= 2036 2037
+ 466 5
+ 2039 1
= 2040 1984
all 2041
spec 23 1509 1707
spec 2042 1509 2043
spec 2038 1953 2044
subst 1958 2003 1962 2035 2045
subst 1958 1962 1948 2001 2046
+ 1945 1935
+ 1955 1941
= 2049 2036
= 1941 1
+ 51 51
+ 51 2052
* 2053 1453
* 2053 1509
= 2055 1
* 51 1453
* 2052 1453
+ 2057 2058
* 51 1509
* 2052 1509
+ 2060 2061
= 2062 1
+ 1453 2058
+ 1509 2061
= 2065 1972
= 2061 1
+ 2057 2057
+ 2060 2060
= 2069 1
+ 1453 2057
+ 1509 2060
= 2072 1972
spec 56 1453 1707
refl 2071
law 2075
subst 2073 2057 1453 2074 2076
+ 1 2060
= 2069 2078
refl 2068
law 2080
subst 2079 2057 1453 2074 2081
subst 2070 2071 1952 2077 2082
* 2052 1
+ 55 55
= 2084 2085
+ 51 5
* 2087 1
+ 55 59
= 2088 2089
all 2090
spec 80 51 1707
spec 2091 51 2092
spec 2086 1453 2093
subst 2067 2068 1952 2083 2094
refl 2064
law 2096
subst 2066 2058 1952 2095 2097
+ 1 2061
= 2062 2099
refl 2059
law 2101
subst 2100 2057 1453 2074 2102
subst 2063 2064 1953 2098 2103
* 2053 1
+ 55 2084
= 2105 2106
spec 2091 2052 2092
spec 2107 1453 2108
subst 2056 2059 1953 2104 2109
* 1 1509
= 1941 2111
= 463 1
+ 2052 51
+ 2052 1
+ 51 363
= 2115 2116
+ 2087 1
+ 51 8
= 2118 2119
all 2120
spec 23 51 1707
spec 2121 51 2122
spec 2117 51 2123
s 2052
= 1 2114
= 2114 1
+ 2052 0
s 2128
= 2129 198
add0 2052
law 2131
refl 2129
law 2133
subst 2130 2128 2052 2132 2134
addS 2052 0
law 2136
subst 2127 2129 2125 2135 2137
refl 2114
law 2139
subst 2126 2114 2125 2138 2140
= 463 198
= 1 2052
= 2052 1
+ 51 0
s 2145
= 2146 198
add0 51
law 2148
refl 2146
law 2150
subst 2147 2145 51 2149 2151
addS 51 0
law 2153
subst 2144 2146 346 2152 2154
refl 2052
law 2156
subst 2143 2052 346 2155 2157
refl 463
law 2159
subst 2142 346 2052 2158 2160
subst 2113 2125 2114 2141 2161
subst 2113 2114 2053 2124 2162
refl 1935
law 2164
subst 2112 463 2053 2163 2165
subst 2051 2054 1953 2110 2166
refl 2048
law 2168
subst 2050 1935 1953 2167 2169
+ 1 1941
= 1949 2171
= 1651 1
* 2052 450
= 2174 1
* 51 450
+ 2176 2176
= 2177 1
+ 450 2176
= 2179 1981
spec 56 1509 1707
refl 2072
law 2182
subst 2180 2060 1509 2181 2183
+ 1 2176
= 2177 2185
refl 2069
law 2187
subst 2186 2060 1509 2181 2188
subst 2178 2072 1945 2184 2189
spec 2086 1509 2093
subst 2175 2069 1945 2190 2191
* 1 450
= 1651 2193
refl 1938
law 2195
subst 2194 346 2052 2158 2196
subst 2173 2061 1945 2192 2197
refl 1939
law 2199
subst 2172 1938 1945 2198 2200
subst 1951 2048 1954 2170 2201
subst 1951 1954 1948 2047 2202
subst 1950 1939 1948 2203 2200
+ 1945 1936
+ 1955 1942
= 2206 2036
= 1942 1
* 1953 51
* 1956 51
= 2210 1
* 1453 51
* 1952 51
+ 2212 2213
* 1509 51
* 1945 51
+ 2215 2216
= 2217 1
+ 1453 2213
+ 1509 2216
= 2220 1972
= 2216 1
+ 2212 2212
+ 2215 2215
= 2224 1
+ 1453 2212
+ 1509 2215
= 2227 1972
spec 53 1453 1707
refl 2226
law 2230
subst 2228 2212 1453 2229 2231
+ 1 2215
= 2224 2233
refl 2223
law 2235
subst 2234 2212 1453 2229 2236
subst 2225 2226 1952 2232 2237
* 1945 1
* 1509 1
+ 2240 2240
= 2239 2241
+ 450 5
* 2243 1
* 450 1
+ 2245 59
= 2244 2246
all 2247
spec 80 1453 1707
spec 2248 1453 2249
spec 2242 51 2250
subst 2222 2223 1952 2238 2251
refl 2219
law 2253
subst 2221 2213 1952 2252 2254
+ 1 2216
= 2217 2256
refl 2214
law 2258
subst 2257 2212 1453 2229 2259
subst 2218 2219 1953 2255 2260
* 1956 1
+ 2240 2239
= 2262 2263
spec 2248 1952 2249
spec 2264 51 2265
subst 2211 2214 1953 2261 2266
= 1942 52
refl 1936
law 2269
subst 2268 1935 1953 2167 2270
subst 2208 2209 1953 2267 2271
refl 2205
law 2273
subst 2207 1936 1953 2272 2274
+ 1 1942
= 1943 2276
= 1940 1
* 1509 2052
* 450 2052
= 2280 1
* 450 51
+ 2282 2282
= 2283 1
+ 450 2282
= 2285 1981
spec 53 1509 1707
refl 2227
law 2288
subst 2286 2215 1509 2287 2289
+ 1 2282
= 2283 2291
refl 2224
law 2293
subst 2292 2215 1509 2287 2294
subst 2284 2227 1945 2290 2295
* 450 363
+ 2282 2245
= 2297 2298
* 466 8
+ 467 469
= 2300 2301
all 2302
spec 74 1509 1707
spec 2303 51 2304
spec 2299 51 2305
subst 2281 2224 1945 2296 2306
= 1940 2245
refl 1934
law 2309
subst 2308 346 2052 2158 2310
subst 2278 2279 1945 2307 2311
refl 1937
law 2313
subst 2277 1934 1945 2312 2314
subst 1944 2205 1954 2275 2315
subst 1944 1954 1948 2047 2316
subst 1944 1948 1939 2204 2317
+ 117 607
* 466 346
* 1641 51
+ 2320 2321
+ 2322 609
= 2319 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
+ 132 1914
= 2331 1917
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 1933
+ 117 716
= 2340 728
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
+ 17 716
= 2348 719
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2347 2355
all 2356
spec 972 450 1707
spec 2357 5 2358
spec 2339 1937 2359
+ 384 402
+ 2361 607
= 2362 2323
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
+ 2361 609
= 2319 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
+ 391 409
+ 2378 1916
= 2331 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
+ 2378 1914
= 2387 1917
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 2338
imp 2386 2395
+ 230 716
= 2397 719
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
= 2397 728
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2347 2411
imp 2404 2412
all 2413
v n17
* 2415 5
+ 132 2416
* 2415 1
+ 117 2418
= 2417 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
+ 117 2416
+ 17 2418
= 2427 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 2417 2428
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2435 2442
imp 2426 2443
all 2444
all 2445
spec 1053 450 1707
spec 2446 5 2447
spec 2414 1570 2448
spec 2396 1937 2449
= 466 0
= 1 1574
imp 2451 2452
= 363 606
imp 2454 89
all 2455
imp 2456 89
= 7 606
imp 2458 89
all 2459
imp 2460 89
+ 609 5
= 2462 2361
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2461 2467
imp 2468 89
imp 2457 2469
imp 2470 89
imp 2453 2471
imp 2472 89
= 1925 2379
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2473 2480
= 1 2361
imp 1216 2482
= 1314 2378
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 224 2488
imp 2489 89
imp 1248 2490
imp 2491 89
imp 2483 2492
imp 2493 89
+ 1453 384
+ 2495 888
= 911 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2494 2503
all 2504
spec 1336 1570 1707
spec 2505 450 2506
spec 2481 5 2507
mp 1585 2508 1707
mp 2377 2450 2509
+ 402 607
+ 2321 609
= 2511 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
+ 384 607
+ 2320 609
= 2520 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
+ 391 1914
* 606 346
+ 2530 1916
= 2529 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
+ 409 1914
= 2539 1917
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
+ 2530 17
+ 2547 1916
= 2387 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2546 2555
imp 2538 2556
+ 1453 716
* 703 346
+ 2559 718
= 2558 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
+ 1453 117
+ 2568 716
+ 2559 17
+ 2570 718
= 2569 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2347 2578
imp 2567 2579
all 2580
+ 1509 2416
+ 132 2418
= 2582 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
+ 1509 117
+ 2591 2416
+ 138 2418
= 2592 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2435 2600
imp 2590 2601
all 2602
all 2603
v n18
* 2605 5
+ 230 2606
* 2605 1
+ 132 2608
= 2607 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
+ 117 2606
+ 17 2608
= 2617 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
+ 1372 2606
+ 138 2608
= 2626 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2625 2634
imp 2616 2635
all 2636
all 2637
all 2638
spec 1387 450 1707
spec 2639 402 2640
spec 2604 1934 2641
spec 2581 132 2642
spec 2557 1936 2643
* 466 1453
+ 2645 607
= 2646 2521
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
+ 2645 609
= 2520 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
* 606 1509
+ 2662 1916
= 2529 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
+ 2662 1914
= 2671 1917
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
= 2529 1917
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2678 2685
imp 2670 2686
= 2558 719
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
= 2558 728
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2347 2701
imp 2694 2702
all 2703
spec 2446 402 2447
spec 2704 1510 2705
spec 2687 1934 2706
= 1 1518
imp 2451 2708
= 2462 2645
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2461 2714
imp 2715 89
imp 2457 2716
imp 2717 89
imp 2709 2718
imp 2719 89
= 1925 2663
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2720 2727
= 1 2645
imp 1216 2729
= 1314 2662
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 224 2735
imp 2736 89
imp 1248 2737
imp 2738 89
imp 2730 2739
imp 2740 89
* 703 450
+ 2742 888
= 911 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2741 2750
all 2751
spec 1336 1510 1707
spec 2752 450 2753
spec 2728 402 2754
mp 1529 2755 1707
mp 2661 2707 2756
+ 1453 607
+ 346 609
= 2758 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
+ 466 607
+ 466 609
= 2767 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
+ 606 1914
+ 606 1916
= 2776 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
+ 1509 1914
= 2785 1917
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
* 606 17
+ 2793 1916
= 2671 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2792 2801
imp 2784 2802
+ 703 716
+ 703 718
= 2804 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
* 703 117
+ 2813 716
* 703 17
+ 2815 718
= 2814 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2347 2823
imp 2812 2824
all 2825
+ 715 2416
= 2827 2583
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
* 715 117
+ 2835 2416
+ 151 2418
= 2836 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2435 2844
imp 2834 2845
all 2846
all 2847
+ 1419 2606
+ 151 2608
= 2849 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2625 2857
imp 2616 2858
all 2859
all 2860
all 2861
spec 1434 450 1707
spec 2862 1509 2863
spec 2848 1509 2864
spec 2826 384 2865
spec 2803 346 2866
= 1925 1917
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
spec 1444 450 1707
spec 2874 1509 2875
mp 2775 2867 2876
= 1 346
imp 2451 2878
= 2462 346
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2461 2884
imp 2885 89
imp 2457 2886
imp 2887 89
imp 2879 2888
imp 2889 89
+ 346 1916
= 1925 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2890 2898
imp 1216 2878
= 1314 346
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 224 2905
imp 2906 89
imp 1248 2907
imp 2908 89
imp 2900 2909
imp 2910 89
+ 346 888
= 911 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2911 2919
all 2920
spec 1336 346 1707
spec 2921 450 2922
spec 2899 384 2923
mp 1490 2924 1707
mp 2766 2877 2925
mp 2653 2757 2926
mp 2528 2644 2927
* 409 1509
+ 2929 607
= 2930 2512
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
+ 2929 609
= 2511 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
* 384 450
+ 2946 1916
= 2539 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
+ 2946 1914
= 2955 1917
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 2546
imp 2954 2963
+ 384 716
= 2965 719
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
= 2965 728
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2347 2979
imp 2972 2980
all 2981
spec 2446 132 2447
spec 2982 1550 2983
spec 2964 1936 2984
= 1 1558
imp 2451 2986
= 2462 2929
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2461 2992
imp 2993 89
imp 2457 2994
imp 2995 89
imp 2987 2996
imp 2997 89
= 1925 2947
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 2998 3005
= 1 2929
imp 1216 3007
= 1314 2946
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 224 3013
imp 3014 89
imp 1248 3015
imp 3016 89
imp 3008 3017
imp 3018 89
* 391 466
+ 3020 888
= 911 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3019 3028
all 3029
spec 1336 1550 1707
spec 3030 450 3031
spec 3006 132 3032
mp 1569 3033 1707
mp 2945 2985 3034
+ 1509 607
+ 51 609
= 3036 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
+ 409 607
+ 1641 609
= 3045 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
+ 384 1914
+ 1912 1916
= 3054 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
+ 450 1914
= 3063 1917
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
* 1912 17
+ 3071 1916
= 2955 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3070 3079
imp 3062 3080
+ 391 716
* 463 606
+ 3083 718
= 3082 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
* 391 117
+ 3092 716
* 3083 17
+ 3094 718
= 3093 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 2347 3102
imp 3091 3103
all 3104
+ 1453 2416
= 3106 2583
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
* 1453 117
+ 3114 2416
= 3115 2837
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 2435 3122
imp 3113 3123
all 3124
all 3125
spec 2862 230 2863
spec 3126 1935 3127
spec 3105 391 3128
spec 3081 51 3129
* 391 450
+ 3131 607
= 3132 3046
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
+ 3131 609
= 3045 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
* 1453 466
+ 3148 1916
= 3054 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
+ 3148 1914
= 3157 1917
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
= 3054 1917
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3164 3171
imp 3156 3172
= 3082 719
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
= 3082 728
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 2347 3187
imp 3180 3188
all 3189
spec 2446 230 2447
spec 3190 1530 3191
spec 3173 1935 3192
= 1 1538
imp 2451 3194
= 2462 3131
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 2461 3200
imp 3201 89
imp 2457 3202
imp 3203 89
imp 3195 3204
imp 3205 89
= 1925 3149
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3206 3213
= 1 3131
imp 1216 3215
= 1314 3148
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 224 3221
imp 3222 89
imp 1248 3223
imp 3224 89
imp 3216 3225
imp 3226 89
* 1509 606
+ 3228 888
= 911 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3227 3236
all 3237
spec 1336 1530 1707
spec 3238 450 3239
spec 3214 230 3240
mp 1549 3241 1707
mp 3147 3193 3242
* 1453 463
* 1509 463
= 3245 1
= 1 1941
subst 3247 1935 1953 2167 2165
* 1453 2053
* 1509 2053
= 3250 1
* 1453 2052
+ 2212 3252
+ 2215 2279
= 3254 1
+ 1453 3252
+ 1509 2279
= 3257 1972
= 2279 1
* 1509 363
+ 2215 2240
= 3260 3261
* 450 8
* 450 5
+ 3264 2245
= 3263 3265
all 3266
spec 74 1453 1707
spec 3267 51 3268
spec 3262 51 3269
subst 3259 2223 1952 2238 3270
refl 3256
law 3272
subst 3258 3252 1952 3271 3273
+ 1 2279
= 3254 3275
refl 3253
law 3277
subst 3276 2212 1453 2229 3278
subst 3255 3256 1953 3274 3279
spec 3262 2052 3269
subst 3251 3253 1953 3280 3281
= 3245 2240
refl 3244
law 3284
subst 3283 463 2053 2163 3285
subst 3246 3249 1953 3282 3286
subst 3246 1953 1935 3248 3287
* 466 463
+ 3289 1916
= 1925 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
* 1453 409
= 2240 2111
spec 66 1453 1707
spec 3299 409 3300
+ 391 607
+ 463 609
= 3302 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
+ 450 607
+ 450 609
= 3311 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
+ 466 1914
+ 466 1916
= 3320 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
+ 1453 1914
= 3329 1917
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
+ 2645 1914
* 466 17
+ 3338 1916
= 3337 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3336 3346
imp 3328 3347
+ 606 716
+ 606 718
= 3349 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
* 606 117
+ 3358 716
+ 2793 718
= 3359 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 2347 3367
imp 3357 3368
all 3369
+ 703 2416
= 3371 2583
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
+ 2813 2416
= 3379 2837
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 2435 3386
imp 3378 3387
all 3388
all 3389
spec 2862 1453 2863
spec 3390 1453 3391
spec 3370 409 3392
spec 3348 463 3393
spec 2874 1453 2875
mp 3319 3394 3395
= 1 463
imp 2451 3397
= 2462 463
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 2461 3403
imp 3404 89
imp 2457 3405
imp 3406 89
imp 3398 3407
imp 3408 89
+ 463 1916
= 1925 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3409 3417
imp 1216 3397
= 1314 463
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 224 3424
imp 3425 89
imp 1248 3426
imp 3427 89
imp 3419 3428
imp 3429 89
+ 463 888
= 911 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3430 3438
all 3439
spec 1336 463 1707
spec 3440 450 3441
spec 3418 409 3442
mp 1508 3443 1707
mp 3310 3396 3444
subst 3297 3298 1530 3301 3445
subst 3164 3244 1935 3288 3446
mp 3139 3243 3447
mp 3053 3130 3448
= 1 51
imp 2451 3450
= 2462 51
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 2461 3456
imp 3457 89
imp 2457 3458
imp 3459 89
imp 3451 3460
imp 3461 89
+ 51 1916
= 1925 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3462 3470
imp 1216 3450
= 1314 51
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 224 3477
imp 3478 89
imp 1248 3479
imp 3480 89
imp 3472 3481
imp 3482 89
+ 51 888
= 911 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3483 3491
all 3492
spec 1336 51 1707
spec 3493 450 3494
spec 3471 391 3495
mp 1471 3496 1707
mp 3044 3449 3497
mp 2937 3035 3498
mp 2519 2928 3499
mp 2369 2510 3500
mp 2330 2360 3501
subst 1933 1937 1939 2318 3502
subst 1924 5 5 1842 3503
mp 1650 1707 3504
+ 606 1640
+ 3506 1914
= 3507 1917
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
refl 1
law 3515
+ 117 1916
= 1925 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
* 1453 346
+ 2215 3525
* 346 1453
+ 1509 3527
+ 2282 1934
= 3529 1
+ 450 1938
= 1 3531
= 3531 1
= 3531 1981
= 1938 1
= 1938 2111
refl 3527
law 3537
subst 3536 346 2052 2158 3538
subst 3535 2058 1952 2095 3539
refl 3528
law 3541
subst 3534 3527 1952 3540 3542
subst 3533 2008 1960 2027 3543
subst 3532 3528 1960 3544 3542
+ 1509 3525
+ 450 1934
= 3547 1981
= 1934 1
= 1934 2240
refl 3525
law 3551
subst 3550 346 2052 2158 3552
subst 3549 3252 1952 3271 3553
refl 3546
law 3555
subst 3548 3525 1952 3554 3556
+ 1 1934
= 3529 3558
refl 3526
law 3560
subst 3559 2215 1509 2287 3561
subst 3530 3546 2008 3557 3562
subst 3530 2008 1960 2027 3563
subst 3530 1960 3528 3545 3564
+ 17 607
* 466 51
+ 3567 1940
+ 3568 609
= 3566 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
+ 117 1914
= 3577 1917
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 3524
spec 2357 1 2358
spec 3585 3526 3586
+ 230 132
+ 3588 607
= 3589 3569
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
+ 3588 609
= 3566 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
+ 402 230
+ 3605 1916
= 3577 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
+ 3605 1914
= 3614 1917
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 3584
imp 3613 3622
+ 132 716
= 3624 719
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
= 3624 728
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 2347 3638
imp 3631 3639
all 3640
spec 2446 1 2447
spec 3641 982 3642
spec 3623 3526 3643
= 1 1628
imp 2451 3645
= 2462 3588
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 2461 3651
imp 3652 89
imp 2457 3653
imp 3654 89
imp 3646 3655
imp 3656 89
= 1925 3606
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3657 3664
= 1 3588
imp 1216 3666
= 1314 3605
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 224 3672
imp 3673 89
imp 1248 3674
imp 3675 89
imp 3667 3676
imp 3677 89
+ 409 402
+ 3679 888
= 911 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3678 3687
all 3688
spec 1336 982 1707
spec 3689 450 3690
spec 3665 1 3691
mp 1639 3692 1707
mp 3604 3644 3693
+ 132 607
+ 1940 609
= 3695 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
+ 230 607
+ 3567 609
= 3704 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
+ 402 1914
* 606 51
+ 3714 1916
= 3713 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
+ 230 1914
= 3723 1917
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
+ 3714 17
+ 3731 1916
= 3614 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3730 3739
imp 3722 3740
+ 409 716
* 703 51
+ 3743 718
= 3742 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
+ 409 117
+ 3752 716
+ 3743 17
+ 3754 718
= 3753 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 2347 3762
imp 3751 3763
all 3764
+ 384 2416
= 3766 2583
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
+ 384 117
+ 3774 2416
= 3775 2593
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 2435 3782
imp 3773 3783
all 3784
all 3785
spec 2639 117 2640
spec 3786 2215 3787
spec 3765 17 3788
spec 3741 3525 3789
* 466 1509
+ 3791 607
= 3792 3705
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
+ 3791 609
= 3704 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
* 606 450
+ 3808 1916
= 3713 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
+ 3808 1914
= 3817 1917
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
= 3713 1917
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3824 3831
imp 3816 3832
= 3742 719
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
= 3742 728
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 2347 3847
imp 3840 3848
all 3849
spec 2446 117 2447
spec 3850 1586 3851
spec 3833 2215 3852
= 1 1594
imp 2451 3854
= 2462 3791
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 2461 3860
imp 3861 89
imp 2457 3862
imp 3863 89
imp 3855 3864
imp 3865 89
= 1925 3809
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3866 3873
= 1 3791
imp 1216 3875
= 1314 3808
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 224 3881
imp 3882 89
imp 1248 3883
imp 3884 89
imp 3876 3885
imp 3886 89
* 703 466
+ 3888 888
= 911 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3887 3896
all 3897
spec 1336 1586 1707
spec 3898 450 3899
spec 3874 117 3900
mp 1605 3901 1707
mp 3807 3853 3902
= 3817 2794
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3070 3910
imp 2784 3911
spec 2826 391 2865
spec 3912 51 3913
mp 2775 3914 2876
mp 3044 3915 3497
mp 3799 3903 3916
mp 3712 3790 3917
+ 1594 607
= 3919 3696
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
+ 1594 609
= 3695 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
+ 3791 1916
= 3723 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
+ 3791 1914
= 3943 1917
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 3730
imp 3942 3951
+ 402 716
= 3953 719
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
= 3953 728
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 2347 3967
imp 3960 3968
all 3969
spec 2446 17 2447
spec 3970 1606 3971
spec 3952 3525 3972
= 1 1586
imp 2451 3974
= 2462 1594
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 2461 3980
imp 3981 89
imp 2457 3982
imp 3983 89
imp 3975 3984
imp 3985 89
= 1925 3935
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3986 3993
imp 1216 3854
= 1314 3791
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 224 4000
imp 4001 89
imp 1248 4002
imp 4003 89
imp 3995 4004
imp 4005 89
+ 3808 888
= 911 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4006 4014
all 4015
spec 1336 1606 1707
spec 4016 450 4017
spec 3994 17 4018
mp 1624 4019 1707
mp 3934 3973 4020
= 3943 3339
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 2792 4028
imp 3328 4029
spec 3370 384 3392
spec 4030 346 4031
mp 3319 4032 3395
mp 2766 4033 2925
mp 3926 4021 4034
mp 3703 3918 4035
mp 3596 3694 4036
mp 3576 3587 4037
subst 3524 3526 3528 3565 4038
subst 3514 1 1 3516 4039
mp 1660 3505 4040
intro 4041
intro 4042
intro 4043
intro 4044
intro 4045
intro 4046
intro 4047
intro 4048
intro 4049
intro 4050
intro 4051
gen 4052
gen 4053
gen 4054
gen 4055
gen 4056
gen 4057
gen 4058
gen 4059
gen 4060
gen 4061
gen 4062
gen 4063
gen 4064
mp 1686 1910 4065
intro 4066
+ 5 1843
+ 5 70
= 4068 4069
imp 4070 89
all 4071
imp 4072 89
spec 1441 0 1707
+ 1 1851
= 4075 4075
spec 4071 0 1707
refl 4075
law 4078
mp 4076 4077 4079
intro 4080
mp 4073 4074 4081
intro 4082
gen 4083
gen 4084
mp 1445 4067 4085
intro 4086
+ 1262 1352
= 4088 1421
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
+ 1262 1354
= 1420 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
* 402 132
+ 4104 821
* 230 132
+ 4106 823
= 4105 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
+ 4106 821
+ 17 823
= 4115 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
= 4105 4116
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4123 4130
imp 4114 4131
* 409 230
+ 4133 1080
= 4134 1105
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
+ 117 1080
= 4142 1113
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
= 4134 1113
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4149 4156
imp 4141 4157
all 4158
* 391 5
+ 132 4160
* 391 1
+ 117 4162
= 4161 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
+ 117 4160
+ 17 4162
= 4171 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
= 4161 4172
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4179 4186
imp 4170 4187
all 4188
all 4189
spec 1053 132 1707
spec 4190 153 4191
spec 4159 69 4192
spec 4132 70 4193
+ 402 821
= 4195 824
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
* 402 17
+ 4203 821
* 230 17
+ 4205 823
= 4204 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4202 4213
+ 409 1080
= 4215 1105
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
* 409 17
+ 4223 1080
+ 1226 1082
= 4224 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4222 4232
all 4233
+ 151 4160
+ 1226 4162
= 4235 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4170 4243
all 4244
all 4245
spec 1401 132 1707
spec 4246 117 4247
spec 4234 17 4248
spec 4214 5 4249
mp 1362 4250 1707
mp 4103 4194 4251
+ 132 821
+ 117 823
= 4253 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
+ 1403 821
+ 1405 823
= 4262 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4261 4270
+ 230 1080
= 4272 1105
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
* 17 230
+ 4280 1080
+ 1405 1082
= 4281 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4279 4289
all 4290
+ 1403 4160
+ 1405 4162
= 4292 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4170 4300
all 4301
all 4302
spec 1417 132 1707
spec 4303 5 4304
spec 4291 1 4305
spec 4271 17 4306
mp 1371 4307 1707
mp 4095 4252 4308
intro 4309
intro 4310
gen 4311
gen 4312
gen 4313
gen 4314
gen 4315
mp 1435 4087 4316
intro 4317
* 117 230
+ 4319 1352
* 117 132
+ 4321 1354
= 4320 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
* 132 402
+ 4330 821
* 132 230
+ 4332 823
= 4331 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
* 402 1226
+ 4319 4341
= 4342 4322
imp 4343 89
all 4344
imp 4345 89
spec 4338 69 1707
* 230 69
+ 1403 4348
* 230 70
+ 1405 4350
= 4349 4351
spec 4344 70 1707
= 4342 1
* 17 936
+ 230 4203
* 117 4356
= 4357 1
* 17 937
* 117 1760
= 4360 1
* 1 4280
+ 4362 1405
* 402 153
+ 4321 4364
= 1 4365
= 4365 1
+ 1405 4362
+ 4321 1
+ 1 4321
= 4369 4370
spec 15 1405 1707
spec 4371 4362 4372
= 4365 4369
= 4364 1
* 1 17
* 230 4376
* 5 117
* 402 4378
= 4379 1
* 1 4205
* 402 117
* 5 4382
= 4383 59
* 1 402
= 1354 4385
spec 66 230 1707
spec 4386 17 4387
refl 4381
law 4389
subst 4384 4205 4280 4388 4390
* 1 230
* 4392 17
* 5 402
* 4394 1
* 5 1354
= 4395 4396
spec 86 1 1707
spec 85 230 4398
spec 4397 17 4399
* 927 17
* 1352 117
* 1 117
= 4402 4403
spec 4386 1 4387
refl 4401
law 4406
subst 4404 927 4392 4405 4407
= 1 4402
* 1352 1
* 402 59
= 4410 4411
* 821 1
* 409 59
= 4413 4414
all 4415
spec 86 230 1707
spec 4416 1 4417
spec 4412 17 4418
subst 4409 4401 4377 4419 4407
subst 4380 4401 4393 4408 4420
subst 4380 4393 4381 4400 4421
subst 4380 4381 4362 4391 4422
= 4364 1354
= 888 4403
spec 66 17 1707
spec 4425 1 4426
refl 4350
law 4428
subst 4424 70 4376 4427 4429
subst 4375 4377 4362 4423 4430
refl 4351
law 4432
subst 4374 4350 4362 4431 4433
subst 4367 4368 4363 4373 4434
subst 4366 4351 4363 4435 4433
+ 4392 117
* 17 4437
+ 4394 132
* 117 4439
= 4440 1
* 17 4392
+ 4442 1405
* 117 4394
+ 4444 4321
= 4445 4370
= 4444 1
* 4376 230
* 4378 1
* 5 888
= 4449 4450
spec 85 17 4398
spec 4451 230 4452
* 70 230
* 153 402
= 4455 4385
refl 4454
law 4457
subst 4456 70 4376 4427 4458
= 1 4455
* 153 1
* 117 59
= 4461 4462
* 950 1
* 132 59
= 4464 4465
all 4466
spec 86 17 1707
spec 4467 1 4468
spec 4463 230 4469
subst 4460 4454 4442 4470 4458
subst 4447 4454 4448 4459 4471
subst 4447 4448 4362 4453 4472
refl 4443
law 4474
subst 4446 4442 4362 4473 4475
+ 4394 1
* 117 4477
+ 4444 888
= 4478 4479
* 132 8
+ 950 952
= 4481 4482
all 4483
spec 74 17 1707
spec 4484 4392 4485
spec 4480 117 4486
subst 4441 4443 4363 4476 4487
= 4360 888
= 1760 1
+ 117 4392
+ 1 132
= 133 4492
spec 15 117 1707
spec 4493 4392 4494
= 1760 133
refl 937
law 4497
subst 4496 927 4392 4405 4498
subst 4490 4491 4437 4495 4499
refl 4359
law 4501
subst 4489 937 4437 4500 4502
subst 4361 4438 4363 4488 4503
subst 4361 4363 4351 4436 4504
= 4357 888
refl 4355
law 4507
subst 4506 936 937 1707 4508
subst 4358 4359 4351 4505 4509
* 5 4280
+ 4511 1403
= 1 4357
* 5 230
+ 4514 132
* 17 4515
* 17 402
+ 4517 230
* 117 4518
= 4519 1
* 17 4514
+ 4521 1403
* 117 4517
+ 4523 4319
+ 1 4319
= 4524 4525
= 4523 1
* 5 17
* 4528 230
* 1405 1
* 17 888
= 4530 4531
all 4463
spec 86 5 1707
spec 4533 17 4534
spec 4532 230 4535
* 69 230
* 1226 402
= 4538 4385
spec 4425 5 4426
refl 4537
law 4541
subst 4539 69 4528 4540 4542
= 1 4538
* 1226 1
* 117 70
= 4545 4546
spec 4467 5 4468
spec 4547 230 4548
subst 4544 4537 4521 4549 4542
subst 4527 4537 4529 4543 4550
subst 4527 4529 4511 4536 4551
refl 4522
law 4553
subst 4526 4521 4511 4552 4554
+ 4517 1
* 117 4556
+ 4523 888
= 4557 4558
spec 4484 4514 4485
spec 4559 132 4560
subst 4520 4522 4512 4555 4561
= 4356 1
+ 132 4514
+ 230 1
+ 1 230
= 4565 4566
spec 15 132 1707
spec 4567 4514 4568
= 4356 4565
spec 4386 5 4387
refl 936
law 4572
subst 4570 924 4514 4571 4573
subst 4563 4564 4515 4569 4574
subst 4506 936 4515 4575 4508
subst 4358 4516 4512 4562 4576
subst 4513 4355 4512 4577 4508
+ 1403 4511
+ 4319 1
= 4580 4525
spec 15 1403 1707
spec 4581 4511 4582
= 4342 4580
= 4341 1
* 230 4528
* 402 1405
= 4587 1
* 5 4205
* 17 4382
= 4590 70
refl 4589
law 4592
subst 4591 4205 4280 4388 4593
* 4514 17
* 4517 1
* 17 1354
= 4596 4597
spec 4533 230 4534
spec 4598 17 4599
* 924 17
* 4203 117
= 4602 4403
refl 4601
law 4604
subst 4603 924 4514 4571 4605
= 1 4602
* 4203 1
* 402 70
= 4608 4609
spec 4416 5 4417
spec 4610 17 4611
subst 4607 4601 4586 4612 4605
subst 4588 4601 4595 4606 4613
subst 4588 4595 4589 4600 4614
subst 4588 4589 4511 4594 4615
= 4341 1354
refl 4348
law 4618
subst 4617 69 4528 4540 4619
subst 4585 4586 4511 4616 4620
refl 4349
law 4622
subst 4584 4348 4511 4621 4623
subst 4354 4579 4512 4583 4624
subst 4354 4512 4355 4578 4625
subst 4354 4355 4351 4510 4626
mp 4352 4353 4627
intro 4628
mp 4346 4347 4629
intro 4630
mp 4340 1707 4631
intro 4632
gen 4633
mp 940 1707 4634
intro 4635
dne 4636
mp 4329 1707 4637
intro 4638
gen 4639
mp 943 1707 4640
intro 4641
dne 4642
intro 4643
gen 4644
gen 4645
gen 4646
gen 4647
mp 1418 4318 4648
intro 4649
+ 1419 4341
= 4651 4096
imp 4652 89
all 4653
imp 4654 89
spec 4112 69 1707
+ 151 4348
+ 1226 4350
= 4657 4658
spec 4653 70 1707
= 4651 1
* 936 17
* 4356 117
= 4663 1
* 937 17
* 1760 117
= 4666 1
+ 1262 4364
= 1 4668
= 4668 1
+ 1 4364
= 4668 4671
* 1 132
= 952 4673
spec 66 117 1707
spec 4674 17 4675
refl 4658
law 4677
subst 4672 1226 1405 4676 4678
subst 4670 4351 4368 4434 4679
subst 4670 4368 4363 4373 4680
subst 4669 4658 4363 4681 4678
* 4437 17
* 4439 117
= 4684 1
+ 4393 1226
* 4394 117
+ 4687 1262
= 4688 1
+ 4362 1226
* 117 402
* 5 4691
+ 4692 1262
+ 4692 1
= 4693 4694
refl 4690
law 4696
subst 4695 1226 1405 4676 4697
+ 1 1262
= 4688 4699
= 4687 1
subst 4701 4381 4362 4391 4400
refl 4686
law 4703
subst 4700 4393 4362 4702 4704
subst 4689 4690 4363 4698 4705
* 4439 1
+ 4395 952
= 4707 4708
* 17 409
+ 4710 5
* 4711 1
* 4710 1
+ 4713 59
= 4712 4714
all 4715
spec 80 4392 1707
spec 4716 117 4717
spec 4709 17 4718
subst 4685 4686 4363 4706 4719
= 4666 4403
refl 4665
law 4722
subst 4721 937 4437 4500 4723
subst 4667 4683 4363 4720 4724
subst 4667 4363 4658 4682 4725
= 4663 4403
refl 4662
law 4728
subst 4727 936 937 1707 4729
subst 4664 4665 4658 4726 4730
= 1 4663
* 4515 17
* 4518 117
= 4734 1
+ 4595 151
* 4517 117
+ 4737 1419
= 4738 1
+ 4511 151
* 17 4691
+ 4741 1419
+ 4741 1
= 4742 4743
= 927 4392
spec 66 132 1707
spec 4745 17 4746
refl 4740
law 4748
subst 4744 151 1403 4747 4749
+ 1 1419
= 4738 4751
= 4737 1
subst 4753 4589 4511 4594 4600
refl 4736
law 4755
subst 4752 4595 4511 4754 4756
subst 4739 4740 4512 4750 4757
* 4518 1
+ 4596 927
= 4759 4760
* 117 409
+ 4762 5
* 4763 1
* 4762 1
+ 4765 59
= 4764 4766
all 4767
spec 80 4514 1707
spec 4768 132 4769
spec 4761 17 4770
subst 4735 4736 4512 4758 4771
subst 4727 936 4515 4575 4729
subst 4664 4733 4512 4772 4773
subst 4732 4662 4512 4774 4729
+ 1 4341
= 4651 4776
refl 4657
law 4778
subst 4777 151 1403 4747 4779
subst 4661 4349 4579 4624 4780
subst 4661 4579 4512 4583 4781
subst 4661 4512 4662 4775 4782
subst 4661 4662 4658 4731 4783
mp 4659 4660 4784
intro 4785
mp 4655 4656 4786
intro 4787
mp 4114 1707 4788
intro 4789
gen 4790
mp 940 1707 4791
intro 4792
dne 4793
mp 4103 1707 4794
intro 4795
gen 4796
mp 943 1707 4797
intro 4798
dne 4799
intro 4800
gen 4801
gen 4802
gen 4803
gen 4804
mp 1402 4650 4805
intro 4806
+ 1628 1352
= 4808 1374
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
+ 1628 1354
= 1373 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
+ 1570 821
+ 3588 823
= 4824 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
+ 3588 821
= 4833 4116
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
= 4824 4116
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4840 4847
imp 4832 4848
+ 1574 1080
= 4850 1105
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
= 4850 1113
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4149 4864
imp 4857 4865
all 4866
spec 4190 140 4191
spec 4867 18 4868
spec 4849 25 4869
+ 402 17
+ 4871 821
+ 230 17
+ 4873 823
= 4872 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4202 4881
+ 409 17
+ 4883 1080
+ 982 1082
= 4884 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4222 4892
all 4893
+ 138 4160
+ 982 4162
= 4895 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4170 4903
all 4904
all 4905
spec 1350 132 1707
spec 4906 117 4907
spec 4894 17 4908
spec 4882 5 4909
mp 1362 4910 1707
mp 4823 4870 4911
+ 923 821
+ 926 823
= 4913 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4261 4921
+ 17 230
+ 4923 1080
+ 926 1082
= 4924 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4279 4932
all 4933
+ 923 4160
+ 926 4162
= 4935 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4170 4943
all 4944
all 4945
spec 977 132 1707
spec 4946 5 4947
spec 4934 1 4948
spec 4922 17 4949
mp 1371 4950 1707
mp 4815 4912 4951
intro 4952
intro 4953
gen 4954
gen 4955
gen 4956
gen 4957
gen 4958
mp 1388 4807 4959
intro 4960
+ 1372 4203
= 4962 4816
imp 4963 89
all 4964
imp 4965 89
spec 4830 5 1707
spec 4964 1 1707
= 4962 1
+ 936 17
+ 4356 117
= 4971 1
+ 937 17
+ 1760 117
= 4974 1
+ 4392 926
= 1 4808
= 4808 1
+ 926 4392
+ 117 132
+ 4980 4394
= 4981 1
+ 17 4437
+ 117 4477
+ 4394 118
= 4984 4985
+ 132 8
+ 5 133
= 4987 4988
all 4989
spec 34 17 1707
spec 4990 4392 4991
spec 4986 117 4992
+ 17 4491
+ 132 4394
+ 117 4995
= 4996 118
refl 4994
law 4998
subst 4997 4491 4437 4495 4999
+ 4980 1
+ 117 133
= 5001 5002
+ 132 5
+ 5004 1
= 5005 4987
all 5006
spec 23 17 1707
spec 5007 117 5008
spec 5003 4392 5009
subst 4982 4994 4983 5000 5010
subst 4982 4983 4976 4993 5011
+ 4980 1352
= 5013 5001
refl 928
law 5015
subst 5014 927 4392 4405 5016
+ 1 1352
= 4808 5018
spec 4493 17 4494
refl 1339
law 5021
subst 5019 982 926 5020 5022
subst 4978 928 4979 5017 5023
subst 4978 4979 4976 5012 5024
subst 4977 1339 4976 5025 5022
+ 4437 17
+ 4439 117
= 5028 1
+ 4392 982
+ 4394 1628
= 5031 4477
refl 5030
law 5033
subst 5032 982 926 5020 5034
+ 4439 1
+ 4394 133
= 5036 5037
+ 4711 1
+ 4710 8
= 5039 5040
all 5041
spec 23 4392 1707
spec 5042 117 5043
spec 5038 17 5044
subst 5029 5030 4976 5035 5045
+ 1 117
= 4974 5047
refl 4973
law 5049
subst 5048 937 4437 4500 5050
subst 4975 5027 4976 5046 5051
subst 4975 4976 1339 5026 5052
= 4971 5047
refl 4970
law 5055
subst 5054 936 937 1707 5056
subst 4972 4973 1339 5053 5057
+ 4514 923
= 1 4971
+ 4515 17
+ 4518 117
= 5062 1
+ 4514 138
+ 4517 1372
= 5065 4556
spec 4567 17 4568
refl 5064
law 5068
subst 5066 138 923 5067 5069
+ 4518 1
+ 4517 4565
= 5071 5072
+ 4763 1
+ 4762 8
= 5074 5075
all 5076
spec 23 4514 1707
spec 5077 132 5078
spec 5073 17 5079
subst 5063 5064 5059 5070 5080
subst 5054 936 4515 4575 5056
subst 4972 5061 5059 5081 5082
subst 5060 4970 5059 5083 5056
+ 923 4514
+ 117 230
+ 5086 4517
= 5087 1
+ 17 4515
+ 117 4556
+ 4517 118
= 5090 5091
spec 4990 4514 4991
spec 5092 132 5093
+ 17 4564
+ 230 4517
+ 117 5096
= 5097 118
refl 5095
law 5099
subst 5098 4564 4515 4569 5100
+ 5086 1
+ 117 4565
= 5102 5103
spec 5007 132 5008
spec 5104 4514 5105
subst 5088 5095 5089 5101 5106
subst 5088 5089 5059 5094 5107
+ 5086 4203
= 5109 5102
refl 925
law 5111
subst 5110 924 4514 4571 5112
+ 1 4203
= 4962 5114
refl 1338
law 5116
subst 5115 138 923 5067 5117
subst 4969 925 5085 5113 5118
subst 4969 5085 5059 5108 5119
subst 4969 5059 4970 5084 5120
subst 4969 4970 1339 5058 5121
mp 1340 4968 5122
intro 5123
mp 4966 4967 5124
intro 5125
mp 4832 1707 5126
intro 5127
gen 5128
mp 940 1707 5129
intro 5130
dne 5131
mp 4823 1707 5132
intro 5133
gen 5134
mp 943 1707 5135
intro 5136
dne 5137
intro 5138
gen 5139
gen 5140
gen 5141
gen 5142
mp 1351 4961 5143
intro 5144
imp 1215 196
+ 153 1
= 5147 132
imp 5148 89
imp 1225 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 1221 5154
imp 5155 89
imp 5146 5156
imp 5157 89
imp 5158 89
all 5159
= 1201 230
imp 5161 89
imp 1026 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 1248 5167
imp 5168 89
imp 1244 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
spec 1256 17 1707
spec 5174 5 5175
+ 230 952
= 951 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
spec 5182 1 1707
+ 117 1843
= 4069 5186
spec 1328 0 1707
= 911 1
+ 153 17
= 5190 1
* 117 0
+ 132 5192
= 1 5193
= 5193 1
+ 117 0
add0 117
law 5197
= 5193 133
mul0 17
law 5200
refl 5186
law 5202
subst 5199 1843 0 5201 5203
subst 5195 5196 117 5198 5204
subst 5194 5186 117 5205 5203
= 5 117
imp 1215 5207
+ 888 17
= 5209 132
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 1022 5214
imp 5215 89
imp 1221 5216
imp 5217 89
imp 5208 5218
imp 5219 89
= 117 0
imp 5221 1216
= 363 132
imp 5223 89
all 5224
imp 5225 89
= 152 230
imp 5227 89
imp 1271 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5226 5233
imp 5234 89
imp 5222 5235
imp 5236 89
= 1 132
imp 5221 5238
+ 952 5
= 5240 230
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 1225 5245
imp 5246 89
imp 5226 5247
imp 5248 89
imp 5239 5249
imp 5250 89
imp 5251 5148
imp 5237 5252
= 132 0
imp 5254 1216
= 363 230
imp 5256 89
all 5257
imp 5258 89
= 7 402
imp 5260 89
all 5261
imp 5262 89
+ 4205 1
= 5264 402
imp 5265 89
imp 5263 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5259 5271
imp 5272 89
imp 5255 5273
imp 5274 89
= 1 230
imp 5254 5276
+ 927 5
= 5278 402
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 1271 5283
imp 5284 89
imp 5259 5285
imp 5286 89
imp 5277 5287
imp 5288 89
imp 5289 1273
imp 5275 5290
all 5291
= 1227 409
imp 5293 89
imp 1225 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 1221 5299
imp 5300 89
imp 1217 5301
imp 5302 89
= 1 402
imp 1215 5304
= 1287 409
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 1026 5310
imp 5311 89
imp 1221 5312
imp 5313 89
imp 5305 5314
imp 5315 89
= 1201 402
imp 5316 5317
imp 5303 5318
all 5319
all 5320
spec 1310 117 1707
spec 5321 17 5322
spec 5292 1 5323
spec 5253 5 5324
mp 5158 5325 1707
mp 5220 5326 1707
subst 5191 117 5186 5206 5327
+ 4376 5
= 1 5190
= 5190 42
refl 1314
law 5332
subst 5331 70 4376 4427 5333
subst 5330 1314 5329 5334 5333
+ 5 4376
= 25 42
spec 15 5 1707
spec 5337 4376 5338
= 911 25
refl 4069
law 5341
subst 5340 70 4376 4427 5342
subst 5189 5336 5329 5339 5343
subst 5189 5329 1314 5335 5344
subst 5189 1314 5186 5328 5345
mp 5187 5188 5346
intro 5347
mp 1330 5185 5348
intro 5349
mp 5184 1707 5350
intro 5351
gen 5352
mp 5160 5176 5353
intro 5354
dne 5355
intro 5356
gen 5357
gen 5358
gen 5359
mp 1337 5145 5360
intro 5361
imp 1215 89
imp 5221 1215
+ 1262 1
= 5365 230
imp 5366 89
imp 1271 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5226 5372
imp 5373 89
imp 5364 5374
imp 5375 89
imp 5251 1231
imp 5376 5377
imp 5226 5378
imp 5289 1276
imp 5275 5380
imp 5259 5381
all 5382
imp 5317 89
imp 1026 5384
imp 5385 89
imp 5316 5386
imp 5303 5387
imp 1221 5388
all 5389
all 5390
spec 1304 117 1707
spec 5391 17 5392
spec 5383 5 5393
spec 5379 1 5394
= 0 17
imp 5396 89
= 2 117
imp 5398 89
all 5399
imp 5400 89
= 0 1
imp 5402 89
imp 5403 866
imp 102 5404
spec 215 0 1707
spec 5405 17 5406
spec 102 17 1707
mp 5401 5407 5408
subst 196 0 17 1707 1832
mp 1215 1707 5410
intro 5411
mp 5397 5409 5412
mp 1221 5395 5413
mp 1238 5414 1707
mp 1298 5415 1707
mp 1202 1707 1707
intro 5417
intro 5418
mp 1204 5416 5419
intro 5420
dne 5421
mp 1202 1707 5422
intro 5423
+ 1226 5
= 5425 1
mp 1286 1707 1707
intro 5427
intro 5428
mp 1297 1707 5429
intro 5430
dne 5431
mp 1215 5432 1707
spec 3 1 1707
= 5425 13
= 1226 1
* 0 5
spec 49 5 1707
= 1226 4376
refl 69
law 5440
subst 5439 17 0 1707 5441
subst 5436 5437 0 5438 5442
refl 1201
law 5444
subst 5435 69 0 5443 5445
subst 5426 2 1 5434 5446
subst 5426 1 117 5433 5447
mp 1202 1707 5448
intro 5449
mp 5363 5424 5450
intro 5451
dne 5452
intro 5453
intro 5454
gen 5455
gen 5456
gen 5457
gen 5458
mp 1311 5362 5459
intro 5460
mp 1235 1707 1707
intro 5462
intro 5463
mp 1237 1707 5464
intro 5465
dne 5466
mp 1221 5467 1707
= 5425 132
imp 5469 89
imp 1718 5470
imp 5471 89
+ 952 17
= 5473 230
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 1718 5478
imp 5479 89
imp 1261 5475
imp 5481 89
+ 4106 1
= 5483 402
imp 5484 89
imp 5263 5485
imp 5486 89
= 117 1
= 5 17
imp 5489 89
imp 5488 5490
= 174 230
imp 5492 89
all 5493
imp 5494 89
+ 1262 5
= 5496 230
imp 5497 89
imp 5495 5498
imp 5499 89
+ 4106 17
= 5501 402
imp 5502 89
imp 814 5503
imp 5504 89
+ 924 1
= 5506 402
imp 5507 89
imp 5263 5508
imp 5509 89
= 132 5
imp 5511 1126
imp 5512 89
imp 5510 5513
imp 5505 5514
* 402 230
+ 5516 117
= 5517 409
imp 5518 89
imp 1058 5519
imp 5520 89
+ 1352 1
= 5522 409
imp 5523 89
imp 1073 5524
imp 5525 89
= 230 5
imp 5488 89
imp 5527 5528
imp 5529 89
imp 5526 5530
imp 5521 5531
all 5532
= 401 384
imp 5534 89
all 5535
imp 5536 89
* 409 402
+ 5538 17
= 5539 384
imp 5540 89
imp 5537 5541
imp 5542 89
= 7 384
imp 5544 89
all 5545
imp 5546 89
+ 821 1
= 5548 384
imp 5549 89
imp 5547 5550
imp 5551 89
= 402 5
imp 5553 1126
imp 5554 89
imp 5552 5555
imp 5543 5556
all 5557
all 5558
= 401 391
imp 5560 89
all 5561
imp 5562 89
* 384 117
+ 5564 17
= 5565 391
imp 5566 89
imp 5563 5567
imp 5568 89
= 7 391
imp 5570 89
all 5571
imp 5572 89
+ 1080 1
= 5574 391
imp 5575 89
imp 5573 5576
imp 5577 89
imp 5578 1128
imp 5569 5579
all 5580
all 5581
all 5582
= 1263 1453
imp 5584 89
imp 1261 5585
imp 5586 89
= 1272 1453
imp 5588 89
imp 1271 5589
imp 5590 89
imp 5591 1128
imp 5587 5592
all 5593
all 5594
all 5595
all 5596
spec 1283 230 1707
spec 5597 132 5598
spec 5583 117 5599
spec 5559 5 5600
spec 5533 1 5601
spec 5515 17 5602
mp 5500 5603 1707
mp 5482 5604 1707
mp 5489 1707 1707
intro 5606
intro 5607
mp 5491 5605 5608
intro 5609
dne 5610
subst 5487 5 17 5611 1707
intro 5612
mp 1261 1707 1707
mp 5474 5614 1707
intro 5615
mp 5482 5613 5616
mp 1267 1707 5617
intro 5618
gen 5619
mp 5476 1707 5620
intro 5621
dne 5622
intro 5623
mp 5477 1707 1707
intro 5625
intro 5626
mp 5479 1707 5627
intro 5628
dne 5629
mp 5477 5624 5630
intro 5631
mp 1718 1707 1707
intro 5633
intro 5634
mp 5479 1707 5635
intro 5636
dne 5637
mp 1718 5632 5638
intro 5639
= 5 132
imp 5221 5641
imp 5226 5480
imp 5643 89
imp 5642 5644
mp 5643 1707 1707
intro 5646
intro 5647
mp 5645 1707 5648
intro 5649
dne 5650
mp 5226 5651 1707
mp 5480 5640 5652
intro 5653
mp 1228 1707 1707
intro 5655
intro 5656
mp 1230 1707 5657
intro 5658
dne 5659
mp 1228 5654 5660
intro 5661
mp 1225 1707 1707
intro 5663
intro 5664
mp 1230 1707 5665
intro 5666
dne 5667
mp 1225 5662 5668
intro 5669
mp 1231 5670 1707
mp 5472 1707 5671
intro 5672
gen 5673
mp 1233 5468 5674
intro 5675
dne 5676
intro 5677
intro 5678
intro 5679
gen 5680
gen 5681
gen 5682
gen 5683
mp 1305 5461 5684
intro 5685
= 230 198
imp 5687 89
all 5688
spec 1199 132 1707
= 363 251
imp 5691 89
all 5692
imp 5693 89
= 363 228
imp 5695 89
all 5696
imp 5697 89
= 229 5
imp 5699 89
all 5700
imp 5701 89
imp 5702 866
imp 5698 5703
imp 113 866
imp 1248 5705
all 5706
spec 130 51 1707
spec 5707 173 5708
spec 5704 132 5709
imp 102 565
spec 180 0 1707
spec 5711 17 5712
mp 5401 5713 5408
mp 5694 5710 5714
intro 5614
intro 5716
mp 1266 1707 5717
intro 5718
dne 5719
mp 1261 5715 5720
mp 5259 5690 5721
= 132 17
imp 1124 89
imp 5723 5724
imp 5725 89
= 229 6
imp 5727 89
all 5728
imp 5729 89
* 198 132
+ 5731 117
= 5732 402
imp 5733 89
imp 5730 5734
imp 5735 89
* 198 17
+ 5737 5
= 5738 402
imp 5739 89
imp 178 5740
imp 5741 89
= 118 230
imp 5743 89
all 5744
imp 5745 89
= 4565 117
imp 5747 89
all 5748
imp 5749 89
+ 402 1
= 5751 5
imp 5752 89
all 5753
imp 5754 89
= 8 402
imp 5756 89
all 5757
imp 5758 89
= 230 1
imp 5759 5760
imp 5755 5761
spec 219 132 1707
spec 5762 17 5763
= 401 173
imp 5765 89
all 5766
imp 5767 89
* 6 117
+ 5769 17
= 5770 409
+ 58 132
= 5772 409
= 8 132
imp 5774 89
all 5775
imp 5776 89
imp 5773 5777
imp 5771 5778
imp 5768 5779
= 229 251
imp 5781 89
all 5782
imp 5783 89
* 173 5
+ 5785 117
= 5786 384
* 173 1
+ 5788 230
= 5789 384
imp 5790 209
imp 5787 5791
imp 5784 5792
all 5793
= 379 228
imp 5795 89
all 5796
imp 5797 89
* 251 5
+ 5799 132
= 5800 391
= 257 391
imp 5802 209
imp 5801 5803
imp 5798 5804
all 5805
all 5806
= 237 1453
= 240 1453
imp 5809 209
imp 5808 5810
imp 235 5811
all 5812
all 5813
all 5814
= 237 1509
= 240 1509
imp 5817 209
imp 5816 5818
imp 235 5819
all 5820
all 5821
all 5822
all 5823
spec 249 402 1707
spec 5824 1 5825
spec 5815 5 5826
spec 5807 117 5827
spec 5794 17 5828
spec 5780 132 5829
mp 178 5830 1707
mp 5739 5831 1707
mp 5733 5832 1707
mp 5750 5764 5833
= 379 173
imp 5835 89
all 5836
imp 5837 89
* 6 230
+ 5839 132
= 5840 409
+ 58 17
= 5842 409
imp 5843 5759
imp 5841 5844
imp 5838 5845
= 506 251
imp 5847 89
all 5848
imp 5849 89
+ 5785 230
= 5851 384
+ 5788 117
= 5853 384
imp 5854 209
imp 5852 5855
imp 5850 5856
all 5857
= 1154 228
imp 5859 89
all 5860
imp 5861 89
+ 5799 402
= 5863 391
imp 5864 5803
imp 5862 5865
all 5866
all 5867
spec 5815 117 5826
spec 5868 5 5869
spec 5858 132 5870
spec 5846 17 5871
mp 5730 5872 1707
mp 5733 5873 1707
mp 5739 5874 1707
mp 5746 5834 5875
mp 5723 1707 5876
+ 5731 5
= 5732 5878
= 4492 42
imp 5880 5723
= 4566 13
imp 5882 5527
all 5883
spec 46 117 1707
spec 5884 5 5885
spec 5881 5731 5886
= 5840 1
= 409 1
= 5770 5842
refl 132
law 5891
subst 5276 132 17 5876 5892
refl 5738
law 5894
subst 5890 17 132 5893 5895
= 1 5770
subst 5897 5738 402 1707 5895
subst 5889 5738 5878 5896 5898
subst 5888 402 5878 5899 1707
mp 5879 5887 5900
mp 1124 5877 5901
intro 5902
intro 5903
mp 5739 1707 1707
intro 5905
intro 5906
mp 5741 1707 5907
intro 5908
dne 5909
mp 5739 5904 5910
intro 5911
mp 178 1707 1707
intro 5913
intro 5914
mp 5741 1707 5915
intro 5916
dne 5917
mp 178 5912 5918
intro 5919
= 401 5
imp 5921 89
all 5922
imp 5923 89
+ 4403 17
= 5925 409
imp 5926 89
imp 5924 5927
imp 5928 89
subst 5929 230 198 1707 1707
mp 5742 5920 5930
intro 5931
mp 5733 1707 1707
intro 5933
intro 5934
mp 5735 1707 5935
intro 5936
dne 5937
mp 5733 5932 5938
intro 5939
mp 5730 1707 1707
intro 5941
intro 5942
mp 5735 1707 5943
intro 5944
dne 5945
mp 5730 5940 5946
intro 5947
= 379 5
imp 5949 89
all 5950
imp 5951 89
+ 4392 132
= 5953 409
imp 5954 89
imp 5952 5955
imp 5956 89
subst 5957 230 198 1707 1707
mp 5736 5948 5958
mp 5726 1707 5959
intro 5960
gen 5961
mp 5689 5722 5962
intro 5963
dne 5964
intro 5965
intro 5966
gen 5967
gen 5968
gen 5969
gen 5970
gen 5971
gen 5972
mp 1284 5686 5973
intro 5974
= 1201 132
imp 5976 89
imp 1026 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 866 5985
spec 1213 5 1707
spec 5986 1 5987
spec 5405 1 5406
spec 102 1 1707
mp 102 5989 5990
subst 196 0 1 1707 1832
mp 196 1707 5992
intro 5993
mp 5403 5991 5994
mp 866 5988 5995
imp 5160 89
imp 5221 196
imp 1276 89
all 5999
imp 6000 89
imp 5226 6001
imp 6002 89
imp 5998 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
spec 6006 5 1707
imp 1231 5376
imp 1276 5275
all 6011
imp 5386 5303
all 6013
all 6014
spec 1242 117 1707
spec 6015 17 6016
spec 6012 5 6017
spec 6010 1 6018
mp 1205 6019 1707
mp 1238 6009 6020
intro 6021
mp 6008 1707 6022
intro 6023
gen 6024
mp 1207 1707 6025
intro 6026
dne 6027
mp 5997 1707 6028
intro 6029
gen 6030
mp 1210 5996 6031
intro 6032
dne 6033
mp 1255 1707 6034
intro 6035
= 0 0
imp 196 6037
+ 1851 1
= 6039 17
imp 6040 89
imp 224 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 866 6046
imp 6047 89
imp 6038 6048
imp 6049 89
spec 1253 0 1707
intro 1832
mp 6038 1707 6052
imp 866 5403
spec 194 0 1707
spec 6054 1 6055
mp 866 6056 1707
subst 1687 1 0 1707 3516
mp 5402 6057 6058
intro 6059
dne 6060
intro 6061
mp 6047 6053 6062
intro 6063
mp 6050 6051 6064
intro 6065
mp 1255 1707 6066
intro 6067
mp 197 6036 6068
intro 6069
dne 6070
gen 6071
gen 6072
mp 1257 5975 6073
intro 6074
spec 6054 17 6055
= 363 173
imp 6077 89
all 6078
imp 6079 89
imp 191 866
imp 6080 6081
spec 5707 198 5708
spec 6082 17 6083
spec 5711 1 5712
mp 102 6085 5990
mp 565 6084 6086
mp 1026 1707 1707
intro 6088
intro 6089
mp 1204 1707 6090
intro 6091
dne 6092
mp 1026 6087 6093
mp 1221 6076 6094
refl 17
law 6096
subst 1285 17 0 1707 6097
mp 5396 6095 6098
intro 6099
dne 6100
intro 6101
mp 1217 1707 6102
spec 1232 1 1707
mp 1205 6104 1707
intro 6105
intro 6106
mp 1235 6103 6107
intro 6108
intro 6109
gen 6110
gen 6111
gen 6112
gen 6113
mp 1243 6075 6114
intro 6115
spec 1199 1 1707
mp 866 6117 1707
imp 5154 89
all 6119
imp 6120 89
imp 5167 89
all 6122
imp 6123 89
subst 1312 5 198 1707 1842
= 7 173
imp 6126 89
all 6127
imp 6128 89
+ 5788 5
= 6130 132
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6129 6135
imp 6136 89
imp 6137 89
all 6138
spec 577 1 1707
spec 576 17 6140
= 7 228
imp 6142 89
all 6143
imp 6144 89
+ 5799 1
= 6146 230
imp 6147 89
imp 6145 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
= 7 231
imp 6157 89
all 6158
imp 6159 89
+ 236 1
= 6161 402
imp 6162 89
imp 6160 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
spec 6169 1 1707
imp 255 6132
imp 6173 89
spec 6151 5 1707
mp 255 1707 1707
mp 6131 6176 1707
intro 6177
mp 6174 6175 6178
intro 6179
mp 6153 6172 6180
intro 6181
mp 6171 1707 6182
intro 6183
gen 6184
mp 6133 1707 6185
intro 6186
dne 6187
intro 6188
mp 6134 1707 1707
intro 6190
intro 6191
mp 6136 1707 6192
intro 6193
dne 6194
mp 6134 6189 6195
intro 6196
mp 6129 1707 1707
intro 6198
intro 6199
mp 6136 1707 6200
intro 6201
dne 6202
mp 6129 6197 6203
intro 6204
mp 6137 6205 1707
mp 6156 1707 6206
intro 6207
gen 6208
mp 6139 6141 6209
intro 6210
dne 6211
subst 6124 198 5 6125 6212
mp 6121 1707 6213
intro 6214
gen 6215
mp 201 6118 6216
intro 6217
dne 6218
intro 6219
gen 6220
gen 6221
mp 1214 6116 6222
intro 6223
spec 203 1 1707
mp 197 6225 6060
intro 6226
gen 6227
mp 1200 6224 6228
intro 6229
s 606
= 379 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 745
all 6236
all 6237
all 6238
all 6239
all 6240
s 752
* 6242 117
s 6243
= 1141 6244
imp 6245 89
all 6246
imp 6247 89
* 1 6244
+ 6249 384
= 132 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
* 6242 5
s 6258
= 1154 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 409
= 17 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
imp 6272 89
imp 6257 6273
imp 6274 89
imp 6275 89
imp 6241 6276
imp 6277 89
imp 6278 89
imp 378 6279
imp 6280 89
imp 6281 89
imp 362 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
= 506 6244
imp 6297 89
all 6298
imp 6299 89
+ 6249 402
= 132 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
= 379 6259
imp 6309 89
all 6310
imp 6311 89
+ 6264 230
= 17 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
imp 6320 89
imp 6308 6321
imp 6322 89
imp 6323 89
imp 6241 6324
imp 6325 89
imp 6326 89
imp 378 6327
imp 6328 89
imp 6329 89
imp 362 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 1128
imp 6296 6345
all 6346
all 6347
all 6348
all 6349
imp 1196 6350
all 6351
= 174 606
imp 6353 89
all 6354
imp 6355 89
imp 2461 89
imp 6356 6357
imp 6358 89
+ 465 1914
= 6360 3517
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
+ 479 1914
= 6368 1917
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6367 6376
imp 6377 89
imp 6378 89
imp 6359 6379
imp 6380 89
imp 449 6381
imp 434 6382
imp 418 6383
imp 400 6384
imp 383 6385
all 6386
all 6387
all 6388
all 6389
all 6390
= 1141 349
imp 6392 89
all 6393
imp 6394 89
+ 354 384
= 132 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
= 1154 365
imp 6404 89
all 6405
imp 6406 89
+ 370 409
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
imp 6415 89
imp 6403 6416
imp 6417 89
imp 6418 89
imp 6391 6419
imp 6420 89
imp 6421 89
imp 378 6422
imp 6423 89
imp 6424 89
imp 362 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6391 534
imp 6440 89
imp 6441 89
imp 378 6442
imp 6443 89
imp 6444 89
imp 362 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 1128
imp 6439 6460
all 6461
all 6462
all 6463
all 6464
ind 1196
= 132 1
imp 383 745
all 6468
all 6469
all 6470
all 6471
all 6472
= 1154 349
imp 6474 89
all 6475
imp 6476 89
+ 354 409
= 132 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 6485 531
imp 6486 89
imp 6487 89
imp 6473 6488
imp 6489 89
imp 6490 89
imp 378 6491
imp 6492 89
imp 6493 89
imp 362 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
= 17 51
imp 6509 197
imp 6510 89
imp 6508 6511
= 174 715
imp 6513 89
all 6514
imp 6515 89
= 7 715
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6516 6521
imp 6522 89
+ 465 2416
= 6524 2419
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
+ 479 2416
= 6532 2428
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6531 6540
imp 6541 89
imp 6542 89
imp 6523 6543
imp 6544 89
imp 449 6545
imp 434 6546
imp 418 6547
imp 400 6548
imp 383 6549
all 6550
all 6551
all 6552
all 6553
all 6554
imp 6555 534
imp 6556 89
imp 6557 89
imp 378 6558
imp 6559 89
imp 6560 89
imp 362 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 557
all 6576
spec 560 132 1707
spec 6577 5 6578
spec 6512 1 6579
mp 6459 6580 1707
mp 555 1707 1707
intro 6582
intro 6583
mp 556 6581 6584
intro 6585
dne 6586
subst 1312 5 51 6587 1842
= 117 51
imp 6589 5363
= 1474 349
imp 6591 89
all 6592
imp 6593 89
+ 354 391
= 132 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 6601 89
imp 6602 531
imp 6603 89
imp 6604 89
imp 6473 6605
imp 6606 89
imp 6607 89
imp 378 6608
imp 6609 89
imp 6610 89
imp 362 6611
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
imp 6622 89
all 6623
imp 6624 89
= 132 51
imp 6626 197
imp 6627 89
imp 6625 6628
spec 6577 117 6578
spec 6629 17 6630
mp 6439 6631 1707
mp 6589 1707 1707
intro 6633
intro 6634
mp 6590 6632 6635
intro 6636
dne 6637
subst 6467 51 5 6588 6638
mp 1124 1707 6639
mp 196 1707 1707
intro 6641
intro 6642
mp 556 6581 6643
intro 6644
dne 6645
subst 1687 1 0 6646 3516
mp 1215 1707 1707
intro 6648
intro 6649
mp 6590 6632 6650
intro 6651
dne 6652
subst 5488 0 1 6647 6653
mp 1125 6640 6654
intro 6655
intro 6656
intro 6657
gen 6658
gen 6659
gen 6660
gen 6661
mp 6465 6466 6662
= 379 715
imp 6664 89
all 6665
imp 6666 89
= 174 2415
imp 6668 89
all 6669
imp 6670 89
= 7 2415
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6671 6676
imp 6677 89
+ 465 2606
+ 117 2608
= 6679 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
+ 479 2606
= 6688 2618
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 6687 6696
imp 6697 89
imp 6698 89
imp 6678 6699
imp 6700 89
imp 449 6701
imp 434 6702
imp 418 6703
imp 400 6704
imp 6667 6705
all 6706
all 6707
all 6708
all 6709
all 6710
s 1509
* 6712 117
s 6713
= 506 6714
imp 6715 89
all 6716
imp 6717 89
* 1 6714
+ 6719 402
= 132 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6718 6725
imp 6726 89
* 6712 5
s 6728
= 379 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 230
= 17 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
imp 6742 89
imp 6727 6743
imp 6744 89
imp 6745 89
imp 6711 6746
imp 6747 89
imp 6748 89
imp 378 6749
imp 6750 89
imp 6751 89
imp 362 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
= 506 384
imp 6767 89
all 6768
imp 6769 89
= 379 384
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6770 6775
imp 6776 89
+ 820 4160
+ 409 4162
= 6778 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
+ 833 4160
+ 402 4162
= 6787 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6786 6796
imp 6797 89
imp 6798 89
imp 6777 6799
imp 6800 89
imp 6801 89
imp 6766 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
s 703
= 379 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 6549
all 6815
all 6816
all 6817
all 6818
all 6819
s 1454
* 6821 117
s 6822
= 1474 6823
imp 6824 89
all 6825
imp 6826 89
* 1 6823
+ 6828 391
= 132 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6827 6834
imp 6835 89
* 6821 5
s 6837
= 379 6838
imp 6839 89
all 6840
imp 6841 89
* 1 6838
+ 6843 230
= 17 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6842 6849
imp 6850 89
imp 6851 89
imp 6836 6852
imp 6853 89
imp 6854 89
imp 6820 6855
imp 6856 89
imp 6857 89
imp 378 6858
imp 6859 89
imp 6860 89
imp 362 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
= 379 2415
imp 6876 89
all 6877
imp 6878 89
= 174 2605
imp 6880 89
all 6881
imp 6882 89
= 7 2605
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6883 6888
imp 6889 89
v n19
* 6891 5
+ 465 6892
* 6891 1
+ 117 6894
= 6893 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
+ 479 6892
+ 17 6894
= 6903 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6902 6912
imp 6913 89
imp 6914 89
imp 6890 6915
imp 6916 89
imp 449 6917
imp 434 6918
imp 418 6919
imp 400 6920
imp 6879 6921
all 6922
all 6923
all 6924
all 6925
all 6926
* 590 117
s 6928
= 506 6929
imp 6930 89
all 6931
imp 6932 89
* 1 6929
+ 6934 402
= 132 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6933 6940
imp 6941 89
* 590 5
s 6943
= 379 6944
imp 6945 89
all 6946
imp 6947 89
* 1 6944
+ 6949 230
= 17 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6948 6955
imp 6956 89
imp 6957 89
imp 6942 6958
imp 6959 89
imp 6960 89
imp 6927 6961
imp 6962 89
imp 6963 89
imp 378 6964
imp 6965 89
imp 6966 89
imp 362 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
= 1154 391
imp 6982 89
all 6983
imp 6984 89
imp 5563 89
imp 6985 6986
imp 6987 89
* 1453 5
+ 820 6989
* 1453 1
+ 384 6991
= 6990 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
+ 833 6989
+ 132 6991
= 7000 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 6999 7009
imp 7010 89
imp 7011 89
imp 6988 7012
imp 7013 89
imp 7014 89
imp 6981 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 6875 7023
s 715
= 379 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 6705
all 7030
all 7031
all 7032
all 7033
all 7034
s 6712
* 7036 117
s 7037
= 506 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 402
= 132 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
* 7036 5
s 7052
= 379 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 230
= 17 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
imp 7066 89
imp 7051 7067
imp 7068 89
imp 7069 89
imp 7035 7070
imp 7071 89
imp 7072 89
imp 378 7073
imp 7074 89
imp 7075 89
imp 362 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
= 379 2605
imp 7091 89
all 7092
imp 7093 89
= 174 6891
imp 7095 89
all 7096
imp 7097 89
= 7 6891
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7098 7103
imp 7104 89
v n20
* 7106 5
+ 465 7107
* 7106 1
+ 117 7109
= 7108 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
+ 479 7107
+ 17 7109
= 7118 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7117 7127
imp 7128 89
imp 7129 89
imp 7105 7130
imp 7131 89
imp 449 7132
imp 434 7133
imp 418 7134
imp 400 7135
imp 7094 7136
all 7137
all 7138
all 7139
all 7140
all 7141
s 466
* 7143 117
s 7144
= 506 7145
imp 7146 89
all 7147
imp 7148 89
* 1 7145
+ 7150 402
= 132 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
* 7143 5
s 7159
= 379 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 230
= 17 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
imp 7173 89
imp 7158 7174
imp 7175 89
imp 7176 89
imp 7142 7177
imp 7178 89
imp 7179 89
imp 378 7180
imp 7181 89
imp 7182 89
imp 362 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
= 229 1453
imp 7198 89
all 7199
imp 7200 89
= 401 1453
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7201 7206
imp 7207 89
* 1509 5
+ 820 7209
+ 230 2240
= 7210 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
+ 833 7209
+ 132 2240
= 7219 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7218 7228
imp 7229 89
imp 7230 89
imp 7208 7231
imp 7232 89
imp 7233 89
imp 7197 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7090 7242
all 7243
imp 594 6921
all 7245
all 7246
all 7247
all 7248
all 7249
imp 7250 678
imp 7251 89
imp 7252 89
imp 378 7253
imp 7254 89
imp 7255 89
imp 362 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
= 174 7106
imp 7271 89
all 7272
imp 7273 89
= 7 7106
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7274 7279
imp 7280 89
v n21
* 7282 5
+ 465 7283
* 7282 1
+ 117 7285
= 7284 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
+ 479 7283
+ 17 7285
= 7294 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7293 7303
imp 7304 89
imp 7305 89
imp 7281 7306
imp 7307 89
imp 449 7308
imp 434 7309
imp 418 7310
imp 400 7311
imp 702 7312
all 7313
all 7314
all 7315
all 7316
all 7317
imp 7318 786
imp 7319 89
imp 7320 89
imp 378 7321
imp 7322 89
imp 7323 89
imp 362 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
= 229 1509
imp 7339 89
all 7340
imp 7341 89
= 401 1509
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7342 7347
imp 7348 89
+ 820 3264
+ 230 2245
= 7350 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
+ 833 3264
+ 132 2245
= 7359 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7358 7368
imp 7369 89
imp 7370 89
imp 7349 7371
imp 7372 89
imp 7373 89
imp 7338 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7270 7382
all 7383
all 7384
spec 861 230 1707
spec 7385 132 7386
spec 7244 117 7387
spec 7024 17 7388
mp 6296 7389 1707
= 230 117
imp 5723 89
imp 7391 7392
imp 7393 89
= 506 1453
imp 7395 89
all 7396
imp 7397 89
= 379 1453
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7398 7403
imp 7404 89
+ 409 2240
= 7210 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
+ 402 2240
= 7219 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7413 7422
imp 7423 89
imp 7424 89
imp 7405 7425
imp 7426 89
imp 7427 89
imp 7197 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
= 1141 7038
imp 7436 89
all 7437
imp 7438 89
+ 7043 384
= 132 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7439 7445
imp 7446 89
= 1154 7053
imp 7448 89
all 7449
imp 7450 89
+ 7058 409
= 17 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7451 7457
imp 7458 89
imp 7459 89
imp 7447 7460
imp 7461 89
imp 7462 89
imp 7035 7463
imp 7464 89
imp 7465 89
imp 378 7466
imp 7467 89
imp 7468 89
imp 362 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
s 2415
= 379 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 6921
all 7489
all 7490
all 7491
all 7492
all 7493
s 590
* 7495 117
s 7496
= 1474 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 391
= 132 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
* 7495 5
s 7511
= 379 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 230
= 17 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
imp 7525 89
imp 7510 7526
imp 7527 89
imp 7528 89
imp 7494 7529
imp 7530 89
imp 7531 89
imp 378 7532
imp 7533 89
imp 7534 89
imp 362 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
= 379 6891
imp 7550 89
all 7551
imp 7552 89
imp 7553 7312
all 7554
all 7555
all 7556
all 7557
all 7558
* 6231 117
s 7560
= 506 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 402
= 132 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
* 6231 5
s 7575
= 379 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 230
= 17 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
imp 7589 89
imp 7574 7590
imp 7591 89
imp 7592 89
imp 7559 7593
imp 7594 89
imp 7595 89
imp 378 7596
imp 7597 89
imp 7598 89
imp 362 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
= 1154 1509
imp 7614 89
all 7615
imp 7616 89
imp 7617 7347
imp 7618 89
+ 384 2245
= 7350 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 7368
imp 7628 89
imp 7629 89
imp 7619 7630
imp 7631 89
imp 7632 89
imp 7613 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7549 7641
s 2605
= 379 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 7136
all 7648
all 7649
all 7650
all 7651
all 7652
s 7143
* 7654 117
s 7655
= 506 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 402
= 132 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
* 7654 5
s 7670
= 379 7671
imp 7672 89
all 7673
imp 7674 89
* 1 7671
+ 7676 230
= 17 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7675 7682
imp 7683 89
imp 7684 89
imp 7669 7685
imp 7686 89
imp 7687 89
imp 7653 7688
imp 7689 89
imp 7690 89
imp 378 7691
imp 7692 89
imp 7693 89
imp 362 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
= 379 7106
imp 7709 89
all 7710
imp 7711 89
= 174 7282
imp 7713 89
all 7714
imp 7715 89
= 7 7282
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7716 7721
imp 7722 89
v n22
* 7724 5
+ 465 7725
* 7724 1
+ 117 7727
= 7726 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
+ 479 7725
+ 17 7727
= 7736 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7735 7745
imp 7746 89
imp 7747 89
imp 7723 7748
imp 7749 89
imp 449 7750
imp 434 7751
imp 418 7752
imp 400 7753
imp 7712 7754
all 7755
all 7756
all 7757
all 7758
all 7759
* 6810 117
s 7761
= 506 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 402
= 132 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
* 6810 5
s 7776
= 379 7777
imp 7778 89
all 7779
imp 7780 89
* 1 7777
+ 7782 230
= 17 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 7781 7788
imp 7789 89
imp 7790 89
imp 7775 7791
imp 7792 89
imp 7793 89
imp 7760 7794
imp 7795 89
imp 7796 89
imp 378 7797
imp 7798 89
imp 7799 89
imp 362 7800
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
imp 7811 89
all 7812
imp 7813 89
= 229 450
imp 7815 89
all 7816
imp 7817 89
= 401 450
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7818 7823
imp 7824 89
+ 820 467
+ 230 469
= 7826 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
+ 833 467
+ 132 469
= 7835 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7834 7844
imp 7845 89
imp 7846 89
imp 7825 7847
imp 7848 89
imp 7849 89
imp 7814 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7708 7858
all 7859
imp 594 7312
all 7861
all 7862
all 7863
all 7864
all 7865
imp 7866 678
imp 7867 89
imp 7868 89
imp 378 7869
imp 7870 89
imp 7871 89
imp 362 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
= 174 7724
imp 7887 89
all 7888
imp 7889 89
= 7 7724
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7890 7895
imp 7896 89
v n23
* 7898 5
+ 465 7899
* 7898 1
+ 117 7901
= 7900 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
+ 479 7899
+ 17 7901
= 7910 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7909 7919
imp 7920 89
imp 7921 89
imp 7897 7922
imp 7923 89
imp 449 7924
imp 434 7925
imp 418 7926
imp 400 7927
imp 702 7928
all 7929
all 7930
all 7931
all 7932
all 7933
imp 7934 786
imp 7935 89
imp 7936 89
imp 378 7937
imp 7938 89
imp 7939 89
imp 362 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 1612 89
imp 1592 7955
imp 7956 89
+ 820 607
+ 230 609
= 7958 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
+ 833 607
+ 132 609
= 7967 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7966 7976
imp 7977 89
imp 7978 89
imp 7957 7979
imp 7980 89
imp 7981 89
imp 7954 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7886 7990
all 7991
all 7992
spec 861 409 1707
spec 7993 402 7994
spec 7860 117 7995
spec 7642 17 7996
mp 7483 7997 1707
= 402 132
imp 7391 89
imp 7999 8000
imp 8001 89
= 409 230
imp 7999 89
imp 8003 8004
imp 8005 89
+ 465 7209
= 8007 7406
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
+ 479 7209
= 8015 7414
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8014 8023
imp 8024 89
+ 391 2240
= 8007 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
+ 384 2240
= 8015 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 8033 8042
imp 8043 89
= 1141 1453
imp 8045 89
all 8046
imp 8047 89
= 1154 1453
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8048 8053
imp 8054 89
= 1474 1509
imp 8056 89
all 8057
imp 8058 89
= 1141 1509
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8059 8064
imp 8065 89
= 7 1509
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 7617 8071
imp 8072 89
* 463 230
+ 1091 8074
+ 8075 3264
+ 1453 2245
= 8076 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
+ 402 462
+ 8085 3264
+ 391 2245
= 8086 8087
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8084 8095
imp 8096 89
= 8076 7620
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
+ 17 2245
= 8086 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8104 8113
imp 8114 89
= 384 402
imp 5889 89
imp 8116 8117
imp 8118 89
imp 8115 8119
imp 8097 8120
imp 8073 8121
imp 8066 8122
= 1455 450
imp 8124 89
all 8125
imp 8126 89
= 1474 450
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8127 8132
imp 8133 89
+ 1079 467
+ 1509 469
= 8135 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
+ 1092 467
+ 1453 469
= 8144 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8143 8153
imp 8154 89
= 8135 470
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
= 8144 481
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8162 8170
imp 8171 89
= 391 5
= 384 1
imp 8174 89
imp 8173 8175
imp 8176 89
imp 8172 8177
imp 8155 8178
imp 461 8179
imp 8134 8180
all 8181
+ 6712 1
= 8183 466
imp 8184 89
all 8185
imp 8186 89
imp 8187 7955
imp 8188 89
* 346 384
* 463 409
+ 8190 8191
+ 8192 607
= 8193 3312
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
+ 384 1077
+ 8201 607
= 8202 7968
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8200 8210
imp 8211 89
= 8193 610
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
= 8202 619
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8219 8227
imp 8228 89
= 1453 5
imp 8230 1126
imp 8231 89
imp 8229 8232
imp 8212 8233
imp 605 8234
imp 8189 8235
all 8236
all 8237
= 229 606
imp 8239 89
all 8240
imp 8241 89
= 401 606
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8242 8247
imp 8248 89
* 346 391
* 463 384
+ 8250 8251
+ 8252 1914
+ 230 1916
= 8253 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
+ 391 8190
+ 8262 1914
= 8263 1926
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8261 8271
imp 8272 89
= 8253 3517
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
= 8263 1917
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8280 8288
imp 8289 89
imp 8290 1128
imp 8273 8291
imp 6359 8292
imp 8249 8293
all 8294
all 8295
all 8296
= 229 703
imp 8298 89
all 8299
imp 8300 89
= 401 703
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8301 8306
imp 8307 89
+ 3527 1078
+ 8309 716
+ 230 718
= 8310 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
+ 1453 1091
+ 8319 716
+ 132 718
= 8320 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8318 8329
imp 8330 89
= 8310 719
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
= 8320 728
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8338 8346
imp 8347 89
imp 8348 1128
imp 8331 8349
imp 714 8350
imp 8308 8351
all 8352
all 8353
all 8354
all 8355
= 229 715
imp 8357 89
all 8358
imp 8359 89
= 401 715
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8360 8365
imp 8366 89
+ 1079 2416
+ 230 2418
= 8368 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
+ 1092 2416
= 8377 2583
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8376 8385
imp 8386 89
= 8368 2419
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
= 8377 2428
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8394 8402
imp 8403 89
imp 8404 1128
imp 8387 8405
imp 6523 8406
imp 8367 8407
all 8408
all 8409
all 8410
all 8411
all 8412
spec 1138 391 1707
spec 8413 117 8414
spec 8356 17 8415
spec 8297 409 8416
spec 8238 402 8417
spec 8182 230 8418
spec 8123 132 8419
mp 8055 8420 1707
mp 7405 8421 1707
mp 8044 8422 1707
+ 832 8074
+ 8424 3264
= 8425 7620
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
+ 17 462
+ 8433 3264
+ 409 2245
= 8434 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8432 8443
imp 8444 89
= 1141 7145
imp 8446 89
all 8447
imp 8448 89
+ 7150 384
= 132 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8449 8455
imp 8456 89
= 1154 7160
imp 8458 89
all 8459
imp 8460 89
+ 7165 409
= 17 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8461 8467
imp 8468 89
imp 8469 89
imp 8457 8470
imp 8471 89
imp 8472 89
imp 7142 8473
imp 8474 89
imp 8475 89
imp 378 8476
imp 8477 89
imp 8478 89
imp 362 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
= 1474 7561
imp 8494 89
all 8495
imp 8496 89
+ 7566 391
= 132 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8497 8503
imp 8504 89
= 1141 7576
imp 8506 89
all 8507
imp 8508 89
+ 7581 384
= 17 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8509 8515
imp 8516 89
imp 8517 89
imp 8505 8518
imp 8519 89
imp 8520 89
imp 7559 8521
imp 8522 89
imp 8523 89
imp 378 8524
imp 8525 89
imp 8526 89
imp 362 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
= 1154 7561
imp 8542 89
all 8543
imp 8544 89
+ 7566 409
= 132 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8545 8551
imp 8552 89
imp 8553 7590
imp 8554 89
imp 8555 89
imp 7559 8556
imp 8557 89
imp 8558 89
imp 378 8559
imp 8560 89
imp 8561 89
imp 362 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 5723 5528
imp 8577 89
imp 8576 8578
imp 8541 8579
= 1455 7762
imp 8581 89
all 8582
imp 8583 89
+ 7767 1453
= 132 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8584 8590
imp 8591 89
= 1474 7777
imp 8593 89
all 8594
imp 8595 89
+ 7782 391
= 17 8597
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 8596 8602
imp 8603 89
imp 8604 89
imp 8592 8605
imp 8606 89
imp 8607 89
imp 7760 8608
imp 8609 89
imp 8610 89
imp 378 8611
imp 8612 89
imp 8613 89
imp 362 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 6467 89
imp 5527 8629
imp 8630 89
imp 7814 8631
imp 8628 8632
all 8633
= 379 7282
imp 8635 89
all 8636
imp 8637 89
imp 8638 7928
all 8639
all 8640
all 8641
all 8642
all 8643
* 7025 117
s 8645
= 8183 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 1509
= 132 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
* 7025 5
s 8660
= 1154 8661
imp 8662 89
all 8663
imp 8664 89
* 1 8661
+ 8666 409
= 17 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8665 8672
imp 8673 89
imp 8674 89
imp 8659 8675
imp 8676 89
imp 8677 89
imp 8644 8678
imp 8679 89
imp 8680 89
imp 378 8681
imp 8682 89
imp 8683 89
imp 362 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
= 506 8646
imp 8699 89
all 8700
imp 8701 89
+ 8651 402
= 132 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
= 379 8661
imp 8711 89
all 8712
imp 8713 89
+ 8666 230
= 17 8715
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 8714 8720
imp 8721 89
imp 8722 89
imp 8710 8723
imp 8724 89
imp 8725 89
imp 8644 8726
imp 8727 89
imp 8728 89
imp 378 8729
imp 8730 89
imp 8731 89
imp 362 8732
imp 8733 89
imp 8734 89
all 8735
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
imp 8746 5555
imp 8698 8747
all 8748
all 8749
= 379 7724
imp 8751 89
all 8752
imp 8753 89
= 174 7898
imp 8755 89
all 8756
imp 8757 89
= 7 7898
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8758 8763
imp 8764 89
v n24
* 8766 5
+ 465 8767
* 8766 1
+ 117 8769
= 8768 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
+ 479 8767
+ 17 8769
= 8778 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8777 8787
imp 8788 89
imp 8789 89
imp 8765 8790
imp 8791 89
imp 449 8792
imp 434 8793
imp 418 8794
imp 400 8795
imp 8754 8796
all 8797
all 8798
all 8799
all 8800
all 8801
* 7484 117
s 8803
= 1141 8804
imp 8805 89
all 8806
imp 8807 89
* 1 8804
+ 8809 384
= 132 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8808 8815
imp 8816 89
* 7484 5
s 8818
= 1154 8819
imp 8820 89
all 8821
imp 8822 89
* 1 8819
+ 8824 409
= 17 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8823 8830
imp 8831 89
imp 8832 89
imp 8817 8833
imp 8834 89
imp 8835 89
imp 8802 8836
imp 8837 89
imp 8838 89
imp 378 8839
imp 8840 89
imp 8841 89
imp 362 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
= 506 8804
imp 8857 89
all 8858
imp 8859 89
+ 8809 402
= 132 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 8860 8866
imp 8867 89
= 379 8819
imp 8869 89
all 8870
imp 8871 89
+ 8824 230
= 17 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8872 8878
imp 8879 89
imp 8880 89
imp 8868 8881
imp 8882 89
imp 8883 89
imp 8802 8884
imp 8885 89
imp 8886 89
imp 378 8887
imp 8888 89
imp 8889 89
imp 362 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 1128
imp 8856 8905
all 8906
all 8907
all 8908
spec 8909 117 1707
spec 8750 17 8910
spec 8634 5 8911
spec 8580 1 8912
mp 8493 8913 1707
mp 7197 8914 1707
mp 1124 1707 1707
intro 8916
intro 8917
mp 1127 8915 8918
intro 8919
dne 8920
refl 117
law 8922
subst 5238 117 5 8921 8923
+ 478 819
+ 8925 3264
= 8926 7620
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
+ 132 832
+ 8934 3264
= 8935 8435
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
imp 8933 8943
imp 8944 89
mp 1125 1707 1707
intro 8946
intro 8947
mp 1127 8915 8948
intro 8949
dne 8950
subst 1285 17 1 8951 6097
subst 8945 1 17 8952 1707
subst 8445 5 117 8924 8953
mp 8025 8423 8954
intro 8955
mp 7424 1707 1707
intro 8957
intro 8958
mp 7426 1707 8959
intro 8960
dne 8961
mp 7424 8956 8962
intro 8963
mp 7405 1707 1707
intro 8965
intro 8966
mp 7426 1707 8967
intro 8968
dne 8969
mp 7405 8964 8970
intro 8971
mp 7427 1707 1707
intro 8973
intro 8974
mp 7429 1707 8975
intro 8976
dne 8977
mp 7427 8972 8978
intro 8979
mp 7197 1707 1707
intro 8981
intro 8982
mp 7429 1707 8983
intro 8984
dne 8985
mp 7197 8980 8986
intro 8987
mp 7430 8988 1707
mp 8006 1707 8989
intro 8990
gen 8991
mp 7432 1707 8992
intro 8993
dne 8994
mp 8002 1707 8995
intro 8996
gen 8997
mp 7435 7998 8998
intro 8999
dne 9000
intro 9001
mp 6798 1707 1707
intro 9003
intro 9004
mp 6800 1707 9005
intro 9006
dne 9007
mp 6798 9002 9008
intro 9009
mp 6777 1707 1707
intro 9011
intro 9012
mp 6800 1707 9013
intro 9014
dne 9015
mp 6777 9010 9016
intro 9017
mp 6801 1707 1707
intro 9019
intro 9020
mp 6803 1707 9021
intro 9022
dne 9023
mp 6801 9018 9024
intro 9025
mp 6766 1707 1707
intro 9027
intro 9028
mp 6803 1707 9029
intro 9030
dne 9031
mp 6766 9026 9032
intro 9033
mp 6804 9034 1707
mp 7394 1707 9035
intro 9036
gen 9037
mp 6806 1707 9038
intro 9039
dne 9040
mp 5726 1707 9041
intro 9042
gen 9043
mp 6809 7390 9044
intro 9045
dne 9046
intro 9047
intro 9048
gen 9049
gen 9050
gen 9051
gen 9052
intro 9053
gen 9054
mp 6352 6663 9055
gen 9056
mp 1198 6230 9057
intro 9058
+ 402 4160
= 9060 4172
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 5547 6467
imp 6774 9068
imp 9067 9069
+ 117 6989
+ 17 6991
= 9071 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
= 174 391
imp 9080 89
all 9081
imp 9082 89
imp 5573 109
imp 9083 9084
imp 9079 9085
all 9086
spec 1031 402 1707
spec 9087 117 9088
spec 9070 5 9089
+ 1079 1082
= 4272 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
+ 8192 4162
= 9060 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
+ 8192 4160
= 9107 4172
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 9067
imp 9106 9115
+ 409 6989
+ 117 6991
= 9117 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
= 9117 9072
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9079 9132
imp 9125 9133
all 9134
+ 132 7209
+ 117 2240
= 9136 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
+ 117 7209
+ 17 2240
= 9145 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
= 9136 9146
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9153 9160
imp 9144 9161
all 9162
all 9163
spec 1053 402 1707
spec 9164 117 9165
spec 9135 465 9166
spec 9116 5 9167
+ 17 4160
= 9169 9099
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9114 9176
+ 17 6989
= 9178 9118
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9079 9185
all 9186
spec 972 402 1707
spec 9187 465 9188
spec 9177 117 9189
mp 1090 1707 1707
intro 9191
intro 9192
mp 1103 1707 9193
intro 9194
dne 9195
mp 1090 9190 9196
mp 9098 9168 9197
mp 1112 1707 1707
intro 9199
intro 9200
mp 1122 1707 9201
intro 9202
dne 9203
mp 1112 9198 9204
mp 4279 9090 9205
mp 1058 1707 1707
intro 9207
intro 9208
mp 1064 1707 9209
intro 9210
dne 9211
mp 1058 9206 9212
mp 1069 1707 1707
intro 9214
intro 9215
mp 1075 1707 9216
intro 9217
dne 9218
mp 1069 9213 9219
mp 1124 1707 9220
+ 132 1080
= 9222 1113
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
+ 230 4160
= 9230 4172
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
= 229 384
imp 9238 89
all 9239
imp 9240 89
imp 5547 5488
imp 9241 9242
imp 9237 9243
spec 9087 17 9088
spec 9244 1 9245
+ 1092 1082
= 9222 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
+ 8201 4162
= 9230 9255
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
+ 8201 4160
= 9263 4172
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 9237
imp 9262 9271
+ 402 6989
= 9273 9118
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
= 9273 9072
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9079 9287
imp 9280 9288
all 9289
spec 9164 17 9165
spec 9290 479 9291
spec 9272 1 9292
= 9169 9255
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9270 9300
spec 9187 479 9188
spec 9301 17 9302
mp 1101 1707 1707
intro 9304
intro 9305
mp 1103 1707 9306
intro 9307
dne 9308
mp 1101 9303 9309
mp 9254 9293 9310
mp 1120 1707 1707
intro 9312
intro 9313
mp 1122 1707 9314
intro 9315
dne 9316
mp 1120 9311 9317
mp 9229 9246 9318
mp 1062 1707 1707
intro 9320
intro 9321
mp 1064 1707 9322
intro 9323
dne 9324
mp 1062 9319 9325
mp 1073 1707 1707
intro 9327
intro 9328
mp 1075 1707 9329
intro 9330
dne 9331
mp 1073 9326 9332
mp 1125 9221 9333
intro 9334
intro 9335
intro 9336
intro 9337
intro 9338
gen 9339
gen 9340
gen 9341
gen 9342
gen 9343
gen 9344
gen 9345
mp 1139 9059 9346
intro 9347
= 1353 1761
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
= 4195 835
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
+ 230 821
= 9363 835
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
= 4215 1083
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
+ 384 4160
= 9377 6788
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
* 384 138
+ 409 9385
= 9386 1083
imp 9387 89
all 9388
imp 9389 89
spec 9382 140 1707
* 409 140
+ 402 9392
* 409 25
+ 132 9394
= 9393 9395
spec 9388 25 1707
= 9386 1
* 409 117
+ 402 9399
+ 9400 821
* 384 132
+ 409 9402
* 384 17
+ 9403 9404
= 9405 1
+ 230 4223
+ 9407 821
+ 402 5564
+ 9409 9404
= 9410 1
+ 9363 4223
+ 402 9404
+ 9413 5564
= 9414 1
+ 835 4223
+ 4272 5564
= 9417 1
* 1 409
+ 4710 132
+ 9419 9420
* 384 140
+ 230 9422
= 1 9423
= 9423 1
+ 9419 4710
+ 132 9426
* 5 384
* 117 384
+ 9428 9429
+ 230 9430
= 9431 1
+ 132 4710
+ 9419 9433
+ 230 9429
+ 9428 9435
+ 9428 1
= 9436 9437
spec 4567 4710 4568
refl 9434
law 9440
subst 9438 9433 9420 9439 9441
+ 230 9437
+ 9428 4565
= 9443 9444
+ 402 8
+ 5 5751
= 9446 9447
all 9448
spec 34 132 1707
spec 9449 9419 9450
spec 9445 4710 9451
subst 9432 9434 9421 9442 9452
= 9423 4565
= 9422 1
* 409 42
* 384 1009
= 9457 1
+ 823 4223
+ 1080 5564
= 9460 1
+ 9419 4223
+ 9428 5564
= 9463 9437
* 1 384
= 1082 9465
spec 66 409 1707
spec 9466 17 9467
refl 9462
law 9469
subst 9464 4223 4710 9468 9470
+ 1 5564
= 9460 9472
spec 9466 1 9467
refl 9459
law 9475
subst 9473 823 9419 9474 9476
subst 9461 9462 9426 9471 9477
* 384 8
+ 1080 1082
= 9479 9480
* 391 8
+ 4160 4162
= 9482 9483
all 9484
spec 74 409 1707
spec 9485 1 9486
spec 9481 17 9487
subst 9458 9459 9426 9478 9488
= 9422 1082
= 118 5047
spec 15 17 1707
spec 9491 1 9492
refl 9394
law 9494
subst 9490 25 42 9493 9495
subst 9455 9456 9426 9489 9496
refl 9395
law 9498
subst 9454 9394 9426 9497 9499
subst 9425 9427 9421 9453 9500
subst 9424 9395 9421 9501 9499
+ 9419 132
+ 9503 4710
+ 9428 230
+ 9505 9429
= 9506 1
+ 9505 1
= 9508 9444
* 17 391
+ 9510 5
+ 9511 1
+ 9510 8
= 9512 9513
all 9514
spec 23 9419 1707
spec 9515 132 9516
spec 9509 4710 9517
subst 9507 9434 9421 9442 9518
+ 9503 4223
+ 9505 5564
= 9521 9508
refl 9520
law 9523
subst 9522 4223 4710 9468 9524
= 9417 9472
= 4272 1
+ 132 9419
spec 4567 9419 4568
= 4272 4565
refl 835
law 9531
subst 9530 823 9419 9474 9532
subst 9527 9528 9503 9529 9533
refl 9416
law 9535
subst 9526 835 9503 9534 9536
subst 9418 9520 9504 9525 9537
subst 9418 9504 9421 9519 9538
subst 9418 9421 9395 9502 9539
= 9414 9472
refl 9412
law 9542
subst 9541 9363 835 1707 9543
subst 9415 9416 9395 9540 9544
* 5 409
+ 4710 230
+ 9546 9547
= 1 9414
+ 9546 230
+ 9550 4710
* 17 384
+ 9552 402
+ 9553 9429
= 9554 1
+ 230 4710
+ 9546 9556
+ 402 9429
+ 9552 9558
+ 9552 1
= 9559 9560
+ 1 402
= 5751 9562
spec 15 230 1707
spec 9563 4710 9564
refl 9557
law 9566
subst 9561 9556 9547 9565 9567
+ 9553 1
+ 9552 5751
= 9569 9570
* 117 391
+ 9572 5
+ 9573 1
+ 9572 8
= 9574 9575
all 9576
spec 23 9546 1707
spec 9577 230 9578
spec 9571 4710 9579
subst 9555 9557 9548 9568 9580
+ 9550 4223
+ 9553 5564
= 9583 9569
refl 9582
law 9585
subst 9584 4223 4710 9468 9586
= 9413 1
+ 230 9546
spec 9563 9546 9564
= 9413 5751
spec 9466 5 9467
refl 9363
law 9593
subst 9591 821 9546 9592 9594
subst 9588 9589 9550 9590 9595
subst 9541 9363 9550 9596 9543
subst 9415 9582 9551 9587 9597
subst 9415 9551 9548 9581 9598
subst 9549 9412 9548 9599 9543
+ 9547 9546
+ 9429 402
+ 9602 9552
= 9603 1
+ 4710 9550
+ 9429 9560
+ 9429 1
+ 9552 9607
= 9606 9608
* 132 391
+ 9610 8
+ 9610 1
+ 5 9612
= 9611 9613
all 9614
spec 34 4710 1707
spec 9615 9546 9616
spec 9609 230 9617
+ 4710 9589
+ 402 9552
+ 9429 9620
= 9621 9607
refl 9619
law 9623
subst 9622 9589 9550 9590 9624
+ 9602 1
+ 9429 5751
= 9626 9627
+ 9610 5
+ 9629 1
= 9630 9611
all 9631
spec 23 4710 1707
spec 9632 230 9633
spec 9628 9546 9634
subst 9604 9619 9605 9625 9635
subst 9604 9605 9548 9618 9636
+ 9547 821
+ 9602 9404
= 9639 9626
refl 9638
law 9641
subst 9640 821 9546 9592 9642
+ 1 9404
= 9410 9644
= 9409 1
= 9409 5751
refl 9407
law 9648
subst 9647 4223 4710 9468 9649
subst 9646 9556 9547 9565 9650
refl 9408
law 9652
subst 9645 9407 9547 9651 9653
subst 9411 9638 9601 9643 9654
subst 9411 9601 9548 9637 9655
subst 9411 9548 9412 9600 9656
subst 9411 9412 9395 9545 9657
= 9405 9644
refl 9401
law 9660
subst 9659 9400 9407 1707 9661
subst 9406 9408 9395 9658 9662
+ 4762 402
+ 9546 9664
= 1 9405
+ 9664 9546
* 132 384
+ 9668 409
+ 9669 9552
= 9670 1
+ 9546 402
+ 4762 9672
+ 9668 9560
+ 9668 1
+ 9552 9675
= 9674 9676
+ 1550 8
+ 1550 1
+ 5 9679
= 9678 9680
all 9681
spec 34 4762 1707
spec 9682 9546 9683
spec 9677 402 9684
+ 402 9546
+ 4762 9686
+ 409 9552
+ 9668 9688
= 9689 9675
+ 409 1
+ 1 409
= 9691 9692
spec 15 402 1707
spec 9693 9546 9694
refl 9687
law 9696
subst 9690 9686 9672 9695 9697
+ 9669 1
+ 9668 9691
= 9699 9700
+ 1550 5
+ 9702 1
= 9703 9678
all 9704
spec 23 4762 1707
spec 9705 402 9706
spec 9701 9546 9707
subst 9671 9687 9673 9698 9708
subst 9671 9673 9665 9685 9709
+ 9664 821
+ 9669 9404
= 9712 9699
refl 9711
law 9714
subst 9713 821 9546 9592 9715
= 9403 1
+ 402 4762
spec 9693 4762 9694
= 9403 9691
spec 9466 117 9467
refl 9400
law 9722
subst 9720 9399 4762 9721 9723
subst 9717 9718 9664 9719 9724
subst 9659 9400 9664 9725 9661
subst 9406 9711 9667 9716 9726
subst 9406 9667 9665 9710 9727
subst 9666 9401 9665 9728 9661
+ 9546 4762
+ 402 9730
+ 9552 9668
+ 409 9732
= 9733 1
+ 9546 9718
+ 409 9668
+ 9552 9736
= 9737 9560
refl 9735
law 9739
subst 9738 9718 9664 9719 9740
+ 409 9560
+ 9552 9691
= 9742 9743
+ 384 8
+ 384 1
+ 5 9746
= 9745 9747
all 9748
spec 34 402 1707
spec 9749 9546 9750
spec 9744 4762 9751
subst 9734 9735 9665 9741 9752
= 9386 9691
= 9385 1
* 409 1009
* 384 923
= 9757 1
+ 821 9399
+ 9404 9402
= 9760 1
+ 9546 9399
+ 9552 9402
= 9763 9560
refl 9762
law 9765
subst 9764 9399 4762 9721 9766
+ 1 9402
= 9760 9768
refl 9759
law 9770
subst 9769 821 9546 9592 9771
subst 9761 9762 9730 9767 9772
* 384 25
+ 9404 1082
= 9774 9775
spec 9485 5 9486
spec 9776 117 9777
subst 9758 9759 9730 9773 9778
= 9385 1082
spec 4493 5 4494
refl 9392
law 9782
subst 9780 140 1009 9781 9783
subst 9755 9756 9730 9779 9784
refl 9393
law 9786
subst 9754 9392 9730 9785 9787
subst 9398 9731 9665 9753 9788
subst 9398 9665 9401 9729 9789
subst 9398 9401 9395 9663 9790
mp 9396 9397 9791
intro 9792
mp 9390 9391 9793
intro 9794
mp 9384 1707 9795
intro 9796
gen 9797
mp 9366 1707 9798
intro 9799
dne 9800
mp 9376 1707 9801
intro 9802
gen 9803
mp 9369 1707 9804
intro 9805
dne 9806
mp 9362 1707 9807
intro 9808
gen 9809
mp 940 1707 9810
intro 9811
dne 9812
mp 9355 1707 9813
intro 9814
gen 9815
mp 943 1707 9816
intro 9817
dne 9818
intro 9819
intro 9820
gen 9821
gen 9822
gen 9823
gen 9824
mp 1054 9348 9825
intro 9826
= 8 117
imp 9828 89
all 9829
imp 9830 89
imp 9831 1125
imp 126 9832
spec 219 5 1707
spec 9833 1 9834
+ 5 132
= 401 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 126
imp 1048 9841
+ 5 230
= 174 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 113
imp 1371 9848
all 9849
spec 1017 17 1707
spec 9850 5 9851
spec 9842 1 9852
mp 960 9853 1707
= 118 1009
imp 9855 89
all 9856
imp 9857 89
= 401 132
imp 9859 89
all 9860
imp 9861 89
= 133 5
imp 9863 89
all 9864
imp 9865 89
imp 9866 5924
imp 9862 9867
= 229 17
imp 9869 89
all 9870
imp 9871 89
imp 113 5702
imp 9872 9873
all 9874
spec 130 6 1707
spec 9875 17 9876
spec 9868 42 9877
mp 1022 9878 1707
spec 9856 1 1707
mp 5337 9880 9493
intro 9881
mp 9858 9879 9882
mp 1013 9854 9883
mp 113 9835 9884
= 7 926
imp 9886 89
all 9887
imp 9888 89
= 174 9836
imp 9890 89
all 9891
imp 9892 89
imp 9893 113
imp 1041 9894
spec 9850 1 9851
spec 9895 5 9896
+ 17 924
+ 132 927
= 9898 9899
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 1048 9906
+ 17 1352
= 9908 1761
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 1371 9915
all 9916
spec 972 17 1707
spec 9917 5 9918
spec 9907 1 9919
mp 960 9920 1707
mp 969 9897 9921
= 118 926
imp 9923 89
all 9924
imp 9925 89
imp 9866 191
imp 1718 9927
+ 5 17
= 401 17
imp 9930 89
all 9931
imp 9932 89
imp 113 5924
imp 9933 9934
all 9935
spec 130 198 1707
spec 9936 17 9937
spec 9928 9929 9938
mp 1026 9939 1707
= 18 9929
spec 9924 5 1707
spec 9491 5 9492
mp 9941 9942 9943
intro 9944
mp 9926 9940 9945
mp 9889 9922 9946
mp 209 9885 9947
intro 9948
intro 9949
intro 9950
gen 9951
gen 9952
gen 9953
mp 1032 9827 9954
intro 9955
= 174 17
imp 9957 89
all 9958
imp 9959 89
spec 186 5 1707
+ 1009 1
= 9962 17
imp 9963 89
all 9964
imp 9965 89
= 401 923
imp 9967 89
all 9968
imp 9969 89
+ 923 1
= 9971 5
imp 9972 89
all 9973
imp 9974 89
imp 9975 5924
imp 9970 9976
spec 9875 42 9876
spec 9977 5 9978
mp 1013 9979 1707
imp 191 9975
imp 1041 9981
+ 4923 1
= 9983 5
imp 9984 89
all 9985
imp 9986 89
imp 191 9987
imp 1371 9988
all 9989
spec 1007 17 1707
spec 9990 1 9991
spec 9982 5 9992
mp 969 9993 9921
imp 126 89
imp 9995 1026
spec 226 5 1707
spec 9996 1 9997
mp 205 9998 1707
mp 224 9994 9999
mp 9966 9980 10000
mp 9960 9961 10001
intro 10002
dne 10003
intro 10004
intro 10005
gen 10006
gen 10007
gen 10008
mp 1018 9956 10009
intro 10010
= 25 173
imp 10012 89
all 10013
imp 10014 89
= 118 251
imp 10016 89
all 10017
imp 10018 89
imp 5924 126
imp 10019 10020
= 133 17
imp 10022 89
all 10023
imp 10024 89
imp 113 9866
imp 10025 10026
all 10027
spec 130 5 1707
spec 10028 6 10029
spec 10021 1 10030
spec 107 5 1707
mp 10015 10031 10032
mp 191 10033 1707
= 5001 17
imp 10035 89
all 10036
imp 10037 89
= 164 17
imp 10039 89
all 10040
imp 10041 89
= 5001 140
imp 10043 89
all 10044
imp 10045 89
+ 132 230
+ 10047 1
= 10048 138
imp 10049 89
all 10050
imp 10051 89
= 139 5
imp 10053 89
all 10054
imp 10055 89
= 10048 5
imp 10057 89
all 10058
imp 10059 89
imp 10056 10060
imp 10052 10061
+ 230 402
+ 10063 1
= 10064 17
imp 10065 89
all 10066
imp 10067 89
= 10064 5
imp 10069 89
all 10070
imp 10071 89
imp 113 10072
imp 10068 10073
all 10074
spec 130 926 1707
spec 10075 25 10076
spec 10062 5 10077
= 118 117
imp 10079 89
all 10080
imp 10081 89
= 133 132
imp 10083 89
all 10084
imp 10085 89
= 4565 5
imp 10087 89
all 10088
imp 10089 89
= 10048 5004
imp 10091 89
all 10092
imp 10093 89
imp 10090 10094
imp 10086 10095
= 4565 230
imp 10097 89
all 10098
imp 10099 89
+ 4873 1
+ 230 5
= 10101 10102
imp 10103 89
all 10104
imp 10105 89
imp 113 10106
imp 10100 10107
all 10108
= 5751 117
imp 10110 89
all 10111
imp 10112 89
+ 4871 1
= 10114 140
imp 10115 89
all 10116
imp 10117 89
imp 113 10118
imp 10113 10119
all 10120
all 10121
spec 149 17 1707
spec 10122 17 10123
spec 10109 117 10124
spec 10096 1 10125
spec 97 17 1707
mp 10082 10126 10127
= 952 5
imp 10129 89
all 10130
imp 10131 89
= 927 5
imp 10133 89
all 10134
imp 10135 89
imp 197 10090
imp 10136 10137
spec 880 117 1707
spec 10138 1 10139
+ 138 927
= 936 10141
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 10132
imp 10132 10148
imp 10150 89
imp 10149 10151
+ 4873 1354
= 1353 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 10136
imp 10136 10160
imp 10162 89
imp 10161 10163
imp 10164 89
+ 117 821
+ 982 823
= 10166 10167
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
= 1354 5
imp 10175 89
all 10176
imp 10177 89
imp 10174 10178
imp 10178 10174
imp 10180 89
imp 10179 10181
imp 10182 89
all 10183
spec 997 117 1707
spec 10184 17 10185
spec 10165 1 10186
mp 10149 1707 1707
intro 10188
intro 10189
mp 10152 10187 10190
intro 10191
dne 10192
= 1353 1364
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
= 1 140
refl 25
law 10202
subst 10201 25 5 1707 10203
subst 10200 5 25 10204 1707
mp 10148 10193 10205
mp 10132 10140 10206
mp 197 10207 1707
mp 9866 10128 10208
mp 10046 10078 10209
= 140 1
imp 10211 10056
spec 115 25 1707
spec 10212 5 10213
mp 110 10214 1707
mp 10042 10210 10215
intro 10216
imp 5702 5528
spec 194 17 1707
spec 10218 5 10219
mp 9933 10220 1707
+ 17 0
= 5196 1
= 5196 118
refl 10222
law 10225
subst 10224 0 1 6058 10226
subst 10223 25 5 1707 10227
= 1 5196
add0 17
law 10230
subst 10229 10222 17 10231 10226
subst 5488 10222 5 10228 10232
mp 37 10221 10233
intro 10234
mp 197 10217 10235
mp 10038 1707 10236
intro 10237
gen 10238
mp 112 10034 10239
intro 10240
dne 10241
intro 10242
intro 10243
gen 10244
gen 10245
gen 10246
mp 1008 10011 10247
intro 10248
+ 0 927
= 9898 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 10132
spec 921 17 1707
spec 10258 1 10259
+ 982 950
+ 5196 952
= 10261 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
+ 926 924
+ 10222 927
= 10270 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
= 1033 10250
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10278 10285
+ 923 1352
+ 926 1354
= 10287 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 1768
all 10296
imp 4921 4261
all 10298
all 10299
spec 948 17 1707
spec 10300 1 10301
spec 10297 0 10302
spec 10286 5 10303
+ 1628 924
= 10305 1034
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
= 1 10222
refl 1871
law 10314
subst 10313 1871 5 1873 10315
refl 8
law 10317
spec 9907 8 9919
mp 990 10319 1707
subst 9906 8 8 10318 10320
subst 10312 5 1871 10316 10321
mp 10269 10304 10322
mp 1840 10260 10323
intro 10324
mp 991 1707 10325
= 10261 962
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
+ 1628 927
= 9898 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10312 10341
spec 9917 8 9918
spec 10342 5 10343
+ 132 0
+ 10345 927
= 9898 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10285 10278
imp 1768 10295
all 10355
all 4922
all 10357
spec 977 17 1707
spec 10358 1 10359
spec 10356 0 10360
spec 10354 5 10361
imp 10132 10257
spec 980 17 1707
spec 10363 1 10364
mp 900 10365 1707
mp 1840 10362 10366
subst 10353 8 8 10318 10367
subst 10312 1871 5 1873 10368
mp 10333 10344 10369
intro 10370
mp 992 10326 10371
intro 10372
gen 10373
gen 10374
gen 10375
mp 998 10249 10376
intro 10377
= 951 1833
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
+ 17 5192
= 10386 912
imp 10387 89
all 10388
imp 10389 89
spec 10383 0 1707
= 4068 1845
spec 10388 1 1707
= 10386 1
= 153 1
+ 0 153
= 1 10396
= 10396 1
+ 0 4376
spec 3 4376 1707
= 10396 2
refl 1845
law 10402
subst 10401 70 4376 4427 10403
subst 10398 10399 4376 10400 10404
subst 10397 1845 4376 10405 10403
subst 10395 4376 1845 10406 4427
= 1 153
refl 70
law 10409
subst 10408 70 5 1707 10410
subst 1125 70 1845 10407 10411
= 10386 25
refl 4068
law 10414
subst 10413 1843 0 5201 10415
subst 10394 1871 5 1873 10416
subst 10394 5 1845 10412 10417
mp 10392 10393 10418
intro 10419
mp 10390 10391 10420
intro 10421
mp 10385 1707 10422
intro 10423
gen 10424
mp 876 1707 10425
intro 10426
dne 10427
intro 10428
gen 10429
gen 10430
mp 981 10378 10431
intro 10432
+ 5086 1352
+ 4980 1354
= 10434 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
+ 132 402
+ 10443 821
+ 10047 823
= 10444 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
= 5109 10435
imp 10453 89
all 10454
imp 10455 89
spec 10450 5 1707
spec 10454 1 1707
= 5109 1
+ 17 936
+ 117 4356
= 10461 1
+ 17 937
+ 117 1760
= 10464 1
= 1 5013
= 5013 1
subst 10467 4979 4976 5012 5017
subst 10466 928 4976 10468 5016
= 10464 118
refl 10463
law 10471
subst 10470 937 4437 4500 10472
subst 10465 4983 4976 4993 10473
subst 10465 4976 928 10469 10474
= 10461 118
refl 10460
law 10477
subst 10476 936 937 1707 10478
subst 10462 10463 928 10475 10479
= 1 10461
subst 10476 936 4515 4575 10478
subst 10462 5089 5059 5094 10482
subst 10481 10460 5059 10483 10478
subst 10459 5085 5059 5108 5113
subst 10459 5059 10460 10484 10485
subst 10459 10460 928 10480 10486
mp 929 10458 10487
intro 10488
mp 10456 10457 10489
intro 10490
mp 10452 1707 10491
intro 10492
gen 10493
mp 940 1707 10494
intro 10495
dne 10496
mp 10442 1707 10497
intro 10498
gen 10499
mp 943 1707 10500
intro 10501
dne 10502
intro 10503
gen 10504
gen 10505
gen 10506
gen 10507
mp 978 10433 10508
intro 10509
= 1033 9899
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
+ 230 1354
= 1760 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
spec 10523 1 1707
= 953 951
spec 10512 5 1707
+ 132 4205
= 1 10529
refl 951
law 10531
subst 10530 951 953 1707 10532
mp 10527 10528 10533
intro 10534
mp 10514 10526 10535
intro 10536
mp 10525 1707 10537
intro 10538
gen 10539
mp 956 1707 10540
intro 10541
dne 10542
mp 10517 1707 10543
intro 10544
gen 10545
mp 959 1707 10546
intro 10547
dne 10548
intro 10549
gen 10550
gen 10551
gen 10552
mp 973 10510 10553
intro 10554
= 4356 1355
imp 10556 89
all 10557
imp 10558 89
spec 4200 5 1707
spec 10557 1 1707
= 10460 10463
+ 1 4356
+ 1 1760
= 10563 10564
= 4356 1760
imp 10565 10566
+ 1 9400
= 10568 13
= 9400 5
imp 10569 10570
all 10571
spec 46 936 1707
spec 10572 937 10573
spec 10567 17 10574
= 1 10464
subst 10576 10463 4976 10474 10472
subst 10467 4976 10463 10577 10468
subst 10459 928 10463 10578 1707
= 1 5109
subst 10580 925 5059 10485 5112
subst 10462 5059 925 10581 10483
subst 10462 925 10463 10579 10582
mp 10562 10575 10583
mp 938 10561 10584
intro 10585
mp 10559 10560 10586
intro 10587
mp 4202 1707 10588
intro 10589
gen 10590
mp 931 1707 10591
intro 10592
dne 10593
mp 1362 1707 10594
intro 10595
gen 10596
mp 934 1707 10597
intro 10598
dne 10599
intro 10600
gen 10601
gen 10602
gen 10603
gen 10604
mp 949 10555 10605
intro 10606
= 952 117
imp 10608 89
all 10609
imp 10610 89
+ 117 151
= 952 10612
imp 10613 89
all 10614
imp 10615 89
= 952 151
imp 10617 89
all 10618
imp 10619 89
= 927 5004
imp 10621 89
all 10622
imp 10623 89
= 927 132
imp 10625 89
all 10626
imp 10627 89
imp 10624 10628
imp 10136 10629
= 1354 18
imp 10631 89
all 10632
imp 10633 89
= 1354 17
imp 10635 89
all 10636
imp 10637 89
imp 10634 10638
imp 10178 10639
all 10640
spec 909 117 1707
spec 10641 17 10642
spec 10630 153 10643
= 153 153
spec 10618 5 1707
refl 153
law 10647
mp 10645 10646 10648
intro 10649
mp 10620 10644 10650
= 888 911
spec 10614 1 1707
= 950 1
= 1 10612
refl 911
law 10656
subst 10655 911 912 1707 10657
+ 0 950
= 1 10659
= 10659 1
+ 0 4403
spec 3 4403 1707
= 10659 2
spec 4674 1 4675
refl 912
law 10666
subst 10664 888 4403 10665 10667
subst 10661 10662 4403 10663 10668
subst 10660 912 4403 10669 10667
subst 10654 4403 912 10670 10665
subst 10654 912 911 10658 10671
mp 10652 10653 10672
intro 10673
mp 10616 10651 10674
mp 10611 1707 10675
intro 10676
gen 10677
mp 915 1707 10678
intro 10679
dne 10680
mp 892 1707 10681
intro 10682
gen 10683
mp 918 1707 10684
intro 10685
dne 10686
intro 10687
gen 10688
gen 10689
mp 922 10607 10690
intro 10691
= 888 9929
imp 10693 89
all 10694
imp 10695 89
= 952 17
imp 10697 89
all 10698
imp 10699 89
= 952 18
imp 10701 89
all 10702
imp 10703 89
imp 10704 10132
imp 10700 10705
= 927 17
imp 10707 89
all 10708
imp 10709 89
= 927 18
imp 10711 89
all 10712
imp 10713 89
imp 10714 10136
imp 10710 10715
all 10716
spec 904 17 1707
spec 10717 1 10718
spec 10706 5 10719
mp 900 10720 1707
spec 5337 1 5338
subst 10132 8 13 10722 1707
mp 10696 10721 10723
intro 10724
intro 10725
gen 10726
gen 10727
gen 10728
mp 910 10692 10729
intro 10730
= 952 982
imp 10732 89
all 10733
= 927 117
imp 10735 89
all 10736
imp 10737 89
+ 1628 1
= 10739 132
imp 10740 89
all 10741
imp 10742 89
spec 92 132 1707
subst 10178 0 17 6098 10744
intro 10745
= 118 0
imp 10747 89
all 10748
imp 10749 89
spec 886 17 1707
+ 0 132
= 5001 10752
imp 10753 89
all 10754
imp 10755 89
= 5005 1862
imp 10757 89
all 10758
imp 10759 89
= 133 0
imp 10761 89
all 10762
imp 10763 89
imp 10760 10764
+ 10102 1
= 10766 18
imp 10767 89
all 10768
imp 10769 89
= 4565 17
imp 10771 89
all 10772
imp 10773 89
imp 10770 10774
all 10775
spec 171 17 1707
spec 10776 0 10777
spec 10765 117 10778
= 10739 10752
imp 10780 89
all 10781
imp 10782 89
= 5001 1628
imp 10784 89
all 10785
imp 10786 89
= 10048 3588
imp 10788 89
all 10789
imp 10790 89
+ 3588 1
= 10792 5
imp 10793 89
all 10794
imp 10795 89
imp 10796 10060
imp 10791 10797
+ 0 117
spec 10075 982 10076
spec 10798 10799 10800
= 926 982
= 4980 1
imp 10803 10060
spec 115 926 1707
spec 10804 982 10805
refl 982
law 10807
subst 3645 982 926 5020 10808
mp 10802 10806 10809
mp 10787 10801 10810
= 133 10752
imp 10812 89
all 10813
imp 10814 89
= 10792 230
imp 10816 89
all 10817
imp 10818 89
imp 10090 10796
imp 10819 10820
+ 3605 1
= 10822 17
imp 10823 89
all 10824
imp 10825 89
= 10822 5
imp 10827 89
all 10828
imp 10829 89
imp 113 10830
imp 10826 10831
all 10832
spec 130 982 1707
spec 10833 117 10834
spec 10821 10799 10835
mp 10743 10836 1707
= 117 10799
imp 6467 10090
spec 115 117 1707
spec 10839 10799 10840
= 1 10752
spec 3 117 1707
refl 10799
law 10844
subst 10842 10799 117 10843 10845
mp 10838 10841 10846
mp 10815 10837 10847
mp 10783 10811 10848
mp 10756 10779 10849
mp 10750 10751 10850
mp 1215 10746 10851
intro 10852
= 5506 132
imp 10854 89
all 10855
imp 10856 89
= 10739 924
imp 10858 89
all 10859
imp 10860 89
= 10792 4203
imp 10862 89
all 10863
imp 10864 89
+ 4203 1
= 10866 5
imp 10867 89
all 10868
imp 10869 89
imp 10870 10796
imp 10865 10871
spec 10833 952 10834
spec 10872 117 10873
= 982 952
= 1628 1
imp 10876 10796
spec 115 982 1707
spec 10877 952 10878
= 1 924
refl 952
law 10881
subst 10880 952 982 1707 10882
mp 10875 10879 10883
mp 10861 10874 10884
= 5264 132
imp 10886 89
all 10887
imp 10888 89
= 5506 4205
imp 10890 89
all 10891
imp 10892 89
= 10866 4382
imp 10894 89
all 10895
imp 10896 89
+ 4382 1
= 10898 5
imp 10899 89
all 10900
imp 10901 89
imp 10902 10870
imp 10897 10903
+ 9399 1
= 10905 17
imp 10906 89
all 10907
imp 10908 89
= 10905 5
imp 10910 89
all 10911
imp 10912 89
imp 113 10913
imp 10909 10914
all 10915
spec 130 952 1707
spec 10916 950 10917
spec 10904 117 10918
= 5751 402
imp 10920 89
all 10921
imp 10922 89
= 10866 1352
imp 10924 89
all 10925
imp 10926 89
imp 113 10927
imp 10923 10928
= 9691 409
imp 10930 89
all 10931
imp 10932 89
+ 4223 1
= 10934 821
imp 10935 89
all 10936
imp 10937 89
imp 113 10938
imp 10933 10939
all 10940
= 9746 117
imp 10942 89
all 10943
imp 10944 89
+ 9404 1
= 10946 153
imp 10947 89
all 10948
imp 10949 89
imp 113 10950
imp 10945 10951
all 10952
all 10953
spec 162 132 1707
spec 10954 132 10955
spec 10941 1 10956
spec 10929 5 10957
spec 97 132 1707
mp 10100 10958 10959
imp 9995 9831
spec 211 5 1707
spec 10961 1 10962
mp 205 10963 1707
mp 209 10960 10964
mp 10893 10919 10965
= 950 117
= 4205 1
imp 10968 10902
spec 115 950 1707
spec 10969 117 10970
mp 10967 10971 1707
mp 10889 10966 10972
mp 10857 10885 10973
mp 10743 10853 10974
mp 10738 1707 10975
intro 10976
= 1354 132
imp 10978 89
all 10979
imp 10980 89
spec 10979 1 1707
= 9899 1628
= 5018 4492
= 1352 132
imp 10984 10985
+ 1 4223
= 10987 13
= 4223 5
imp 10988 10989
all 10990
spec 46 927 1707
spec 10991 117 10992
spec 10986 132 10993
= 1353 1
+ 4205 927
+ 4382 1352
= 10997 1
* 230 25
* 402 140
= 11000 1
= 11000 1354
refl 10999
law 11003
subst 11002 25 5 1707 11004
subst 11001 924 1628 1707 11005
= 1 11000
* 402 118
+ 4382 1354
= 11008 11009
* 409 8
+ 821 823
= 11011 11012
all 11013
spec 74 230 1707
spec 11014 17 11015
spec 11010 1 11016
subst 11007 10999 10996 11017 11004
subst 10998 10999 1628 11006 11018
= 1353 5018
= 1 4382
refl 4205
law 11022
subst 11021 4205 132 1707 11023
refl 9899
law 11025
subst 11020 132 4205 11024 11026
subst 10995 10996 1628 11019 11027
mp 10983 10994 11028
mp 10735 10982 11029
intro 11030
mp 10981 1707 11031
intro 11032
gen 11033
mp 112 1707 11034
intro 11035
dne 11036
mp 10738 1707 11037
intro 11038
mp 205 10977 11039
intro 11040
dne 11041
mp 10738 1707 11042
intro 11043
gen 11044
mp 10734 1707 11045
intro 11046
dne 11047
mp 10700 1707 11048
intro 11049
gen 11050
mp 891 1707 11051
intro 11052
dne 11053
intro 11054
intro 11055
gen 11056
gen 11057
gen 11058
mp 905 10731 11059
intro 11060
spec 219 1 1707
spec 218 0 11062
mp 885 11063 1707
mp 102 11064 5990
intro 11065
gen 11066
mp 887 11061 11067
intro 11068
= 5147 17
imp 11070 89
all 11071
imp 11072 89
= 118 153
imp 11074 89
all 11075
imp 11076 89
= 133 151
imp 11078 89
all 11079
imp 11080 89
= 152 5
imp 11082 89
all 11083
imp 11084 89
imp 11085 9866
imp 11081 11086
imp 113 10090
imp 10774 11088
all 11089
spec 130 17 1707
spec 11090 70 11091
spec 11087 5 11092
= 133 950
imp 11094 89
all 11095
imp 11096 89
imp 866 11097
spec 872 17 1707
spec 11098 1 11099
mp 866 11100 5995
mp 11077 11093 11101
imp 10395 11085
spec 115 70 1707
spec 11103 5 11104
mp 874 11105 1707
mp 11073 11102 11106
intro 11107
= 153 888
subst 11109 1 0 1707 10410
subst 10395 1843 0 5201 11110
subst 1125 70 0 11111 10411
mp 1216 1707 11112
intro 11113
mp 197 11108 11114
mp 122 1707 11115
intro 11116
gen 11117
mp 876 1707 11118
intro 11119
dne 11120
intro 11121
intro 11122
gen 11123
gen 11124
mp 881 11069 11125
intro 11126
+ 1858 1
= 11128 69
imp 11129 89
all 11130
imp 11131 89
= 25 1858
imp 11133 89
all 11134
imp 11135 89
* 117 51
= 118 11137
imp 11138 89
all 11139
imp 11140 89
+ 11137 1
= 11142 5
imp 11143 89
all 11144
imp 11145 89
imp 11146 126
imp 11141 11147
spec 10028 1853 10029
spec 11148 59 11149
= 5 1853
imp 1125 126
spec 115 5 1707
spec 11152 1853 11153
= 1 1858
refl 1853
law 11156
subst 11155 1853 5 1865 11157
mp 11151 11154 11158
mp 11136 11150 11159
= 25 17
imp 11161 89
all 11162
imp 11163 89
= 11142 153
imp 11165 89
all 11166
imp 11167 89
imp 866 11168
imp 10082 11169
= 152 950
imp 11171 89
all 11172
imp 11173 89
imp 113 11174
imp 10086 11175
all 11176
= 5264 153
imp 11178 89
all 11179
imp 11180 89
imp 113 11181
imp 5750 11182
all 11183
all 11184
spec 162 5 1707
spec 11185 5 11186
spec 11177 51 11187
spec 11170 1 11188
spec 97 5 1707
mp 11164 11189 11190
mp 866 11191 1707
mp 11132 11160 11192
intro 11193
gen 11194
gen 11195
mp 873 11127 11196
intro 11197
= 379 703
imp 11199 89
all 11200
imp 11201 89
imp 11202 6549
all 11203
all 11204
all 11205
all 11206
all 11207
* 1454 117
s 11209
= 506 11210
imp 11211 89
all 11212
imp 11213 89
* 1 11210
+ 11215 402
= 132 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11214 11221
imp 11222 89
* 1454 5
s 11224
= 379 11225
imp 11226 89
all 11227
imp 11228 89
* 1 11225
+ 11230 230
= 17 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11229 11236
imp 11237 89
imp 11238 89
imp 11223 11239
imp 11240 89
imp 11241 89
imp 11208 11242
imp 11243 89
imp 11244 89
imp 378 11245
imp 11246 89
imp 11247 89
imp 362 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
= 379 409
imp 11263 89
all 11264
imp 11265 89
imp 1058 89
imp 11266 11267
imp 11268 89
+ 820 1080
+ 402 1082
= 11270 11271
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
+ 833 1080
= 11279 1083
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 11278 11287
imp 11288 89
imp 11289 89
imp 11269 11290
imp 11291 89
imp 11292 89
imp 11262 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 6809 89
= 506 391
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 6985 11307
imp 11308 89
+ 409 6991
= 7000 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 6999 11318
imp 11319 89
imp 11320 89
imp 11309 11321
imp 11322 89
imp 11323 89
imp 6981 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
= 7210 8026
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
= 7219 8034
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11339 11347
imp 11348 89
imp 11349 89
imp 8055 11350
imp 11351 89
imp 11352 89
imp 7197 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
* 1140 132
s 11362
= 7 11363
imp 11364 89
all 11365
imp 11366 89
* 1 11363
+ 11368 5
= 230 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11367 11374
imp 11375 89
imp 11376 89
all 11377
* 173 230
s 11379
= 7 11380
imp 11381 89
all 11382
imp 11383 89
* 1 11380
+ 11385 5
= 402 11386
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 11384 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
= 409 290
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 288 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
all 11406
spec 588 117 1707
spec 11407 17 11408
spec 11396 402 11409
= 7350 8077
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
= 7359 8087
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11417 11425
imp 11426 89
imp 11427 89
imp 8066 11428
imp 11429 89
imp 11430 89
imp 7613 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
= 7 754
imp 11440 89
all 11441
imp 11442 89
+ 759 5
= 132 11444
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11443 11449
imp 11450 89
imp 11451 89
all 11452
* 173 132
s 11454
= 7 11455
imp 11456 89
all 11457
imp 11458 89
* 1 11455
+ 11460 5
= 230 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11459 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
= 402 290
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 288 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
all 11481
spec 588 17 1707
spec 11482 5 11483
spec 11471 409 11484
= 7826 8136
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
= 7835 8145
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 11492 11500
imp 11501 89
imp 11502 89
imp 8134 11503
imp 11504 89
imp 11505 89
imp 7814 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
= 8926 8077
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
= 8935 8087
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11521 11529
imp 11530 89
imp 11531 89
imp 8066 11532
imp 11533 89
imp 11534 89
imp 8576 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
spec 11512 5 1707
spec 11538 1 1707
= 391 355
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 353 11547
imp 11548 89
= 606 393
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
imp 390 11554
imp 11555 89
= 606 427
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 425 11561
imp 11562 89
imp 11563 6918
imp 418 11564
imp 11556 11565
imp 6879 11566
all 11567
all 11568
all 11569
all 11570
all 11571
= 379 6929
imp 11573 89
all 11574
imp 11575 89
+ 6934 230
= 391 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11576 11582
imp 11583 89
= 229 6944
imp 11585 89
all 11586
imp 11587 89
+ 6949 132
= 17 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11588 11594
imp 11595 89
imp 11596 89
imp 11584 11597
imp 11598 89
imp 11599 89
imp 11572 11600
imp 11601 89
imp 11602 89
imp 378 11603
imp 11604 89
imp 11605 89
imp 11549 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
spec 7195 230 1707
* 51 409
s 11619
= 347 11620
imp 11621 89
all 11622
imp 11623 89
* 1 11620
+ 11625 51
= 384 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11624 11631
imp 11632 89
* 231 450
s 11634
= 229 11635
imp 11636 89
all 11637
imp 11638 89
* 1 11635
+ 11640 132
= 466 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11639 11646
imp 11647 89
* 419 450
s 11649
= 174 11650
imp 11651 89
all 11652
imp 11653 89
* 1 11650
+ 11655 17
= 466 11656
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 11654 11661
imp 11662 89
imp 11663 6702
imp 418 11664
imp 11648 11665
imp 6667 11666
all 11667
all 11668
all 11669
all 11670
all 11671
* 6712 409
s 11673
= 229 11674
imp 11675 89
all 11676
imp 11677 89
* 1 11674
+ 11679 132
= 384 11680
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 11678 11685
imp 11686 89
= 401 6729
imp 11688 89
all 11689
imp 11690 89
+ 6734 117
= 17 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 11691 11697
imp 11698 89
imp 11699 89
imp 11687 11700
imp 11701 89
imp 11702 89
imp 11672 11703
imp 11704 89
imp 11705 89
imp 378 11706
imp 11707 89
imp 11708 89
imp 11633 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
spec 11615 132 1707
* 51 402
s 11719
= 347 11720
imp 11721 89
all 11722
imp 11723 89
* 1 11720
+ 11725 51
= 409 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11724 11731
imp 11732 89
= 230 371
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 369 11738
imp 11739 89
* 231 1509
s 11741
= 229 11742
imp 11743 89
all 11744
imp 11745 89
* 1 11742
+ 11747 132
= 450 11748
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 11746 11753
imp 11754 89
= 1453 411
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 408 11760
imp 11761 89
* 419 1509
s 11763
= 174 11764
imp 11765 89
all 11766
imp 11767 89
* 1 11764
+ 11769 17
= 450 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11768 11775
imp 11776 89
= 1453 442
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 440 11782
imp 11783 89
imp 11784 6545
imp 11777 11785
imp 11762 11786
imp 11755 11787
imp 11202 11788
all 11789
all 11790
all 11791
all 11792
all 11793
* 1454 402
s 11795
= 401 11796
imp 11797 89
all 11798
imp 11799 89
* 1 11796
+ 11801 117
= 409 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11800 11807
imp 11808 89
= 174 11225
imp 11810 89
all 11811
imp 11812 89
+ 11230 17
= 230 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11821 89
imp 11809 11822
imp 11823 89
imp 11824 89
imp 11794 11825
imp 11826 89
imp 11827 89
imp 11740 11828
imp 11829 89
imp 11830 89
imp 11733 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
spec 11715 117 1707
* 51 230
s 11838
= 347 11839
imp 11840 89
all 11841
imp 11842 89
* 1 11839
+ 11844 51
= 402 11845
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 11843 11850
imp 11851 89
= 363 349
imp 11853 89
all 11854
imp 11855 89
+ 354 0
= 132 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11856 11862
imp 11863 89
* 231 1453
s 11865
= 229 11866
imp 11867 89
all 11868
imp 11869 89
* 1 11866
+ 11871 132
= 1509 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11870 11877
imp 11878 89
= 401 386
imp 11880 89
all 11881
imp 11882 89
+ 392 117
= 391 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11883 11889
imp 11890 89
* 419 1453
s 11892
= 174 11893
imp 11894 89
all 11895
imp 11896 89
* 1 11893
+ 11898 17
= 1509 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 11897 11904
imp 11905 89
= 7 421
imp 11907 89
all 11908
imp 11909 89
+ 426 5
= 391 11911
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 11910 11916
imp 11917 89
imp 11918 741
imp 11906 11919
imp 11891 11920
imp 11879 11921
imp 702 11922
all 11923
all 11924
all 11925
all 11926
all 11927
* 752 230
s 11929
= 174 11930
imp 11931 89
all 11932
imp 11933 89
* 1 11930
+ 11935 17
= 402 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11934 11941
imp 11942 89
imp 11943 11452
imp 11944 89
imp 11945 89
imp 11928 11946
imp 11947 89
imp 11948 89
imp 11864 11949
imp 11950 89
imp 11951 89
imp 11852 11952
imp 11953 89
spec 11834 17 1707
mp 11852 1707 1707
mp 11864 1707 1707
= 506 6810
imp 11958 89
all 11959
imp 11960 89
* 505 1509
s 11962
= 379 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 230
= 450 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
* 505 391
s 11977
= 229 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 132
= 1453 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
s 505
* 11992 1509
s 11993
= 401 11994
imp 11995 89
all 11996
imp 11997 89
* 1 11994
+ 11999 117
= 450 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 11998 12005
imp 12006 89
* 11992 391
s 12008
= 7 12009
imp 12010 89
all 12011
imp 12012 89
* 1 12009
+ 12014 5
= 1453 12015
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 12013 12020
imp 12021 89
imp 8364 6521
imp 12023 89
+ 8075 2416
= 12025 2583
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
+ 8085 2416
= 12033 2428
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12032 12041
imp 12042 89
imp 12043 89
imp 12024 12044
imp 12045 89
imp 12022 12046
imp 12007 12047
imp 11991 12048
imp 11976 12049
imp 11961 12050
= 1154 7025
imp 12052 89
all 12053
imp 12054 89
* 643 450
s 12056
= 506 12057
imp 12058 89
all 12059
imp 12060 89
* 1 12057
+ 12062 402
= 466 12063
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 12061 12068
imp 12069 89
* 643 1453
s 12071
= 379 12072
imp 12073 89
all 12074
imp 12075 89
* 1 12072
+ 12077 230
= 1509 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 12076 12083
imp 12084 89
* 644 450
s 12086
= 174 12087
imp 12088 89
all 12089
imp 12090 89
* 1 12087
+ 12092 17
= 466 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12091 12098
imp 12099 89
* 644 1453
s 12101
= 7 12102
imp 12103 89
all 12104
imp 12105 89
* 1 12102
+ 12107 5
= 1509 12108
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 12106 12113
imp 12114 89
+ 1079 2606
= 12116 6680
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
+ 1092 2606
= 12124 2618
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12123 12132
imp 12133 89
imp 12134 89
imp 6678 12135
imp 12136 89
imp 12115 12137
imp 12100 12138
imp 12085 12139
imp 12070 12140
imp 12055 12141
all 12142
= 1141 7484
imp 12144 89
all 12145
imp 12146 89
* 1140 466
s 12148
= 1154 12149
imp 12150 89
all 12151
imp 12152 89
* 1 12149
+ 12154 409
= 606 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 12153 12160
imp 12161 89
* 1140 1509
s 12163
= 401 12164
imp 12165 89
all 12166
imp 12167 89
* 1 12164
+ 12169 117
= 450 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12168 12175
imp 12176 89
s 1140
* 12178 466
s 12179
= 174 12180
imp 12181 89
all 12182
imp 12183 89
* 1 12180
+ 12185 17
= 606 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12184 12191
imp 12192 89
* 12178 1509
s 12194
= 7 12195
imp 12196 89
all 12197
imp 12198 89
* 1 12195
+ 12200 5
= 450 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12199 12206
imp 12207 89
+ 8190 464
+ 12209 6892
= 12210 6895
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
+ 384 478
+ 12218 6892
= 12219 6904
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
imp 12217 12227
imp 12228 89
imp 12229 89
imp 6890 12230
imp 12231 89
imp 12208 12232
imp 12193 12233
imp 12177 12234
imp 12162 12235
imp 12147 12236
all 12237
all 12238
= 1474 7643
imp 12240 89
all 12241
imp 12242 89
* 752 606
s 12244
= 229 12245
imp 12246 89
all 12247
imp 12248 89
* 1 12245
+ 12250 132
= 703 12251
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 12249 12256
imp 12257 89
* 752 450
s 12259
= 401 12260
imp 12261 89
all 12262
imp 12263 89
* 1 12260
+ 12265 117
= 466 12266
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12264 12271
imp 12272 89
* 6242 606
s 12274
= 174 12275
imp 12276 89
all 12277
imp 12278 89
* 1 12275
+ 12280 17
= 703 12281
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 12279 12286
imp 12287 89
* 6242 450
s 12289
= 7 12290
imp 12291 89
all 12292
imp 12293 89
* 1 12290
+ 12295 5
= 466 12296
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 12294 12301
imp 12302 89
imp 12303 7132
imp 12288 12304
imp 12273 12305
imp 12258 12306
imp 12243 12307
all 12308
all 12309
all 12310
s 6891
= 379 12312
imp 12313 89
all 12314
imp 12315 89
* 231 703
s 12317
= 229 12318
imp 12319 89
all 12320
imp 12321 89
* 1 12318
+ 12323 132
= 715 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12322 12329
imp 12330 89
* 231 466
s 12332
= 401 12333
imp 12334 89
all 12335
imp 12336 89
* 1 12333
+ 12338 117
= 606 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12337 12344
imp 12345 89
* 419 703
s 12347
= 174 12348
imp 12349 89
all 12350
imp 12351 89
* 1 12348
+ 12353 17
= 715 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12352 12359
imp 12360 89
* 419 466
s 12362
= 7 12363
imp 12364 89
all 12365
imp 12366 89
* 1 12363
+ 12368 5
= 606 12369
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 12367 12374
imp 12375 89
imp 12376 7308
imp 12361 12377
imp 12346 12378
imp 12331 12379
imp 12316 12380
all 12381
all 12382
all 12383
all 12384
spec 12385 132 1707
spec 12311 117 12386
spec 12239 17 12387
spec 12143 5 12388
spec 12051 1 12389
+ 606 1
= 12391 6231
imp 12392 89
all 12393
imp 12394 89
= 506 703
imp 12396 89
all 12397
imp 12398 89
+ 703 1
= 12400 5
imp 12401 89
all 12402
imp 12403 89
= 506 5
imp 12405 89
all 12406
imp 12407 89
imp 12404 12408
imp 12399 12409
= 1154 17
imp 12411 89
all 12412
imp 12413 89
= 1154 5
imp 12415 89
all 12416
imp 12417 89
imp 113 12418
imp 12414 12419
all 12420
spec 130 228 1707
spec 12421 466 12422
spec 12410 7143 12423
mp 702 12424 1707
spec 107 466 1707
mp 12395 12425 12426
mp 6235 12390 12427
mp 11879 12428 1707
mp 11891 12429 1707
mp 11906 12430 1707
mp 11918 12431 1707
intro 12432
intro 12433
intro 12434
intro 12435
intro 12436
gen 12437
gen 12438
gen 12439
gen 12440
gen 12441
mp 11928 1707 12442
mp 11943 1707 1707
mp 11451 12444 1707
intro 12445
mp 11945 12443 12446
intro 12447
mp 11948 11957 12448
intro 12449
mp 11951 11956 12450
intro 12451
mp 11954 11955 12452
intro 12453
mp 11836 11837 12454
intro 12455
mp 11717 11718 12456
intro 12457
mp 11617 11618 12458
intro 12459
mp 7197 1707 12460
= 1154 6244
imp 12462 89
all 12463
imp 12464 89
+ 6249 409
= 132 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 12465 12471
imp 12472 89
* 6242 230
s 12474
= 1141 12475
imp 12476 89
all 12477
imp 12478 89
* 1 12475
+ 12480 384
= 402 12481
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 12479 12486
imp 12487 89
= 1474 752
imp 12489 89
all 12490
imp 12491 89
= 1455 1454
imp 12493 89
all 12494
imp 12495 89
* 1454 132
s 12497
= 174 12498
imp 12499 89
all 12500
imp 12501 89
* 1 12498
+ 12503 17
= 230 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 12502 12509
imp 12510 89
* 6821 402
s 12512
= 1474 12513
imp 12514 89
all 12515
imp 12516 89
* 1 12513
+ 12518 391
= 409 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12517 12524
imp 12525 89
* 6821 132
s 12527
= 7 12528
imp 12529 89
all 12530
imp 12531 89
* 1 12528
+ 12533 5
= 230 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
imp 8059 8071
imp 12542 89
* 463 117
+ 478 12544
+ 12545 3264
= 12546 8077
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
+ 132 818
+ 12554 3264
= 12555 8105
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 12553 12563
imp 12564 89
imp 12565 89
imp 12543 12566
imp 12567 89
imp 12541 12568
imp 12526 12569
imp 12511 12570
imp 11809 12571
imp 12496 12572
= 8183 6712
imp 12574 89
all 12575
imp 12576 89
* 6712 230
s 12578
= 401 12579
imp 12580 89
all 12581
imp 12582 89
* 1 12579
+ 12584 117
= 402 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12583 12590
imp 12591 89
* 7036 409
s 12593
= 174 12594
imp 12595 89
all 12596
imp 12597 89
* 1 12594
+ 12599 17
= 384 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12598 12605
imp 12606 89
* 7036 230
s 12608
= 7 12609
imp 12610 89
all 12611
imp 12612 89
* 1 12609
+ 12614 5
= 402 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12613 12620
imp 12621 89
imp 12622 494
imp 12607 12623
imp 12592 12624
imp 11687 12625
imp 12577 12626
all 12627
+ 590 1
= 12629 590
imp 12630 89
all 12631
imp 12632 89
* 590 384
s 12634
= 379 12635
imp 12636 89
all 12637
imp 12638 89
* 1 12635
+ 12640 230
= 391 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12639 12646
imp 12647 89
* 590 402
s 12649
= 401 12650
imp 12651 89
all 12652
imp 12653 89
* 1 12650
+ 12655 117
= 409 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12654 12661
imp 12662 89
* 7495 384
s 12664
= 174 12665
imp 12666 89
all 12667
imp 12668 89
* 1 12665
+ 12670 17
= 391 12671
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 12669 12676
imp 12677 89
* 7495 402
s 12679
= 7 12680
imp 12681 89
all 12682
imp 12683 89
* 1 12680
+ 12685 5
= 409 12686
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
imp 12684 12691
imp 12692 89
+ 1091 464
+ 12694 607
= 12695 610
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
+ 402 478
+ 12703 607
= 12704 619
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 12702 12712
imp 12713 89
imp 12714 89
imp 605 12715
imp 12716 89
imp 12693 12717
imp 12678 12718
imp 12663 12719
imp 12648 12720
imp 12633 12721
all 12722
all 12723
+ 7143 1
= 12725 7143
imp 12726 89
all 12727
imp 12728 89
* 7143 391
s 12730
= 229 12731
imp 12732 89
all 12733
imp 12734 89
* 1 12731
+ 12736 132
= 1453 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12735 12742
imp 12743 89
* 7143 409
s 12745
= 401 12746
imp 12747 89
all 12748
imp 12749 89
* 1 12746
+ 12751 117
= 384 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12750 12757
imp 12758 89
* 7654 391
s 12760
= 174 12761
imp 12762 89
all 12763
imp 12764 89
* 1 12761
+ 12766 17
= 1453 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 12765 12772
imp 12773 89
* 7654 409
s 12775
= 7 12776
imp 12777 89
all 12778
imp 12779 89
* 1 12776
+ 12781 5
= 384 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12780 12787
imp 12788 89
imp 12789 6381
imp 12774 12790
imp 12759 12791
imp 12744 12792
imp 12729 12793
all 12794
all 12795
all 12796
imp 6235 11922
all 12798
all 12799
all 12800
all 12801
spec 12802 384 1707
spec 12797 5 12803
spec 12724 1 12804
spec 12628 409 12805
spec 12573 402 12806
spec 97 1140 1707
mp 12492 12807 12808
mp 11943 12809 1707
mp 11451 12810 1707
mp 12488 12811 1707
mp 12473 12812 1707
mp 11352 12461 12813
intro 12814
mp 11355 11542 12815
intro 12816
mp 11540 11541 12817
intro 12818
mp 11514 1707 12819
intro 12820
gen 12821
mp 11453 11485 12822
intro 12823
dne 12824
mp 11439 1707 12825
intro 12826
gen 12827
mp 11378 11410 12828
intro 12829
dne 12830
intro 12831
mp 674 1707 1707
intro 12833
intro 12834
mp 676 1707 12835
intro 12836
dne 12837
mp 674 12832 12838
intro 12839
mp 659 1707 1707
intro 12841
intro 12842
mp 676 1707 12843
intro 12844
dne 12845
mp 659 12840 12846
intro 12847
mp 677 1707 1707
intro 12849
intro 12850
mp 679 1707 12851
intro 12852
dne 12853
mp 677 12848 12854
intro 12855
mp 642 1707 1707
intro 12857
intro 12858
mp 679 1707 12859
intro 12860
dne 12861
mp 642 12856 12862
intro 12863
mp 680 1707 1707
intro 12865
intro 12866
mp 682 1707 12867
intro 12868
dne 12869
mp 680 12864 12870
intro 12871
mp 378 1707 1707
intro 12873
intro 12874
mp 682 1707 12875
intro 12876
dne 12877
mp 378 12872 12878
intro 12879
mp 683 1707 1707
intro 12881
intro 12882
mp 685 1707 12883
intro 12884
dne 12885
mp 683 12880 12886
intro 12887
mp 362 1707 1707
intro 12889
intro 12890
mp 685 1707 12891
intro 12892
dne 12893
mp 362 12888 12894
intro 12895
mp 686 12896 1707
mp 11361 1707 12897
intro 12898
gen 12899
mp 688 1707 12900
intro 12901
dne 12902
mp 11332 1707 12903
intro 12904
gen 12905
mp 691 1707 12906
intro 12907
dne 12908
mp 11302 1707 12909
intro 12910
gen 12911
mp 694 1707 12912
intro 12913
dne 12914
mp 11301 1707 12915
intro 12916
gen 12917
mp 697 1707 12918
intro 12919
dne 12920
intro 12921
gen 12922
gen 12923
gen 12924
gen 12925
mp 862 11198 12926
intro 12927
imp 306 89
all 12929
* 313 1
+ 12931 5
= 12932 17
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 330 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
* 198 5
spec 577 12943 1707
spec 12942 17 12944
imp 338 89
all 12946
imp 12947 89
spec 12946 1 1707
= 12932 230
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 330 12954
imp 12955 89
imp 12956 338
* 11380 1
+ 12958 5
= 12959 402
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 11384 12964
imp 12965 89
imp 12966 11393
all 12967
= 299 409
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 288 12973
imp 12974 89
imp 12975 11403
all 12976
all 12977
spec 582 117 1707
spec 12978 17 12979
spec 12968 5 12980
spec 12957 1 12981
mp 306 12982 1707
mp 297 12949 12983
intro 12984
mp 12948 1707 12985
intro 12986
gen 12987
mp 12930 12945 12988
intro 12989
dne 12990
gen 12991
gen 12992
gen 12993
mp 589 12928 12994
intro 12995
mp 288 1707 1707
intro 12997
intro 12998
mp 305 1707 12999
intro 13000
dne 13001
mp 288 1707 13002
mp 303 1707 1707
intro 13004
intro 13005
mp 305 1707 13006
intro 13007
dne 13008
spec 321 1 1707
* 313 5
+ 13011 17
= 13012 42
= 12931 318
spec 66 284 1707
spec 13014 1 13015
refl 299
law 13017
subst 13013 298 289 13016 13018
= 1 13012
subst 13020 299 132 1707 13018
subst 5760 299 290 13019 13021
mp 291 13010 13022
intro 13023
mp 323 1707 13024
intro 13025
gen 13026
mp 302 13009 13027
intro 13028
dne 13029
mp 294 13003 13030
intro 13031
intro 13032
gen 13033
gen 13034
gen 13035
gen 13036
mp 583 12996 13037
intro 13038
= 269 173
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 268 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 576 13049
all 13050
= 6130 0
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 6129 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
ind 576
+ 58 0
= 13063 0
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 565 13068
imp 13069 89
spec 13059 0 1707
spec 565 1 1707
mp 565 1707 13072
* 198 0
+ 13074 0
= 13075 0
spec 13065 0 1707
* 6 0
+ 13078 0
= 13079 1
mul0 198
law 13081
add0 13074
law 13083
subst 13080 13074 0 13082 13084
mp 13076 13077 13085
intro 13086
mp 13067 13073 13087
intro 13088
mp 13070 13071 13089
intro 13090
mp 13061 13062 13091
+ 239 5
= 13093 251
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
imp 6145 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
mp 570 1707 1707
intro 13104
intro 13105
mp 572 1707 13106
intro 13107
dne 13108
* 231 1
+ 13110 5
= 13111 228
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 6160 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
= 6 251
imp 13122 89
s 173
+ 13124 1
= 13125 228
imp 13126 89
all 13127
imp 13128 89
+ 239 173
= 13130 251
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
imp 13129 13135
imp 13136 89
spec 13119 6 1707
= 174 228
imp 13139 89
all 13140
imp 13141 89
= 173 1
imp 13143 89
s 251
+ 13145 1
= 13146 5
imp 13147 89
all 13148
imp 13149 89
imp 13144 13150
imp 5924 13151
spec 215 6 1707
spec 13152 251 13153
mp 13142 13154 1707
mp 13123 13155 1707
mp 13129 1707 13156
+ 256 6
= 13158 173
spec 13132 1 1707
+ 236 173
= 13161 1
s 269
+ 236 17
s 13164
= 13165 198
refl 13163
law 13167
subst 13166 269 17 1707 13168
addS 256 5
law 13170
subst 13162 13163 173 13169 13171
mp 13159 13160 13172
intro 13173
mp 13134 13157 13174
intro 13175
mp 13137 13138 13176
intro 13177
mp 13121 1707 13178
intro 13179
+ 239 0
= 13181 251
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 5698 13186
imp 13187 89
spec 13119 0 1707
spec 565 117 1707
mp 5698 1707 13190
* 251 198
+ 13192 0
= 13193 173
spec 13183 198 1707
* 228 6
+ 13196 0
= 13197 1
+ 256 251
+ 236 228
= 13200 1
+ 64 1
+ 64 173
= 13202 13203
= 1 228
= 1 173
refl 6
law 13207
subst 13206 6 251 1707 13208
refl 251
law 13210
subst 13205 251 6 13209 13211
+ 58 6
refl 13213
law 13214
subst 13204 6 251 13212 13215
subst 13201 13158 173 13172 13216
mulS 251 1
law 13218
add0 13192
law 13220
subst 13198 13192 13199 13219 13221
subst 13198 13199 173 13217 13222
mp 13194 13195 13223
intro 13224
mp 13185 13191 13225
intro 13226
mp 13188 13189 13227
intro 13228
mp 13121 1707 13229
intro 13230
mp 13123 13180 13231
intro 13232
dne 13233
mp 13121 1707 13234
intro 13235
gen 13236
mp 569 13109 13237
intro 13238
dne 13239
intro 13240
mp 268 1707 1707
intro 13242
intro 13243
mp 572 1707 13244
intro 13245
dne 13246
mp 268 13241 13247
mp 13103 1707 13248
intro 13249
gen 13250
mp 575 1707 13251
intro 13252
dne 13253
intro 13254
gen 13255
mp 13051 13092 13256
gen 13257
mp 578 13039 13258
intro 13259
gen 6086
mp 566 13260 13261
intro 13262
imp 1216 89
imp 6509 13264
imp 13265 89
imp 6590 89
imp 5221 89
imp 6626 13268
imp 13269 89
= 230 51
imp 5254 89
imp 13271 13272
imp 13273 89
* 51 132
s 13275
= 1154 13276
imp 13277 89
all 13278
imp 13279 89
* 1 13276
+ 13281 409
= 230 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 13280 13287
imp 13288 89
= 7 13276
imp 13290 89
all 13291
imp 13292 89
+ 13281 5
= 230 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13293 13299
imp 13300 89
= 402 1
imp 13301 13302
imp 13289 13303
= 174 11839
imp 13305 89
all 13306
imp 13307 89
+ 11844 17
= 402 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 13308 13314
imp 13315 89
= 7 11839
imp 13317 89
all 13318
imp 13319 89
+ 11844 5
= 402 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13320 13326
imp 13327 89
imp 13328 109
imp 13316 13329
all 13330
* 251 402
s 13332
= 174 13333
imp 13334 89
all 13335
imp 13336 89
* 1 13333
+ 13338 17
= 409 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13337 13344
imp 13345 89
= 7 13333
imp 13347 89
all 13348
imp 13349 89
+ 13338 5
= 409 13351
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
imp 13350 13356
imp 13357 89
imp 13358 109
imp 13346 13359
all 13360
all 13361
= 384 319
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 317 13367
imp 13368 89
= 384 331
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
imp 330 13374
imp 13375 89
imp 13376 109
imp 13369 13377
all 13378
all 13379
all 13380
spec 344 117 1707
spec 13381 17 13382
spec 13362 0 13383
spec 13331 230 13384
spec 13304 51 13385
mp 518 13386 1707
mp 362 13387 1707
mp 13271 1707 13388
* 51 17
s 13390
= 506 13391
imp 13392 89
all 13393
imp 13394 89
* 1 13391
+ 13396 402
= 117 13397
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 13395 13402
imp 13403 89
= 7 13391
imp 13405 89
all 13406
imp 13407 89
+ 13396 5
= 117 13409
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 13408 13414
imp 13415 89
imp 13416 5760
imp 13404 13417
= 174 349
imp 13419 89
all 13420
imp 13421 89
+ 354 17
= 132 13423
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 13422 13428
imp 13429 89
= 7 349
imp 13431 89
all 13432
imp 13433 89
+ 354 5
= 132 13435
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13434 13440
imp 13441 89
imp 13442 109
imp 13430 13443
all 13444
= 402 319
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 317 13450
imp 13451 89
= 402 331
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 330 13457
imp 13458 89
imp 13459 109
imp 13452 13460
all 13461
all 13462
all 13463
spec 344 5 1707
spec 13464 1 13465
spec 342 0 13466
spec 13445 132 13467
spec 13418 0 13468
mp 530 13469 1707
mp 378 13470 1707
mp 5254 13389 13471
intro 13472
intro 13473
mp 530 1707 1707
intro 13475
intro 13476
mp 532 1707 13477
intro 13478
dne 13479
mp 530 13474 13480
intro 13481
mp 518 1707 1707
intro 13483
intro 13484
mp 532 1707 13485
intro 13486
dne 13487
mp 518 13482 13488
intro 13489
mp 533 1707 1707
intro 13491
intro 13492
mp 535 1707 13493
intro 13494
dne 13495
mp 533 13490 13496
intro 13497
mp 504 1707 1707
intro 13499
intro 13500
mp 535 1707 13501
intro 13502
dne 13503
mp 504 13498 13504
intro 13505
mp 536 1707 1707
intro 13507
intro 13508
mp 538 1707 13509
intro 13510
dne 13511
mp 536 13506 13512
intro 13513
mp 538 1707 12875
intro 13515
dne 13516
mp 378 13514 13517
intro 13518
mp 539 1707 1707
intro 13520
intro 13521
mp 541 1707 13522
intro 13523
dne 13524
mp 539 13519 13525
intro 13526
mp 541 1707 12891
intro 13528
dne 13529
mp 362 13527 13530
intro 13531
mp 542 13532 1707
mp 13274 1707 13533
intro 13534
gen 13535
mp 544 1707 13536
intro 13537
dne 13538
mp 13270 1707 13539
intro 13540
gen 13541
mp 547 1707 13542
intro 13543
dne 13544
mp 13267 1707 13545
intro 13546
gen 13547
mp 550 1707 13548
intro 13549
dne 13550
mp 13266 1707 13551
intro 13552
gen 13553
mp 553 1707 13554
intro 13555
dne 13556
intro 13557
gen 13558
gen 13559
gen 13560
mp 561 13263 13561
intro 13562
+ 12931 17
= 13564 230
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 317 13569
imp 13570 89
* 228 230
s 13572
= 401 13573
imp 13574 89
all 13575
imp 13576 89
* 13573 1
+ 13578 117
= 13579 402
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 13577 13584
imp 13585 89
= 7 13573
imp 13587 89
all 13588
imp 13589 89
+ 13578 5
= 13591 402
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13590 13596
imp 13597 89
imp 13598 1125
imp 13586 13599
= 174 404
imp 13601 89
all 13602
imp 13603 89
* 404 1
+ 13605 17
= 13606 409
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 13604 13611
imp 13612 89
= 7 404
imp 13614 89
all 13615
imp 13616 89
+ 13605 5
= 13618 409
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13617 13623
imp 13624 89
imp 13625 109
imp 13613 13626
all 13627
= 257 384
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 255 13633
imp 13634 89
= 269 384
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
imp 268 13640
imp 13641 89
imp 13642 109
imp 13635 13643
all 13644
all 13645
spec 281 132 1707
spec 13646 283 13647
spec 13628 5 13648
spec 13600 1 13649
* 1 13573
+ 13651 5
= 402 13652
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 13590 13657
imp 13658 89
imp 13659 13598
* 173 402
s 13661
= 7 13662
imp 13663 89
all 13664
imp 13665 89
* 1 13662
+ 13667 5
= 409 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13666 13673
imp 13674 89
* 13662 1
+ 13676 5
= 13677 409
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13666 13682
imp 13683 89
imp 13675 13684
all 13685
= 384 290
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 288 13691
imp 13692 89
= 299 384
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 288 13698
imp 13699 89
imp 13693 13700
all 13701
all 13702
spec 310 132 1707
spec 13703 117 13704
spec 13686 17 13705
spec 13660 5 13706
mp 326 13707 1707
mp 13571 13650 13708
spec 13660 1 13706
mp 338 13710 1707
mp 12956 13709 13711
intro 13712
intro 13713
gen 13714
gen 13715
gen 13716
gen 13717
gen 13718
mp 345 13563 13719
intro 13720
mp 296 1707 12999
intro 13722
dne 13723
mp 288 1707 13724
mp 294 1707 1707
intro 13726
intro 13727
mp 296 1707 13728
intro 13729
dne 13730
spec 13566 1 1707
= 13012 1
subst 5276 132 290 1707 5892
subst 13733 290 132 13734 13019
mp 300 13732 13735
intro 13736
mp 13568 1707 13737
intro 13738
gen 13739
mp 293 13731 13740
intro 13741
dne 13742
mp 303 13725 13743
intro 13744
intro 13745
gen 13746
gen 13747
gen 13748
gen 13749
mp 311 13721 13750
intro 13751
imp 241 89
all 13753
= 117 17
= 237 13164
= 4492 5047
= 132 117
imp 13757 13758
spec 5884 17 5885
spec 13759 236 13760
* 231 17
+ 13762 132
= 13763 1
+ 13110 117
+ 13762 117
= 13765 13766
= 401 231
imp 13768 89
all 13769
imp 13770 89
= 229 505
imp 13772 89
all 13773
imp 13774 89
* 231 5
+ 13776 117
= 13777 402
+ 13110 132
= 13779 402
imp 13780 209
imp 13778 13781
imp 13775 13782
= 379 643
imp 13784 89
all 13785
imp 13786 89
* 505 5
+ 13788 132
= 13789 409
* 505 1
+ 13791 230
= 13792 409
imp 13793 209
imp 13790 13794
imp 13787 13795
all 13796
= 506 1140
imp 13798 89
all 13799
imp 13800 89
* 643 5
+ 13802 230
= 13803 384
* 643 1
+ 13805 17
= 13806 384
imp 13807 209
imp 13804 13808
imp 13801 13809
all 13810
all 13811
= 229 752
imp 13813 89
all 13814
imp 13815 89
* 1140 5
+ 13817 117
= 13818 391
* 1140 1
+ 13820 17
= 13821 391
imp 13822 209
imp 13819 13823
imp 13816 13824
all 13825
all 13826
all 13827
all 5815
spec 249 230 1707
spec 13829 132 13830
spec 13828 17 13831
spec 13812 117 13832
spec 13797 1 13833
spec 13783 5 13834
mp 13771 13835 1707
mp 241 13836 1707
mp 238 13837 1707
mp 113 9835 13838
= 379 505
imp 13840 89
all 13841
imp 13842 89
= 13763 402
= 13765 402
imp 13845 9831
imp 13844 13846
imp 13843 13847
= 506 643
imp 13849 89
all 13850
imp 13851 89
+ 13788 230
= 13853 409
+ 13791 132
= 13855 409
imp 13856 209
imp 13854 13857
imp 13852 13858
all 13859
= 1154 1140
imp 13861 89
all 13862
imp 13863 89
+ 13802 402
= 13865 384
imp 13866 13808
imp 13864 13867
all 13868
all 13869
spec 13828 117 13831
spec 13870 17 13871
spec 13860 5 13872
spec 13848 1 13873
mp 235 13874 1707
mp 238 13875 1707
mp 241 13876 1707
mp 209 13839 13877
subst 1312 5 1 13878 1842
subst 1687 1 5 13879 3516
refl 13164
law 13881
subst 13767 5 1 13880 13882
= 1 13777
refl 240
law 13885
subst 13884 240 230 1707 13886
subst 13302 240 13164 13883 13887
subst 13764 230 13164 13888 1707
mp 13756 13761 13889
mp 13755 1707 13890
intro 13891
gen 13892
mp 13754 1707 13893
intro 13894
dne 13895
mp 37 1707 13896
intro 13897
gen 13898
mp 260 1707 13899
intro 13900
dne 13901
intro 13902
mp 273 1707 1707
intro 13904
intro 13905
mp 275 1707 13906
intro 13907
dne 13908
mp 273 13903 13909
intro 13910
mp 275 1707 13244
intro 13912
dne 13913
mp 268 13911 13914
intro 13915
mp 276 13916 1707
intro 13917
mp 261 1707 1707
intro 13919
intro 13920
mp 263 1707 13921
intro 13922
dne 13923
mp 261 13918 13924
intro 13925
intro 6176
intro 13927
mp 263 1707 13928
intro 13929
dne 13930
mp 255 13926 13931
intro 13932
mp 264 13933 1707
intro 13934
intro 13935
gen 13936
gen 13937
gen 13938
gen 13939
mp 282 13752 13940
intro 13941
s 13763
+ 13943 1
= 13944 13763
imp 13945 89
all 13946
imp 13947 89
spec 186 237 1707
+ 13777 1
= 13950 13763
imp 13951 89
all 13952
imp 13953 89
= 13944 13777
imp 13955 89
all 13956
imp 13957 89
* 505 117
+ 13959 230
s 13960
+ 13961 1
* 505 17
+ 13963 132
= 13962 13964
imp 13965 89
all 13966
imp 13967 89
+ 13964 1
= 13969 5
imp 13970 89
all 13971
imp 13972 89
= 13962 5
imp 13974 89
all 13975
imp 13976 89
imp 13973 13977
imp 13968 13978
* 643 132
+ 13980 402
s 13981
+ 13982 1
= 13983 17
imp 13984 89
all 13985
imp 13986 89
= 13983 5
imp 13988 89
all 13989
imp 13990 89
imp 113 13991
imp 13987 13992
all 13993
s 237
spec 130 13995 1707
spec 13994 240 13996
spec 13979 237 13997
+ 13762 231
+ 13999 1
= 14000 13777
imp 14001 89
all 14002
imp 14003 89
= 13944 13999
imp 14005 89
all 14006
imp 14007 89
+ 13959 505
= 13962 14009
imp 14010 89
all 14011
imp 14012 89
+ 14009 1
= 14014 5
imp 14015 89
all 14016
imp 14017 89
imp 14018 13977
imp 14013 14019
spec 13994 13200 13996
spec 14020 240 14021
+ 13762 228
+ 14023 1
= 14024 13999
imp 14025 89
all 14026
imp 14027 89
= 13944 14023
imp 14029 89
all 14030
imp 14031 89
+ 13959 231
= 13962 14033
imp 14034 89
all 14035
imp 14036 89
+ 14033 1
= 14038 5
imp 14039 89
all 14040
imp 14041 89
imp 14042 13977
imp 14037 14043
+ 236 251
spec 13994 14045 13996
spec 14044 13200 14046
= 13995 14045
= 13943 1
imp 14049 13977
spec 115 13995 1707
spec 14050 14045 14051
= 1 14023
addS 236 117
law 14054
refl 14045
law 14056
subst 14053 14045 13995 14055 14057
mp 14048 14052 14058
mp 14032 14047 14059
+ 13762 1
= 14061 13762
imp 14062 89
all 14063
imp 14064 89
+ 13959 1
= 14066 13959
imp 14067 89
all 14068
imp 14069 89
+ 13959 5
= 14038 14071
imp 14072 89
all 14073
imp 14074 89
imp 5952 14075
imp 14070 14076
+ 13980 1
= 14078 13980
imp 14079 89
all 14080
imp 14081 89
+ 13980 17
+ 14083 1
+ 13980 5
= 14084 14085
imp 14086 89
all 14087
imp 14088 89
imp 113 14089
imp 14082 14090
all 14091
* 1140 230
+ 14093 1
= 14094 117
imp 14095 89
all 14096
imp 14097 89
+ 14093 17
+ 14099 1
= 14100 140
imp 14101 89
all 14102
imp 14103 89
imp 113 14104
imp 14098 14105
all 14106
all 14107
spec 149 236 1707
spec 14108 236 14109
spec 14092 251 14110
spec 14077 228 14111
spec 97 236 1707
mp 14065 14112 14113
mp 235 14114 1707
mp 14028 14060 14115
mp 14008 14022 14116
+ 13776 1
= 14118 13777
imp 14119 89
all 14120
imp 14121 89
= 14000 13776
imp 14123 89
all 14124
imp 14125 89
= 14014 13963
imp 14127 89
all 14128
imp 14129 89
+ 13963 1
= 14131 5
imp 14132 89
all 14133
imp 14134 89
imp 14135 14018
imp 14130 14136
+ 13980 643
+ 14138 1
= 14139 17
imp 14140 89
all 14141
imp 14142 89
= 14139 5
imp 14144 89
all 14145
imp 14146 89
imp 113 14147
imp 14143 14148
all 14149
spec 130 13200 1707
spec 14150 239 14151
spec 14137 240 14152
* 231 173
+ 14154 1
= 14155 13776
imp 14156 89
all 14157
imp 14158 89
= 14000 14154
imp 14160 89
all 14161
imp 14162 89
* 505 251
= 14014 14164
imp 14165 89
all 14166
imp 14167 89
+ 14164 1
= 14169 5
imp 14170 89
all 14171
imp 14172 89
imp 14173 14018
imp 14168 14174
spec 14150 13196 14151
spec 14175 239 14176
= 13200 13196
= 13999 1
imp 14179 14018
spec 115 13200 1707
spec 14180 13196 14181
= 1 14154
mulS 228 5
law 14184
refl 13196
law 14186
subst 14183 13196 13200 14185 14187
mp 14178 14182 14188
mp 14163 14177 14189
= 379 231
imp 14191 89
all 14192
imp 14193 89
= 506 505
imp 14195 89
all 14196
imp 14197 89
= 14169 13788
imp 14199 89
all 14200
imp 14201 89
imp 5924 14202
imp 14198 14203
= 1154 643
imp 14205 89
all 14206
imp 14207 89
* 643 17
+ 14209 1
= 14210 13802
imp 14211 89
all 14212
imp 14213 89
imp 113 14214
imp 14208 14215
all 14216
= 1141 117
imp 14218 89
all 14219
imp 14220 89
* 1140 17
+ 14222 1
= 14223 153
imp 14224 89
all 14225
imp 14226 89
imp 113 14227
imp 14221 14228
all 14229
all 14230
spec 162 228 1707
spec 14231 228 14232
spec 14217 6 14233
spec 14204 1 14234
spec 97 228 1707
mp 14194 14235 14236
mp 191 14237 1707
mp 14159 14190 14238
mp 14126 14153 14239
= 240 240
spec 14120 17 1707
mp 14241 14242 13886
intro 14243
mp 14122 14240 14244
mp 14004 14117 14245
mp 13958 13998 14246
= 240 237
= 13777 1
imp 14249 13973
spec 115 240 1707
spec 14250 237 14251
= 1 13763
refl 237
law 14254
subst 14253 237 230 1707 14255
subst 14249 230 237 14256 1707
mp 14248 14252 14257
mp 13954 14247 14258
mp 13948 13949 14259
intro 14260
imp 209 89
spec 226 1 1707
spec 225 5 14263
mp 14262 14264 1707
mp 191 14261 14265
intro 14266
dne 14267
intro 14268
intro 14269
intro 14270
gen 14271
gen 14272
gen 14273
gen 14274
gen 14275
gen 14276
mp 250 13942 14277
intro 14278
imp 1687 89
spec 215 1 1707
spec 214 5 14281
mp 209 14282 10964
spec 11152 1 11153
subst 1687 1 5 1707 3516
mp 109 14284 14285
mp 113 1707 14286
intro 14287
mp 14280 14283 14288
intro 14289
gen 14290
gen 14291
mp 227 14279 14292
intro 14293
spec 9875 1 9876
spec 9935 5 14295
imp 1126 5924
imp 126 14297
spec 215 5 1707
spec 14298 1 14299
mp 113 14300 1707
mp 192 14301 1707
mp 191 14296 14302
mp 209 14303 1707
mp 9960 9961 14304
intro 14305
dne 14306
intro 14307
intro 14308
gen 14309
gen 14310
mp 220 14294 14311
intro 14312
mp 197 6225 1707
= 229 117
imp 14315 89
all 14316
imp 14317 89
spec 14316 1 1707
+ 228 5
= 14320 1
= 1 138
refl 140
law 14323
subst 14322 140 17 1707 14324
subst 1285 17 140 14325 6097
= 14320 133
+ 51 5047
+ 117 198
+ 132 6
= 1 14330
= 14330 1
+ 117 363
+ 132 2087
= 14334 1
+ 51 118
+ 51 5004
= 14337 363
spec 4493 1 4494
refl 14336
law 14340
subst 14338 118 5047 14339 14341
+ 132 363
+ 51 133
= 14343 14344
+ 230 8
+ 5 4565
= 14346 14347
all 14348
spec 34 117 1707
spec 14349 51 14350
spec 14345 1 14351
subst 14335 14336 14328 14342 14352
= 14330 133
= 6 1
+ 1 51
spec 15 1 1707
spec 14 51 14357
+ 5 51
= 1 14359
= 14359 1
+ 1 0
s 14362
s 1871
= 14364 198
add0 1
law 14366
refl 14363
law 14368
subst 14365 14362 1 14367 14369
addS 1 0
law 14371
subst 14361 14363 198 14370 14372
refl 14356
law 14374
subst 14360 14356 198 14373 14375
subst 14355 14356 363 14358 14376
refl 14329
law 14378
subst 14354 198 363 14377 14379
subst 14332 14333 14328 14353 14380
subst 14331 14329 14328 14381 14379
+ 51 117
+ 14383 1
+ 51 132
+ 14385 5
= 14386 1
+ 14385 1
= 14388 14344
spec 2121 117 2122
spec 14389 1 14390
subst 14387 14336 14328 14342 14391
= 14320 13
= 228 1
+ 117 51
spec 4493 51 4494
+ 132 51
= 1 14397
= 14397 1
s 5196
s 10345
= 14401 198
refl 14400
law 14403
subst 14402 5196 117 5198 14404
addS 117 0
law 14406
subst 14399 14400 251 14405 14407
refl 14395
law 14409
subst 14398 14395 251 14408 14410
subst 14394 14395 14383 14396 14411
refl 401
law 14413
subst 14393 251 14383 14412 14414
subst 14321 14384 14328 14392 14415
subst 14321 14328 14329 14382 14416
subst 14327 198 5 6125 14417
subst 14321 140 17 14326 14418
mp 9930 14319 14419
intro 14420
mp 14318 1707 14421
intro 14422
gen 14423
mp 201 14314 14424
intro 14425
dne 14426
mp 9933 1707 14427
intro 14428
= 117 118
subst 14430 0 1 6058 10232
subst 5488 25 5 1707 14431
mp 37 1707 14432
intro 14433
dne 14434
mp 9933 1707 14435
intro 14436
mp 197 14429 14437
intro 14438
dne 14439
mp 9933 1707 14440
intro 14441
gen 14442
mp 112 1707 14443
intro 14444
dne 14445
intro 14446
intro 14447
gen 14448
gen 14449
mp 216 14313 14450
intro 14451
imp 191 89
= 8 173
imp 14454 89
all 14455
imp 14456 89
imp 14453 14457
all 14458
imp 211 14459
all 14460
imp 102 89
imp 14462 885
all 14463
ind 211
mp 102 1707 5990
intro 14466
dne 14467
intro 14468
gen 14469
mp 14464 14465 14470
= 25 251
imp 14472 89
all 14473
imp 14474 89
= 8 228
imp 14476 89
all 14477
imp 14478 89
spec 180 1 1707
spec 179 17 14480
imp 9866 89
imp 14482 5777
spec 14483 1 1707
imp 9866 5730
spec 180 17 1707
spec 14485 1 14486
mp 126 14487 1707
subst 5702 198 5 6125 14488
mp 9933 1707 14489
intro 14490
mp 9995 14484 14491
mp 9831 14481 14492
subst 14479 198 5 6125 14493
mp 14475 1707 14494
intro 14495
gen 14496
mp 201 14314 14497
intro 14498
dne 14499
mp 14457 1707 14500
intro 14501
= 8 251
imp 14503 89
all 14504
imp 14505 89
spec 102 6 1707
subst 14506 0 1 6058 14507
mp 14457 1707 14508
intro 14509
mp 197 14502 14510
intro 14511
dne 14512
intro 14513
gen 14514
intro 14515
gen 14516
mp 14461 14471 14517
mp 212 14452 14518
intro 14519
= 198 0
imp 14521 89
= 6 198
imp 14523 89
all 14524
imp 14525 89
imp 14522 14526
imp 203 14527
all 14528
imp 6037 89
= 0 198
imp 14531 89
all 14532
imp 14533 89
imp 14530 14534
ind 203
mp 6037 1707 1832
intro 14537
dne 14538
intro 14539
mp 14535 14536 14540
= 198 198
spec 14524 1 1707
refl 198
law 14544
mp 14542 14543 14545
intro 14546
intro 14547
intro 14548
gen 14549
mp 14529 14541 14550
mp 204 14520 14551
intro 14552
mp 191 14296 1707
spec 115 1 1707
spec 114 5 14555
subst 1312 5 1 1707 1842
mp 1687 14556 14557
mp 209 14554 14558
mp 9960 9961 14559
intro 14560
intro 14561
gen 14562
gen 14563
mp 195 14553 14564
intro 14565
nz 1
law 14567
+ 5 198
= 14569 1871
+ 1 6
= 14571 14362
= 6 0
imp 14572 14573
+ 1 173
= 14575 13
= 173 5
imp 14576 14577
all 14578
spec 46 198 1707
spec 14579 0 14580
spec 14574 5 14581
+ 17 6
= 14583 1
+ 173 5
= 14585 1
subst 14586 5 1871 10316 1707
+ 51 13
= 1 14585
+ 51 17
+ 14590 5
= 14591 1
+ 51 18
= 14593 363
refl 2119
law 14595
subst 14594 8 13 10722 14596
+ 14590 1
+ 51 25
= 14598 14599
spec 2121 5 2122
spec 14600 1 14601
subst 14592 2119 14588 14597 14602
= 14585 13
spec 5337 51 5338
+ 17 51
= 1 14606
= 14606 1
s 10222
= 14609 198
refl 14364
law 14611
subst 14610 1871 5 1873 14612
addS 5 0
law 14614
subst 14608 14364 6 14613 14615
refl 14359
law 14617
subst 14607 14359 6 14616 14618
subst 13143 14359 2087 14605 14619
refl 7
law 14621
subst 14604 6 2087 14620 14622
subst 14586 2118 14588 14603 14623
subst 14589 7 14588 14624 14622
+ 5 363
+ 17 2087
= 14627 1
+ 17 363
= 14629 14599
+ 117 8
+ 5 118
= 14631 14632
all 14633
spec 34 5 1707
spec 14634 51 14635
spec 14630 1 14636
subst 14628 2119 14588 14597 14637
= 14583 25
refl 14569
law 14640
subst 14639 198 363 14377 14641
subst 14584 14626 14588 14638 14642
subst 14584 14588 7 14625 14643
subst 14584 7 1871 14587 14644
mp 14570 14582 14645
mp 14521 14568 14646
mp 89 1707 14647
intro 14648
gen 14649
mp 184 1707 14650
intro 14651
dne 14652
intro 14653
gen 14654
mp 187 14566 14655
intro 14656
spec 5766 1 1707
+ 251 5
= 14659 198
subst 1312 5 25 10204 1842
= 14659 1
+ 51 42
s 25
s 140
= 1 14665
= 14665 1
+ 42 51
+ 1009 51
= 14669 1
+ 1 14590
= 14626 2119
spec 34 1 1707
spec 33 51 14673
spec 14672 17 14674
+ 1 14606
+ 5 14395
= 14677 8
spec 9491 51 9492
refl 14676
law 14680
subst 14678 14606 14590 14679 14681
= 9962 14632
spec 23 1 1707
spec 22 17 14684
spec 14683 51 14685
subst 14670 14676 14671 14682 14686
subst 14670 14671 14663 14675 14687
s 42
= 1 14669
+ 42 0
s 14691
+ 1009 0
s 14693
= 14694 198
add0 42
law 14696
refl 14692
law 14698
subst 14695 14691 42 14697 14699
addS 42 0
law 14701
subst 14670 14692 14689 14700 14702
refl 14668
law 14704
subst 14690 14668 14689 14703 14705
= 14665 198
refl 14664
law 14708
subst 14707 25 42 9493 14709
subst 14667 14689 14668 14706 14710
subst 14667 14668 14663 14688 14711
subst 14666 14664 14663 14712 14709
+ 14383 5
= 14714 1
+ 51 140
= 14716 363
refl 14599
law 14718
subst 14717 25 42 9493 14719
= 14384 14336
spec 2121 17 2122
spec 14721 1 14722
subst 14715 14599 14663 14720 14723
= 14659 13
= 251 1
= 1 14395
= 14395 1
= 14400 198
refl 14609
law 14730
subst 14729 10222 17 10231 14731
addS 17 0
law 14733
subst 14728 14609 173 14732 14734
refl 14606
law 14736
subst 14727 14606 173 14735 14737
subst 14726 14606 14590 14679 14738
refl 174
law 14740
subst 14725 173 14590 14739 14741
subst 14662 14598 14663 14724 14742
subst 14662 14663 14664 14713 14743
subst 14660 25 5 14661 14744
mp 175 14658 14745
intro 14746
mp 5768 1707 14747
intro 14748
gen 14749
mp 112 1707 14750
intro 14751
dne 14752
intro 14753
gen 14754
gen 14755
mp 181 14657 14756
intro 14757
spec 135 1 1707
+ 118 5
= 14760 18
= 5005 118
= 5004 117
imp 14762 14763
= 10101 8
= 4873 5
imp 14765 14766
all 14767
spec 40 118 1707
spec 14768 17 14769
spec 14764 5 14770
+ 5004 17
= 14772 1
+ 1 1009
+ 138 5
= 1 14775
= 14775 1
+ 923 5
= 14778 1
+ 5 5047
spec 14634 1 14635
spec 32 117 14781
+ 17 5004
= 14783 25
refl 14632
law 14785
subst 14784 118 5047 14339 14786
+ 17 133
= 9971 14788
= 164 14631
all 14790
spec 23 5 1707
spec 14791 117 14792
spec 14789 1 14793
subst 14779 14632 14780 14787 14794
subst 14779 14780 14774 14782 14795
= 14775 13
refl 164
law 14798
subst 14797 140 1009 9781 14799
subst 14777 9962 14774 14796 14800
subst 14776 164 14774 14801 14799
+ 5047 5
+ 9836 17
= 14804 1
+ 1 140
+ 5 138
= 14807 8
refl 14806
law 14809
subst 14808 140 1009 9781 14810
+ 9836 1
= 14812 4988
spec 22 117 14684
spec 14813 5 14814
subst 14805 14806 14774 14811 14815
= 14772 42
refl 14760
law 14818
subst 14817 118 5047 14339 14819
subst 14773 14803 14774 14816 14820
subst 14773 14774 164 14802 14821
subst 14773 164 18 1707 14822
mp 14761 14771 14823
mp 119 14759 14824
intro 14825
mp 137 1707 14826
intro 14827
gen 14828
mp 167 1707 14829
intro 14830
dne 14831
intro 14832
gen 14833
gen 14834
gen 14835
mp 172 14758 14836
intro 14837
+ 1419 1
= 14839 151
imp 14840 89
all 14841
imp 14842 89
+ 4104 1
= 14844 1419
imp 14845 89
all 14846
imp 14847 89
+ 4378 952
+ 1419 14849
= 14850 151
spec 14846 14849 1707
+ 1403 64
+ 4104 14853
= 14854 4403
= 1 4871
refl 10102
law 14857
subst 14856 10102 132 1707 14858
subst 5276 132 10102 14859 5892
* 4871 5
+ 1403 14861
+ 4104 14862
* 4871 1
= 14863 14864
= 1 5004
refl 118
law 14867
subst 14866 118 17 1707 14868
subst 1285 17 118 14869 6097
= 14863 1
+ 4378 4319
+ 4392 14872
+ 64 14873
* 10102 118
* 4871 5004
= 1 14876
= 14876 1
* 9843 5047
+ 17 402
* 14880 9836
= 14881 1
+ 64 4378
+ 4392 4319
+ 14883 14884
+ 4528 1403
+ 4394 4330
+ 14886 14887
= 14888 1
+ 4378 14884
+ 64 14890
+ 1403 14887
+ 4528 14892
+ 4528 1
= 14893 14894
+ 1403 4477
+ 1403 1
+ 4394 14897
= 14896 14898
+ 4319 8
+ 5 4580
= 14900 14901
all 14902
spec 34 4378 1707
spec 14903 4392 14904
spec 14899 4319 14905
refl 14891
law 14907
subst 14895 14890 14873 14906 14908
+ 14886 1
+ 4528 14897
= 14910 14911
+ 1405 5
+ 14913 1
+ 1405 8
= 14914 14915
all 14916
spec 23 64 1707
spec 14917 4378 14918
spec 14912 14884 14919
subst 14889 14891 14874 14909 14920
* 5 5047
* 230 5047
+ 14922 14923
* 17 9836
* 402 9836
+ 14925 14926
= 14927 1
+ 14883 14923
+ 14886 14926
= 14930 14910
= 14926 1
+ 927 1419
+ 1352 4104
= 14934 1
+ 4392 1419
+ 4394 4104
= 14937 4477
spec 4386 117 4387
refl 14936
law 14940
subst 14938 1419 4319 14939 14941
+ 1 4104
= 14934 14943
refl 14933
law 14945
subst 14944 927 4392 4405 14946
subst 14935 14936 14884 14942 14947
* 402 8
+ 1352 1354
= 14949 14950
spec 11014 1 11015
spec 14951 117 14952
subst 14932 14933 14884 14948 14953
refl 14929
law 14955
subst 14931 14923 14884 14954 14956
+ 1 14926
= 14927 14958
= 14925 1
+ 59 4378
+ 69 1403
+ 1 1403
= 14962 14963
= 70 4376
spec 66 5 1707
spec 14965 1 14966
refl 14961
law 14968
subst 14964 59 64 14967 14969
* 117 8
+ 153 888
= 14971 14972
all 14973
spec 74 5 1707
spec 14974 1 14975
spec 72 117 14976
subst 14960 14961 14883 14970 14977
refl 14924
law 14979
subst 14959 14922 14883 14978 14980
subst 14928 14929 14885 14957 14981
* 14880 1
+ 70 1354
= 14983 14984
* 140 1
+ 888 59
= 14986 14987
all 14988
spec 80 5 1707
spec 14989 230 14990
spec 14985 5047 14991
subst 14882 14924 14885 14982 14992
subst 14882 14885 14874 14921 14993
* 9843 118
* 14880 5004
= 14996 14983
refl 14995
law 14998
subst 14997 118 5047 14339 14999
* 1 5004
= 14876 15001
spec 9563 5 9564
refl 14875
law 15004
subst 15002 10102 9843 15003 15005
subst 14878 14995 14879 15000 15006
subst 14878 14879 14874 14994 15007
subst 14877 14875 14874 15008 15005
+ 4392 4378
+ 64 15010
+ 4319 15011
+ 4394 1403
+ 4528 15013
+ 4330 15014
= 15015 1
+ 4319 15010
+ 64 15017
+ 4330 15013
+ 4528 15019
= 15020 14894
= 15019 1
+ 4319 4378
+ 4392 15023
+ 4330 1403
+ 4394 15025
= 15026 4477
+ 4330 1
+ 1 4330
= 15028 15029
spec 15 4319 1707
spec 15030 4378 15031
refl 15024
law 15033
subst 15027 15023 14872 15032 15034
+ 4330 4477
+ 4394 15028
= 15036 15037
* 230 409
+ 15039 8
+ 15039 1
+ 5 15041
= 15040 15042
all 15043
spec 34 4319 1707
spec 15044 4392 15045
spec 15038 4378 15046
subst 15022 15024 14873 15035 15047
refl 15018
law 15049
subst 15021 15017 14873 15048 15050
+ 4330 14894
+ 4528 15028
= 15052 15053
spec 15044 64 15045
spec 15054 15010 15055
subst 15016 15018 14874 15051 15056
* 10102 1
+ 4378 15058
+ 4319 15059
+ 4330 14862
= 15061 15028
= 14862 1
+ 64 4392
+ 4378 15064
+ 4528 4394
+ 1403 15066
= 15067 1
+ 4378 4392
+ 64 15069
+ 1403 4394
+ 4528 15071
= 15072 14894
= 14897 14963
spec 15 4378 1707
spec 15074 4392 15075
refl 15070
law 15077
subst 15073 15069 15010 15076 15078
+ 1403 14894
= 15080 14911
spec 14903 64 14904
spec 15081 4392 15082
subst 15068 15070 15011 15079 15083
= 14862 14897
= 14861 1
* 9843 1
* 14880 5
= 15088 1
+ 59 927
+ 69 1352
= 15091 1
+ 64 927
+ 4528 1352
= 15094 14894
refl 15093
law 15096
subst 15095 927 4392 4405 15097
= 15091 5018
refl 15090
law 15100
subst 15099 59 64 14967 15101
subst 15092 15093 15064 15098 15102
spec 14985 1 14991
subst 15089 15090 15064 15103 15104
= 14861 64
refl 15058
law 15107
subst 15106 10102 9843 15003 15108
subst 15086 15087 15064 15105 15109
refl 15059
law 15111
subst 15085 15058 15064 15110 15112
subst 15063 15065 15011 15084 15113
refl 15060
law 15115
subst 15062 15059 15011 15114 15116
+ 1 14862
= 14863 15118
+ 1419 15059
refl 15120
law 15121
subst 15119 1419 4319 14939 15122
subst 14871 15060 15012 15117 15123
subst 14871 15012 14874 15057 15124
subst 14871 14874 14875 15009 15125
subst 14865 118 17 14870 15126
subst 14855 10102 132 14860 15127
mp 14851 14852 15128
intro 15129
mp 14848 1707 15130
intro 15131
gen 15132
mp 121 1707 15133
intro 15134
dne 15135
mp 14843 1707 15136
intro 15137
gen 15138
mp 136 1707 15139
intro 15140
dne 15141
intro 15142
intro 15143
gen 15144
gen 15145
gen 15146
gen 15147
mp 163 14838 15148
intro 15149
+ 1372 1
= 15151 138
imp 15152 89
all 15153
imp 15154 89
+ 1570 1
= 15156 1372
imp 15157 89
all 15158
imp 15159 89
+ 1372 8
= 15161 138
spec 15158 8 1707
+ 1570 18
= 15164 5047
= 15164 10114
= 15164 1
+ 5 5086
+ 1 15168
+ 10102 118
+ 4871 5004
= 1 15171
= 15171 1
+ 9843 5047
+ 14880 9836
= 15175 1
+ 1 5086
+ 5 15177
spec 32 5086 14781
+ 230 5047
+ 5 15180
+ 402 9836
+ 17 15182
= 15183 25
= 15182 1
+ 1 1372
+ 5 1570
= 15187 8
spec 9563 117 9564
refl 15186
law 15190
subst 15188 1372 5086 15189 15191
+ 409 8
+ 5 9691
= 15193 15194
all 15195
spec 34 230 1707
spec 15196 1 15197
spec 9448 117 15198
subst 15185 15186 15177 15192 15199
refl 15181
law 15201
subst 15184 15180 15177 15200 15202
+ 14880 1
+ 17 5751
= 15204 15205
spec 14791 230 14792
spec 15206 5047 15207
subst 15176 15181 15178 15203 15208
subst 15176 15178 15169 15179 15209
+ 9843 118
+ 14880 5004
= 15212 15204
refl 15211
law 15214
subst 15213 118 5047 14339 15215
+ 1 5004
= 15171 15217
refl 15170
law 15219
subst 15218 10102 9843 15003 15220
subst 15173 15211 15174 15216 15221
subst 15173 15174 15169 15210 15222
subst 15172 15170 15169 15223 15220
+ 5086 13
+ 10443 9929
= 15226 1
+ 1 9843
+ 117 15228
+ 5 14880
+ 132 15230
= 15231 1
+ 117 9843
+ 1 15233
+ 132 14880
+ 5 15235
= 15236 8
+ 132 25
= 15238 14788
spec 14349 5 14350
spec 15239 230 15240
refl 15234
law 15242
subst 15237 15233 15168 15241 15243
spec 14349 1 14350
spec 4989 9843 15245
subst 15232 15234 15169 15244 15246
+ 230 13
+ 117 15248
+ 402 9929
+ 132 15250
= 15251 133
= 15250 1
+ 1 10102
+ 5 4871
= 15255 8
refl 15254
law 15257
subst 15256 10102 9843 15003 15258
spec 9448 5 15198
subst 15253 15254 15228 15259 15260
refl 15249
law 15262
subst 15252 15248 15228 15261 15263
+ 10443 1
+ 132 5751
= 15265 15266
= 10766 14346
all 15268
spec 23 117 1707
spec 15269 230 15270
spec 15267 13 15271
subst 15227 15249 15229 15264 15272
subst 15227 15229 15169 15247 15273
+ 5086 8
+ 10443 18
= 15276 15265
refl 15275
law 15278
subst 15277 8 13 10722 15279
+ 1 18
= 15164 15281
refl 15161
law 15283
subst 15282 1372 5086 15189 15284
subst 15167 15275 15225 15280 15285
subst 15167 15225 15169 15274 15286
subst 15167 15169 15170 15224 15287
subst 15166 118 17 14870 15288
subst 15165 10102 132 14860 15289
mp 15162 15163 15290
intro 15291
mp 15160 1707 15292
intro 15293
gen 15294
mp 121 1707 15295
intro 15296
dne 15297
mp 15155 1707 15298
intro 15299
gen 15300
mp 136 1707 15301
intro 15302
dne 15303
intro 15304
intro 15305
gen 15306
gen 15307
gen 15308
gen 15309
mp 150 15150 15310
intro 15311
= 4987 17
spec 5748 8 1707
+ 230 18
= 15315 1
= 15315 13
= 1 4873
refl 5004
law 15319
subst 15318 5004 117 1707 15320
subst 5238 117 5004 15321 8923
+ 1 9836
+ 4873 5
= 1 15324
= 15324 1
+ 4923 5
= 15327 1
+ 5 4492
spec 32 132 14781
+ 17 10102
= 15331 25
spec 4567 1 4568
refl 4988
law 15334
subst 15332 133 4492 15333 15335
+ 17 4565
= 9983 15337
spec 14791 132 14792
spec 15338 1 15339
subst 15328 4988 15329 15336 15340
subst 15328 15329 15323 15330 15341
= 15324 13
spec 4567 5 4568
refl 5005
law 15345
subst 15343 5004 9836 15344 15346
subst 15326 14812 15323 15342 15347
subst 15325 5005 15323 15348 15346
+ 132 13
+ 230 9929
= 15351 1
+ 5 4873
= 15353 8
refl 15217
law 15355
subst 15354 5004 9836 15344 15356
spec 9449 1 9450
spec 14348 5 15358
subst 15352 15217 15323 15357 15359
= 15315 4565
refl 4987
law 15362
subst 15361 8 13 10722 15363
subst 15316 15350 15323 15360 15364
subst 15316 15323 5005 15349 15365
subst 15317 5004 117 15322 15366
subst 15316 118 17 14870 15367
mp 15313 15314 15368
intro 15369
mp 5750 1707 15370
intro 15371
gen 15372
mp 121 1707 15373
intro 15374
dne 15375
mp 10025 1707 15376
intro 15377
gen 15378
mp 121 1707 15379
intro 15380
dne 15381
intro 15382
intro 15383
gen 15384
gen 15385
gen 15386
mp 131 15312 15387
intro 15388
= 1871 1
spec 111 0 1707
= 10222 1
subst 15392 5 1 1707 1873
mp 15390 15391 15393
intro 15394
intro 15395
gen 15396
gen 15397
mp 116 15389 15398
intro 15399
= 14356 198
spec 105 51 1707
= 1 6
subst 15403 198 363 14377 14545
subst 14361 363 198 15404 14358
mp 15401 15402 15405
intro 15406
gen 15407
mp 108 15400 15408
intro 15409
spec 100 1 1707
mp 3 15411 5434
intro 15412
gen 15413
mp 103 15410 15414
intro 15415
= 14362 1
spec 95 0 1707
mp 15417 15418 14367
intro 15419
gen 15420
mp 98 15416 15421
intro 15422
* 1 0
= 15424 0
spec 90 0 1707
mul0 1
law 15427
mp 15425 15426 15428
intro 15429
gen 15430
mp 93 15423 15431
intro 15432
* 69 198
* 5 198
* 17 15435
= 15434 15436
imp 84 15437
all 15438
* 59 0
* 5 15424
= 15440 15441
ind 84
* 69 0
= 15444 1
= 1843 70
= 1 1851
refl 15424
law 15448
subst 15447 15424 0 15428 15449
refl 1851
law 15451
subst 15446 0 15424 15450 15452
= 1 1843
subst 15454 1851 0 1876 15452
subst 5402 1851 15441 15453 15455
mul0 59
law 15457
subst 15445 0 15441 15456 15458
mp 15442 15443 15459
* 1226 6
= 15461 1
+ 82 69
* 1226 5
+ 15464 1226
= 15465 1
+ 83 69
* 117 69
+ 15468 1226
= 15469 1
+ 59 5
* 17 15471
+ 69 17
* 117 15473
= 15474 888
* 17 6
= 1 15476
mulS 5 1
law 15478
refl 15435
law 15480
subst 15477 15435 15471 15479 15481
refl 15472
law 15483
subst 15475 15471 15435 15482 15484
= 1 15474
* 117 1201
+ 15468 888
= 15487 15488
spec 4484 59 4485
spec 15489 5 15490
subst 15486 15472 15467 15491 15484
subst 15470 15472 15436 15485 15492
+ 1 1226
= 15465 15494
refl 15463
law 15496
subst 15495 82 83 1707 15497
subst 15466 15467 15436 15493 15498
mulS 69 1
law 15500
subst 15462 15463 15436 15499 15501
intro 15502
gen 15503
mp 15439 15460 15504
gen 15505
gen 15506
mp 87 15433 15507
intro 15508
* 982 5
= 15510 1
* 1 18
* 5 982
= 15513 1
+ 4376 64
+ 4378 4528
= 15516 1
+ 70 64
+ 153 4528
= 15519 5147
spec 66 1 1707
spec 65 5 15521
refl 15518
law 15523
subst 15520 64 59 15522 15524
+ 1 4528
= 15516 15526
spec 65 17 15521
refl 15515
law 15529
subst 15527 4376 70 15528 15530
subst 15517 15518 77 15525 15531
* 5 118
+ 4378 59
= 15533 15534
spec 74 1 1707
spec 73 17 15536
spec 15535 5 15537
subst 15514 15515 77 15532 15538
* 982 1
* 1 982
= 15540 15541
spec 66 18 1707
spec 15542 1 15543
subst 15511 15512 77 15539 15544
gen 15545
gen 15546
gen 15547
mp 81 15509 15548
intro 15549
* 17 14569
* 17 198
+ 69 15552
= 15551 15553
imp 72 15554
all 15555
* 5 14362
+ 59 1851
= 15557 15558
ind 72
* 17 1871
= 15561 1
= 69 1
+ 59 0
+ 69 0
= 15565 1201
refl 15564
law 15567
subst 15566 0 1851 15455 15568
= 1 15565
add0 59
law 15571
subst 15570 15564 59 15572 15568
subst 15563 15564 15558 15569 15573
= 15561 70
refl 15557
law 15576
subst 15575 14362 1 14367 15577
subst 15562 59 15558 15574 15578
mp 15559 15560 15579
* 117 14583
= 15581 1
* 17 9
s 18
* 117 15584
= 15585 1
+ 68 17
* 117 18
+ 15588 117
= 15589 1
+ 71 17
+ 1226 153
+ 15592 117
= 15593 1
+ 70 17
+ 69 15595
+ 153 117
+ 1226 15597
= 15598 1227
* 117 6
= 1 15600
mulS 17 1
law 15602
refl 15552
law 15604
subst 15601 15552 15595 15603 15605
refl 15596
law 15607
subst 15599 15595 15552 15606 15608
+ 15592 1
+ 1226 5147
= 15610 15611
+ 5496 1
+ 1262 8
= 15613 15614
all 15615
spec 23 69 1707
spec 15616 70 15617
spec 15612 17 15618
subst 15594 15596 15553 15609 15619
= 15589 5047
refl 15587
law 15622
subst 15621 68 71 1707 15623
subst 15590 15591 15553 15620 15624
mulS 17 8
law 15626
subst 15586 15587 15553 15625 15627
= 15581 888
addS 5 1
law 15630
refl 15551
law 15632
subst 15629 14569 9 15631 15633
subst 15582 15583 15553 15628 15634
intro 15635
gen 15636
mp 15556 15580 15637
gen 15638
gen 15639
mp 75 15550 15640
intro 15641
= 15435 12943
imp 65 15643
all 15644
= 15424 48
ind 65
= 1851 1
= 1 5437
spec 49 1 1707
refl 48
law 15651
subst 15649 48 0 15650 15652
subst 15648 0 48 15653 15428
mp 15646 15647 15654
= 15476 1
= 15473 1
+ 64 5
* 6 17
= 1 15659
spec 62 1 1707
spec 61 5 15661
refl 12943
law 15663
subst 15660 12943 15658 15662 15664
= 15473 42
refl 15471
law 15667
subst 15666 59 64 1707 15668
subst 15657 15658 12943 15665 15669
subst 15656 15471 12943 15670 15479
intro 15671
gen 15672
mp 15645 15655 15673
gen 15674
mp 67 15642 15675
intro 15676
* 6 198
+ 15435 198
= 15678 15679
imp 61 15680
all 15681
+ 15424 0
= 13074 15683
ind 61
= 13078 1
+ 1851 0
= 1 15687
add0 15424
law 15689
refl 15683
law 15691
subst 15688 15683 15424 15690 15692
subst 5402 15424 15683 15693 15450
subst 15686 0 15683 15694 13082
mp 15684 15685 15695
* 173 6
= 15697 1
+ 5785 173
= 15699 1
+ 60 6
+ 69 5
+ 15702 173
= 15703 1
+ 60 5
s 15705
+ 15702 17
s 15707
= 15708 1
+ 15471 1
s 15710
+ 15473 5
s 15712
= 15713 1
+ 15471 198
+ 15473 6
= 15716 14571
refl 15715
law 15718
subst 15717 15471 15435 15482 15719
= 1 15716
addS 15471 1
law 15722
subst 15721 15715 15711 15723 15719
subst 15714 15715 15679 15720 15724
= 15708 198
+ 15702 1
+ 1201 5
= 15727 15728
+ 5425 1
+ 1227 5
= 15730 15731
all 15732
spec 29 59 1707
spec 15733 1 15734
spec 15729 5 15735
refl 15706
law 15737
subst 15726 15705 15710 15736 15738
subst 15709 15711 15679 15725 15739
addS 60 5
law 15741
subst 15704 15706 15679 15740 15742
= 15699 14575
subst 15744 58 60 1707 13215
subst 15700 15701 15679 15743 15745
mulS 6 1
law 15747
subst 15698 13213 15679 15746 15748
intro 15749
gen 15750
mp 15682 15696 15751
gen 15752
mp 63 15677 15753
intro 15754
* 51 198
= 15756 198
imp 56 15757
all 15758
* 51 0
= 15760 0
ind 56
mul0 51
law 15763
mp 15761 15762 15764
* 51 6
= 15766 1
+ 55 51
+ 364 51
= 15769 1
+ 55 0
s 15771
+ 364 0
s 15773
= 15774 1
s 55
= 365 198
refl 15776
law 15778
subst 15777 55 1 1707 15779
= 15774 198
add0 55
law 15782
refl 15772
law 15784
subst 15781 15771 55 15783 15785
subst 15775 15776 198 15780 15786
addS 55 0
law 15788
subst 15770 15772 198 15787 15789
mulS 51 1
law 15791
subst 15767 15768 198 15790 15792
intro 15793
gen 15794
mp 15759 15765 15795
mp 57 15755 15796
intro 15797
= 1853 1
+ 15424 1
+ 1851 5
= 15801 1
= 15801 13
refl 15800
law 15804
subst 15803 15424 0 15428 15805
subst 15802 2 1 5434 15806
mulS 1 0
law 15808
subst 15799 15800 1 15807 15809
gen 15810
mp 54 15798 15811
intro 15812
* 0 198
= 15814 0
imp 49 15815
all 15816
* 0 0
= 15818 0
ind 49
mul0 0
law 15821
mp 15819 15820 15822
* 0 6
= 15824 1
+ 48 0
+ 5437 0
= 15827 1
add0 48
law 15829
subst 15828 48 0 1707 15830
mulS 0 1
law 15832
subst 15825 15826 0 15831 15833
intro 15834
gen 15835
mp 15817 15823 15836
mp 50 15813 15837
intro 15838
= 118 25
imp 15840 13755
= 133 8
imp 15842 5511
all 15843
spec 40 17 1707
spec 15844 5 15845
spec 15841 1 15846
= 1009 1
spec 14 5 14357
subst 15848 13 8 15849 1707
subst 10211 42 8 15850 9493
mp 36 15847 15851
intro 15852
gen 15853
gen 15854
gen 15855
mp 47 15839 15856
intro 15857
+ 17 198
= 15859 14569
imp 15860 37
imp 38 15861
all 15862
= 1871 14362
imp 15864 109
ind 38
subst 15392 14362 1 14367 1707
subst 1125 1871 1 15867 10316
intro 15868
mp 15865 15866 15869
= 14664 9
inj 25 8
law 15872
+ 117 6
= 15874 1
subst 15875 14569 9 15631 1707
= 1 15874
addS 17 1
law 15878
refl 15859
law 15880
subst 15877 15859 14664 15879 15881
subst 14667 15859 9 15876 15882
mp 15871 15873 15883
mp 36 1707 15884
intro 15885
intro 15886
gen 15887
mp 15863 15870 15888
gen 15889
gen 15890
mp 41 15858 15891
intro 15892
+ 117 18
= 15894 1
+ 982 5
= 15896 1
+ 9929 1
+ 17 118
= 999 15899
spec 14791 17 14792
spec 15900 1 15901
= 15896 13
refl 19
law 15904
subst 15903 18 9929 9943 15905
subst 15897 15898 31 15902 15906
= 1 15896
+ 982 1
+ 117 25
= 15909 15910
spec 5007 5 5008
spec 15911 1 15912
subst 15908 19 20 15913 15905
subst 15895 19 31 15907 15914
gen 15915
gen 15916
gen 15917
mp 35 15893 15918
intro 15919
+ 17 13
+ 140 17
= 1 15922
spec 5007 1 5008
spec 14790 5 15924
refl 26
law 15926
subst 15923 26 15921 15925 15927
= 15894 118
refl 20
law 15930
subst 15929 8 13 10722 15931
subst 15895 15921 26 15928 15932
subst 15897 20 26 15933 15913
gen 15934
gen 15935
gen 15936
mp 30 15920 15937
intro 15938
+ 18 198
+ 17 14569
= 15940 15941
imp 21 15942
all 15943
+ 8 0
+ 5 14362
= 15945 15946
ind 21
+ 18 0
= 15949 1
= 18 25
= 1 1871
refl 14362
law 15953
subst 15952 14362 1 14367 15954
subst 15951 1 14362 15955 10318
add0 8
law 15957
subst 15950 8 15946 15956 15958
mp 15947 15948 15959
+ 982 6
= 15961 1
s 19
s 15896
= 15964 1
s 20
s 15894
= 15967 1
+ 17 9
+ 117 15584
= 15970 118
= 1 14583
subst 15972 14569 9 15631 14641
refl 15969
law 15974
subst 15971 9 14569 15973 15975
= 1 15970
addS 17 8
law 15978
subst 15977 15969 15966 15979 15975
subst 15968 15969 15941 15976 15980
= 15964 198
refl 15963
law 15983
subst 15982 19 20 1707 15984
subst 15965 15966 15941 15981 15985
addS 18 1
law 15987
subst 15962 15963 15941 15986 15988
intro 15989
gen 15990
mp 15944 15960 15991
gen 15992
gen 15993
mp 24 15939 15994
intro 15995
+ 198 5
= 14569 15997
imp 14 15998
all 15999
= 14362 2
ind 14
= 1 1862
refl 2
law 16004
subst 16003 2 1 5434 16005
subst 15390 1 2 16006 14367
mp 16001 16002 16007
= 15584 1
s 13
+ 6 17
= 1 16011
spec 11 1 1707
spec 10 5 16013
refl 15997
law 16015
subst 16012 15997 16010 16014 16016
= 15584 198
refl 9
law 16019
subst 16018 8 13 1707 16020
subst 16009 16010 15997 16017 16021
subst 14584 9 15997 16022 15631
intro 16023
gen 16024
mp 16000 16008 16025
gen 16026
mp 16 15996 16027
intro 16028
+ 6 198
s 14569
= 16030 16031
imp 10 16032
all 16033
+ 198 0
= 16035 14363
ind 10
+ 6 0
= 16038 1
subst 14523 1 14362 15955 14545
add0 198
law 16041
subst 16039 198 14363 16040 16042
mp 16036 16037 16043
+ 173 6
= 16045 1
s 7
s 14585
= 16048 1
s 9
s 15584
= 16051 198
refl 16050
law 16053
subst 16052 9 14569 15973 16054
= 16048 198
refl 16047
law 16057
subst 16056 7 9 1707 16058
subst 16049 16050 16031 16055 16059
addS 6 1
law 16061
subst 16046 16047 16031 16060 16062
intro 16063
gen 16064
mp 16034 16044 16065
gen 16066
mp 12 16029 16067
intro 16068
+ 0 198
= 16070 198
imp 3 16071
all 16072
+ 0 0
= 16074 0
ind 3
add0 0
law 16077
mp 16075 16076 16078
+ 0 6
= 16080 1
s 2
s 1862
= 16083 198
refl 16082
law 16085
subst 16084 2 1 1707 16086
addS 0 1
law 16088
subst 16081 16082 198 16087 16089
intro 16090
gen 16091
mp 16073 16079 16092
mp 4 16069 16093"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((((n0 = 0) → (n3 = (Nat.succ 0))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n3) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = (Nat.succ (Nat.succ 0)))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n1 * n4))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n6) = (n1 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n7 = (n5 * n2))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n7) = (n5 * n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n8 = (n7 * n3))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n8) = (n7 * n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n11 = (n6 + n8))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n11) = (n6 + n8)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n9 = (n1 * n3))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n9) = (n1 * n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n10 = (n2 * n4))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n10) = (n2 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n12 = (n9 + n10))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n12) = (n9 + n10)) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n1 + ((Nat.succ (Nat.succ 0)) * n2)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((((n0 = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))))))) → ((n2 = n4) ∧ (n3 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((((n0 = 0) → (n3 = (Nat.succ 0))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n3) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n3) = (Nat.succ 0)))))) → ((((n0 = 0) → (n4 = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n4) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n4) = (Nat.succ (Nat.succ 0))))))) → ((((n0 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n5) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))))))) → ((((n0 = 0) → (n6 = (n1 * n4))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n6) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n6) = (n1 * n4)))))) → ((((n0 = 0) → (n7 = (n5 * n2))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n7) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n7) = (n5 * n2)))))) → ((((n0 = 0) → (n8 = (n7 * n3))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n8) = (n7 * n3)))))) → ((((n0 = 0) → (n11 = (n6 + n8))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n11) = (n6 + n8)))))) → ((((n0 = 0) → (n9 = (n1 * n3))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n9) = (n1 * n3)))))) → ((((n0 = 0) → (n10 = (n2 * n4))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n10) = (n2 * n4)))))) → ((((n0 = 0) → (n12 = (n9 + n10))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n12) = (n9 + n10)))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n1 + ((Nat.succ (Nat.succ 0)) * n2)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((((n0 = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = n0))))) → (n1 = 0))))))) :=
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
