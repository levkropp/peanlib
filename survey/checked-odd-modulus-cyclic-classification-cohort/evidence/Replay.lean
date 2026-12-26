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
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n1
* 12 3
v n4
s 14
= 13 15
imp 16 8
all 17
imp 18 8
= 3 1
imp 20 8
= 3 6
imp 21 22
imp 19 23
all 24
imp 25 8
imp 11 26
imp 27 8
s 2
+ 29 3
= 30 6
imp 31 8
all 32
imp 33 8
* 1 12
s 35
= 4 36
imp 37 8
all 38
imp 39 8
v n2
* 3 36
+ 42 1
= 41 43
imp 44 8
all 45
imp 46 8
imp 47 8
imp 40 48
imp 49 8
s 41
+ 51 3
v n6
= 52 53
imp 54 8
all 55
imp 56 8
s 12
+ 58 3
* 51 5
s 60
= 59 61
imp 62 8
all 63
imp 64 8
* 3 61
+ 66 12
= 14 67
imp 68 8
all 69
imp 70 8
imp 71 8
imp 65 72
imp 73 8
v n7
s 75
* 12 76
s 77
+ 78 3
s 51
* 80 5
s 81
= 79 82
imp 83 8
all 84
imp 85 8
* 3 82
+ 87 77
= 14 88
imp 89 8
all 90
imp 91 8
imp 92 8
imp 86 93
imp 94 8
imp 74 95
imp 57 96
all 97
all 98
+ 6 3
* 15 12
s 101
= 100 102
imp 103 8
all 104
imp 105 8
* 3 102
+ 107 5
= 41 108
imp 109 8
all 110
imp 111 8
imp 112 8
imp 106 113
imp 114 8
imp 115 8
imp 99 116
imp 117 8
imp 118 8
imp 50 119
imp 120 8
imp 121 8
all 122
imp 123 8
imp 124 8
all 125
imp 126 8
= 52 5
imp 128 8
all 129
imp 130 8
= 59 5
imp 132 8
all 133
imp 134 8
* 5 41
* 14 12
+ 136 137
* 14 3
+ 1 139
= 138 140
imp 141 8
all 142
imp 143 8
imp 144 8
all 145
imp 146 8
imp 147 8
imp 135 148
imp 149 8
imp 150 8
imp 131 151
imp 152 8
v n5
= 52 154
imp 155 8
all 156
imp 157 8
= 59 154
imp 159 8
all 160
imp 161 8
* 53 12
+ 136 163
* 53 3
+ 1 165
= 164 166
imp 167 8
all 168
imp 169 8
imp 170 8
all 171
imp 172 8
imp 173 8
imp 162 174
imp 175 8
imp 176 8
imp 158 177
imp 178 8
= 52 75
imp 180 8
all 181
imp 182 8
v n10
* 12 184
s 185
+ 186 3
= 187 82
imp 188 8
all 189
imp 190 8
+ 87 185
= 14 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 191 197
imp 198 8
imp 74 199
imp 57 200
all 201
all 202
imp 203 116
imp 204 8
imp 205 8
imp 50 206
imp 207 8
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
v n8
* 215 12
+ 41 216
* 215 3
+ 154 218
= 217 219
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
imp 226 8
imp 214 227
imp 228 8
imp 229 8
imp 183 230
imp 231 8
imp 232 8
all 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 179 238
all 239
all 240
imp 241 8
imp 153 242
imp 243 8
imp 244 8
all 245
imp 246 8
imp 247 8
all 248
imp 249 8
imp 127 250
imp 34 251
imp 28 252
all 253
all 254
all 255
* 2 3
+ 257 1
= 12 258
imp 259 8
all 260
imp 261 8
v n9
* 12 263
s 264
+ 265 3
= 266 82
imp 267 8
all 268
imp 269 8
+ 87 264
= 14 271
imp 272 8
all 273
imp 274 8
imp 275 8
imp 270 276
imp 277 8
imp 74 278
imp 57 279
all 280
all 281
imp 282 116
imp 283 8
imp 284 8
imp 50 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 290 8
all 291
imp 292 8
imp 293 227
imp 294 8
imp 230 295
imp 296 8
all 297
imp 298 8
imp 299 8
all 300
imp 301 8
imp 179 302
all 303
all 304
imp 305 8
imp 153 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
+ 41 3
= 315 5
imp 316 8
all 317
imp 318 8
+ 12 3
= 320 5
imp 321 8
all 322
imp 323 8
= 4 41
imp 325 8
all 326
imp 327 8
= 13 5
imp 329 8
all 330
imp 331 8
= 3 41
imp 21 333
imp 332 334
all 335
imp 336 8
imp 328 337
imp 338 8
= 41 258
imp 340 8
all 341
imp 342 8
* 12 53
s 344
+ 345 3
= 346 82
imp 347 8
all 348
imp 349 8
+ 87 344
= 14 351
imp 352 8
all 353
imp 354 8
imp 355 8
imp 350 356
imp 357 8
imp 74 358
imp 158 359
all 360
all 361
s 154
+ 363 3
* 6 12
s 365
= 364 366
imp 367 8
all 368
imp 369 8
* 3 366
+ 371 154
= 41 372
imp 373 8
all 374
imp 375 8
imp 376 8
imp 370 377
imp 378 8
imp 379 8
imp 362 380
imp 381 8
imp 382 8
imp 50 383
imp 384 8
imp 385 8
all 386
imp 387 8
imp 388 8
all 389
imp 390 8
imp 391 8
imp 343 392
imp 393 8
imp 394 8
imp 339 395
imp 396 8
imp 397 8
imp 324 398
imp 399 8
imp 400 8
imp 319 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 8
all 407
imp 408 8
imp 21 409
imp 314 410
imp 262 411
all 412
all 398
imp 414 8
imp 415 8
all 416
imp 417 8
imp 314 418
imp 418 314
imp 420 8
imp 419 421
imp 422 8
imp 411 8
imp 423 424
imp 425 8
imp 262 426
all 427
imp 413 428
imp 256 429"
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
imp 183 118
all 226
all 227
s 51
+ 229 1
= 230 5
imp 231 89
all 232
imp 233 89
= 59 17
imp 235 89
all 236
imp 237 89
= 1 51
imp 239 89
= 1 5
imp 240 241
imp 238 242
all 243
imp 244 89
imp 234 245
imp 246 89
imp 247 89
imp 241 89
imp 249 89
imp 240 250
imp 251 89
imp 252 89
imp 238 253
imp 254 89
imp 255 89
all 256
imp 257 89
imp 248 258
imp 234 259
all 260
= 48 5
imp 262 89
all 263
imp 264 89
imp 265 201
all 266
= 70 5
imp 268 89
all 269
imp 270 89
= 5 0
imp 272 89
imp 202 273
imp 271 274
all 275
all 276
+ 51 1
= 278 5
imp 279 89
all 280
imp 281 89
= 25 69
imp 283 89
all 284
imp 285 89
imp 282 286
all 287
all 288
imp 202 118
imp 271 290
all 291
all 292
= 7 17
imp 294 89
all 295
imp 296 89
imp 297 89
imp 234 298
imp 299 89
imp 300 89
imp 238 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 248 306
imp 234 307
all 308
* 122 1
= 310 17
imp 311 89
all 312
imp 313 89
= 310 5
imp 315 89
all 316
imp 317 89
imp 271 318
imp 314 319
all 320
all 321
all 322
* 0 0
+ 324 1
= 325 0
imp 326 89
all 327
imp 328 89
* 51 51
= 278 330
imp 331 89
all 332
imp 333 89
imp 334 89
imp 329 335
imp 336 89
imp 210 297
all 338
all 339
imp 196 89
imp 341 214
all 342
all 343
* 5 5
s 345
+ 346 1
* 6 6
= 347 348
imp 349 89
all 350
imp 351 89
all 352
+ 345 1
= 354 345
imp 355 89
all 356
imp 357 89
imp 352 89
imp 358 359
imp 360 89
all 361
= 354 17
imp 363 89
all 364
imp 365 89
= 179 348
imp 367 89
all 368
imp 369 89
imp 370 89
imp 366 371
imp 372 89
s 122
= 354 374
imp 375 89
all 376
imp 377 89
s 374
+ 379 1
= 380 348
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 373 390
all 391
all 392
imp 373 89
all 394
imp 395 89
all 396
= 5 51
imp 398 89
imp 197 248
imp 399 400
imp 271 401
all 402
all 403
= 230 17
imp 405 89
all 406
imp 407 89
imp 196 248
imp 408 409
imp 271 410
all 411
all 412
s 137
+ 414 1
= 415 122
imp 416 89
all 417
imp 418 89
= 278 17
imp 420 89
all 421
imp 422 89
s 156
+ 424 1
= 425 158
imp 426 89
all 427
imp 428 89
imp 118 429
imp 423 430
imp 419 431
all 432
all 433
all 434
all 435
= 7 345
imp 437 89
all 438
imp 439 89
imp 234 440
all 441
imp 373 297
imp 408 443
all 444
all 445
all 443
imp 234 447
all 448
* 17 17
+ 450 1
= 451 122
imp 452 89
all 453
imp 454 89
= 354 122
imp 456 89
all 457
imp 458 89
+ 374 1
= 460 348
imp 461 89
all 462
imp 463 89
imp 464 89
imp 459 465
imp 466 89
imp 467 118
imp 455 468
all 469
all 470
all 471
all 468
imp 238 89
imp 473 474
imp 234 475
all 476
imp 477 89
imp 234 478
imp 479 89
imp 247 480
imp 480 247
imp 482 89
imp 481 483
imp 484 89
all 485
= 59 122
imp 487 89
all 488
imp 489 89
imp 490 89
imp 214 491
imp 234 492
all 493
= 1 17
imp 240 495
imp 490 496
all 497
imp 498 89
imp 408 499
imp 500 89
imp 494 501
imp 370 502
imp 408 503
all 504
all 505
= 230 229
imp 507 89
all 508
imp 509 89
= 59 229
imp 511 89
all 512
imp 513 89
= 1 229
imp 240 515
imp 514 516
all 517
imp 518 89
imp 510 519
imp 520 89
imp 247 474
imp 522 89
imp 523 89
all 524
imp 525 89
imp 240 526
all 527
imp 282 207
all 529
= 278 6
imp 531 89
all 532
imp 533 89
all 534
= 7 374
imp 536 89
all 537
imp 538 89
* 374 1
+ 540 5
= 541 17
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
all 549
imp 550 89
all 551
all 552
= 7 122
imp 554 89
all 555
imp 556 89
+ 69 1
= 558 122
imp 559 89
imp 557 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 282 568
all 569
all 570
= 17 0
imp 572 272
= 278 122
imp 574 89
all 575
imp 576 89
= 7 137
imp 578 89
all 579
imp 580 89
* 122 17
+ 582 1
= 583 137
imp 584 89
imp 581 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 577 590
imp 591 89
imp 573 592
imp 593 89
imp 562 594
all 595
all 596
all 597
all 598
imp 272 201
imp 423 565
imp 601 89
imp 600 602
imp 603 89
imp 604 89
all 605
imp 606 89
all 607
all 608
= 1 122
imp 572 610
+ 310 5
= 612 137
imp 613 89
all 614
imp 615 89
imp 616 89
imp 557 617
imp 618 89
imp 577 619
imp 620 89
imp 611 621
imp 622 89
imp 562 623
all 624
all 625
all 626
all 627
imp 272 495
+ 70 5
= 630 122
imp 631 89
all 632
imp 633 89
imp 634 89
imp 297 635
imp 636 89
imp 423 637
imp 638 89
imp 629 639
imp 640 89
imp 641 89
all 642
imp 643 89
all 644
all 645
= 229 0
imp 647 241
= 278 229
imp 649 89
all 650
imp 651 89
= 7 229
imp 653 89
all 654
imp 655 89
* 229 1
+ 657 5
= 658 17
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 652 665
imp 666 89
imp 648 667
imp 668 89
imp 202 239
imp 669 670
all 671
all 672
+ 1 1
= 5 674
imp 675 89
all 676
imp 677 89
= 657 5
imp 679 89
all 680
imp 681 89
imp 678 682
imp 682 678
imp 684 89
imp 683 685
imp 686 89
all 687
= 8 0
imp 689 89
all 690
imp 691 89
imp 692 201
all 693
= 310 18
imp 695 89
all 696
imp 697 89
imp 698 318
imp 314 699
all 700
all 701
all 702
imp 698 314
imp 318 704
all 705
all 706
all 707
+ 17 158
+ 0 310
= 709 710
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 271
all 718
all 719
* 137 5
+ 122 721
* 137 1
+ 17 723
= 722 724
imp 725 89
all 726
imp 727 89
imp 728 89
all 729
imp 730 89
+ 17 721
+ 122 723
= 732 733
imp 734 89
all 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 731 740
all 741
all 742
all 743
v n5
s 745
= 415 746
imp 747 89
all 748
imp 749 89
* 414 5
+ 751 122
= 752 745
* 414 1
+ 754 17
= 755 745
imp 756 214
imp 753 757
imp 750 758
all 759
all 760
all 761
all 762
all 763
all 764
= 460 745
imp 766 89
all 767
imp 768 89
* 137 122
+ 770 17
= 771 745
imp 772 89
imp 769 773
imp 774 89
= 7 745
imp 776 89
all 777
imp 778 89
+ 721 1
= 780 745
imp 781 89
imp 779 782
imp 783 89
= 122 5
= 17 1
imp 786 89
imp 785 787
imp 788 89
imp 784 789
imp 775 790
all 791
all 792
all 793
all 794
all 795
all 796
imp 623 562
imp 594 798
imp 577 799
all 800
all 801
all 802
all 803
imp 623 559
imp 594 805
all 806
all 807
all 808
all 809
+ 137 310
= 709 811
imp 812 89
all 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 641 818
all 819
all 820
all 821
+ 17 137
* 745 5
+ 823 824
+ 17 122
* 745 1
+ 826 827
= 825 828
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
+ 137 824
+ 122 827
= 836 837
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 835 844
all 845
all 846
all 847
all 848
imp 844 835
all 850
all 851
all 852
all 853
imp 271 717
all 855
all 856
+ 122 17
+ 858 723
= 722 859
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 318
imp 318 866
imp 868 89
imp 867 869
imp 870 89
all 871
all 872
all 873
+ 826 1
= 875 5
imp 876 89
all 877
imp 878 89
imp 196 879
imp 731 880
all 881
all 882
all 883
+ 5 122
= 179 885
imp 886 89
all 887
imp 888 89
imp 889 118
imp 731 890
all 891
all 892
all 893
= 179 122
imp 895 89
all 896
imp 897 89
imp 557 114
imp 898 899
imp 731 900
all 901
all 902
all 903
+ 122 824
+ 17 827
= 905 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 836 906
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 913 920
imp 844 921
all 922
all 923
all 924
all 925
+ 17 310
= 709 927
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
all 934
all 935
* 0 5
+ 122 937
+ 17 48
= 938 939
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 114
imp 114 946
imp 948 89
imp 947 949
imp 950 89
all 951
all 952
= 137 0
= 5 122
imp 954 955
= 278 745
imp 957 89
all 958
imp 959 89
= 179 745
imp 961 89
all 962
imp 963 89
+ 827 17
= 965 137
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 960 972
imp 973 89
imp 956 974
imp 975 89
imp 954 495
+ 827 5
= 978 122
imp 979 89
all 980
imp 981 89
imp 982 89
imp 779 983
imp 984 89
imp 960 985
imp 986 89
imp 977 987
imp 988 89
v n6
* 990 5
+ 745 991
* 990 1
+ 137 993
= 992 994
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 114
imp 114 1001
imp 1003 89
imp 1002 1004
imp 1005 89
imp 989 1006
imp 976 1007
all 1008
all 1009
all 1010
all 1011
all 1012
imp 572 955
+ 310 17
= 1015 137
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 898 1020
imp 1021 89
imp 577 1022
imp 1023 89
imp 1014 1024
imp 1025 89
imp 623 114
imp 1026 1027
all 1028
all 1029
all 1030
all 1031
= 630 0
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 297 1037
imp 1038 89
imp 423 1039
imp 1040 89
imp 600 1041
imp 1042 89
imp 1043 201
all 1044
all 1045
= 70 122
imp 1047 89
all 1048
imp 1049 89
imp 201 1050
imp 1050 201
imp 1052 89
imp 1051 1053
imp 1054 89
imp 641 1055
all 1056
all 1057
all 1058
+ 137 69
+ 122 70
= 1060 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 272 610
= 630 137
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 297 1074
imp 1075 89
imp 423 1076
imp 1077 89
imp 1069 1078
imp 1079 89
imp 1080 495
all 1081
imp 196 1082
imp 1068 1083
all 1084
all 1085
all 1086
imp 669 201
all 1088
imp 678 1089
imp 1089 678
imp 1091 89
imp 1090 1092
imp 1093 89
all 1094
imp 678 89
imp 669 239
all 1097
imp 1096 1098
imp 1098 1096
imp 1100 89
imp 1099 1101
imp 1102 89
all 1103
* 229 5
+ 1105 51
= 657 1106
imp 1107 89
all 1108
all 1109
imp 1109 89
imp 1111 89
all 1112
= 1106 674
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
+ 657 51
= 5 1120
imp 1121 89
all 1122
imp 1123 89
imp 1096 1124
imp 1124 1096
imp 1126 89
imp 1125 1127
imp 1128 89
all 1129
imp 682 89
imp 1124 1131
all 1132
= 5 229
imp 1134 89
imp 271 1135
imp 1124 1136
all 1137
all 1138
imp 515 89
imp 1140 1124
imp 247 1141
all 1142
s 229
+ 1144 1
= 1145 5
imp 1146 89
all 1147
imp 1148 89
imp 1124 1149
imp 1149 1124
imp 1151 89
imp 1150 1152
imp 1153 89
imp 247 1154
all 1155
= 17 1120
imp 1157 89
all 1158
imp 1159 89
imp 271 1160
imp 1124 1161
all 1162
all 1163
= 230 1144
imp 1165 89
all 1166
imp 1167 89
= 59 1144
imp 1169 89
all 1170
imp 1171 89
= 1 1144
imp 240 1173
imp 1172 1174
all 1175
imp 1176 89
imp 1168 1177
imp 1178 89
* 51 5
s 1180
= 230 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 51
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
= 179 0
imp 1195 89
all 1196
imp 1197 89
* 178 122
s 1199
= 7 1200
imp 1201 89
all 1202
imp 1203 89
* 1 1200
+ 1205 5
= 137 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1204 1211
imp 1212 89
* 5 745
s 1214
+ 1215 1
s 178
* 1217 122
s 1218
= 1216 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 1214
= 137 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
imp 1213 1232
imp 1198 1233
all 1234
all 1235
imp 1194 89
imp 1236 1237
imp 1238 89
imp 1239 89
imp 1194 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
all 1248
= 25 122
imp 1250 89
all 1251
imp 1252 89
= 8 122
imp 1254 89
all 1255
imp 1256 89
* 5 990
s 1258
+ 1259 1
= 1260 1219
imp 1261 89
all 1262
imp 1263 89
+ 1224 1258
= 137 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
imp 1213 1272
imp 964 1273
all 1274
all 1275
+ 746 1
* 374 5
s 1278
= 1277 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 745
= 17 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
imp 1292 89
imp 1276 1293
imp 1294 89
imp 1295 89
imp 1194 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1160 1305
imp 1306 89
imp 1307 89
imp 501 1308
imp 1309 89
imp 1310 89
imp 1257 1311
imp 1312 89
imp 1313 89
imp 1253 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 240 1322
all 1311
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1323 1328
all 1329
+ 582 721
+ 51 723
= 1331 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 557 1340
imp 1341 89
imp 1342 89
imp 898 1343
imp 1344 89
+ 582 991
+ 51 993
= 1346 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 779 1355
imp 1356 89
imp 1357 89
imp 964 1358
imp 1359 89
v n7
= 179 1361
imp 1362 89
all 1363
imp 1364 89
= 179 990
imp 1366 89
all 1367
imp 1368 89
v n10
* 5 1370
s 1371
+ 1372 1
= 1373 1219
imp 1374 89
all 1375
imp 1376 89
+ 1224 1371
= 137 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1377 1383
imp 1384 89
imp 1213 1385
imp 1369 1386
all 1387
all 1388
s 751
= 460 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 122
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
imp 1403 89
imp 1389 1404
imp 1405 89
imp 1406 89
imp 1194 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
v n8
* 1416 5
+ 17 1417
* 1416 1
+ 745 1419
= 1418 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1415 1428
imp 1429 89
imp 1430 89
imp 1365 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1360 1439
all 1440
all 1441
imp 1442 89
imp 1345 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
v n9
* 5 1452
s 1453
+ 1454 1
= 1455 1219
imp 1456 89
all 1457
imp 1458 89
+ 1224 1453
= 137 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
imp 1213 1467
imp 1369 1468
all 1469
all 1470
imp 1471 1404
imp 1472 89
imp 1473 89
imp 1194 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 1428
imp 1483 89
imp 1431 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1360 1491
all 1492
all 1493
imp 1494 89
imp 1345 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1451 1503
all 1504
= 230 374
imp 1506 89
all 1507
imp 1508 89
= 59 414
imp 1510 89
all 1511
imp 1512 89
= 1 374
imp 240 1514
imp 1513 1515
all 1516
imp 1517 89
imp 1509 1518
imp 1519 89
= 1145 374
imp 1521 89
all 1522
imp 1523 89
s 1361
* 5 1525
s 1526
+ 1527 1
= 1528 1219
imp 1529 89
all 1530
imp 1531 89
+ 1224 1526
= 137 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1213 1540
imp 1369 1541
all 1542
all 1543
imp 1544 1404
imp 1545 89
imp 1546 89
imp 1194 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 1451
imp 1524 1556
imp 1520 1557
all 1558
all 1559
all 1560
= 230 122
imp 1562 89
all 1563
imp 1564 89
= 59 137
imp 1566 89
all 1567
imp 1568 89
imp 240 610
imp 1569 1570
all 1571
imp 1572 89
imp 1565 1573
imp 1574 89
= 122 1120
imp 1576 89
all 1577
imp 1578 89
* 5 1361
s 1580
+ 1581 1
= 1582 1219
imp 1583 89
all 1584
imp 1585 89
+ 1224 1580
= 137 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
imp 1213 1594
imp 1369 1595
all 1596
all 1597
imp 1598 1404
imp 1599 89
imp 1600 89
imp 1194 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 1503
imp 1579 1610
imp 1575 1611
imp 1561 1612
all 1613
all 1614
all 1615
imp 1328 1503
imp 1561 1617
all 1618
imp 1503 1323
imp 1503 1328
imp 1617 89
imp 1621 1622
imp 1623 89
hyp
spec 1329 1 1625
imp 1124 1620
spec 1627 1 1625
mp 1124 1628 1625
mp 1503 1629 1625
mp 1323 1626 1630
intro 1631
mp 1621 1625 1632
spec 1618 1 1625
mp 1561 1634 1625
mp 1328 1635 1625
intro 1636
mp 1617 1633 1637
intro 1638
mp 1624 1625 1639
intro 1630
mp 1620 1640 1641
intro 1642
intro 1643
gen 1644
intro 1645
intro 1646
intro 1647
= 179 137
imp 1649 89
all 1650
imp 1651 89
+ 582 824
+ 51 827
= 1653 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 581 1662
imp 1663 89
imp 1664 89
imp 1652 1665
imp 1666 89
= 7 990
imp 1668 89
all 1669
imp 1670 89
* 1361 5
+ 582 1672
* 1361 1
+ 51 1674
= 1673 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1671 1683
imp 1684 89
imp 1685 89
imp 1369 1686
imp 1687 89
* 1452 5
+ 17 1689
* 1452 1
+ 745 1691
= 1690 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1415 1700
imp 1701 89
imp 1702 89
imp 1482 1700
imp 1704 89
imp 1703 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1688 1712
all 1713
all 1714
imp 1715 89
imp 1667 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
= 7 1361
imp 1725 89
all 1726
imp 1727 89
+ 582 1417
+ 51 1419
= 1729 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1728 1738
imp 1739 89
imp 1740 89
imp 1365 1741
imp 1742 89
* 1370 5
+ 17 1744
* 1370 1
+ 745 1746
= 1745 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1415 1755
imp 1756 89
imp 1757 89
imp 1482 1755
imp 1759 89
imp 1758 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1743 1767
all 1768
all 1769
imp 1770 89
imp 1360 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
= 230 137
imp 1780 89
all 1781
imp 1782 89
= 59 745
imp 1784 89
all 1785
imp 1786 89
= 1 137
imp 240 1788
imp 1787 1789
all 1790
imp 1791 89
imp 1783 1792
imp 1793 89
= 137 1120
imp 1795 89
all 1796
imp 1797 89
* 5 1416
s 1799
+ 1800 1
= 1801 1219
imp 1802 89
all 1803
imp 1804 89
+ 1224 1799
= 137 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1213 1813
imp 1369 1814
all 1815
all 1816
imp 1817 1404
imp 1818 89
imp 1819 89
imp 1194 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 1503
imp 1798 1829
imp 1794 1830
imp 1561 1831
all 1832
spec 1615 5 1625
spec 1833 1 1834
spec 1613 17 1835
mp 1561 1836 1625
mp 501 1837 1625
mp 1160 1838 1625
mp 1304 1839 1625
intro 1840
mp 1304 1625 1625
intro 1842
intro 1843
mp 1306 1625 1844
intro 1845
dne 1846
mp 1304 1841 1847
intro 1848
mp 1160 1625 1625
intro 1850
intro 1851
mp 1306 1625 1852
intro 1853
dne 1854
mp 1160 1849 1855
intro 1856
mp 1307 1625 1625
intro 1858
intro 1859
mp 1309 1625 1860
intro 1861
dne 1862
mp 1307 1857 1863
intro 1864
mp 501 1625 1625
intro 1866
intro 1867
mp 1309 1625 1868
intro 1869
dne 1870
mp 501 1865 1871
intro 1872
mp 1310 1873 1625
mp 1779 1625 1874
intro 1875
gen 1876
mp 1324 1625 1877
intro 1878
dne 1879
mp 1724 1625 1880
intro 1881
gen 1882
mp 1327 1625 1883
intro 1884
dne 1885
intro 1886
intro 1887
gen 1888
mp 1619 1648 1889
intro 1890
= 122 203
imp 1892 89
all 1893
spec 529 17 1625
imp 234 282
imp 652 1896
imp 118 282
imp 423 1898
all 1899
spec 135 51 1625
spec 1900 229 1901
spec 1897 17 1902
+ 51 51
= 1904 229
spec 650 51 1625
= 1 1904
= 1904 1
+ 51 0
s 1909
= 1910 203
add0 51
law 1912
refl 1910
law 1914
subst 1911 1909 51 1913 1915
addS 51 0
law 1917
subst 1908 1910 229 1916 1918
refl 1904
law 1920
subst 1907 1904 229 1919 1921
refl 229
law 1923
subst 515 229 1904 1922 1924
mp 1905 1906 1925
intro 1926
mp 652 1903 1927
mp 1565 1625 1625
intro 1929
intro 1930
mp 1574 1625 1931
intro 1932
dne 1933
mp 1565 1928 1934
mp 577 1895 1935
= 179 1416
imp 1937 89
all 1938
imp 1939 89
imp 1940 1703
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1688 1948
all 1949
all 1950
imp 1951 89
imp 1667 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
spec 1504 5 1625
* 5 746
s 1962
+ 1963 1
= 1964 1219
imp 1965 89
all 1966
imp 1967 89
+ 1224 1962
= 137 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 1213 1976
imp 1365 1977
all 1978
all 1979
* 746 5
s 1981
= 415 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 137
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 89
imp 1980 1996
imp 1997 89
imp 1998 89
imp 1194 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 1145 6
imp 2008 89
all 2009
imp 2010 89
= 230 6
imp 2012 89
all 2013
imp 2014 89
= 59 178
imp 2016 89
all 2017
imp 2018 89
= 1 6
imp 240 2020
imp 2019 2021
all 2022
imp 2023 89
imp 2015 2024
imp 2025 89
= 230 178
imp 2027 89
all 2028
imp 2029 89
= 59 374
imp 2031 89
all 2032
imp 2033 89
= 1 178
imp 240 2035
imp 2034 2036
all 2037
imp 2038 89
imp 2030 2039
imp 2040 89
= 1145 178
imp 2042 89
all 2043
imp 2044 89
s 990
* 5 2046
s 2047
+ 2048 1
= 2049 1219
imp 2050 89
all 2051
imp 2052 89
+ 1224 2047
= 137 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 1213 2061
imp 1940 2062
all 2063
all 2064
* 2046 5
s 2066
= 460 2067
imp 2068 89
all 2069
imp 2070 89
* 1 2067
+ 2072 122
= 17 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2071 2078
imp 2079 89
imp 2080 89
imp 2065 2081
imp 2082 89
imp 2083 89
imp 1194 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 1451
imp 2045 2093
imp 2041 2094
spec 1560 1 1625
spec 1559 17 2096
spec 2095 5 2097
subst 247 122 203 1625 1625
mp 2026 2098 2099
= 1145 137
imp 2101 89
all 2102
imp 2103 89
imp 1798 2104
imp 2104 1798
imp 2106 89
imp 2105 2107
spec 1155 122 1625
mp 1794 2109 1625
mp 2105 1625 1625
intro 2111
intro 2112
mp 2108 2110 2113
intro 2114
dne 2115
mp 1798 2116 1625
subst 1149 122 203 1625 2117
mp 2011 2100 2118
imp 1940 1233
all 2120
all 2121
= 1277 2067
imp 2123 89
all 2124
imp 2125 89
+ 2072 745
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 2134 89
imp 2122 2135
imp 2136 89
imp 2137 89
imp 1194 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
subst 2146 122 203 1625 1625
mp 2007 2119 2147
mp 1960 1961 2148
mp 1724 1625 2149
intro 2150
gen 2151
mp 1894 1936 2152
intro 2153
dne 2154
intro 2155
intro 2156
intro 2157
intro 2158
gen 2159
gen 2160
gen 2161
mp 1616 1891 2162
intro 2163
= 460 137
imp 2165 89
all 2166
imp 2167 89
+ 156 824
= 2169 1654
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 581 2177
imp 2178 89
imp 2179 89
imp 2168 2180
imp 2181 89
v n11
* 5 2183
s 2184
+ 2185 1
= 2186 1219
imp 2187 89
all 2188
imp 2189 89
+ 1224 2184
= 137 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
imp 1213 2198
imp 1369 2199
all 2200
all 2201
imp 2202 1404
imp 2203 89
imp 2204 89
imp 1194 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 1700
imp 2214 89
imp 2215 89
imp 2216 1705
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 1688 2223
all 2224
all 2225
imp 2226 89
imp 2182 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
spec 1777 5 1625
spec 2230 1 1625
mp 1345 1625 1625
= 460 990
imp 2236 89
all 2237
imp 2238 89
+ 156 1672
= 2240 1675
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 1671 2248
imp 2249 89
imp 2250 89
imp 2239 2251
imp 2252 89
+ 990 1691
= 1690 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2213 2262
imp 2263 89
imp 2264 89
imp 1940 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2253 2273
= 179 1452
imp 2275 89
all 2276
imp 2277 89
v n12
* 5 2279
s 2280
+ 2281 1
= 2282 1219
imp 2283 89
all 2284
imp 2285 89
+ 1224 2280
= 137 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2286 2292
imp 2293 89
imp 1213 2294
imp 1369 2295
all 2296
all 2297
imp 2298 1404
imp 2299 89
imp 2300 89
imp 1194 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 1755
imp 2310 89
imp 2311 89
imp 2278 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 1743 2320
all 2321
spec 2322 5 1625
spec 2274 1 2323
mp 1360 2324 1625
imp 1415 2262
imp 2326 89
imp 2265 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
+ 1361 1746
= 1745 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2309 2343
imp 2344 89
imp 2345 89
imp 2213 2343
imp 2347 89
imp 2346 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 1365 2199
all 2356
all 2357
= 460 1982
imp 2359 89
all 2360
imp 2361 89
+ 1987 122
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2362 2368
imp 2369 89
imp 2370 89
imp 2358 2371
imp 2372 89
imp 2373 89
imp 1194 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 2262
imp 2383 89
imp 2384 89
imp 1365 1386
all 2386
all 2387
imp 2388 2371
imp 2389 89
imp 2390 89
imp 1194 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 2262
imp 2400 89
imp 2385 2401
imp 2402 89
all 2403
imp 2404 89
spec 2353 5 1625
spec 2403 1 1625
mp 1415 1625 1625
mp 1427 2408 1625
intro 2409
mp 1430 1625 2410
intro 2411
dne 2412
intro 2413
mp 1485 2407 2414
intro 2415
mp 2405 2406 2416
intro 2417
intro 2418
mp 1427 1625 1625
intro 2420
intro 2421
mp 1429 1625 2422
intro 2423
dne 2424
mp 1427 2419 2425
intro 2426
intro 2408
intro 2428
mp 1429 1625 2429
intro 2430
dne 2431
mp 1415 2427 2432
intro 2433
mp 1430 1625 1625
intro 2435
intro 2436
mp 1432 1625 2437
intro 2438
dne 2439
mp 1430 2434 2440
intro 2441
mp 1365 1625 1625
intro 2443
intro 2444
mp 1432 1625 2445
intro 2446
dne 2447
mp 1365 2442 2448
intro 2449
mp 1433 2450 1625
mp 2355 1625 2451
intro 2452
gen 2453
mp 1435 1625 2454
intro 2455
dne 2456
mp 2334 1625 2457
intro 2458
gen 2459
mp 1438 2325 2460
intro 2461
dne 2462
intro 2463
gen 2464
gen 2465
mp 1494 2235 2466
intro 2467
mp 1497 2234 2468
intro 2469
mp 2232 2233 2470
intro 2471
intro 2472
mp 1442 1625 1625
intro 2474
intro 2475
mp 1444 1625 2476
intro 2477
dne 2478
mp 1442 2473 2479
intro 2480
intro 2235
intro 2482
mp 1444 1625 2483
intro 2484
dne 2485
mp 1345 2481 2486
intro 2487
mp 1445 2488 1625
mp 1779 1625 2489
intro 2490
gen 2491
mp 1447 1625 2492
intro 2493
dne 2494
mp 1724 1625 2495
intro 2496
gen 2497
mp 1450 1625 2498
intro 2499
dne 2500
intro 2501
gen 2502
mp 1505 2164 2503
intro 2504
mp 240 1625 1625
+ 2046 1
= 2507 1279
imp 2508 89
all 2509
imp 2510 89
+ 1284 990
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2518 89
imp 2519 89
imp 1276 2520
imp 2521 89
imp 2522 89
imp 1194 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 1160 2532
imp 2533 89
imp 2534 89
imp 501 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
+ 1525 1
= 2544 1279
imp 2545 89
all 2546
imp 2547 89
+ 1284 1361
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 89
imp 1276 2557
imp 2558 89
imp 2559 89
imp 1194 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 1160 2569
imp 2570 89
imp 2571 89
imp 501 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 964 1595
all 2581
all 2582
imp 2583 2520
imp 2584 89
imp 2585 89
imp 1194 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 1579 2595
imp 2596 89
imp 2597 89
imp 1575 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
spec 2578 5 1625
spec 2601 1 1625
mp 1304 1850 1625
intro 2606
mp 1307 1866 2607
intro 2608
mp 1310 2605 2609
intro 2610
mp 2603 2604 2611
intro 2612
intro 2613
mp 1304 2614 1847
intro 2615
mp 1160 2616 1855
intro 2617
mp 1307 2618 1863
intro 2619
mp 501 2620 1871
intro 2621
mp 1310 1625 1625
intro 2623
intro 2624
mp 1312 1625 2625
intro 2626
dne 2627
mp 1310 2622 2628
intro 2629
mp 1257 1625 1625
intro 2631
intro 2632
mp 1312 1625 2633
intro 2634
dne 2635
mp 1257 2630 2636
intro 2637
mp 1313 1625 1625
intro 2639
intro 2640
mp 1315 1625 2641
intro 2642
dne 2643
mp 1313 2638 2644
intro 2645
mp 1253 1625 1625
intro 2647
intro 2648
mp 1315 1625 2649
intro 2650
dne 2651
mp 1253 2646 2652
intro 2653
mp 1316 2654 1625
mp 2580 1625 2655
intro 2656
gen 2657
mp 1318 1625 2658
intro 2659
dne 2660
mp 2543 1625 2661
intro 2662
gen 2663
mp 1321 2506 2664
intro 2665
dne 2666
mp 1328 1625 2667
intro 2668
refl 1
law 2670
subst 241 1 51 1625 2671
= 1144 1120
imp 2673 89
all 2674
imp 2675 89
* 5 1144
s 2677
+ 2678 1
= 2679 1219
imp 2680 89
all 2681
imp 2682 89
+ 1224 2677
= 137 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 1213 2691
imp 964 2692
all 2693
all 2694
= 230 1279
imp 2696 89
all 2697
imp 2698 89
+ 1284 51
= 17 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2699 2705
imp 2706 89
imp 2707 89
imp 2695 2708
imp 2709 89
imp 2710 89
imp 1194 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2676 2720
imp 2721 89
imp 2722 89
imp 1179 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 1276 2708
imp 2729 89
imp 2730 89
imp 1194 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 1160 2740
imp 2741 89
imp 2742 89
imp 501 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
spec 2749 1144 1625
imp 1198 2692
all 2751
all 2752
imp 2753 1237
imp 2754 89
imp 2755 89
imp 1194 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2676 2765
imp 2766 89
imp 2767 89
imp 1179 2768
imp 2769 89
spec 2726 0 1625
mp 1179 1625 1625
* 229 51
+ 2773 51
= 1144 2774
spec 2674 51 1625
= 1144 1
+ 51 1904
= 1 2774
= 2774 1
+ 1904 51
+ 1904 1
+ 51 278
= 2782 2783
+ 51 5
+ 2785 1
+ 51 8
= 2786 2787
all 2788
spec 23 51 1625
spec 2789 51 2790
spec 2784 51 2791
+ 1 51
= 2774 2793
= 2773 1
* 1904 51
= 2796 1
+ 330 330
= 2798 1
+ 51 330
= 2800 278
spec 56 51 1625
refl 2800
law 2803
subst 2801 330 51 2802 2804
+ 1 330
= 2798 2806
refl 2798
law 2808
subst 2807 330 51 2802 2809
subst 2799 2800 1904 2805 2810
* 1904 1
+ 55 55
= 2812 2813
* 2785 1
+ 55 59
= 2815 2816
all 2817
spec 80 51 1625
spec 2818 51 2819
spec 2814 51 2820
subst 2797 2798 1904 2811 2821
= 2773 52
refl 2773
law 2824
subst 2823 229 1904 1922 2825
subst 2795 2796 1904 2822 2826
refl 2774
law 2828
subst 2794 2773 1904 2827 2829
subst 2780 2781 2778 2792 2830
subst 2779 2774 2778 2831 2829
s 1904
= 1 2781
= 2781 1
+ 1904 0
s 2836
= 2837 203
add0 1904
law 2839
refl 2837
law 2841
subst 2838 2836 1904 2840 2842
addS 1904 0
law 2844
subst 2835 2837 2833 2843 2845
refl 2781
law 2847
subst 2834 2781 2833 2846 2848
= 1144 203
refl 1144
law 2851
subst 2850 229 1904 1922 2852
subst 2777 2833 2781 2849 2853
subst 2777 2781 2778 2792 2854
subst 2777 2778 2774 2832 2855
mp 2775 2776 2856
intro 2857
mp 2676 1625 2858
spec 1248 1144 1625
mp 2764 2859 2860
intro 2861
mp 2767 2772 2862
intro 2863
mp 2770 2771 2864
intro 2865
mp 2728 2750 2866
intro 2867
subst 1328 51 1 2672 2868
mp 1328 1625 2869
intro 2870
mp 240 2669 2871
intro 2872
dne 2873
intro 2874
gen 2875
mp 1330 2505 2876
intro 2877
= 51 1187
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 1185 2883
imp 2884 89
= 51 1206
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 1204 2890
imp 2891 89
* 5 137
s 2893
+ 2894 1
= 2895 1219
imp 2896 89
all 2897
imp 2898 89
+ 1224 2893
= 51 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 2892 2907
imp 1198 2908
all 2909
all 2910
imp 2885 89
imp 2911 2912
imp 2913 89
imp 2914 89
imp 2885 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
spec 1246 51 1625
s 330
= 230 2922
imp 2923 89
all 2924
imp 2925 89
* 1 2922
+ 2927 51
= 51 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2926 2933
imp 2934 89
* 178 51
s 2936
= 7 2937
imp 2938 89
all 2939
imp 2940 89
* 1 2937
+ 2942 5
= 51 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2941 2948
imp 2949 89
* 5 122
s 2951
+ 2952 1
* 1217 51
s 2954
= 2953 2955
imp 2956 89
all 2957
imp 2958 89
* 1 2955
+ 2960 2951
= 51 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
imp 2950 2968
imp 1198 2969
all 2970
all 2971
imp 2935 89
imp 2972 2973
imp 2974 89
imp 2975 89
imp 2935 2976
imp 2977 89
spec 2918 51 1625
+ 229 0
= 2980 2922
spec 2924 0 1625
= 2980 1
= 1 2922
= 2922 1
= 2922 203
refl 2922
law 2987
subst 2986 330 51 2802 2988
subst 2985 229 1904 1922 2989
subst 2984 2922 1904 2990 2988
+ 1 0
= 2980 2992
refl 2980
law 2994
subst 2993 229 1904 1922 2995
subst 2983 2836 1904 2840 2996
subst 2983 1904 2922 2991 2997
mp 2981 2982 2998
intro 2999
mp 2926 1625 3000
* 0 2922
+ 3002 51
= 51 3003
spec 2930 0 1625
= 1 3003
= 3003 1
+ 0 51
spec 3 51 1625
= 3003 2793
= 3002 1
* 0 1904
spec 49 1904 1625
= 3002 48
refl 3002
law 3015
subst 3014 2922 1904 2990 3016
subst 3011 3012 0 3013 3017
refl 3003
law 3019
subst 3010 3002 0 3018 3020
subst 3007 3008 51 3009 3021
subst 3006 3003 51 3022 3020
mp 3004 3005 3023
intro 3024
mp 2932 3001 3025
intro 3026
mp 2935 1625 3027
= 179 17
imp 3029 89
all 3030
imp 3031 89
spec 191 5 1625
= 2 17
imp 3034 89
all 3035
imp 3036 89
= 460 0
imp 3038 89
all 3039
imp 3040 89
= 460 5
imp 3042 89
all 3043
imp 3044 89
imp 107 3045
imp 3041 3046
= 415 17
imp 3048 89
all 3049
imp 3050 89
= 415 5
imp 3052 89
all 3053
imp 3054 89
imp 118 3055
imp 3051 3056
all 3057
spec 135 6 1625
spec 3058 0 3059
spec 3047 5 3060
mp 1198 3061 1625
spec 107 5 1625
mp 3037 3062 3063
mp 3032 3033 3064
intro 3065
dne 3066
intro 3067
intro 3068
gen 3069
gen 3070
mp 2972 1625 3071
mp 2935 3072 3027
intro 3073
mp 2975 3028 3074
intro 3075
mp 2978 2979 3076
intro 3077
mp 2920 2921 3078
intro 3079
gen 3080
mp 1249 2878 3081
intro 3082
imp 1172 89
imp 247 3084
imp 3085 89
imp 3086 89
all 3087
= 1144 51
imp 3089 89
spec 527 1144 1625
= 51 1144
= 51 1
imp 3093 89
imp 234 3094
spec 199 51 1625
spec 3095 1144 3096
+ 229 51
= 3098 1144
spec 1166 51 1625
= 3098 1
subst 1173 1144 2778 2855 2852
= 3098 2793
refl 3098
law 3104
subst 3103 229 1904 1922 3105
subst 3101 2781 2778 2792 3106
subst 3101 2778 1144 3102 3107
mp 3099 3100 3108
intro 3109
mp 1168 3097 3110
subst 1173 1144 51 1625 2852
mp 3092 3111 3112
intro 3113
mp 3090 3091 3114
= 8 1144
imp 3116 89
all 3117
imp 3118 89
spec 224 1 1625
spec 223 1144 3120
= 1144 0
imp 3122 89
spec 292 1 1625
spec 291 1144 3124
mp 1172 3125 1625
= 0 1144
= 278 1144
imp 3128 89
all 3129
imp 3130 89
= 0 1
imp 3132 89
imp 282 3133
spec 199 0 1625
spec 3134 1144 3135
+ 51 229
= 3137 1144
spec 3129 229 1625
= 3137 1
= 3137 278
refl 3137
law 3142
subst 3141 229 1904 1922 3143
subst 3140 2778 1144 3102 3144
mp 3138 3139 3145
intro 3146
mp 3131 3136 3147
subst 1173 1144 0 1625 2852
mp 3127 3148 3149
intro 3150
mp 3123 3126 3151
mp 3119 3121 3152
spec 1155 1 1625
mp 247 3154 1625
mp 1150 1625 1625
intro 3156
intro 3157
mp 1153 3155 3158
intro 3159
dne 3160
spec 1163 1 1625
spec 1162 1144 3162
mp 2676 3163 2858
mp 1172 3164 1625
mp 1124 3161 3165
mp 1149 3153 3166
subst 247 1 1144 3167 1625
intro 3168
mp 1172 1625 1625
intro 3170
intro 3171
mp 3085 1625 3172
intro 3173
dne 3174
mp 1172 3169 3175
intro 3176
mp 247 1625 1625
intro 3178
intro 3179
mp 3085 1625 3180
intro 3181
dne 3182
mp 247 3177 3183
intro 3184
mp 3086 3185 1625
mp 1179 1625 3186
intro 3187
gen 3188
mp 3088 3115 3189
intro 3190
dne 3191
mp 1179 3083 3192
intro 3193
= 17 674
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3199 1160
imp 1160 3199
imp 3201 89
imp 3200 3202
spec 1129 5 1625
mp 3200 1625 1625
intro 3205
intro 3206
mp 3203 3204 3207
intro 3208
dne 3209
spec 1132 1 1625
mp 1124 3211 1625
= 657 17
imp 3213 89
all 3214
imp 3215 89
= 657 122
imp 3217 89
all 3218
imp 3219 89
imp 318 682
imp 3220 3221
imp 271 682
imp 3216 3223
all 3224
spec 322 229 1625
spec 3225 5 3226
spec 3222 1 3227
imp 3198 3216
imp 3216 3198
imp 3230 89
imp 3229 3231
spec 687 5 1625
mp 3229 1625 1625
intro 3234
intro 3235
mp 3232 3233 3236
intro 3237
dne 3238
mp 3198 3239 1625
mp 3216 3228 3240
mp 271 3241 1625
mp 682 3212 3242
intro 3243
mp 3199 3210 3244
intro 3245
intro 3246
gen 3247
gen 3248
mp 1164 3194 3249
intro 3250
= 229 1
imp 3252 89
imp 3253 1149
imp 234 3254
spec 220 229 1625
spec 3255 1 3256
mp 234 1625 1625
intro 3258
intro 3259
mp 246 1625 3260
intro 3261
dne 3262
mp 234 3257 3263
spec 1138 1 1625
spec 1137 1 3265
mp 1124 3266 1625
spec 92 1 1625
mp 92 3267 3268
subst 515 229 1 1625 1924
mp 515 3269 3270
intro 3271
mp 3253 3264 3272
intro 3273
mp 1150 1625 3274
spec 1142 1 1625
mp 247 3276 1625
imp 1149 3253
spec 199 229 1625
spec 3278 1 3279
mp 1149 3280 1625
subst 241 1 229 1625 2671
mp 3252 3281 3282
intro 3283
mp 1140 3277 3284
intro 3285
mp 1151 3275 3286
intro 3287
intro 3288
gen 3289
mp 1156 3251 3290
intro 3291
spec 1129 1 1625
mp 1125 1625 1625
intro 3294
intro 3295
mp 1128 3293 3296
intro 3297
dne 3298
= 229 51
imp 3300 89
mp 244 1625 1625
intro 3302
intro 3303
mp 246 1625 3304
intro 3305
dne 3306
spec 243 229 3307
spec 687 1 1625
mp 683 1625 1625
intro 3310
intro 3311
mp 686 3309 3312
intro 3313
dne 3314
mp 678 3315 1625
mp 682 3308 3316
= 51 229
spec 3095 229 3096
mp 510 1625 1625
intro 3320
intro 3321
mp 520 1625 3322
intro 3323
dne 3324
mp 510 3319 3325
subst 515 229 51 1625 1924
mp 3318 3326 3327
intro 3328
mp 3301 3317 3329
subst 515 229 1 3330 1924
mp 515 1625 3331
intro 3332
mp 1096 3299 3333
intro 3334
intro 3335
gen 3336
mp 1143 3292 3337
intro 3338
subst 238 5 229 1625 1625
mp 682 3212 3340
intro 3341
intro 3342
intro 3343
gen 3344
gen 3345
mp 1139 3339 3346
intro 3347
mp 1126 1625 1625
intro 3349
intro 3350
mp 1128 3293 3351
intro 3352
dne 3353
mp 1124 3354 1625
mp 684 1625 1625
intro 3356
intro 3357
mp 686 3309 3358
intro 3359
dne 3360
mp 682 3361 1625
mp 678 3355 3362
intro 3363
intro 3364
gen 3365
mp 1133 3348 3366
intro 3367
imp 647 201
+ 1105 1
= 3370 17
imp 3371 89
imp 656 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 652 3377
imp 3378 89
imp 3369 3379
imp 3380 89
imp 3381 89
all 3382
spec 608 1 1625
spec 607 229 3384
imp 647 495
= 658 122
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 656 3391
imp 3392 89
imp 652 3393
imp 3394 89
imp 3386 3395
imp 3396 89
imp 3397 89
all 3398
imp 1080 89
all 3400
imp 3401 89
spec 645 5 1625
spec 3402 229 3403
= 17 1106
spec 1577 5 1625
* 229 17
+ 3407 51
= 1 3408
= 3408 1
imp 647 272
+ 3407 1
= 3412 122
imp 3413 89
imp 656 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 652 3419
imp 3420 89
imp 3411 3421
imp 3422 89
imp 647 572
* 229 122
+ 3425 1
= 3426 137
imp 3427 89
imp 656 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 652 3433
imp 3434 89
imp 3424 3435
imp 3436 89
imp 647 610
= 658 137
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 656 3443
imp 3444 89
imp 652 3445
imp 3446 89
imp 3438 3447
imp 3448 89
imp 3449 3413
imp 3437 3450
= 3412 745
imp 3452 89
imp 656 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 652 3458
imp 3459 89
imp 3411 3460
imp 3461 89
imp 647 1788
= 658 745
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 656 3468
imp 3469 89
imp 652 3470
imp 3471 89
imp 3463 3472
imp 3473 89
= 3370 137
imp 3474 3475
imp 3462 3476
all 3477
= 583 990
imp 3479 89
imp 581 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 577 3485
imp 3486 89
imp 573 3487
imp 3488 89
= 1 745
imp 572 3490
= 612 990
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 557 3496
imp 3497 89
imp 577 3498
imp 3499 89
imp 3491 3500
imp 3501 89
= 558 745
imp 3502 3503
imp 3489 3504
all 3505
all 3506
spec 809 17 1625
spec 3507 229 3508
spec 3478 5 3509
spec 3451 1 3510
mp 3423 3511 1625
mp 3397 3512 1625
= 3408 3412
imp 3449 239
= 122 674
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3515
imp 3520 3521
imp 3521 3520
imp 3523 89
imp 3522 3524
spec 1103 17 1625
mp 3522 1625 1625
intro 3527
intro 3528
mp 3525 3526 3529
intro 3530
dne 3531
mp 3520 3532 1625
spec 3515 1 3533
mp 3397 3534 1625
subst 241 1 51 3535 2671
refl 1106
law 3537
subst 3514 51 1 3536 3538
subst 3410 3370 17 3513 3539
subst 3409 1106 17 3540 3538
mp 3405 3406 3541
intro 3542
mp 1579 1625 3543
intro 3544
gen 3545
mp 3399 3404 3546
intro 3547
dne 3548
mp 1160 1625 3549
intro 3550
gen 3551
mp 3383 3385 3552
intro 3553
dne 3554
intro 3555
mp 1125 1625 3556
refl 5
law 3558
subst 495 5 1120 1625 3559
spec 1118 1 1625
subst 1096 1120 5 3560 3561
mp 3199 1625 3562
intro 3563
gen 3564
mp 1123 1625 3565
intro 3566
dne 3567
intro 3568
mp 1126 3557 3569
intro 3570
gen 3571
mp 1130 3368 3572
intro 3573
spec 1112 1 1625
imp 1117 1111
imp 1111 1117
imp 3577 89
imp 3576 3578
spec 687 1120 1625
mp 3576 1625 1625
intro 3581
intro 3582
mp 3579 3580 3583
intro 3584
dne 3585
mp 1117 3586 1625
mp 1111 3575 3587
intro 3588
gen 3589
mp 1119 3574 3590
intro 3591
= 657 3408
imp 3593 89
spec 1109 5 1625
spec 3594 1 3595
mp 1107 3596 1625
mp 89 1625 3597
intro 3598
gen 3599
mp 1109 1625 3600
intro 3601
dne 3602
intro 3603
gen 3604
mp 1113 3592 3605
intro 3606
imp 214 89
s 3408
+ 3609 1
= 3610 3408
imp 3611 89
all 3612
imp 3613 89
spec 191 1106 1625
+ 3408 1
= 3616 3408
imp 3617 89
all 3618
imp 3619 89
+ 3425 51
s 3621
+ 3622 1
= 3623 3621
imp 3624 89
all 3625
imp 3626 89
+ 3621 1
= 3628 5
imp 3629 89
all 3630
imp 3631 89
= 3623 5
imp 3633 89
all 3634
imp 3635 89
imp 3632 3636
imp 3627 3637
* 229 137
+ 3639 51
s 3640
+ 3641 1
= 3642 17
imp 3643 89
all 3644
imp 3645 89
= 3642 5
imp 3647 89
all 3648
imp 3649 89
imp 118 3650
imp 3646 3651
all 3652
s 1106
spec 135 3654 1625
spec 3653 1106 3655
spec 3638 1106 3656
* 229 178
+ 3658 1
= 3659 3408
imp 3660 89
all 3661
imp 3662 89
= 3610 3658
imp 3664 89
all 3665
imp 3666 89
* 229 374
= 3623 3668
imp 3669 89
all 3670
imp 3671 89
+ 3668 1
= 3673 5
imp 3674 89
all 3675
imp 3676 89
imp 3677 3636
imp 3672 3678
* 229 6
spec 3653 3680 3655
spec 3679 1106 3681
= 3654 3680
= 3609 1
imp 3684 3636
spec 120 3654 1625
spec 3685 3680 3686
+ 5 5
+ 51 3688
+ 51 3689
= 1 3658
= 3658 1
* 1904 2785
+ 51 17
* 1904 3694
= 3695 1
+ 2785 2785
+ 3694 3694
= 3698 1
+ 5 2785
+ 51 3700
+ 17 3694
+ 51 3702
= 3703 278
+ 17 278
+ 51 25
= 3705 3706
+ 122 8
+ 5 123
= 3708 3709
all 3710
spec 34 5 1625
spec 3711 51 3712
spec 3707 5 3713
refl 3701
law 3715
subst 3704 3700 3689 3714 3716
+ 3694 1
= 3718 3706
spec 2789 5 2790
spec 3719 2785 3720
subst 3699 3701 3690 3717 3721
* 51 2785
+ 3723 3723
* 51 3694
+ 3725 3725
= 3726 1
+ 2785 3723
+ 3694 3725
= 3729 3718
= 3725 1
+ 330 1180
* 51 17
+ 330 3733
= 3734 1
+ 51 1180
+ 51 3733
= 3737 278
spec 56 5 1625
refl 3736
law 3740
subst 3738 1180 5 3739 3741
+ 1 3733
= 3734 3743
refl 3732
law 3745
subst 3744 330 51 2802 3746
subst 3735 3736 2785 3742 3747
* 51 278
+ 330 55
= 3749 3750
* 51 8
+ 1180 55
= 3752 3753
all 3754
spec 74 51 1625
spec 3755 51 3756
spec 3751 5 3757
subst 3731 3732 2785 3748 3758
refl 3728
law 3760
subst 3730 3723 2785 3759 3761
+ 1 3725
= 3726 3763
refl 3724
law 3765
subst 3764 3723 2785 3759 3766
subst 3727 3728 3697 3762 3767
spec 2814 2785 2820
subst 3696 3724 3697 3768 3769
subst 3696 3697 3690 3722 3770
* 1904 6
* 1904 178
= 3773 2812
= 178 1
+ 5 51
= 25 42
spec 15 5 1625
spec 3777 51 3778
+ 17 51
= 1 3780
= 3780 1
+ 5 0
s 3783
+ 17 0
s 3785
= 3786 203
add0 5
law 3788
refl 3784
law 3790
subst 3787 3783 5 3789 3791
addS 5 0
law 3793
subst 3782 3784 6 3792 3794
refl 3776
law 3796
subst 3781 3776 6 3795 3797
subst 3775 3776 2785 3779 3798
refl 3772
law 3800
subst 3774 6 2785 3799 3801
* 1 178
= 3658 3803
refl 3680
law 3805
subst 3804 229 1904 1922 3806
subst 3692 3772 3693 3802 3807
subst 3692 3693 3690 3771 3808
subst 3691 3680 3690 3809 3806
+ 3689 51
+ 17 17
+ 51 3812
+ 3813 51
= 3814 1
+ 3688 51
+ 51 3816
+ 3812 51
+ 51 3818
= 3819 278
= 3818 1
+ 5 3776
+ 17 3780
= 3823 25
refl 3822
law 3825
subst 3824 3776 2785 3779 3826
+ 3812 1
+ 17 25
= 3828 3829
= 169 3708
all 3831
spec 23 5 1625
spec 3832 5 3833
spec 3830 51 3834
subst 3821 3822 3700 3827 3835
subst 3821 3700 3689 3714 3836
refl 3817
law 3838
subst 3820 3816 3689 3837 3839
+ 3813 1
+ 51 3828
= 3841 3842
spec 2789 3688 2790
spec 3843 51 3844
subst 3815 3817 3690 3840 3845
s 3689
= 1 3814
+ 3689 0
s 3849
+ 3813 0
s 3851
= 3852 203
add0 3689
law 3854
refl 3850
law 3856
subst 3853 3849 3689 3855 3857
addS 3689 0
law 3859
subst 3815 3850 3847 3858 3860
refl 3811
law 3862
subst 3848 3811 3847 3861 3863
= 3609 203
= 3408 2793
= 3407 1
* 1904 5
* 1904 17
= 3869 1
+ 1180 1180
+ 3733 3733
= 3872 1
+ 5 1180
+ 17 3733
= 3875 25
refl 3874
law 3877
subst 3876 1180 5 3739 3878
= 3872 3743
refl 3871
law 3881
subst 3880 1180 5 3739 3882
subst 3873 3874 3688 3879 3883
spec 2814 5 2820
subst 3870 3871 3688 3884 3885
* 1 17
= 3407 3887
refl 1105
law 3889
subst 3888 229 1904 1922 3890
subst 3867 3868 3688 3886 3891
subst 3866 1105 3688 3892 3538
subst 3410 3816 3689 3837 3893
refl 3654
law 3895
subst 3865 1106 3689 3894 3896
subst 3684 3847 3811 3864 3897
subst 3684 3811 3690 3846 3898
subst 3684 3690 3680 3810 3899
mp 3683 3687 3900
mp 3667 3682 3901
= 3370 3408
imp 3903 89
all 3904
imp 3905 89
= 3659 1105
imp 3907 89
all 3908
imp 3909 89
= 3673 3407
imp 3911 89
all 3912
imp 3913 89
= 3412 5
imp 3915 89
all 3916
imp 3917 89
imp 3918 3677
imp 3914 3919
* 229 414
+ 3921 1
= 3922 17
imp 3923 89
all 3924
imp 3925 89
= 3922 5
imp 3927 89
all 3928
imp 3929 89
imp 118 3930
imp 3926 3931
all 3932
spec 135 3680 1625
spec 3933 657 3934
spec 3920 1106 3935
= 3673 1105
imp 3937 89
all 3938
imp 3939 89
imp 3045 3940
imp 510 3941
= 3412 1105
imp 3943 89
all 3944
imp 3945 89
imp 118 3946
imp 510 3947
all 3948
= 3412 158
imp 3950 89
all 3951
imp 3952 89
imp 118 3953
imp 1565 3954
all 3955
all 3956
spec 167 229 1625
spec 3957 229 3958
spec 3949 6 3959
spec 3942 1 3960
spec 102 229 1625
mp 510 3961 3962
spec 339 1 1625
spec 338 5 3964
mp 3608 3965 1625
mp 196 3963 3966
mp 3910 3936 3967
= 1105 1
imp 3969 3918
spec 120 657 1625
spec 3970 1106 3971
mp 1107 3972 1625
mp 3906 3968 3973
mp 3663 3902 3974
mp 3614 3657 3975
spec 102 1106 1625
mp 3620 3976 3977
mp 3614 3615 3978
mp 89 1625 3979
intro 3980
s 3407
+ 3982 1
= 3983 3407
imp 3984 89
all 3985
imp 3986 89
spec 191 1105 1625
= 3412 3407
imp 3989 89
all 3990
imp 3991 89
s 3425
+ 3993 1
= 3994 3425
imp 3995 89
all 3996
imp 3997 89
= 3426 5
imp 3999 89
all 4000
imp 4001 89
= 3994 5
imp 4003 89
all 4004
imp 4005 89
imp 4002 4006
imp 3998 4007
s 3639
+ 4009 1
= 4010 17
imp 4011 89
all 4012
imp 4013 89
= 4010 5
imp 4015 89
all 4016
imp 4017 89
imp 118 4018
imp 4014 4019
all 4020
s 1105
spec 135 4022 1625
spec 4021 1105 4023
spec 4008 1105 4024
= 3370 3407
imp 4026 89
all 4027
imp 4028 89
= 3983 1105
imp 4030 89
all 4031
imp 4032 89
= 3994 3407
imp 4034 89
all 4035
imp 4036 89
imp 3918 4006
imp 4037 4038
spec 4021 657 4023
spec 4039 1105 4040
= 4022 657
= 3982 1
imp 4043 4006
spec 120 4022 1625
spec 4044 657 4045
= 1 1105
refl 657
law 4048
subst 4047 657 1106 1625 4049
subst 3409 1106 3689 3894 3538
s 3688
= 1 3818
+ 3688 0
s 4054
+ 3812 0
s 4056
= 4057 203
add0 3688
law 4059
refl 4055
law 4061
subst 4058 4054 3688 4060 4062
addS 3688 0
law 4064
subst 3821 4055 4052 4063 4065
refl 3816
law 4067
subst 4053 3816 4052 4066 4068
= 3982 203
refl 4022
law 4071
subst 4070 1105 3688 3892 4072
subst 4043 4052 3816 4069 4073
subst 4043 3816 3689 3837 4074
subst 4043 3689 1106 4051 4075
subst 4043 1106 657 4050 4076
mp 4042 4046 4077
mp 4033 4041 4078
spec 3949 1 3959
spec 3948 5 4080
mp 510 4081 3962
mp 214 4082 1625
mp 4029 4079 4083
mp 3987 4025 4084
spec 102 1105 1625
mp 3992 4085 4086
mp 3987 3988 4087
mp 89 1625 4088
intro 4089
mp 3608 3981 4090
intro 4091
dne 4092
intro 4093
gen 4094
gen 4095
mp 1110 3607 4096
intro 4097
imp 3397 670
spec 672 5 1625
spec 4099 1 4100
mp 669 4101 1625
mp 3230 1625 1625
intro 4103
intro 4104
mp 3232 3233 4105
intro 4106
dne 4107
imp 201 3216
imp 3216 201
imp 4110 89
imp 4109 4111
imp 201 3220
imp 3220 201
imp 4114 89
imp 4113 4115
imp 4116 89
imp 3397 4117
= 70 137
imp 4119 89
all 4120
imp 4121 89
imp 201 4122
imp 4122 201
imp 4124 89
imp 4123 4125
imp 4126 89
imp 1080 4127
all 4128
spec 1058 5 1625
spec 4129 229 4130
spec 4118 1 4131
mp 669 4132 1625
mp 4109 1625 1625
intro 4134
intro 4135
mp 4112 4133 4136
intro 4137
dne 4138
mp 201 4139 1625
mp 3216 4108 4140
mp 3198 1625 4141
intro 4142
mp 202 4102 4143
intro 4144
gen 4145
intro 4146
mp 1099 1625 4147
imp 669 89
all 4149
spec 645 1 1625
spec 644 229 4151
= 0 51
= 278 51
imp 4154 89
all 4155
imp 4156 89
spec 3134 51 3135
spec 534 0 1625
mp 4157 4158 4159
imp 3397 239
spec 4161 1 1625
mp 669 4162 1625
imp 3397 201
all 4164
imp 3198 4165
imp 4165 3198
imp 4167 89
imp 4166 4168
spec 1094 5 1625
mp 4166 1625 1625
intro 4171
intro 4172
mp 4169 4170 4173
intro 4174
dne 4175
mp 3198 4176 1625
spec 4164 1 4177
mp 669 4178 1625
subst 241 1 0 4179 2671
subst 3132 1 51 4163 4180
mp 4153 4160 4181
mp 89 1625 4182
intro 4183
gen 4184
mp 4150 4152 4185
intro 4186
dne 4187
intro 4188
intro 4189
mp 1100 4148 4190
intro 4191
gen 4192
mp 1104 4098 4193
intro 4194
+ 17 1105
+ 0 657
= 4196 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
+ 122 69
+ 0 70
= 4205 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 641 201
all 4214
imp 282 4215
imp 4213 4216
spec 1086 1 1625
spec 1085 0 4218
spec 4217 229 4219
imp 682 4204
spec 856 229 1625
spec 4221 1 4222
mp 682 4223 3316
mp 4204 4220 4224
mp 652 4225 1927
intro 4226
mp 1090 1625 4227
imp 4204 682
spec 719 229 1625
spec 4229 1 4230
+ 122 1105
= 4232 4197
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
+ 137 1105
+ 17 657
= 4240 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
spec 4164 1 1625
mp 669 4249 1625
+ 122 657
= 4196 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
= 4232 4241
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 4258
all 4266
spec 743 229 1625
spec 4267 1 4268
spec 4266 5 4269
+ 137 657
= 4196 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 3397 4278
+ 745 310
= 709 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 1080 4287
all 4288
spec 821 5 1625
spec 4289 229 4290
spec 4279 1 4291
mp 669 4292 1625
mp 4258 4270 4293
subst 4248 1 0 4250 4294
mp 4239 1625 4295
intro 4296
gen 4297
mp 4150 4152 4298
intro 4299
dne 4300
mp 4204 4231 4301
mp 682 3361 4302
intro 4303
mp 1091 4228 4304
intro 4305
gen 4306
mp 1095 4195 4307
intro 4308
= 460 17
imp 4310 89
all 4311
imp 4312 89
imp 581 114
imp 1652 4314
imp 913 4315
all 4316
spec 903 5 1625
spec 4317 1 4318
spec 901 17 4319
+ 745 158
= 4321 811
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
+ 990 723
= 722 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
+ 990 721
= 4337 724
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 731
imp 4336 4345
+ 137 991
+ 122 993
= 4347 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
+ 122 991
+ 17 993
= 4356 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
= 4347 4357
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4364 4371
imp 4355 4372
all 4373
all 4374
spec 925 5 1625
spec 4375 1 4376
spec 923 122 4377
spec 4346 17 4378
imp 572 1788
= 612 745
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 557 4385
imp 4386 89
imp 577 4387
imp 4388 89
imp 4380 4389
imp 4390 89
= 732 4329
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4391 4398
imp 272 3490
= 630 990
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 297 4405
imp 4406 89
imp 423 4407
imp 4408 89
imp 4400 4409
imp 4410 89
+ 1361 310
= 709 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4411 4419
all 4420
spec 821 122 1625
spec 4421 5 4422
spec 4399 1 4423
mp 1080 4424 1625
mp 4287 4379 4425
mp 4328 4426 1625
mp 818 4320 4427
mp 1077 1625 1625
intro 4429
intro 4430
mp 1079 1625 4431
intro 4432
dne 4433
= 278 374
imp 4435 89
all 4436
imp 4437 89
= 278 414
imp 4439 89
all 4440
imp 4441 89
imp 3055 282
imp 4442 4443
spec 1900 178 1901
spec 4444 5 4445
= 2 122
imp 4447 89
all 4448
imp 4449 89
imp 107 534
spec 185 0 1625
spec 4451 17 4452
spec 107 17 1625
mp 4450 4453 4454
mp 4438 4446 4455
mp 4313 4456 1625
mp 423 4434 4457
mp 297 1625 1625
intro 4459
intro 4460
mp 1075 4458 4461
intro 4462
dne 4463
mp 297 4428 4464
mp 4313 4465 1625
intro 4466
gen 4467
intro 4468
intro 4469
gen 4470
gen 4471
gen 4472
mp 1087 4309 4473
intro 4474
+ 137 158
= 4476 710
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
+ 0 723
= 732 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 318
spec 719 5 1625
spec 4492 17 4493
+ 745 721
= 4495 724
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
+ 17 824
= 4503 837
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 913 4510
all 4511
spec 743 5 1625
spec 4512 1 4513
spec 741 17 4514
+ 745 723
= 732 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 623 4523
imp 272 1788
= 630 745
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 297 4530
imp 4531 89
imp 423 4532
imp 4533 89
imp 4525 4534
imp 4535 89
+ 990 310
= 709 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4536 4544
all 4545
spec 821 17 1625
spec 4546 5 4547
spec 4524 1 4548
mp 641 4549 1625
mp 818 4515 4550
subst 4502 1 0 1625 4551
mp 4483 4494 4552
intro 4553
mp 1051 1625 4554
imp 572 201
= 612 0
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 557 4561
imp 4562 89
imp 577 4563
imp 4564 89
imp 4556 4565
imp 4566 89
imp 4567 89
all 4568
imp 1043 89
all 4570
imp 4571 89
spec 645 0 1625
spec 4572 5 4573
= 122 0
imp 4575 201
= 278 137
imp 4577 89
all 4578
imp 4579 89
+ 723 5
= 4581 0
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 581 4586
imp 4587 89
imp 4580 4588
imp 4589 89
imp 4576 4590
imp 4591 89
imp 4592 201
spec 1045 17 1625
spec 4593 1 4594
mp 4567 4595 1625
= 4495 4484
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 114
imp 114 4603
imp 4605 89
imp 4604 4606
= 17 137
imp 4575 4608
+ 723 122
= 4610 745
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 2168 4615
imp 4616 89
imp 4580 4617
imp 4618 89
imp 4609 4619
imp 4620 89
+ 990 824
+ 0 827
= 4622 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 786
imp 786 4630
imp 4632 89
imp 4631 4633
imp 4634 89
imp 4592 4635
imp 4621 4636
= 5 745
imp 954 4638
= 965 990
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 964 4644
imp 4645 89
imp 960 4646
imp 4647 89
imp 4639 4648
imp 4649 89
imp 954 201
= 978 0
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 779 4656
imp 4657 89
imp 960 4658
imp 4659 89
imp 4651 4660
imp 4661 89
+ 1361 991
+ 0 993
= 4663 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 114
imp 114 4671
imp 4673 89
imp 4672 4674
imp 4675 89
imp 4662 4676
imp 4650 4677
all 4678
= 745 0
= 5 990
imp 4680 4681
= 278 990
imp 4683 89
all 4684
imp 4685 89
+ 993 17
= 4687 1361
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 1369 4692
imp 4693 89
imp 4686 4694
imp 4695 89
imp 4682 4696
imp 4697 89
imp 4680 495
+ 993 5
= 4700 122
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 1671 4705
imp 4706 89
imp 4686 4707
imp 4708 89
imp 4699 4709
imp 4710 89
+ 1416 1672
+ 137 1674
= 4712 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 114
imp 114 4720
imp 4722 89
imp 4721 4723
imp 4724 89
imp 4711 4725
imp 4698 4726
all 4727
all 4728
= 990 0
imp 4730 955
= 278 1361
imp 4732 89
all 4733
imp 4734 89
+ 1674 17
= 4736 137
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 1365 4741
imp 4742 89
imp 4735 4743
imp 4744 89
imp 4731 4745
imp 4746 89
imp 4730 495
+ 1674 5
= 4749 122
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 1728 4754
imp 4755 89
imp 4735 4756
imp 4757 89
imp 4748 4758
imp 4759 89
+ 745 1417
+ 137 1419
= 4761 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 114
imp 114 4769
imp 4771 89
imp 4770 4772
imp 4773 89
imp 4760 4774
imp 4747 4775
all 4776
all 4777
all 4778
spec 1012 17 1625
spec 4779 122 4780
spec 4729 0 4781
spec 4679 5 4782
spec 4637 1 4783
mp 1026 4784 1625
mp 4567 4785 1625
mp 4604 1625 1625
intro 4787
intro 4788
mp 4607 4786 4789
intro 4790
dne 4791
= 310 137
imp 4793 89
all 4794
imp 4795 89
= 723 5
imp 4797 89
all 4798
imp 4799 89
= 4503 4623
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4800 4807
spec 856 17 1625
spec 4808 122 4809
mp 4796 4810 1625
mp 4603 4792 4811
subst 786 1 0 4596 4812
mp 272 1625 4813
intro 4814
gen 4815
mp 4569 4574 4816
intro 4817
dne 4818
intro 4819
mp 1052 4555 4820
intro 4821
intro 4822
gen 4823
gen 4824
gen 4825
mp 1059 4475 4826
intro 4827
= 0 0
imp 272 4829
+ 70 0
= 4831 0
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 423 4836
imp 4837 89
imp 423 4838
imp 4839 89
imp 4830 4840
imp 4841 89
= 1015 0
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 898 4847
imp 4848 89
imp 577 4849
imp 4850 89
imp 573 4851
imp 4852 89
imp 4567 114
imp 4853 4854
imp 4575 272
+ 723 17
= 4857 0
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 1652 4862
imp 4863 89
imp 4580 4864
imp 4865 89
imp 4856 4866
imp 4867 89
imp 4592 114
imp 4868 4869
all 4870
all 4855
all 4872
spec 1031 0 1625
spec 4873 5 4874
spec 4871 1 4875
spec 4855 0 4876
mp 1043 4877 1625
refl 0
law 4879
intro 4880
mp 4830 1625 4881
mp 423 1625 1625
* 5 0
+ 4884 0
= 4885 0
spec 4833 0 1625
* 17 0
+ 4888 0
= 4889 1
+ 0 0
add0 0
law 4892
= 4889 2992
mul0 5
law 4895
refl 4885
law 4897
subst 4894 4884 0 4896 4898
subst 4890 4891 0 4893 4899
mp 4886 4887 4900
intro 4901
mp 4835 4883 4902
intro 4903
intro 4904
mp 4839 4882 4905
intro 4906
mp 4842 4878 4907
intro 4908
gen 4909
gen 4910
mp 1046 4828 4911
intro 4912
imp 572 89
imp 2168 1017
imp 4915 89
= 4857 745
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 1652 4921
imp 4922 89
= 122 17
imp 769 4918
imp 4925 89
imp 4924 89
imp 114 4927
= 415 745
imp 4929 89
all 4930
imp 4931 89
+ 721 122
= 4933 745
imp 4934 89
imp 4932 4935
imp 4936 89
= 1277 990
imp 4938 89
all 4939
imp 4940 89
* 745 17
+ 4942 137
= 4943 990
imp 4944 89
imp 4941 4945
imp 4946 89
+ 824 1
= 4948 990
imp 4949 89
imp 1671 4950
imp 4951 89
= 137 1
imp 4953 89
imp 37 4954
imp 4955 89
imp 4952 4956
imp 4947 4957
= 2507 1361
imp 4959 89
all 4960
imp 4961 89
* 990 122
+ 4963 745
= 4964 1361
imp 4965 89
imp 4962 4966
imp 4967 89
+ 991 1
= 4969 1361
imp 4970 89
imp 1728 4971
imp 4972 89
= 745 1
imp 4974 89
imp 785 4975
imp 4976 89
imp 4973 4977
imp 4968 4978
all 4979
= 460 1416
imp 4981 89
all 4982
imp 4983 89
* 1361 137
+ 4985 17
= 4986 1416
imp 4987 89
imp 4984 4988
imp 4989 89
= 7 1416
imp 4991 89
all 4992
imp 4993 89
+ 1672 1
= 4995 1416
imp 4996 89
imp 4994 4997
imp 4998 89
= 137 5
imp 5000 787
imp 5001 89
imp 4999 5002
imp 4990 5003
all 5004
all 5005
= 460 1452
imp 5007 89
all 5008
imp 5009 89
* 1416 122
+ 5011 17
= 5012 1452
imp 5013 89
imp 5010 5014
imp 5015 89
= 7 1452
imp 5017 89
all 5018
imp 5019 89
+ 1417 1
= 5021 1452
imp 5022 89
imp 5020 5023
imp 5024 89
imp 5025 789
imp 5016 5026
all 5027
all 5028
all 5029
= 771 1370
imp 5031 89
imp 769 5032
imp 5033 89
= 780 1370
imp 5035 89
imp 779 5036
imp 5037 89
imp 5038 789
imp 5034 5039
all 5040
all 5041
all 5042
all 5043
spec 796 745 1625
spec 5044 137 5045
spec 5030 5 5046
spec 5006 122 5047
spec 4980 1 5048
spec 4958 17 5049
mp 4937 5050 1625
mp 4926 5051 1625
mp 4924 1625 1625
intro 5053
intro 5054
mp 4928 5052 5055
intro 5056
dne 5057
intro 5058
mp 769 1625 1625
mp 4917 5060 1625
intro 5061
mp 4926 5059 5062
mp 4924 1625 5063
intro 5064
gen 5065
mp 4919 1625 5066
intro 5067
dne 5068
intro 5069
mp 4920 1625 1625
intro 5071
intro 5072
mp 4922 1625 5073
intro 5074
dne 5075
mp 4920 5070 5076
intro 5077
mp 1652 1625 1625
intro 5079
intro 5080
mp 4922 1625 5081
intro 5082
dne 5083
mp 1652 5078 5084
intro 5085
= 5 137
imp 4575 5087
imp 4580 4923
imp 5089 89
imp 5088 5090
mp 5089 1625 1625
intro 5092
intro 5093
mp 5091 1625 5094
intro 5095
dne 5096
= 0 122
imp 5098 89
= 2 137
imp 5100 89
all 5101
imp 5102 89
imp 3133 282
imp 107 5104
spec 220 0 1625
spec 5105 122 5106
spec 107 122 1625
mp 5103 5107 5108
subst 201 0 122 1625 4880
mp 4575 1625 5110
intro 5111
mp 5099 5109 5112
mp 4580 5097 5113
mp 4923 5086 5114
intro 5115
mp 2168 1625 1625
mp 1016 5117 1625
intro 5118
mp 4916 5116 5119
mp 37 1625 5120
intro 5121
gen 5122
mp 1018 1625 5123
intro 5124
dne 5125
intro 5126
mp 1019 1625 1625
intro 5128
intro 5129
mp 1021 1625 5130
intro 5131
dne 5132
mp 1019 5127 5133
intro 5134
mp 898 1625 1625
intro 5136
intro 5137
mp 1021 1625 5138
intro 5139
dne 5140
mp 898 5135 5141
intro 5142
mp 1023 1625 1625
intro 5144
intro 5145
mp 1025 1625 5146
intro 5147
dne 5148
= 0 17
imp 5150 89
spec 5105 17 5106
mp 4450 5152 4454
subst 201 0 17 1625 4880
mp 572 1625 5154
intro 5155
mp 5151 5153 5156
mp 577 5149 5157
mp 1022 5143 5158
mp 114 1625 5159
intro 5160
mp 611 1625 1625
intro 5162
intro 5163
mp 622 1625 5164
intro 5165
dne 5166
mp 572 5167 1625
subst 241 1 122 5168 2671
mp 1014 1625 1625
intro 5170
intro 5171
mp 1025 1625 5172
intro 5173
dne 5174
mp 572 5175 1625
subst 786 122 1 5169 5176
mp 114 1625 5177
intro 5178
mp 4914 5161 5179
intro 5180
dne 5181
intro 5182
intro 5183
gen 5184
gen 5185
gen 5186
gen 5187
mp 1032 4913 5188
intro 5189
imp 954 89
+ 137 1672
+ 17 1674
= 5192 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 1671 786
imp 2239 5201
imp 5200 5202
+ 122 1417
+ 17 1419
= 5204 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 1728 114
imp 1365 5213
imp 5212 5214
all 5215
spec 903 137 1625
spec 5216 5 5217
spec 5203 1 5218
= 992 4357
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
+ 745 993
= 4356 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
+ 990 1674
= 5192 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
+ 990 1672
= 5243 5193
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 5200
imp 5242 5251
+ 122 1419
= 4761 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
= 4761 5205
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5212 5267
imp 5260 5268
all 5269
+ 137 1689
+ 122 1691
= 5271 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
+ 122 1689
+ 17 1691
= 5280 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
= 5271 5281
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5288 5295
imp 5279 5296
all 5297
all 5298
spec 925 137 1625
spec 5299 5 5300
spec 5270 122 5301
spec 5252 1 5302
imp 4680 1788
= 4700 745
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 1671 5309
imp 5310 89
imp 4686 5311
imp 5312 89
imp 5304 5313
imp 5314 89
+ 17 1672
= 5316 5235
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5315 5323
spec 4421 137 4422
spec 5324 5 5325
mp 976 5326 1625
mp 5234 5303 5327
+ 745 1674
= 5243 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
+ 745 1672
= 5337 5193
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 5250
imp 5336 5345
+ 1361 1417
= 5347 5253
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
= 5347 5205
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5212 5361
imp 5354 5362
all 5363
spec 5299 122 5300
spec 5364 17 5365
spec 5346 1 5366
mp 1001 5367 1625
+ 17 991
= 5369 994
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
+ 122 1672
= 5377 5193
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
+ 122 1674
= 5316 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5384 5392
= 1418 5253
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5212 5400
all 5401
spec 743 137 1625
spec 5402 1 5403
spec 5393 17 5404
imp 4680 610
= 4700 137
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 1671 5411
imp 5412 89
imp 4686 5413
imp 5414 89
imp 5406 5415
imp 5416 89
= 5316 5329
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5417 5424
spec 4546 137 4547
spec 5425 1 5426
mp 989 5427 1625
mp 5376 5405 5428
mp 4371 5368 5429
mp 5226 5328 5430
mp 4364 5219 5431
mp 973 1625 1625
intro 5433
intro 5434
mp 975 1625 5435
intro 5436
dne 5437
= 0 137
imp 5439 89
= 2 745
imp 5441 89
all 5442
imp 5443 89
spec 5105 137 5106
spec 107 137 1625
mp 5444 5445 5446
subst 201 0 137 1625 4880
mp 954 1625 5448
intro 5449
mp 5440 5447 5450
mp 960 5438 5451
mp 964 1625 1625
intro 5453
intro 5454
mp 971 5452 5455
intro 5456
dne 5457
mp 964 5432 5458
mp 986 1625 1625
intro 5460
intro 5461
mp 988 1625 5462
intro 5463
dne 5464
mp 960 5465 5451
mp 779 1625 1625
intro 5467
intro 5468
mp 984 5466 5469
intro 5470
dne 5471
mp 779 5459 5472
mp 114 1625 5473
intro 5474
mp 977 1625 1625
intro 5476
intro 5477
mp 988 1625 5478
intro 5479
dne 5480
mp 954 5481 1625
subst 241 1 17 5482 2671
+ 745 937
+ 137 48
= 5484 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 4924
imp 4924 5492
imp 5494 89
imp 5493 5495
+ 990 937
= 5497 939
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 4953
imp 4953 5504
imp 5506 89
imp 5505 5507
imp 5508 89
spec 952 122 1625
spec 5509 17 5510
mp 5493 1625 1625
intro 5512
intro 5513
mp 5496 5511 5514
intro 5515
dne 5516
+ 990 69
+ 745 70
= 5518 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
subst 5526 137 0 1625 1625
mp 5492 5517 5527
subst 4953 17 1 5483 5528
mp 956 1625 1625
intro 5530
intro 5531
mp 975 1625 5532
intro 5533
dne 5534
mp 954 5535 1625
subst 786 122 1 5529 5536
mp 114 1625 5537
intro 5538
mp 5191 5475 5539
intro 5540
dne 5541
intro 5542
mp 1002 1625 5543
= 4356 994
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
= 992 4348
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
= 5243 4713
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5200 5250
imp 5565 5566
spec 5364 5 5365
spec 5567 17 5568
= 5316 4713
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5200 5576
spec 5402 5 5403
spec 5577 122 5578
mp 5234 5579 5327
mp 5558 5569 5580
subst 495 5 1 1625 3559
subst 5424 1 5 5582 5428
mp 5551 5581 5583
intro 5584
mp 1003 5544 5585
intro 5586
intro 5587
intro 5588
gen 5589
gen 5590
gen 5591
gen 5592
gen 5593
mp 1013 5190 5594
intro 5595
* 0 17
+ 137 5597
= 5598 1
= 938 1
add0 17
law 5601
= 938 123
spec 49 1 1625
refl 939
law 5605
subst 5603 48 0 5604 5606
subst 5600 3785 17 5602 5607
subst 5599 939 17 5608 1625
= 1 5598
+ 122 0
add0 122
law 5612
= 5598 138
spec 49 5 1625
refl 938
law 5616
subst 5614 937 0 5615 5617
subst 5599 5611 122 5613 5618
subst 5610 938 122 5619 5617
subst 4953 938 17 5609 5620
mp 4924 1625 5621
intro 5622
gen 5623
mp 942 1625 5624
intro 5625
dne 5626
mp 37 1625 5627
intro 5628
gen 5629
mp 945 1625 5630
intro 5631
dne 5632
intro 5633
mp 947 1625 5634
+ 137 937
= 5636 939
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
+ 17 937
= 5644 939
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
spec 935 0 1625
spec 5651 5 5652
subst 5643 5 1 1625 5653
intro 5654
mp 948 5635 5655
intro 5656
gen 5657
gen 5658
mp 953 5596 5659
intro 5660
+ 5 4888
+ 5 70
= 5662 5663
imp 5664 89
all 5665
imp 5666 89
spec 932 0 1625
+ 1 4884
= 5669 5669
spec 5665 0 1625
refl 5669
law 5672
mp 5670 5671 5673
intro 5674
mp 5667 5668 5675
intro 5676
gen 5677
gen 5678
mp 936 5661 5679
intro 5680
= 5337 4713
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
= 5347 1420
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
+ 1416 1689
= 5695 2254
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
* 1416 143
+ 1361 5703
= 5704 1420
imp 5705 89
all 5706
imp 5707 89
spec 5700 145 1625
* 1361 145
+ 990 5710
* 1361 25
+ 137 5712
= 5711 5713
spec 5706 25 1625
= 5704 1
* 1361 122
+ 990 5717
+ 5718 1672
* 1416 137
+ 1361 5720
* 1416 17
+ 5721 5722
= 5723 1
* 1361 17
+ 745 5725
+ 5726 1672
+ 990 5011
+ 5728 5722
= 5729 1
+ 5337 5725
+ 990 5722
+ 5732 5011
= 5733 1
+ 4713 5725
+ 4761 5011
= 5736 1
* 1 1361
* 17 1361
+ 5739 137
+ 5738 5740
* 1416 145
+ 745 5742
= 1 5743
= 5743 1
+ 5738 5739
+ 137 5746
* 122 1416
+ 1799 5748
+ 745 5749
= 5750 1
+ 137 5739
+ 5738 5752
+ 745 5748
+ 1799 5754
+ 1799 1
= 5755 5756
+ 745 1
+ 1 745
= 5758 5759
spec 15 137 1625
spec 5760 5739 5761
refl 5753
law 5763
subst 5757 5752 5740 5762 5764
+ 745 5756
+ 1799 5758
= 5766 5767
+ 990 8
+ 990 1
+ 5 5770
= 5769 5771
all 5772
spec 34 137 1625
spec 5773 5738 5774
spec 5768 5739 5775
subst 5751 5753 5741 5765 5776
= 5743 5758
= 5742 1
* 1361 42
* 1416 885
= 5781 1
+ 1674 5725
+ 1417 5011
= 5784 1
+ 5738 5725
+ 1799 5011
= 5787 5756
* 1 1416
= 1419 5789
spec 66 1361 1625
spec 5790 17 5791
refl 5786
law 5793
subst 5788 5725 5739 5792 5794
+ 1 5011
= 5784 5796
spec 5790 1 5791
refl 5783
law 5799
subst 5797 1674 5738 5798 5800
subst 5785 5786 5746 5795 5801
* 1416 8
+ 1417 1419
= 5803 5804
* 1452 8
+ 1689 1691
= 5806 5807
all 5808
spec 74 1361 1625
spec 5809 1 5810
spec 5805 17 5811
subst 5782 5783 5746 5802 5812
= 5742 1419
+ 1 122
= 123 5815
spec 15 17 1625
spec 5816 1 5817
refl 5712
law 5819
subst 5814 25 42 5818 5820
subst 5779 5780 5746 5813 5821
refl 5713
law 5823
subst 5778 5712 5746 5822 5824
subst 5745 5747 5741 5777 5825
subst 5744 5713 5741 5826 5824
+ 5738 137
+ 5828 5739
+ 1799 745
+ 5830 5748
= 5831 1
+ 5830 1
= 5833 5767
* 17 1452
+ 5835 5
+ 5836 1
+ 5835 8
= 5837 5838
all 5839
spec 23 5738 1625
spec 5840 137 5841
spec 5834 5739 5842
subst 5832 5753 5741 5765 5843
+ 5828 5725
+ 5830 5011
= 5846 5833
refl 5845
law 5848
subst 5847 5725 5739 5792 5849
= 5736 5796
= 4761 1
+ 137 5738
spec 5760 5738 5761
= 4761 5758
refl 4713
law 5856
subst 5855 1674 5738 5798 5857
subst 5852 5853 5828 5854 5858
refl 5735
law 5860
subst 5851 4713 5828 5859 5861
subst 5737 5845 5829 5850 5862
subst 5737 5829 5741 5844 5863
subst 5737 5741 5713 5827 5864
= 5733 5796
refl 5731
law 5867
subst 5866 5337 4713 1625 5868
subst 5734 5735 5713 5865 5869
+ 5739 745
+ 1580 5871
= 1 5733
+ 1580 745
+ 5874 5739
* 17 1416
+ 5876 990
+ 5877 5748
= 5878 1
+ 745 5739
+ 1580 5880
+ 990 5748
+ 5876 5882
+ 5876 1
= 5883 5884
+ 1 990
= 5770 5886
spec 15 745 1625
spec 5887 5739 5888
refl 5881
law 5890
subst 5885 5880 5871 5889 5891
+ 5877 1
+ 5876 5770
= 5893 5894
* 122 1452
+ 5896 5
+ 5897 1
+ 5896 8
= 5898 5899
all 5900
spec 23 1580 1625
spec 5901 745 5902
spec 5895 5739 5903
subst 5879 5881 5872 5892 5904
+ 5874 5725
+ 5877 5011
= 5907 5893
refl 5906
law 5909
subst 5908 5725 5739 5792 5910
= 5732 1
+ 745 1580
spec 5887 1580 5888
= 5732 5770
spec 5790 5 5791
refl 5337
law 5917
subst 5915 1672 1580 5916 5918
subst 5912 5913 5874 5914 5919
subst 5866 5337 5874 5920 5868
subst 5734 5906 5875 5911 5921
subst 5734 5875 5872 5905 5922
subst 5873 5731 5872 5923 5868
+ 5871 1580
+ 5748 990
+ 5926 5876
= 5927 1
+ 5739 5874
+ 5748 5884
+ 5748 1
+ 5876 5931
= 5930 5932
* 137 1452
+ 5934 8
+ 5934 1
+ 5 5936
= 5935 5937
all 5938
spec 34 5739 1625
spec 5939 1580 5940
spec 5933 745 5941
+ 5739 5913
+ 990 5876
+ 5748 5944
= 5945 5931
refl 5943
law 5947
subst 5946 5913 5874 5914 5948
+ 5926 1
+ 5748 5770
= 5950 5951
+ 5934 5
+ 5953 1
= 5954 5935
all 5955
spec 23 5739 1625
spec 5956 745 5957
spec 5952 1580 5958
subst 5928 5943 5929 5949 5959
subst 5928 5929 5872 5942 5960
+ 5871 1672
+ 5926 5722
= 5963 5950
refl 5962
law 5965
subst 5964 1672 1580 5916 5966
+ 1 5722
= 5729 5968
= 5728 1
= 5728 5770
refl 5726
law 5972
subst 5971 5725 5739 5792 5973
subst 5970 5880 5871 5889 5974
refl 5727
law 5976
subst 5969 5726 5871 5975 5977
subst 5730 5962 5925 5967 5978
subst 5730 5925 5872 5961 5979
subst 5730 5872 5731 5924 5980
subst 5730 5731 5713 5870 5981
= 5723 5968
refl 5719
law 5984
subst 5983 5718 5726 1625 5985
subst 5724 5727 5713 5982 5986
* 122 1361
+ 5988 990
+ 1580 5989
= 1 5723
+ 5989 1580
* 137 1416
+ 5993 1361
+ 5994 5876
= 5995 1
+ 1580 990
+ 5988 5997
+ 5993 5884
+ 5993 1
+ 5876 6000
= 5999 6001
* 745 1452
+ 6003 8
+ 6003 1
+ 5 6005
= 6004 6006
all 6007
spec 34 5988 1625
spec 6008 1580 6009
spec 6002 990 6010
+ 990 1580
+ 5988 6012
+ 1361 5876
+ 5993 6014
= 6015 6000
+ 1361 1
+ 1 1361
= 6017 6018
spec 15 990 1625
spec 6019 1580 6020
refl 6013
law 6022
subst 6016 6012 5997 6021 6023
+ 5994 1
+ 5993 6017
= 6025 6026
+ 6003 5
+ 6028 1
= 6029 6004
all 6030
spec 23 5988 1625
spec 6031 990 6032
spec 6027 1580 6033
subst 5996 6013 5998 6024 6034
subst 5996 5998 5990 6011 6035
+ 5989 1672
+ 5994 5722
= 6038 6025
refl 6037
law 6040
subst 6039 1672 1580 5916 6041
= 5721 1
+ 990 5988
spec 6019 5988 6020
= 5721 6017
spec 5790 122 5791
refl 5718
law 6048
subst 6046 5717 5988 6047 6049
subst 6043 6044 5989 6045 6050
subst 5983 5718 5989 6051 5985
subst 5724 6037 5992 6042 6052
subst 5724 5992 5990 6036 6053
subst 5991 5719 5990 6054 5985
+ 1580 5988
+ 990 6056
+ 5876 5993
+ 1361 6058
= 6059 1
+ 1580 6044
+ 1361 5993
+ 5876 6062
= 6063 5884
refl 6061
law 6065
subst 6064 6044 5989 6045 6066
+ 1361 5884
+ 5876 6017
= 6068 6069
+ 1416 8
+ 1416 1
+ 5 6072
= 6071 6073
all 6074
spec 34 990 1625
spec 6075 1580 6076
spec 6070 5988 6077
subst 6060 6061 5990 6067 6078
= 5704 6017
= 5703 1
* 1361 885
* 1416 823
= 6083 1
+ 1672 5717
+ 5722 5720
= 6086 1
+ 1580 5717
+ 5876 5720
= 6089 5884
refl 6088
law 6091
subst 6090 5717 5988 6047 6092
+ 1 5720
= 6086 6094
refl 6085
law 6096
subst 6095 1672 1580 5916 6097
subst 6087 6088 6056 6093 6098
* 1416 25
+ 5722 1419
= 6100 6101
spec 5809 5 5810
spec 6102 122 6103
subst 6084 6085 6056 6099 6104
= 5703 1419
+ 1 137
= 138 6107
spec 15 122 1625
spec 6108 5 6109
refl 5710
law 6111
subst 6106 145 885 6110 6112
subst 6081 6082 6056 6105 6113
refl 5711
law 6115
subst 6080 5710 6056 6114 6116
subst 5716 6057 5990 6079 6117
subst 5716 5990 5719 6055 6118
subst 5716 5719 5713 5987 6119
mp 5714 5715 6120
intro 6121
mp 5708 5709 6122
intro 6123
mp 5702 1625 6124
intro 6125
gen 6126
mp 5684 1625 6127
intro 6128
dne 6129
mp 5694 1625 6130
intro 6131
gen 6132
mp 5687 1625 6133
intro 6134
dne 6135
mp 5565 1625 6136
intro 6137
gen 6138
mp 840 1625 6139
intro 6140
dne 6141
mp 5558 1625 6142
intro 6143
gen 6144
mp 843 1625 6145
intro 6146
dne 6147
intro 6148
intro 6149
gen 6150
gen 6151
gen 6152
gen 6153
mp 926 5681 6154
intro 6155
imp 1257 786
imp 131 6157
spec 224 5 1625
spec 6158 1 6159
+ 5 137
= 460 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 131
imp 920 6166
+ 5 745
= 179 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 118
imp 4364 6173
all 6174
spec 893 17 1625
spec 6175 5 6176
spec 6167 1 6177
mp 731 6178 1625
= 123 885
imp 6180 89
all 6181
imp 6182 89
= 138 5
imp 6184 89
all 6185
imp 6186 89
imp 6187 3045
imp 2168 6188
spec 3058 17 3059
spec 6189 42 6190
mp 898 6191 1625
spec 6181 1 1625
mp 3777 6193 5818
intro 6194
mp 6183 6192 6195
mp 889 6179 6196
mp 118 6160 6197
= 7 826
imp 6199 89
all 6200
imp 6201 89
= 179 6161
imp 6203 89
all 6204
imp 6205 89
imp 6206 118
imp 913 6207
spec 6175 1 6176
spec 6208 5 6209
+ 137 827
= 4503 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 920 6218
= 5369 4348
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 4364 6226
all 6227
spec 743 17 1625
spec 6228 5 6229
spec 6219 1 6230
mp 731 6231 1625
mp 740 6210 6232
= 123 826
imp 6234 89
all 6235
imp 6236 89
imp 6187 196
imp 1652 6238
+ 5 17
imp 118 3045
imp 4313 6241
all 6242
spec 135 203 1625
spec 6243 17 6244
spec 6239 6240 6245
mp 557 6246 1625
= 18 6240
spec 6235 5 1625
spec 5816 5 5817
mp 6248 6249 6250
intro 6251
mp 6237 6247 6252
mp 6202 6233 6253
mp 214 6198 6254
intro 6255
intro 6256
intro 6257
gen 6258
gen 6259
gen 6260
mp 904 6156 6261
intro 6262
+ 885 1
= 6264 17
imp 6265 89
all 6266
imp 6267 89
= 460 823
imp 6269 89
all 6270
imp 6271 89
+ 823 1
= 6273 5
imp 6274 89
all 6275
imp 6276 89
imp 6277 3045
imp 6272 6278
spec 3058 42 3059
spec 6279 5 6280
mp 889 6281 1625
imp 196 6277
imp 913 6283
+ 17 745
+ 6285 1
= 6286 5
imp 6287 89
all 6288
imp 6289 89
imp 196 6290
imp 4364 6291
all 6292
spec 883 17 1625
spec 6293 1 6294
spec 6284 5 6295
mp 740 6296 6232
imp 131 89
imp 6298 557
spec 339 5 1625
spec 6299 1 6300
mp 210 6301 1625
mp 297 6297 6302
mp 6268 6282 6303
mp 3032 3033 6304
intro 6305
dne 6306
intro 6307
intro 6308
gen 6309
gen 6310
gen 6311
mp 894 6263 6312
intro 6313
= 25 178
imp 6315 89
all 6316
imp 6317 89
= 123 374
imp 6319 89
all 6320
imp 6321 89
imp 3045 131
imp 6322 6323
= 138 17
imp 6325 89
all 6326
imp 6327 89
imp 118 6187
imp 6328 6329
all 6330
spec 135 5 1625
spec 6331 6 6332
spec 6324 1 6333
spec 112 5 1625
mp 6318 6334 6335
mp 196 6336 1625
+ 122 137
+ 6338 1
= 6339 17
imp 6340 89
all 6341
imp 6342 89
= 169 17
imp 6344 89
all 6345
imp 6346 89
= 6339 145
imp 6348 89
all 6349
imp 6350 89
+ 137 745
+ 6352 1
= 6353 143
imp 6354 89
all 6355
imp 6356 89
= 144 5
imp 6358 89
all 6359
imp 6360 89
= 6353 5
imp 6362 89
all 6363
imp 6364 89
imp 6361 6365
imp 6357 6366
+ 745 990
+ 6368 1
= 6369 17
imp 6370 89
all 6371
imp 6372 89
= 6369 5
imp 6374 89
all 6375
imp 6376 89
imp 118 6377
imp 6373 6378
all 6379
spec 135 826 1625
spec 6380 25 6381
spec 6367 5 6382
= 123 122
imp 6384 89
all 6385
imp 6386 89
= 138 137
imp 6388 89
all 6389
imp 6390 89
= 5758 5
imp 6392 89
all 6393
imp 6394 89
+ 137 5
= 6353 6396
imp 6397 89
all 6398
imp 6399 89
imp 6395 6400
imp 6391 6401
= 5758 745
imp 6403 89
all 6404
imp 6405 89
+ 745 17
+ 6407 1
+ 745 5
= 6408 6409
imp 6410 89
all 6411
imp 6412 89
imp 118 6413
imp 6406 6414
all 6415
= 5770 122
imp 6417 89
all 6418
imp 6419 89
+ 990 17
+ 6421 1
= 6422 145
imp 6423 89
all 6424
imp 6425 89
imp 118 6426
imp 6420 6427
all 6428
all 6429
spec 154 17 1625
spec 6430 17 6431
spec 6416 122 6432
spec 6402 1 6433
spec 102 17 1625
mp 6387 6434 6435
= 827 5
imp 6437 89
all 6438
imp 6439 89
imp 202 6395
imp 6440 6441
spec 292 122 1625
spec 6442 1 6443
+ 143 827
= 836 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 4800
imp 4800 6452
imp 6454 89
imp 6453 6455
+ 6407 993
= 992 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 6440
imp 6440 6464
imp 6466 89
imp 6465 6467
imp 6468 89
+ 858 1674
= 5377 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
= 993 5
imp 6478 89
all 6479
imp 6480 89
imp 6477 6481
imp 6481 6477
imp 6483 89
imp 6482 6484
imp 6485 89
all 6486
spec 873 122 1625
spec 6487 17 6488
spec 6469 1 6489
mp 6453 1625 1625
intro 6491
intro 6492
mp 6456 6490 6493
intro 6494
dne 6495
= 1 145
refl 25
law 6498
subst 6497 25 5 1625 6499
subst 5226 5 25 6500 1625
mp 6452 6496 6501
mp 4800 6444 6502
mp 202 6503 1625
mp 6187 6436 6504
mp 6351 6383 6505
= 145 1
imp 6507 6361
spec 120 25 1625
spec 6508 5 6509
mp 115 6510 1625
mp 6347 6506 6511
intro 6512
= 122 1
imp 6514 89
imp 3055 6515
spec 199 17 1625
spec 6516 5 6517
mp 4313 6518 1625
= 5611 1
= 5611 123
subst 241 1 0 1625 2671
refl 3785
law 6523
subst 6521 0 1 6522 6524
subst 6520 25 5 1625 6525
= 1 5611
subst 6527 3785 17 5602 6524
subst 6514 3785 5 6526 6528
mp 37 6519 6529
intro 6530
mp 202 6513 6531
mp 6343 1625 6532
intro 6533
gen 6534
mp 117 6337 6535
intro 6536
dne 6537
intro 6538
intro 6539
gen 6540
gen 6541
gen 6542
mp 884 6314 6543
intro 6544
imp 4807 4800
spec 719 17 1625
spec 6546 1 6547
+ 858 721
+ 5611 723
= 6549 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
+ 826 824
+ 3785 827
= 6558 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
= 905 4623
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6566 6573
+ 823 991
+ 826 993
= 6575 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 4355
all 6584
+ 823 1672
+ 826 1674
= 6586 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
= 5192 5385
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6594 6601
all 6602
all 6603
spec 848 17 1625
spec 6604 1 6605
spec 6585 0 6606
spec 6574 5 6607
+ 137 122
+ 6609 824
= 6610 906
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
= 1 3785
refl 3783
law 6619
subst 6618 3783 5 3789 6620
refl 8
law 6622
spec 6219 8 6230
mp 866 6624 1625
subst 6218 8 8 6623 6625
subst 6617 5 3783 6621 6626
mp 6557 6608 6627
mp 4491 6548 6628
intro 6629
mp 867 1625 6630
= 6549 733
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
+ 6609 827
= 4503 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6617 6646
spec 6228 8 6229
spec 6647 5 6648
+ 137 0
+ 6650 827
= 4503 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6573 6566
imp 4355 6583
all 6660
imp 6601 6594
all 6662
all 6663
spec 853 17 1625
spec 6664 1 6665
spec 6661 0 6666
spec 6659 5 6667
spec 4808 1 4809
mp 318 6669 1625
mp 4491 6668 6670
subst 6658 8 8 6623 6671
subst 6617 3783 5 3789 6672
mp 6638 6649 6673
intro 6674
mp 868 6631 6675
intro 6676
gen 6677
gen 6678
gen 6679
mp 874 6545 6680
intro 6681
= 722 4484
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
* 122 0
+ 17 6690
= 6691 710
imp 6692 89
all 6693
imp 6694 89
spec 6687 0 1625
= 5662 4206
spec 6693 1 1625
= 6691 1
= 158 1
+ 0 158
= 1 6701
= 6701 1
+ 0 3887
spec 3 3887 1625
= 6701 2
* 1 122
= 310 6707
spec 66 17 1625
spec 6708 1 6709
refl 4206
law 6711
subst 6706 70 3887 6710 6712
subst 6703 6704 3887 6705 6713
subst 6702 4206 3887 6714 6712
subst 6700 3887 4206 6715 6710
= 1 158
refl 70
law 6718
subst 6717 70 5 1625 6719
subst 786 70 4206 6716 6720
= 6691 25
mul0 17
law 6723
refl 5662
law 6725
subst 6722 4888 0 6724 6726
subst 6699 3783 5 3789 6727
subst 6699 5 4206 6721 6728
mp 6697 6698 6729
intro 6730
mp 6695 6696 6731
intro 6732
mp 6689 1625 6733
intro 6734
gen 6735
mp 270 1625 6736
intro 6737
dne 6738
intro 6739
gen 6740
gen 6741
mp 857 6682 6742
intro 6743
+ 122 745
+ 6745 991
+ 6338 993
= 6746 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
+ 137 990
+ 6755 1672
+ 6352 1674
= 6756 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
* 990 17
+ 6745 6765
= 6766 6747
imp 6767 89
all 6768
imp 6769 89
spec 6762 5 1625
spec 6768 1 1625
= 6766 1
+ 17 836
+ 745 6765
+ 122 6775
= 6776 1
+ 17 837
+ 122 4347
= 6779 1
* 1 745
+ 6781 826
+ 6338 991
= 1 6783
= 6783 1
+ 826 6781
+ 6338 1258
= 6787 1
+ 6781 122
+ 17 6789
+ 1258 1
+ 122 6791
+ 1258 123
= 6792 6793
+ 137 8
+ 5 138
= 6795 6796
all 6797
spec 34 17 1625
spec 6798 6781 6799
spec 6794 122 6800
+ 122 6781
+ 17 6802
+ 137 1258
+ 122 6804
= 6805 123
spec 6108 6781 6109
refl 6803
law 6808
subst 6806 6802 6789 6807 6809
+ 122 138
= 6339 6811
+ 6396 1
= 6813 6795
all 6814
spec 23 17 1625
spec 6815 122 6816
spec 6812 6781 6817
subst 6788 6803 6790 6810 6818
subst 6788 6790 6782 6801 6819
= 6783 6339
* 1 990
= 993 6822
spec 66 745 1625
spec 6823 1 6824
refl 828
law 6826
subst 6821 827 6781 6825 6827
subst 6785 6786 6782 6820 6828
subst 6784 828 6782 6829 6827
= 6779 123
= 4347 1
= 4347 138
refl 837
law 6834
subst 6833 827 6781 6825 6835
subst 6832 6802 6789 6807 6836
refl 6778
law 6838
subst 6831 837 6789 6837 6839
subst 6780 6790 6782 6801 6840
subst 6780 6782 828 6830 6841
= 6776 123
refl 6774
law 6844
subst 6843 836 837 1625 6845
subst 6777 6778 828 6842 6846
+ 1214 823
= 1 6776
+ 1214 137
+ 17 6850
* 17 990
+ 6852 1
+ 122 6853
+ 6852 123
= 6854 6855
spec 6798 1214 6799
spec 6856 137 6857
= 6775 1
+ 137 1214
spec 5760 1214 5761
= 6775 5758
spec 6823 5 6824
refl 836
law 6864
subst 6862 824 1214 6863 6865
subst 6859 6860 6850 6861 6866
subst 6843 836 6850 6867 6845
subst 6777 6851 6848 6858 6868
subst 6849 6774 6848 6869 6845
+ 823 1214
+ 6745 6852
= 6872 1
+ 17 6860
+ 745 6852
+ 122 6875
= 6876 123
refl 6874
law 6878
subst 6877 6860 6850 6861 6879
+ 6745 1
+ 122 5758
= 6881 6882
spec 6815 137 6816
spec 6883 1214 6884
subst 6873 6874 6851 6880 6885
subst 6873 6851 6848 6858 6886
= 6766 6881
refl 825
law 6889
subst 6888 824 1214 6863 6890
subst 6773 6871 6848 6887 6891
subst 6773 6848 6774 6870 6892
subst 6773 6774 828 6847 6893
mp 829 6772 6894
intro 6895
mp 6770 6771 6896
intro 6897
mp 6764 1625 6898
intro 6899
gen 6900
mp 840 1625 6901
intro 6902
dne 6903
mp 6754 1625 6904
intro 6905
gen 6906
mp 843 1625 6907
intro 6908
dne 6909
intro 6910
gen 6911
gen 6912
gen 6913
gen 6914
mp 854 6744 6915
intro 6916
= 6775 994
imp 6918 89
all 6919
imp 6920 89
spec 5334 5 1625
spec 6919 1 1625
= 6774 6778
+ 1 6775
+ 1 4347
= 6925 6926
= 6775 4347
imp 6927 6928
+ 1 5718
= 6930 13
= 5718 5
imp 6931 6932
all 6933
spec 46 836 1625
spec 6934 837 6935
spec 6929 17 6936
= 1 6779
subst 6938 6778 6782 6841 6839
subst 6785 6782 6778 6939 6829
subst 6773 828 6778 6940 1625
= 1 6766
subst 6942 825 6848 6892 6890
subst 6777 6848 825 6943 6869
subst 6777 825 6778 6941 6944
mp 6924 6937 6945
mp 838 6923 6946
intro 6947
mp 6921 6922 6948
intro 6949
mp 5336 1625 6950
intro 6951
gen 6952
mp 831 1625 6953
intro 6954
dne 6955
mp 1001 1625 6956
intro 6957
gen 6958
mp 834 1625 6959
intro 6960
dne 6961
intro 6962
gen 6963
gen 6964
gen 6965
gen 6966
mp 849 6917 6967
intro 6968
+ 158 1
= 6970 137
imp 6971 89
imp 581 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 577 6977
imp 6978 89
imp 4556 6979
imp 6980 89
imp 6981 89
all 6982
imp 3503 89
imp 557 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 423 6989
imp 6990 89
imp 600 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
spec 608 17 1625
spec 6996 5 6997
= 722 4516
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
spec 7003 1 1625
+ 122 4888
= 5663 7007
spec 813 0 1625
= 709 1
+ 158 17
= 7011 1
+ 137 6690
= 1 7013
= 7013 1
= 7013 138
refl 7007
law 7017
subst 7016 4888 0 6724 7018
subst 7015 5611 122 5613 7019
subst 7014 7007 122 7020 7018
= 157 745
imp 7022 89
imp 779 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 4580 7028
imp 7029 89
imp 4856 7030
imp 7031 89
imp 4575 1788
= 4581 745
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 581 7038
imp 7039 89
imp 4580 7040
imp 7041 89
imp 7033 7042
imp 7043 89
imp 7044 6971
imp 7032 7045
imp 954 272
+ 4942 1
= 7048 990
imp 7049 89
imp 1671 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 960 7055
imp 7056 89
imp 7047 7057
imp 7058 89
imp 954 3490
= 978 990
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 779 7065
imp 7066 89
imp 960 7067
imp 7068 89
imp 7060 7069
imp 7070 89
imp 7071 781
imp 7059 7072
all 7073
= 583 1361
imp 7075 89
imp 581 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 577 7081
imp 7082 89
imp 573 7083
imp 7084 89
= 1 990
imp 572 7086
= 612 1361
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 557 7092
imp 7093 89
imp 577 7094
imp 7095 89
imp 7087 7096
imp 7097 89
= 558 990
imp 7098 7099
imp 7085 7100
all 7101
all 7102
spec 809 122 1625
spec 7103 17 7104
spec 7074 1 7105
spec 7046 5 7106
mp 6981 7107 1625
mp 1026 7108 1625
subst 7012 122 7007 7021 7109
+ 3887 5
= 1 7011
= 7011 42
refl 630
law 7114
subst 7113 70 3887 6710 7115
subst 7112 630 7111 7116 7115
+ 5 3887
spec 3777 3887 3778
= 709 25
refl 5663
law 7121
subst 7120 70 3887 6710 7122
subst 7010 7118 7111 7119 7123
subst 7010 7111 630 7117 7124
subst 7010 630 7007 7110 7125
mp 7008 7009 7126
intro 7127
mp 815 7006 7128
intro 7129
mp 7005 1625 7130
intro 7131
gen 7132
mp 6983 6998 7133
intro 7134
dne 7135
intro 7136
gen 7137
gen 7138
gen 7139
mp 822 6969 7140
intro 7141
imp 4575 572
+ 770 1
= 7144 745
imp 7145 89
imp 779 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 4580 7151
imp 7152 89
imp 7143 7153
imp 7154 89
imp 7044 587
imp 7155 7156
imp 4580 7157
imp 7071 784
imp 7059 7159
imp 960 7160
all 7161
imp 7099 89
imp 557 7163
imp 7164 89
imp 7098 7165
imp 7085 7166
imp 577 7167
all 7168
all 7169
spec 803 122 1625
spec 7170 17 7171
spec 7162 5 7172
spec 7158 1 7173
mp 577 7174 5157
mp 594 7175 1625
mp 623 7176 1625
mp 559 1625 1625
intro 7178
intro 7179
mp 561 7177 7180
intro 7181
dne 7182
mp 559 1625 7183
intro 7184
+ 582 5
= 7186 1
spec 3 1 1625
= 7186 13
= 582 1
= 582 3887
refl 69
law 7192
subst 7191 17 0 1625 7193
subst 7190 937 0 5615 7194
refl 558
law 7196
subst 7189 69 0 7195 7197
subst 7187 2 1 7188 7198
subst 7187 1 122 5168 7199
mp 559 1625 7200
intro 7201
mp 4914 7185 7202
intro 7203
dne 7204
intro 7205
intro 7206
gen 7207
gen 7208
gen 7209
gen 7210
mp 810 7142 7211
intro 7212
mp 591 1625 1625
intro 7214
intro 7215
mp 593 1625 7216
intro 7217
dne 7218
mp 577 7219 1625
= 7186 137
imp 7221 89
imp 1652 7222
imp 7223 89
* 745 137
+ 7225 1
= 7226 990
imp 7227 89
imp 1671 7228
imp 7229 89
= 5 17
imp 7231 89
imp 6514 7232
+ 770 5
= 7234 745
imp 7235 89
imp 964 7236
imp 7237 89
+ 7225 17
= 7239 990
imp 7240 89
imp 2239 7241
imp 7242 89
imp 4952 5002
imp 7243 7244
= 415 1361
imp 7246 89
all 7247
imp 7248 89
* 990 745
+ 7250 122
= 7251 1361
imp 7252 89
imp 7249 7253
imp 7254 89
= 745 5
imp 7256 6515
imp 7257 89
imp 4973 7258
imp 7255 7259
all 7260
* 1361 990
+ 7262 17
= 7263 1416
imp 7264 89
imp 4984 7265
imp 7266 89
= 990 5
imp 7268 787
imp 7269 89
imp 4999 7270
imp 7267 7271
all 7272
all 7273
spec 5030 122 5046
spec 7274 5 7275
spec 7261 1 7276
spec 7245 17 7277
mp 7238 7278 1625
mp 4926 7279 1625
mp 7231 1625 1625
intro 7281
intro 7282
mp 7233 7280 7283
intro 7284
dne 7285
subst 7230 5 17 7286 1625
intro 7287
mp 4926 7288 5062
mp 775 1625 7289
intro 7290
gen 7291
mp 4919 1625 7292
intro 7293
dne 7294
intro 7295
mp 4920 7296 5076
intro 7297
mp 1652 7298 5084
intro 7299
mp 4580 5097 1625
mp 4923 7300 7301
intro 7302
mp 584 1625 1625
intro 7304
intro 7305
mp 586 1625 7306
intro 7307
dne 7308
mp 584 7303 7309
intro 7310
mp 581 1625 1625
intro 7312
intro 7313
mp 586 1625 7314
intro 7315
dne 7316
mp 581 7311 7317
intro 7318
mp 587 7319 1625
mp 7224 1625 7320
intro 7321
gen 7322
mp 589 7220 7323
intro 7324
dne 7325
intro 7326
intro 7327
intro 7328
gen 7329
gen 7330
gen 7331
gen 7332
mp 804 7213 7333
intro 7334
= 745 203
imp 7336 89
all 7337
spec 529 137 1625
spec 4444 137 4445
mp 4438 7340 4455
intro 5060
intro 7342
mp 774 1625 7343
intro 7344
dne 7345
mp 769 7341 7346
mp 960 7339 7347
= 137 17
imp 785 89
imp 7349 7350
imp 7351 89
= 415 6
imp 7353 89
all 7354
imp 7355 89
* 203 137
+ 7357 122
= 7358 990
imp 7359 89
imp 7356 7360
imp 7361 89
* 203 17
+ 7363 5
= 7364 990
imp 7365 89
imp 183 7366
imp 7367 89
= 123 745
imp 7369 89
all 7370
imp 7371 89
= 5758 122
imp 7373 89
all 7374
imp 7375 89
= 5770 5
imp 7377 89
all 7378
imp 7379 89
= 8 990
imp 7381 89
all 7382
imp 7383 89
imp 7384 4974
imp 7380 7385
spec 224 137 1625
spec 7386 17 7387
= 460 178
imp 7389 89
all 7390
imp 7391 89
* 6 122
+ 7393 17
= 7394 1361
+ 58 137
= 7396 1361
= 8 137
imp 7398 89
all 7399
imp 7400 89
imp 7397 7401
imp 7395 7402
imp 7392 7403
= 415 374
imp 7405 89
all 7406
imp 7407 89
* 178 5
+ 7409 122
= 7410 1416
* 178 1
+ 7412 745
= 7413 1416
imp 7414 214
imp 7411 7415
imp 7408 7416
all 7417
= 1277 414
imp 7419 89
all 7420
imp 7421 89
+ 1278 137
= 7423 1452
+ 540 17
= 7425 1452
imp 7426 214
imp 7424 7427
imp 7422 7428
all 7429
all 7430
= 752 1370
= 755 1370
imp 7433 214
imp 7432 7434
imp 750 7435
all 7436
all 7437
all 7438
= 752 2183
= 755 2183
imp 7441 214
imp 7440 7442
imp 750 7443
all 7444
all 7445
all 7446
all 7447
spec 764 990 1625
spec 7448 1 7449
spec 7439 5 7450
spec 7431 122 7451
spec 7418 17 7452
spec 7404 137 7453
mp 183 7454 1625
mp 7365 7455 1625
mp 7359 7456 1625
mp 7376 7388 7457
= 1277 178
imp 7459 89
all 7460
imp 7461 89
* 6 745
+ 7463 137
= 7464 1361
+ 58 17
= 7466 1361
imp 7467 7384
imp 7465 7468
imp 7462 7469
= 2507 374
imp 7471 89
all 7472
imp 7473 89
+ 7409 745
= 7475 1416
+ 7412 122
= 7477 1416
imp 7478 214
imp 7476 7479
imp 7474 7480
all 7481
= 2544 414
imp 7483 89
all 7484
imp 7485 89
+ 1278 990
= 7487 1452
imp 7488 7427
imp 7486 7489
all 7490
all 7491
spec 7439 122 7450
spec 7492 5 7493
spec 7482 137 7494
spec 7470 17 7495
mp 7356 7496 1625
mp 7359 7497 1625
mp 7365 7498 1625
mp 7372 7458 7499
mp 7349 1625 7500
+ 7357 5
= 7358 7502
= 6107 42
imp 7504 7349
= 5759 13
imp 7506 7256
all 7507
spec 46 122 1625
spec 7508 5 7509
spec 7505 7357 7510
= 7464 1
= 1361 1
= 7394 7466
refl 137
law 7515
subst 3490 137 17 7500 7516
refl 7364
law 7518
subst 7514 17 137 7517 7519
= 1 7394
subst 7521 7364 990 1625 7519
subst 7513 7364 7502 7520 7522
subst 7512 990 7502 7523 1625
mp 7503 7511 7524
mp 785 7501 7525
intro 7526
intro 7527
mp 7365 1625 1625
intro 7529
intro 7530
mp 7367 1625 7531
intro 7532
dne 7533
mp 7365 7528 7534
intro 7535
mp 183 1625 1625
intro 7537
intro 7538
mp 7367 1625 7539
intro 7540
dne 7541
mp 183 7536 7542
intro 7543
+ 6707 17
= 7545 1361
imp 7546 89
imp 3045 7547
imp 7548 89
subst 7549 745 203 1625 1625
mp 7368 7544 7550
intro 7551
mp 7359 1625 1625
intro 7553
intro 7554
mp 7361 1625 7555
intro 7556
dne 7557
mp 7359 7552 7558
intro 7559
mp 7356 1625 1625
intro 7561
intro 7562
mp 7361 1625 7563
intro 7564
dne 7565
mp 7356 7560 7566
intro 7567
= 1277 5
imp 7569 89
all 7570
imp 7571 89
+ 6781 137
= 7573 1361
imp 7574 89
imp 7572 7575
imp 7576 89
subst 7577 745 203 1625 1625
mp 7362 7568 7578
mp 7352 1625 7579
intro 7580
gen 7581
mp 7338 7348 7582
intro 7583
dne 7584
intro 7585
intro 7586
gen 7587
gen 7588
gen 7589
gen 7590
gen 7591
gen 7592
mp 797 7335 7593
intro 7594
* 746 17
+ 7596 137
s 7597
+ 7598 1
= 7599 7597
imp 7600 89
all 7601
imp 7602 89
spec 191 752 1625
+ 1981 122
+ 7605 1
= 7606 7597
imp 7607 89
all 7608
imp 7609 89
= 7599 7605
imp 7611 89
all 7612
imp 7613 89
* 2046 122
+ 7615 745
s 7616
+ 7617 1
* 2046 17
+ 7619 137
= 7618 7620
imp 7621 89
all 7622
imp 7623 89
+ 7620 1
= 7625 5
imp 7626 89
all 7627
imp 7628 89
= 7618 5
imp 7630 89
all 7631
imp 7632 89
imp 7629 7633
imp 7624 7634
* 1525 137
+ 7636 990
s 7637
+ 7638 1
= 7639 17
imp 7640 89
all 7641
imp 7642 89
= 7639 5
imp 7644 89
all 7645
imp 7646 89
imp 118 7647
imp 7643 7648
all 7649
s 752
spec 135 7651 1625
spec 7650 755 7652
spec 7635 752 7653
+ 7596 746
+ 7655 1
= 7656 7605
imp 7657 89
all 7658
imp 7659 89
= 7599 7655
imp 7661 89
all 7662
imp 7663 89
+ 7615 2046
= 7618 7665
imp 7666 89
all 7667
imp 7668 89
+ 7665 1
= 7670 5
imp 7671 89
all 7672
imp 7673 89
imp 7674 7633
imp 7669 7675
+ 751 414
spec 7650 7677 7652
spec 7676 755 7678
+ 7596 414
+ 7680 1
= 7681 7655
imp 7682 89
all 7683
imp 7684 89
= 7599 7680
imp 7686 89
all 7687
imp 7688 89
+ 7615 746
= 7618 7690
imp 7691 89
all 7692
imp 7693 89
+ 7690 1
= 7695 5
imp 7696 89
all 7697
imp 7698 89
imp 7699 7633
imp 7694 7700
+ 751 374
spec 7650 7702 7652
spec 7701 7677 7703
= 7651 7702
= 7598 1
imp 7706 7633
spec 120 7651 1625
spec 7707 7702 7708
= 1 7680
addS 751 122
law 7711
refl 7702
law 7713
subst 7710 7702 7651 7712 7714
mp 7705 7709 7715
mp 7689 7704 7716
+ 7596 1
= 7718 7596
imp 7719 89
all 7720
imp 7721 89
+ 7615 1
= 7723 7615
imp 7724 89
all 7725
imp 7726 89
+ 7615 5
= 7695 7728
imp 7729 89
all 7730
imp 7731 89
imp 7572 7732
imp 7727 7733
+ 7636 1
= 7735 7636
imp 7736 89
all 7737
imp 7738 89
+ 7636 17
+ 7740 1
+ 7636 5
= 7741 7742
imp 7743 89
all 7744
imp 7745 89
imp 118 7746
imp 7739 7747
all 7748
s 1416
* 7750 745
+ 7751 1
= 7752 122
imp 7753 89
all 7754
imp 7755 89
+ 7751 17
+ 7757 1
= 7758 145
imp 7759 89
all 7760
imp 7761 89
imp 118 7762
imp 7756 7763
all 7764
all 7765
spec 154 751 1625
spec 7766 751 7767
spec 7749 374 7768
spec 7734 414 7769
spec 102 751 1625
mp 7722 7770 7771
mp 750 7772 1625
mp 7685 7717 7773
mp 7664 7679 7774
+ 1981 1
= 7776 7605
imp 7777 89
all 7778
imp 7779 89
= 7656 1981
imp 7781 89
all 7782
imp 7783 89
= 7670 7619
imp 7785 89
all 7786
imp 7787 89
+ 7619 1
= 7789 5
imp 7790 89
all 7791
imp 7792 89
imp 7793 7674
imp 7788 7794
+ 7636 1525
+ 7796 1
= 7797 17
imp 7798 89
all 7799
imp 7800 89
= 7797 5
imp 7802 89
all 7803
imp 7804 89
imp 118 7805
imp 7801 7806
all 7807
spec 135 7677 1625
spec 7808 754 7809
spec 7795 755 7810
* 746 178
+ 7812 1
= 7813 1981
imp 7814 89
all 7815
imp 7816 89
= 7656 7812
imp 7818 89
all 7819
imp 7820 89
* 2046 374
= 7670 7822
imp 7823 89
all 7824
imp 7825 89
+ 7822 1
= 7827 5
imp 7828 89
all 7829
imp 7830 89
imp 7831 7674
imp 7826 7832
* 414 6
spec 7808 7834 7809
spec 7833 754 7835
= 7677 7834
= 7655 1
imp 7838 7674
spec 120 7677 1625
spec 7839 7834 7840
= 1 7812
mulS 414 5
law 7843
refl 7834
law 7845
subst 7842 7834 7677 7844 7846
mp 7837 7841 7847
mp 7821 7836 7848
= 1277 746
imp 7850 89
all 7851
imp 7852 89
= 2507 2046
imp 7854 89
all 7855
imp 7856 89
= 7827 2066
imp 7858 89
all 7859
imp 7860 89
imp 3045 7861
imp 7857 7862
= 2544 1525
imp 7864 89
all 7865
imp 7866 89
* 1525 17
+ 7868 1
* 1525 5
= 7869 7870
imp 7871 89
all 7872
imp 7873 89
imp 118 7874
imp 7867 7875
all 7876
+ 7750 1
= 7878 122
imp 7879 89
all 7880
imp 7881 89
* 7750 17
+ 7883 1
= 7884 158
imp 7885 89
all 7886
imp 7887 89
imp 118 7888
imp 7882 7889
all 7890
all 7891
spec 167 414 1625
spec 7892 414 7893
spec 7877 6 7894
spec 7863 1 7895
spec 102 414 1625
mp 7853 7896 7897
mp 196 7898 1625
mp 7817 7849 7899
mp 7784 7811 7900
= 755 755
spec 7778 17 1625
refl 755
law 7904
mp 7902 7903 7905
intro 7906
mp 7780 7901 7907
mp 7660 7775 7908
mp 7614 7654 7909
= 755 752
= 7605 1
imp 7912 7629
spec 120 755 1625
spec 7913 752 7914
= 1 7597
refl 752
law 7917
subst 7916 752 745 1625 7918
subst 7912 745 752 7919 1625
mp 7911 7915 7920
mp 7610 7910 7921
mp 7603 7604 7922
intro 7923
mp 196 7924 3966
intro 7925
dne 7926
intro 7927
intro 7928
intro 7929
gen 7930
gen 7931
gen 7932
gen 7933
gen 7934
gen 7935
mp 765 7595 7936
intro 7937
= 905 6211
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
= 4347 5227
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
spec 7950 1 1625
= 724 722
spec 7940 5 1625
+ 137 4942
= 1 7956
refl 722
law 7958
subst 7957 722 724 1625 7959
mp 7954 7955 7960
intro 7961
mp 7942 7953 7962
intro 7963
mp 7952 1625 7964
intro 7965
gen 7966
mp 727 1625 7967
intro 7968
dne 7969
mp 7945 1625 7970
intro 7971
gen 7972
mp 730 1625 7973
intro 7974
dne 7975
intro 7976
gen 7977
gen 7978
gen 7979
mp 744 7938 7980
intro 7981
= 723 122
imp 7983 89
all 7984
imp 7985 89
+ 122 156
= 723 7987
imp 7988 89
all 7989
imp 7990 89
= 723 156
imp 7992 89
all 7993
imp 7994 89
= 827 6396
imp 7996 89
all 7997
imp 7998 89
= 827 137
imp 8000 89
all 8001
imp 8002 89
imp 7999 8003
imp 6440 8004
= 993 18
imp 8006 89
all 8007
imp 8008 89
= 993 17
imp 8010 89
all 8011
imp 8012 89
imp 8009 8013
imp 6481 8014
all 8015
spec 707 122 1625
spec 8016 17 8017
spec 8005 158 8018
= 158 158
spec 7993 5 1625
refl 158
law 8022
mp 8020 8021 8023
intro 8024
mp 7995 8019 8025
= 310 709
spec 7989 1 1625
= 721 1
= 1 7987
refl 709
law 8031
subst 8030 709 710 1625 8032
+ 0 721
= 1 8034
= 8034 1
+ 0 6707
spec 3 6707 1625
= 8034 2
* 1 137
= 723 8040
spec 66 122 1625
spec 8041 1 8042
refl 710
law 8044
subst 8039 310 6707 8043 8045
subst 8036 8037 6707 8038 8046
subst 8035 710 6707 8047 8045
subst 8029 6707 710 8048 8043
subst 8029 710 709 8033 8049
mp 8027 8028 8050
intro 8051
mp 7991 8026 8052
mp 7986 1625 8053
intro 8054
gen 8055
mp 713 1625 8056
intro 8057
dne 8058
mp 314 1625 8059
intro 8060
gen 8061
mp 716 1625 8062
intro 8063
dne 8064
intro 8065
gen 8066
gen 8067
mp 720 7982 8068
intro 8069
= 310 6240
imp 8071 89
all 8072
imp 8073 89
= 723 17
imp 8075 89
all 8076
imp 8077 89
= 723 18
imp 8079 89
all 8080
imp 8081 89
imp 8082 4800
imp 8078 8083
= 827 17
imp 8085 89
all 8086
imp 8087 89
= 827 18
imp 8089 89
all 8090
imp 8091 89
imp 8092 6440
imp 8088 8093
all 8094
spec 702 17 1625
spec 8095 1 8096
spec 8084 5 8097
mp 318 8098 1625
spec 3777 1 3778
subst 4800 8 13 8100 1625
mp 8074 8099 8101
intro 8102
intro 8103
gen 8104
gen 8105
gen 8106
mp 708 8070 8107
intro 8108
= 723 858
imp 8110 89
all 8111
= 827 122
imp 8113 89
all 8114
imp 8115 89
+ 6609 1
= 8117 137
imp 8118 89
all 8119
imp 8120 89
refl 17
law 8122
subst 610 17 0 1625 8123
spec 97 137 1625
subst 6481 0 17 8124 8125
intro 8126
= 123 0
imp 8128 89
all 8129
imp 8130 89
spec 693 17 1625
+ 0 137
= 6339 8133
imp 8134 89
all 8135
imp 8136 89
+ 0 5
= 6813 8138
imp 8139 89
all 8140
imp 8141 89
= 138 0
imp 8143 89
all 8144
imp 8145 89
imp 8142 8146
+ 6409 1
= 8148 18
imp 8149 89
all 8150
imp 8151 89
= 5758 17
imp 8153 89
all 8154
imp 8155 89
imp 8152 8156
all 8157
spec 176 17 1625
spec 8158 0 8159
spec 8147 122 8160
= 8117 8133
imp 8162 89
all 8163
imp 8164 89
= 6339 6609
imp 8166 89
all 8167
imp 8168 89
+ 745 137
= 6353 8170
imp 8171 89
all 8172
imp 8173 89
+ 8170 1
= 8175 5
imp 8176 89
all 8177
imp 8178 89
imp 8179 6365
imp 8174 8180
+ 0 122
spec 6380 858 6381
spec 8181 8182 8183
= 826 858
= 6338 1
imp 8186 6365
spec 120 826 1625
spec 8187 858 8188
= 1 6609
spec 6108 17 6109
refl 858
law 8192
subst 8190 858 826 8191 8193
mp 8185 8189 8194
mp 8169 8184 8195
= 138 8133
imp 8197 89
all 8198
imp 8199 89
= 8175 745
imp 8201 89
all 8202
imp 8203 89
imp 6395 8179
imp 8204 8205
+ 990 745
+ 8207 1
= 8208 17
imp 8209 89
all 8210
imp 8211 89
= 8208 5
imp 8213 89
all 8214
imp 8215 89
imp 118 8216
imp 8212 8217
all 8218
spec 135 858 1625
spec 8219 122 8220
spec 8206 8182 8221
mp 8121 8222 1625
= 122 8182
imp 4953 6395
spec 120 122 1625
spec 8225 8182 8226
= 1 8133
spec 3 122 1625
refl 8182
law 8230
subst 8228 8182 122 8229 8231
mp 8224 8227 8232
mp 8200 8223 8233
mp 8165 8196 8234
mp 8137 8161 8235
mp 8131 8132 8236
mp 572 8127 8237
intro 8238
= 4948 137
imp 8240 89
all 8241
imp 8242 89
= 8117 824
imp 8244 89
all 8245
imp 8246 89
= 8175 6765
imp 8248 89
all 8249
imp 8250 89
+ 6765 1
= 8252 5
imp 8253 89
all 8254
imp 8255 89
imp 8256 8179
imp 8251 8257
spec 8219 723 8220
spec 8258 122 8259
= 858 723
= 6609 1
imp 8262 8179
spec 120 858 1625
spec 8263 723 8264
= 1 824
refl 723
law 8267
subst 8266 723 858 1625 8268
mp 8261 8265 8269
mp 8247 8260 8270
= 7048 137
imp 8272 89
all 8273
imp 8274 89
= 4948 4942
imp 8276 89
all 8277
imp 8278 89
= 8252 4963
imp 8280 89
all 8281
imp 8282 89
+ 4963 1
= 8284 5
imp 8285 89
all 8286
imp 8287 89
imp 8288 8256
imp 8283 8289
+ 5717 1
= 8291 17
imp 8292 89
all 8293
imp 8294 89
= 8291 5
imp 8296 89
all 8297
imp 8298 89
imp 118 8299
imp 8295 8300
all 8301
spec 135 723 1625
spec 8302 721 8303
spec 8290 122 8304
= 5770 990
imp 8306 89
all 8307
imp 8308 89
= 8252 991
imp 8310 89
all 8311
imp 8312 89
imp 118 8313
imp 8309 8314
= 6017 1361
imp 8316 89
all 8317
imp 8318 89
+ 5725 1
= 8320 1672
imp 8321 89
all 8322
imp 8323 89
imp 118 8324
imp 8319 8325
all 8326
= 6072 122
imp 8328 89
all 8329
imp 8330 89
+ 5722 1
= 8332 158
imp 8333 89
all 8334
imp 8335 89
imp 118 8336
imp 8331 8337
all 8338
all 8339
spec 167 137 1625
spec 8340 137 8341
spec 8327 1 8342
spec 8315 5 8343
spec 102 137 1625
mp 6406 8344 8345
imp 6298 1257
spec 216 5 1625
spec 8347 1 8348
mp 210 8349 1625
mp 214 8346 8350
mp 8279 8305 8351
= 721 122
= 4942 1
imp 8354 8288
spec 120 721 1625
spec 8355 122 8356
mp 8353 8357 1625
mp 8275 8352 8358
mp 8243 8271 8359
mp 8121 8239 8360
mp 8116 1625 8361
intro 8362
= 993 137
imp 8364 89
all 8365
imp 8366 89
spec 8365 1 1625
= 6211 6609
+ 1 991
= 8370 6107
= 991 137
imp 8371 8372
+ 1 5725
= 8374 13
= 5725 5
imp 8375 8376
all 8377
spec 46 827 1625
spec 8378 122 8379
spec 8373 137 8380
= 992 1
+ 4942 827
+ 4963 991
= 8384 1
* 745 25
* 990 145
= 8387 1
= 8387 993
refl 8386
law 8390
subst 8389 25 5 1625 8391
subst 8388 824 6609 1625 8392
= 1 8387
* 990 123
+ 4963 993
= 8395 8396
* 1361 8
+ 1672 1674
= 8398 8399
all 8400
spec 74 745 1625
spec 8401 17 8402
spec 8397 1 8403
subst 8394 8386 8383 8404 8391
subst 8385 8386 6609 8393 8405
= 992 8370
= 1 4963
refl 4942
law 8409
subst 8408 4942 137 1625 8410
refl 6211
law 8412
subst 8407 137 4942 8411 8413
subst 8382 8383 6609 8406 8414
mp 8369 8381 8415
mp 8113 8368 8416
intro 8417
mp 8367 1625 8418
intro 8419
gen 8420
mp 117 1625 8421
intro 8422
dne 8423
mp 8116 1625 8424
intro 8425
mp 210 8363 8426
intro 8427
dne 8428
mp 8116 1625 8429
intro 8430
gen 8431
mp 8112 1625 8432
intro 8433
dne 8434
mp 8078 1625 8435
intro 8436
gen 8437
mp 313 1625 8438
intro 8439
dne 8440
intro 8441
intro 8442
gen 8443
gen 8444
gen 8445
mp 703 8109 8446
intro 8447
spec 223 0 3120
mp 692 8449 1625
spec 107 1 1625
mp 107 8450 8451
intro 8452
gen 8453
mp 694 8448 8454
intro 8455
spec 3214 1 1625
subst 495 5 674 1625 3559
= 3868 1
= 3871 1
+ 1 55
= 3874 8
spec 56 1 1625
refl 8461
law 8464
subst 8462 55 1 8463 8465
+ 1 1180
= 3871 8467
refl 2813
law 8469
subst 8468 55 1 8463 8470
subst 8460 8461 674 8466 8471
spec 2814 1 2820
subst 8459 2813 674 8472 8473
= 1105 64
subst 8475 229 1904 1922 4049
subst 3969 2812 674 8474 8476
subst 3969 674 5 8458 8477
mp 679 8457 8478
intro 8479
mp 3216 1625 8480
intro 8481
gen 8482
mp 677 1625 8483
intro 8484
dne 8485
intro 8486
mp 683 1625 8487
spec 3196 1 1625
subst 4047 657 5 1625 4049
subst 786 657 674 8477 8490
mp 675 8489 8491
intro 8492
mp 3198 1625 8493
intro 8494
gen 8495
mp 681 1625 8496
intro 8497
dne 8498
intro 8499
mp 684 8488 8500
intro 8501
gen 8502
mp 688 8456 8503
intro 8504
= 8 51
imp 8506 89
all 8507
imp 8508 89
spec 223 51 3120
spec 227 1 1625
spec 226 51 8511
mp 666 1625 1625
intro 8513
intro 8514
mp 668 1625 8515
intro 8516
dne 8517
spec 534 51 1625
mp 652 8518 8519
mp 656 1625 1625
intro 8521
intro 8522
mp 664 8520 8523
intro 8524
dne 8525
mp 656 8512 8526
mp 8509 8510 8527
spec 5105 1 5106
mp 107 8529 8451
subst 201 0 1 1625 4880
mp 201 1625 8531
intro 8532
mp 3133 8530 8533
mp 282 8528 8534
intro 8535
intro 8536
gen 8537
gen 8538
mp 673 8505 8539
intro 8540
= 558 137
imp 8542 89
imp 557 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 282 8551
spec 570 5 1625
spec 8552 1 8553
mp 282 8554 8534
imp 623 89
all 8556
imp 8557 89
imp 7044 89
all 8559
imp 8560 89
spec 8559 1 1625
imp 587 7044
imp 784 7071
all 8564
imp 7165 7098
all 8566
all 8567
spec 627 122 1625
spec 8568 17 8569
spec 8565 5 8570
spec 8563 1 8571
mp 562 8572 1625
mp 623 8562 8573
intro 8574
mp 8561 1625 8575
intro 8576
gen 8577
mp 564 1625 8578
intro 8579
dne 8580
mp 8558 1625 8581
intro 8582
gen 8583
mp 567 8555 8584
intro 8585
dne 8586
mp 644 1625 8587
intro 8588
= 5 5
imp 201 8590
+ 59 17
= 8592 17
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 196 8597
imp 8598 89
imp 282 8599
imp 8600 89
imp 8591 8601
imp 8602 89
spec 642 5 1625
intro 3559
mp 8591 1625 8605
spec 3134 1 3135
mp 282 8607 1625
mp 3132 8608 6522
intro 8609
dne 8610
intro 8611
mp 8600 8606 8612
intro 8613
mp 8603 8604 8614
intro 8615
mp 644 1625 8616
intro 8617
mp 202 8589 8618
intro 8619
dne 8620
gen 8621
gen 8622
mp 646 8541 8623
intro 8624
spec 3134 17 3135
= 278 178
imp 8627 89
all 8628
imp 8629 89
imp 196 282
imp 8630 8631
spec 1900 203 1901
spec 8632 17 8633
spec 4451 1 4452
mp 107 8635 8451
mp 534 8634 8636
mp 557 1625 1625
intro 8638
intro 8639
mp 561 1625 8640
intro 8641
dne 8642
mp 557 8637 8643
mp 577 8626 8644
mp 5150 8645 8124
intro 8646
dne 8647
intro 8648
mp 611 1625 8649
mp 557 1625 8643
spec 614 5 1625
mp 561 1625 7180
intro 8653
dne 8654
mp 559 8652 8655
intro 8656
mp 616 8651 8657
intro 8658
intro 8659
mp 620 8650 8660
intro 8661
intro 8662
gen 8663
gen 8664
gen 8665
gen 8666
mp 628 8625 8667
intro 8668
imp 6983 89
imp 784 89
all 8671
imp 8672 89
imp 4580 8673
imp 8674 89
imp 4576 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
spec 8678 5 1625
imp 587 7155
imp 784 7059
all 8683
imp 7165 7085
all 8685
all 8686
spec 598 122 1625
spec 8687 17 8688
spec 8684 5 8689
spec 8682 1 8690
mp 562 8691 1625
mp 594 8681 8692
intro 8693
mp 8680 1625 8694
intro 8695
gen 8696
mp 564 1625 8697
intro 8698
dne 8699
mp 8670 1625 8700
intro 8701
gen 8702
mp 567 8555 8703
intro 8704
dne 8705
mp 607 1625 8706
intro 8707
imp 201 4829
+ 4884 1
= 8710 17
imp 8711 89
imp 297 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 282 8717
imp 8718 89
imp 8709 8719
imp 8720 89
spec 605 0 1625
mp 8709 1625 4881
mp 8718 8723 8612
intro 8724
mp 8721 8722 8725
intro 8726
mp 607 1625 8727
intro 8728
mp 202 8708 8729
intro 8730
dne 8731
gen 8732
gen 8733
mp 609 8669 8734
intro 8735
mp 573 1625 8649
spec 588 1 1625
mp 562 8738 1625
intro 8739
intro 8740
mp 591 8737 8741
intro 8742
intro 8743
gen 8744
gen 8745
gen 8746
gen 8747
mp 599 8736 8748
intro 8749
spec 529 1 1625
mp 282 8751 1625
imp 6977 89
all 8753
imp 8754 89
imp 6989 89
all 8756
imp 8757 89
subst 495 5 203 1625 3559
= 7 178
imp 8760 89
all 8761
imp 8762 89
+ 7412 5
= 8764 137
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8763 8769
imp 8770 89
imp 8771 89
all 8772
spec 552 1 1625
spec 551 17 8774
= 7 414
imp 8776 89
all 8777
imp 8778 89
+ 1278 1
= 8780 745
imp 8781 89
imp 8779 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
= 7 746
imp 8791 89
all 8792
imp 8793 89
+ 751 1
= 8795 990
imp 8796 89
imp 8794 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
spec 8803 1 1625
= 179 374
imp 8807 89
all 8808
imp 8809 89
imp 8810 8766
imp 8811 89
spec 8785 5 1625
mp 8810 1625 1625
mp 8765 8814 1625
intro 8815
mp 8812 8813 8816
intro 8817
mp 8787 8806 8818
intro 8819
mp 8805 1625 8820
intro 8821
gen 8822
mp 8767 1625 8823
intro 8824
dne 8825
intro 8826
mp 8768 1625 1625
intro 8828
intro 8829
mp 8770 1625 8830
intro 8831
dne 8832
mp 8768 8827 8833
intro 8834
mp 8763 1625 1625
intro 8836
intro 8837
mp 8770 1625 8838
intro 8839
dne 8840
mp 8763 8835 8841
intro 8842
mp 8771 8843 1625
mp 8790 1625 8844
intro 8845
gen 8846
mp 8773 8775 8847
intro 8848
dne 8849
subst 8758 203 5 8759 8850
mp 8755 1625 8851
intro 8852
gen 8853
mp 206 8752 8854
intro 8855
dne 8856
intro 8857
gen 8858
gen 8859
mp 571 8750 8860
intro 8861
= 541 178
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 539 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 551 8872
all 8873
= 8764 0
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8763 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
ind 551
+ 58 0
= 8886 0
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 534 8891
imp 8892 89
spec 8882 0 1625
spec 534 1 1625
mp 534 1625 8895
* 203 0
+ 8897 0
= 8898 0
spec 8888 0 1625
* 6 0
+ 8901 0
= 8902 1
mul0 203
law 8904
add0 8897
law 8906
subst 8903 8897 0 8905 8907
mp 8899 8900 8908
intro 8909
mp 8890 8896 8910
intro 8911
mp 8893 8894 8912
intro 8913
mp 8884 8885 8914
+ 754 5
= 8916 374
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 8779 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
mp 545 1625 1625
intro 8927
intro 8928
mp 547 1625 8929
intro 8930
dne 8931
* 746 1
+ 8933 5
= 8934 414
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8794 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
= 6 374
imp 8945 89
+ 1217 1
= 8947 414
imp 8948 89
all 8949
imp 8950 89
+ 754 178
= 8952 374
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8951 8957
imp 8958 89
spec 8942 6 1625
= 179 414
imp 8961 89
all 8962
imp 8963 89
imp 3775 89
= 380 5
imp 8966 89
all 8967
imp 8968 89
imp 8965 8969
imp 3045 8970
spec 220 6 1625
spec 8971 374 8972
mp 8964 8973 1625
mp 8946 8974 1625
mp 8951 1625 8975
+ 540 6
= 8977 178
spec 8954 1 1625
+ 751 178
= 8980 1
s 541
+ 751 17
s 8983
= 8984 203
refl 8982
law 8986
subst 8985 541 17 1625 8987
addS 540 5
law 8989
subst 8981 8982 178 8988 8990
mp 8978 8979 8991
intro 8992
mp 8956 8976 8993
intro 8994
mp 8959 8960 8995
intro 8996
mp 8944 1625 8997
intro 8998
+ 754 0
= 9000 374
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 4442 9005
imp 9006 89
spec 8942 0 1625
spec 534 122 1625
mp 4442 1625 9009
* 374 203
+ 9011 0
= 9012 178
spec 9002 203 1625
+ 7834 0
= 9015 1
+ 540 374
= 7677 1
+ 64 1
+ 64 178
= 9019 9020
= 1 414
refl 6
law 9023
subst 2035 6 374 1625 9024
refl 374
law 9026
subst 9022 374 6 9025 9027
+ 58 6
refl 9029
law 9030
subst 9021 6 374 9028 9031
subst 9018 8977 178 8991 9032
mulS 374 1
law 9034
add0 9011
law 9036
subst 9016 9011 9017 9035 9037
subst 9016 9017 178 9033 9038
mp 9013 9014 9039
intro 9040
mp 9004 9010 9041
intro 9042
mp 9007 9008 9043
intro 9044
mp 8944 1625 9045
intro 9046
mp 8946 8999 9047
intro 9048
dne 9049
mp 8944 1625 9050
intro 9051
gen 9052
mp 544 8932 9053
intro 9054
dne 9055
intro 9056
mp 539 1625 1625
intro 9058
intro 9059
mp 547 1625 9060
intro 9061
dne 9062
mp 539 9057 9063
mp 8926 1625 9064
intro 9065
gen 9066
mp 550 1625 9067
intro 9068
dne 9069
intro 9070
gen 9071
mp 8874 8915 9072
gen 9073
mp 553 8862 9074
intro 9075
gen 8636
mp 535 9076 9077
intro 9078
spec 208 1 1625
mp 202 9080 8610
intro 9081
gen 9082
mp 530 9079 9083
intro 9084
imp 297 527
all 9086
all 9087
= 7 6
imp 9089 89
all 9090
imp 9091 89
imp 8763 527
spec 9087 203 1625
spec 9093 1 9094
spec 102 203 1625
mp 9092 9095 9096
gen 9097
intro 9098
all 9093
imp 9087 9100
all 9101
= 7 0
imp 9103 89
all 9104
imp 9105 89
imp 9106 527
all 9107
ind 9087
spec 191 1 1625
imp 107 196
imp 1198 9111
spec 6243 0 6244
spec 9112 1 9113
mp 9106 9114 1625
mp 107 9115 8451
mp 190 9110 9116
intro 9117
dne 9118
intro 9119
gen 9120
mp 9108 9109 9121
spec 308 1 1625
imp 3094 234
imp 282 9124
spec 220 51 1625
spec 9125 1 9126
mp 282 9127 8534
refl 51
law 9129
subst 239 51 1 1625 9130
mp 239 1625 9131
intro 9132
mp 3094 9128 9133
mp 234 9123 9134
mp 248 9135 1625
imp 247 491
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 557 527
spec 9142 1 1625
mp 297 9143 1625
spec 3095 1 3096
mp 234 9145 1625
mp 3093 9146 2672
intro 9147
mp 240 9144 9148
imp 1569 89
imp 247 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
spec 9153 1 1625
imp 318 271
imp 1050 9157
spec 322 1 1625
spec 321 5 9159
spec 9158 17 9160
mp 238 9161 1625
mp 1050 9162 1625
mp 490 3178 9163
intro 9164
mp 9138 9156 9165
intro 9166
intro 9167
mp 238 1625 1625
intro 9169
intro 9170
mp 522 1625 9171
intro 9172
dne 9173
mp 238 9168 9174
intro 9175
mp 522 1625 3180
intro 9177
dne 9178
mp 247 9176 9179
intro 9180
mp 523 9181 1625
mp 9155 1625 9182
intro 9183
gen 9184
mp 525 9149 9185
intro 9186
dne 9187
intro 9188
mp 299 1625 4461
intro 9190
dne 9191
mp 297 9189 9192
intro 9193
mp 299 1625 3260
intro 9195
dne 9196
mp 234 9194 9197
intro 9198
mp 300 1625 1625
intro 9200
intro 9201
mp 302 1625 9202
intro 9203
dne 9204
mp 300 9199 9205
intro 9206
mp 302 1625 9171
intro 9208
dne 9209
mp 238 9207 9210
intro 9211
mp 303 9212 1625
mp 9141 1625 9213
intro 9214
gen 9215
mp 305 9136 9216
intro 9217
dne 9218
mp 526 1625 9219
intro 9220
imp 92 89
imp 247 9222
imp 9223 89
spec 524 1 1625
mp 92 3178 3268
intro 9226
mp 9224 9225 9227
intro 9228
mp 526 1625 9229
intro 9230
mp 248 9221 9231
intro 9232
dne 9233
mp 526 1625 9234
intro 9235
imp 521 1131
imp 9237 89
spec 524 229 1625
mp 521 1625 1625
spec 97 229 1625
subst 682 0 1 6522 9241
mp 682 9240 9242
intro 9243
mp 9238 9239 9244
intro 9245
mp 526 1625 9246
intro 9247
mp 202 9236 9248
intro 9249
dne 9250
intro 9251
intro 9252
imp 581 527
spec 9254 1 1625
imp 131 196
imp 898 9256
spec 6243 5 6244
spec 9257 17 9258
mp 297 9259 1625
= 460 6
imp 9261 89
all 9262
imp 9263 89
imp 9264 131
spec 227 5 1625
spec 9265 17 9266
mp 8810 9267 1625
mp 1253 9260 9268
mp 557 9255 9269
intro 9270
gen 9271
mp 9087 9253 9272
intro 9273
gen 9274
intro 9275
gen 9276
mp 9102 9122 9277
mp 9088 9099 9278
mp 528 9085 9279
intro 9280
imp 514 89
imp 8509 9282
imp 234 9283
all 9284
* 229 229
= 1145 9286
imp 9287 89
all 9288
imp 9289 89
= 1145 348
imp 9291 89
all 9292
imp 9293 89
imp 214 9282
imp 234 9295
all 9296
imp 9297 521
imp 9294 9298
imp 510 9299
spec 505 229 1625
spec 9300 51 9301
= 2980 229
spec 508 0 1625
subst 2983 1904 229 1925 2997
mp 9303 9304 9305
intro 9306
mp 510 9302 9307
+ 1144 51
= 9309 9286
spec 9288 51 1625
= 9309 1
+ 51 2778
= 1 9286
= 9286 1
* 1904 1904
= 9316 1
+ 1904 1904
spec 2784 1904 2791
* 51 1904
+ 9320 9320
= 9321 1
+ 1904 9320
= 9323 2782
= 9320 1
spec 3751 51 3757
subst 9325 2798 1904 2811 9326
refl 9323
law 9328
subst 9324 9320 1904 9327 9329
+ 1 9320
= 9321 9331
refl 9321
law 9333
subst 9332 9320 1904 9327 9334
subst 9322 9323 9318 9330 9335
spec 2814 1904 2820
subst 9317 9321 9318 9336 9337
subst 9317 9318 9313 9319 9338
* 1904 229
= 9340 2812
refl 9340
law 9342
subst 9341 229 1904 1922 9343
* 1 229
= 9286 9345
refl 9286
law 9347
subst 9346 229 1904 1922 9348
subst 9315 9340 9316 9344 9349
subst 9315 9316 9313 9339 9350
subst 9314 9286 9313 9351 9348
+ 2778 51
= 9353 1
+ 51 2781
= 9355 278
refl 9355
law 9357
subst 9356 2781 2778 2792 9358
+ 2778 1
+ 51 2782
= 9360 9361
spec 2789 1904 2790
spec 9362 51 9363
subst 9354 9355 9313 9359 9364
= 9309 2793
refl 9309
law 9367
subst 9366 1144 2778 2855 9368
subst 9312 9353 9313 9365 9369
subst 9312 9313 9286 9352 9370
mp 9310 9311 9371
intro 9372
mp 9290 9308 9373
= 230 51
imp 9375 89
all 9376
imp 9377 89
spec 191 51 1625
imp 118 234
imp 408 9380
all 9381
spec 135 229 1625
spec 9382 1 9383
spec 9381 51 9384
mp 234 9385 1625
mp 8509 9386 1625
mp 9378 9379 9387
intro 9388
intro 9389
intro 9390
gen 9391
mp 9285 9374 9392
mp 521 9281 9393
intro 9394
= 354 137
imp 9396 89
all 9397
imp 9398 89
= 415 348
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9399 9404
imp 9405 89
imp 9406 118
all 9407
imp 9408 491
imp 234 9409
all 9410
imp 9411 89
imp 408 9412
imp 9413 89
imp 501 9414
imp 9414 501
imp 9416 89
imp 9415 9417
spec 485 5 1625
mp 9416 1625 1625
intro 9420
intro 9421
mp 9418 9419 9422
intro 9423
dne 9424
mp 408 1625 1625
imp 1257 9150
imp 234 9427
spec 9428 1 1625
mp 234 9429 1625
imp 3045 89
imp 9431 1257
spec 343 5 1625
spec 9432 1 9433
imp 9406 89
all 9435
spec 396 17 1625
= 415 137
imp 9438 89
all 9439
imp 9440 89
spec 191 122 1625
* 374 374
+ 9443 1
= 9444 137
imp 9445 89
all 9446
imp 9447 89
= 415 9443
imp 9449 89
all 9450
imp 9451 89
* 414 414
= 1277 9453
imp 9454 89
all 9455
imp 9456 89
+ 9453 1
= 9458 5
imp 9459 89
all 9460
imp 9461 89
imp 9462 7572
imp 9457 9463
= 2507 17
imp 9465 89
all 9466
imp 9467 89
= 2507 5
imp 9469 89
all 9470
imp 9471 89
imp 118 9472
imp 9468 9473
all 9474
* 178 178
spec 135 374 1625
spec 9475 9476 9477
spec 9464 122 9478
mp 9452 9479 1625
= 9444 345
imp 9481 89
all 9482
imp 9483 89
= 9458 450
imp 9485 89
all 9486
imp 9487 89
= 451 5
imp 9489 89
all 9490
imp 9491 89
imp 9492 9462
imp 9488 9493
* 746 746
+ 9495 1
= 9496 17
imp 9497 89
all 9498
imp 9499 89
= 9496 5
imp 9501 89
all 9502
imp 9503 89
imp 118 9504
imp 9500 9505
all 9506
* 1 1
spec 135 9476 1625
spec 9507 9508 9509
spec 9494 122 9510
= 9458 69
imp 9512 89
all 9513
imp 9514 89
imp 3055 9515
imp 3051 9516
= 1277 122
imp 9518 89
all 9519
imp 9520 89
= 7718 158
imp 9522 89
all 9523
imp 9524 89
imp 118 9525
imp 9521 9526
all 9527
= 2507 122
imp 9529 89
all 9530
imp 9531 89
= 7789 158
imp 9533 89
all 9534
imp 9535 89
imp 118 9536
imp 9532 9537
all 9538
all 9539
spec 167 178 1625
spec 9540 1 9541
spec 9528 178 9542
spec 9517 1 9543
imp 131 3055
imp 419 9545
= 1277 17
imp 9547 89
all 9548
imp 9549 89
imp 118 7572
imp 9550 9551
all 9552
spec 135 178 1625
spec 9553 5 9554
spec 9546 1 9555
mp 4313 9556 1625
= 354 745
imp 9558 89
all 9559
imp 9560 89
= 1277 348
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9561 9566
imp 9567 89
imp 9568 131
spec 9569 1 1625
mp 9406 9570 1625
mp 118 9557 9571
mp 3045 9544 9572
mp 3045 9573 9572
mp 9484 9511 9574
mp 9399 1625 1625
intro 9576
intro 9577
mp 9405 1625 9578
intro 9579
dne 9580
mp 9399 9575 9581
mp 9448 9480 9582
mp 9441 9442 9583
mp 89 1625 9584
intro 9585
gen 9586
mp 9436 9437 9587
intro 9588
dne 9589
intro 9590
mp 341 9434 9591
mp 214 9430 9592
mp 490 9593 1625
intro 9594
intro 9595
intro 9596
gen 9597
mp 9411 9426 9598
intro 9599
mp 9414 9425 9600
intro 9601
intro 9602
intro 9603
gen 9604
gen 9605
mp 506 9395 9606
intro 9607
mp 234 1625 3263
imp 467 89
all 9610
spec 396 5 1625
imp 3045 248
imp 1565 9613
imp 318 9614
spec 412 5 1625
spec 9615 17 9616
mp 1050 9617 1625
mp 408 9618 1625
imp 196 3045
imp 7392 9620
spec 3058 203 3059
spec 9621 17 9622
imp 131 9264
spec 185 5 1625
spec 9624 1 9625
imp 9406 131
spec 9627 1 1625
mp 467 9628 1625
mp 118 9626 9629
mp 183 9623 9630
imp 9406 581
spec 448 17 1625
mp 1565 9633 1934
spec 9632 1 9634
mp 467 9635 1625
mp 557 9631 9636
mp 898 9619 9637
mp 1575 9638 1625
mp 89 1625 9639
intro 9640
gen 9641
mp 9611 9612 9642
intro 9643
dne 9644
intro 9645
intro 9646
intro 9647
gen 9648
mp 477 9609 9649
intro 9650
intro 9651
mp 481 1625 9652
mp 234 9123 1625
mp 248 9654 1625
imp 9568 118
all 9656
imp 9657 9150
imp 234 9658
spec 9659 1 1625
spec 276 1 1625
spec 275 17 9661
= 64 17
spec 488 5 1625
* 5 17
= 9665 1
= 1 69
= 70 3887
spec 66 5 1625
spec 9668 1 9669
refl 59
law 9671
subst 9667 59 64 9670 9672
subst 9666 59 17 1625 9673
mp 9663 9664 9674
intro 9675
mp 490 9662 9676
spec 112 51 1625
mp 652 1903 9678
mp 1565 9679 1625
mp 577 8626 9680
mp 5150 9681 8124
intro 9682
mp 4914 9677 9683
mp 201 9684 8531
intro 9685
mp 3133 8530 9686
mp 282 9127 9687
imp 3045 787
spec 199 5 1625
spec 9689 17 9690
mp 898 9691 1625
= 70 17
spec 53 5 1625
subst 9693 51 1 2672 9694
subst 9667 59 5 9695 9672
subst 786 59 17 1625 9696
mp 7231 9692 9697
intro 9698
mp 239 9699 9131
intro 9700
mp 3094 9688 9701
mp 234 9660 9702
= 451 137
imp 9704 89
all 9705
imp 9706 89
* 122 122
+ 9708 1
= 9709 745
imp 9710 89
all 9711
imp 9712 89
imp 9713 9569
= 451 990
imp 9715 89
all 9716
imp 9717 89
= 354 990
imp 9719 89
all 9720
imp 9721 89
= 2507 348
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9722 9727
imp 9728 89
imp 9729 118
imp 9718 9730
all 9731
spec 471 122 1625
spec 9732 5 9733
spec 9714 1 9734
all 585
imp 9736 89
= 451 582
imp 9738 89
all 9739
imp 9740 89
= 9709 770
imp 9742 89
all 9743
imp 9744 89
= 7144 5
imp 9746 89
all 9747
imp 9748 89
= 9709 5
imp 9750 89
all 9751
imp 9752 89
imp 9749 9753
imp 9745 9754
* 137 137
+ 9756 1
= 9757 17
imp 9758 89
all 9759
imp 9760 89
= 9757 5
imp 9762 89
all 9763
imp 9764 89
imp 118 9765
imp 9761 9766
all 9767
spec 135 345 1625
spec 9768 69 9769
spec 9755 122 9770
= 25 17
imp 9772 89
all 9773
imp 9774 89
= 123 137
imp 9776 89
all 9777
imp 9778 89
= 9709 721
imp 9780 89
all 9781
imp 9782 89
imp 131 9783
imp 9779 9784
= 138 745
imp 9786 89
all 9787
imp 9788 89
= 157 824
imp 9790 89
all 9791
imp 9792 89
imp 118 9793
imp 9789 9794
all 9795
= 7048 158
imp 9797 89
all 9798
imp 9799 89
imp 118 9800
imp 7376 9801
all 9802
all 9803
spec 167 5 1625
spec 9804 17 9805
spec 9796 5 9806
spec 9785 5 9807
imp 127 89
imp 6187 89
imp 9810 7401
spec 216 17 1625
spec 9811 5 9812
mp 9809 9813 1625
mp 1253 9808 9814
spec 102 5 1625
mp 9775 9815 9816
mp 9741 9771 9817
= 69 122
imp 7190 9749
spec 120 69 1625
spec 9820 122 9821
mp 9819 9822 1625
mp 9737 9818 9823
mp 9707 9735 9824
mp 9406 9825 1625
intro 9826
gen 9827
mp 9408 9703 9828
mp 490 9829 9676
mp 89 1625 9830
intro 9831
all 9627
spec 9659 5 1625
mp 408 9834 1625
= 9709 137
imp 9836 89
all 9837
imp 9838 89
= 9757 745
imp 9840 89
all 9841
imp 9842 89
imp 9568 6187
imp 9843 9844
spec 9732 17 9733
spec 9845 1 9846
= 9709 582
imp 9848 89
all 9849
imp 9850 89
= 9757 770
imp 9852 89
all 9853
imp 9854 89
imp 9749 9765
imp 9855 9856
* 745 745
+ 9858 1
= 9859 17
imp 9860 89
all 9861
imp 9862 89
= 9859 5
imp 9864 89
all 9865
imp 9866 89
imp 118 9867
imp 9863 9868
all 9869
spec 135 450 1625
spec 9870 69 9871
spec 9857 122 9872
= 9757 721
imp 9874 89
all 9875
imp 9876 89
imp 6187 9877
imp 6391 9878
= 7048 824
imp 9880 89
all 9881
imp 9882 89
imp 118 9883
imp 6406 9884
all 9885
= 8252 158
imp 9887 89
all 9888
imp 9889 89
imp 118 9890
imp 6420 9891
all 9892
all 9893
spec 167 17 1625
spec 9894 17 9895
spec 9886 17 9896
spec 9879 5 9897
mp 6387 9898 6435
mp 127 9899 1625
mp 9851 9873 9900
mp 9737 9901 9823
mp 9839 9847 9902
mp 9406 9903 1625
intro 9904
gen 9905
mp 9833 9835 9906
mp 1050 9907 1625
mp 89 1625 9908
intro 9909
mp 210 9832 9910
intro 9911
dne 9912
mp 89 1625 9913
intro 9914
gen 9915
mp 237 1625 9916
intro 9917
dne 9918
intro 9919
mp 297 9920 9192
intro 9921
mp 234 9922 9197
intro 9923
mp 300 9924 9205
intro 9925
mp 238 9926 9210
intro 9927
mp 303 9928 1625
mp 89 1625 9929
intro 9930
gen 9931
mp 305 9655 9932
intro 9933
dne 9934
intro 9935
dne 9936
intro 9937
mp 477 1625 1625
intro 9939
intro 9940
mp 479 1625 9941
intro 9942
dne 9943
mp 477 9938 9944
intro 9945
mp 479 1625 3260
intro 9947
dne 9948
mp 234 9946 9949
intro 9950
mp 480 9951 1625
intro 9952
mp 482 9653 9953
intro 9954
gen 9955
mp 486 9608 9956
intro 9957
spec 343 1 1625
spec 342 5 9959
= 460 122
imp 9961 89
all 9962
imp 9963 89
spec 191 17 1625
+ 348 1
= 9966 122
imp 9967 89
all 9968
imp 9969 89
= 415 9476
imp 9971 89
all 9972
imp 9973 89
+ 9476 1
= 9975 5
imp 9976 89
all 9977
imp 9978 89
imp 9979 3055
imp 9974 9980
* 203 203
spec 9553 9982 9554
spec 9981 17 9983
mp 464 1625 1625
intro 9985
intro 9986
mp 466 1625 9987
intro 9988
dne 9989
mp 464 9984 9990
= 9966 450
imp 9992 89
all 9993
imp 9994 89
= 9975 9708
imp 9996 89
all 9997
imp 9998 89
imp 9753 9979
imp 9999 10000
= 9444 17
imp 10002 89
all 10003
imp 10004 89
= 9444 5
imp 10006 89
all 10007
imp 10008 89
imp 118 10009
imp 10005 10010
all 10011
spec 135 9982 1625
spec 10012 345 10013
spec 10001 17 10014
= 9975 158
imp 10016 89
all 10017
imp 10018 89
imp 196 10019
imp 898 10020
* 374 17
+ 10022 1
= 10023 721
imp 10024 89
all 10025
imp 10026 89
imp 118 10027
imp 2168 10028
all 10029
* 414 17
+ 10031 1
= 10032 158
imp 10033 89
all 10034
imp 10035 89
imp 118 10036
imp 419 10037
all 10038
all 10039
spec 167 203 1625
spec 10040 5 10041
spec 10030 203 10042
spec 10021 5 10043
mp 297 10044 1625
mp 297 10045 1625
mp 9995 10015 10046
mp 455 10047 1625
mp 9970 9991 10048
mp 9964 9965 10049
intro 10050
mp 298 9960 10051
intro 10052
intro 10053
gen 10054
gen 10055
gen 10056
mp 472 9958 10057
intro 10058
imp 467 557
imp 1565 10060
spec 445 5 1625
spec 10061 1 10062
mp 408 10063 1625
mp 373 10064 1625
intro 10065
gen 10066
intro 10067
gen 10068
mp 449 10059 10069
intro 10070
= 451 17
imp 10072 89
all 10073
imp 10074 89
= 179 450
imp 10076 89
all 10077
imp 10078 89
= 460 9708
imp 10080 89
all 10081
imp 10082 89
imp 9753 3045
imp 10083 10084
spec 3058 345 3059
spec 10085 5 10086
spec 441 5 1625
mp 408 10088 1625
mp 10079 10087 10089
= 451 345
imp 10091 89
all 10092
imp 10093 89
= 9709 450
imp 10095 89
all 10096
imp 10097 89
imp 9492 9753
imp 10098 10099
spec 9768 9508 9769
spec 10100 5 10101
= 9709 69
imp 10103 89
all 10104
imp 10105 89
imp 131 10106
imp 127 10107
spec 9804 1 9805
spec 165 5 10109
spec 10108 1 10110
mp 118 10111 1625
mp 118 10112 1625
mp 10094 10102 10113
mp 366 1625 1625
intro 10115
intro 10116
mp 372 1625 10117
intro 10118
dne 10119
mp 366 10114 10120
mp 10075 10090 10121
mp 3032 3033 10122
intro 10123
mp 210 6301 10124
intro 10125
intro 10126
gen 10127
gen 10128
mp 446 10071 10129
intro 10130
+ 1181 1
= 10132 345
imp 10133 89
all 10134
imp 10135 89
= 7 1181
imp 10137 89
all 10138
imp 10139 89
s 3733
= 179 10141
imp 10142 89
all 10143
imp 10144 89
+ 10141 1
= 10146 5
imp 10147 89
all 10148
imp 10149 89
imp 10150 196
imp 10145 10151
s 55
spec 6243 10153 6244
spec 10152 9508 10154
= 203 10153
= 6 1
imp 10157 196
spec 120 203 1625
spec 10158 10153 10159
= 1 1181
= 1181 1
spec 15 1 1625
spec 14 51 10163
= 1 3776
= 3776 1
s 2992
= 3784 203
add0 1
law 10169
refl 10167
law 10171
subst 10168 2992 1 10170 10172
addS 1 0
law 10174
subst 10166 10167 203 10173 10175
refl 2793
law 10177
subst 10165 2793 203 10176 10178
= 1181 203
refl 10153
law 10181
subst 10180 55 1 8463 10182
subst 10162 203 2793 10179 10183
subst 10162 2793 278 10164 10184
subst 10161 10153 278 10185 10182
subst 10157 2793 278 10164 10179
subst 10157 278 10153 10186 10187
mp 10156 10160 10188
mp 10140 10155 10189
= 10146 450
imp 10191 89
all 10192
imp 10193 89
imp 9492 10150
imp 10194 10195
* 51 122
s 10197
+ 10198 1
= 10199 17
imp 10200 89
all 10201
imp 10202 89
= 10199 5
imp 10204 89
all 10205
imp 10206 89
imp 118 10207
imp 10203 10208
all 10209
spec 135 10153 1625
spec 10210 9508 10211
spec 10196 9508 10212
= 10146 69
imp 10214 89
all 10215
imp 10216 89
imp 118 10217
imp 423 10218
imp 408 10219
= 10146 158
imp 10221 89
all 10222
imp 10223 89
imp 118 10224
imp 423 10225
imp 1565 10226
all 10227
all 10228
spec 435 51 1625
spec 10229 1 10230
spec 10228 1 10231
spec 10220 1 10232
mp 234 10233 1625
spec 1897 1 1902
mp 652 10235 9678
mp 234 10236 1625
mp 282 10234 10237
spec 102 1 1625
mp 102 10238 10239
mp 10136 10213 10240
= 9508 9508
= 345 1
imp 10243 9492
spec 120 9508 1625
spec 10244 9508 10245
refl 9508
law 10247
mp 10242 10246 10248
mp 358 10241 10249
mp 10136 10190 10250
intro 10251
gen 10252
mp 442 10131 10253
intro 10254
= 425 10031
imp 10256 89
all 10257
imp 10258 89
* 745 122
s 10260
+ 10261 1
* 746 122
= 10262 10263
imp 10264 89
all 10265
imp 10266 89
+ 10263 1
= 10268 5
imp 10269 89
all 10270
imp 10271 89
= 10262 5
imp 10273 89
all 10274
imp 10275 89
imp 10272 10276
imp 10267 10277
* 990 137
s 10279
+ 10280 1
= 10281 17
imp 10282 89
all 10283
imp 10284 89
= 10281 5
imp 10286 89
all 10287
imp 10288 89
imp 118 10289
imp 10285 10290
all 10291
s 158
spec 135 10293 1625
spec 10292 1278 10294
spec 10278 70 10295
+ 156 51
+ 10297 1
= 10298 10031
imp 10299 89
all 10300
imp 10301 89
= 425 10297
imp 10303 89
all 10304
imp 10305 89
+ 10260 51
= 10262 10307
imp 10308 89
all 10309
imp 10310 89
+ 10307 1
= 10312 5
imp 10313 89
all 10314
imp 10315 89
imp 10316 10276
imp 10311 10317
+ 158 51
spec 10292 10319 10294
spec 10318 1278 10320
= 10293 10319
= 424 1
imp 10323 10276
spec 120 10293 1625
spec 10324 10319 10325
+ 51 2951
= 1 10297
= 10297 1
+ 2951 51
* 17 137
+ 10331 1
+ 1 10331
= 10332 10333
spec 15 2951 1625
spec 10334 51 10335
= 10297 2793
spec 8041 5 8042
refl 10319
law 10339
subst 10337 158 2951 10338 10340
subst 10329 10330 10327 10336 10341
subst 10328 10319 10327 10342 10340
+ 10331 51
= 1 10344
= 10344 1
+ 2951 0
s 10347
+ 10331 0
s 10349
= 10350 203
add0 2951
law 10352
refl 10348
law 10354
subst 10351 10347 2951 10353 10355
addS 2951 0
law 10357
subst 10346 10348 2952 10356 10358
refl 10330
law 10360
subst 10345 10330 2952 10359 10361
= 424 203
refl 10293
law 10364
subst 10363 158 2951 10338 10365
subst 10323 2952 10330 10362 10366
subst 10323 10330 10327 10336 10367
subst 10323 10327 10319 10343 10368
mp 10322 10326 10369
mp 10306 10321 10370
+ 156 17
+ 10372 1
= 10373 10031
imp 10374 89
all 10375
imp 10376 89
= 10298 10372
imp 10378 89
all 10379
imp 10380 89
+ 10260 122
= 10312 10382
imp 10383 89
all 10384
imp 10385 89
+ 10382 1
= 10387 5
imp 10388 89
all 10389
imp 10390 89
imp 10391 10316
imp 10386 10392
+ 10279 51
+ 10394 1
= 10395 17
imp 10396 89
all 10397
imp 10398 89
= 10395 5
imp 10400 89
all 10401
imp 10402 89
imp 118 10403
imp 10399 10404
all 10405
+ 158 5
spec 135 10319 1625
spec 10406 10407 10408
spec 10393 1278 10409
= 157 156
imp 10411 89
all 10412
imp 10413 89
+ 10260 1
= 10415 10260
imp 10416 89
all 10417
imp 10418 89
+ 10260 5
= 10312 10420
imp 10421 89
all 10422
imp 10423 89
imp 282 10424
imp 10419 10425
+ 10279 1
= 10427 10279
imp 10428 89
all 10429
imp 10430 89
+ 10279 17
+ 10432 1
+ 10279 5
= 10433 10434
imp 10435 89
all 10436
imp 10437 89
imp 118 10438
imp 10431 10439
all 10440
* 1361 745
+ 10442 1
= 10443 122
imp 10444 89
all 10445
imp 10446 89
+ 10442 17
+ 10448 1
= 10449 145
imp 10450 89
all 10451
imp 10452 89
imp 118 10453
imp 10447 10454
all 10455
all 10456
spec 154 158 1625
spec 10457 158 10458
spec 10441 51 10459
spec 10426 5 10460
spec 102 158 1625
mp 10414 10461 10462
mp 423 10463 1625
mp 10381 10410 10464
= 10407 1278
= 10372 1
imp 10467 10391
spec 120 10407 1625
spec 10468 1278 10469
+ 5 2951
= 1 10031
= 10031 1
+ 51 122
* 10474 5
+ 51 137
* 10476 17
= 10477 1
+ 1180 158
+ 3733 156
= 10480 1
+ 5 158
+ 17 156
= 10483 25
refl 10482
law 10485
subst 10484 158 2951 10338 10486
+ 1 156
= 10480 10488
refl 10479
law 10490
subst 10489 1180 5 3739 10491
subst 10481 10482 10471 10487 10492
* 10476 1
+ 55 723
= 10494 10495
spec 2818 122 2819
spec 10496 5 10497
subst 10478 10479 10471 10493 10498
= 10031 3887
= 414 1
+ 122 51
spec 6108 51 6109
+ 137 51
= 1 10504
= 10504 1
s 5611
s 6650
= 10508 203
refl 10507
law 10510
subst 10509 5611 122 5613 10511
addS 122 0
law 10513
subst 10506 10507 374 10512 10514
refl 10502
law 10516
subst 10505 10502 374 10515 10517
subst 10501 10502 10474 10503 10518
refl 1278
law 10520
subst 10500 374 10474 10519 10521
subst 10473 10475 10471 10499 10522
subst 10472 1278 10471 10523 10521
+ 2951 5
spec 10334 5 10335
= 10372 42
refl 10407
law 10528
subst 10527 158 2951 10338 10529
subst 10467 10525 10471 10526 10530
subst 10467 10471 1278 10524 10531
mp 10466 10470 10532
mp 10377 10465 10533
mp 10302 10371 10534
mp 10259 10296 10535
= 1277 137
imp 10537 89
all 10538
imp 10539 89
= 10268 721
imp 10541 89
all 10542
imp 10543 89
imp 131 10544
imp 10540 10545
= 2507 745
imp 10547 89
all 10548
imp 10549 89
= 7789 824
imp 10551 89
all 10552
imp 10553 89
imp 118 10554
imp 10550 10555
all 10556
= 2544 122
imp 10558 89
all 10559
imp 10560 89
= 7869 158
imp 10562 89
all 10563
imp 10564 89
imp 118 10565
imp 10561 10566
all 10567
all 10568
spec 167 374 1625
spec 10569 17 10570
spec 10557 5 10571
spec 10546 1 10572
mp 419 10573 1625
mp 118 10574 1625
mp 10036 10536 10575
intro 10576
intro 10577
intro 10578
gen 10579
gen 10580
gen 10581
gen 10582
mp 436 10255 10583
intro 10584
= 17 51
imp 10586 89
imp 787 248
imp 10587 10588
imp 318 10589
spec 403 5 1625
spec 10590 1 10591
mp 271 10592 1625
= 51 5
spec 3095 5 3096
mp 408 10595 1625
subst 495 5 51 1625 3559
mp 10594 10596 10597
intro 10598
mp 399 10593 10599
spec 9689 1 9690
mp 196 10601 1625
mp 197 10600 10602
intro 10603
intro 10604
intro 10605
gen 10606
gen 10607
mp 413 10585 10608
intro 10609
spec 243 5 3307
mp 271 10611 1625
mp 399 10612 1625
mp 114 1625 10613
intro 10614
intro 10615
intro 10616
intro 10617
gen 10618
gen 10619
mp 404 10610 10620
intro 10621
= 354 178
imp 10623 89
all 10624
imp 10625 89
= 8947 348
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10626 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 396 10636
all 10637
= 354 0
imp 10639 89
all 10640
imp 10641 89
= 278 348
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10642 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
ind 396
spec 10650 0 1625
mp 337 10654 1625
intro 10655
mp 10652 10653 10656
= 354 414
imp 10658 89
all 10659
imp 10660 89
s 414
+ 10662 1
= 10663 348
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10661 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 467 10673
spec 392 5 1625
spec 10674 1 10675
mp 373 10676 1625
mp 390 1625 10677
intro 10678
gen 10679
mp 395 1625 10680
intro 10681
dne 10682
intro 10683
gen 10684
mp 10638 10657 10685
mp 397 10622 10686
intro 10687
= 9966 178
imp 10689 89
all 10690
imp 10691 89
s 6
* 10693 10693
= 8947 10694
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 10692 10699
imp 10700 89
spec 388 203 1625
* 1217 1217
= 7 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 9979 10708
imp 10709 89
= 8 9476
imp 10711 89
all 10712
imp 10713 89
= 348 1
imp 10714 10715
imp 9979 10716
spec 224 9982 1625
spec 10717 6 10718
imp 8969 89
= 8 374
imp 10721 89
all 10722
imp 10723 89
imp 10720 10724
spec 343 6 1625
spec 10725 9982 10726
mp 10631 10727 1625
mp 10692 10719 10728
mp 370 1625 1625
intro 10730
intro 10731
mp 372 1625 10732
intro 10733
dne 10734
mp 370 10729 10735
spec 361 203 1625
subst 10710 9982 6 10736 10737
mp 10701 10702 10738
intro 10739
mp 390 1625 10740
intro 10741
spec 388 1 1625
imp 131 9492
imp 455 10744
= 9709 17
imp 10746 89
all 10747
imp 10748 89
imp 118 9753
imp 10749 10750
all 10751
spec 135 9508 1625
spec 10752 5 10753
spec 10745 6 10754
mp 366 10755 10120
mp 6318 10756 6335
mp 10626 1625 10757
mp 10630 10758 1625
intro 10759
mp 10633 10743 10760
intro 10761
mp 390 1625 10762
intro 10763
mp 10631 10742 10764
intro 10765
dne 10766
intro 10767
gen 10768
gen 10769
mp 393 10688 10770
intro 10771
spec 102 9508 1625
mp 358 1625 10773
spec 352 1 1625
mp 352 10774 10775
intro 10776
gen 10777
mp 362 10772 10778
intro 10779
s 9508
+ 10781 674
= 10782 9982
spec 350 674 1625
+ 346 3688
= 10785 1
+ 1 9508
+ 1 10787
+ 51 10788
= 1 348
* 278 278
* 2785 2785
= 10792 1
+ 278 10787
spec 2789 1 2790
spec 2788 10787 10795
* 1 278
+ 3749 10797
* 5 2785
+ 3723 10799
= 10800 1
+ 278 10797
+ 2785 10799
= 10803 2786
= 10799 1
+ 52 9508
* 5 51
+ 10807 345
+ 1 345
= 10808 10809
spec 53 1 1625
refl 10806
law 10812
subst 10810 52 1 10811 10813
* 5 278
+ 10807 59
= 10815 10816
spec 74 1 1625
spec 73 51 10818
spec 10817 1 10819
subst 10805 10806 10787 10814 10820
refl 10802
law 10822
subst 10804 10797 10787 10821 10823
+ 1 10799
= 10800 10825
= 3723 1
= 3732 1
+ 51 55
= 3736 278
refl 10829
law 10831
subst 10830 55 1 8463 10832
= 3732 8467
refl 3750
law 10835
subst 10834 330 51 2802 10836
subst 10828 10829 278 10833 10837
spec 3751 1 3757
subst 10827 3750 278 10838 10839
refl 10798
law 10841
subst 10826 3749 278 10840 10842
subst 10801 10802 10794 10824 10843
spec 2818 1 2819
spec 2817 278 10845
subst 10793 10798 10794 10844 10846
subst 10793 10794 10789 10796 10847
* 278 203
* 2785 6
= 10850 2815
refl 10849
law 10852
subst 10851 203 278 10187 10853
* 1 6
= 348 10855
refl 9982
law 10857
subst 10856 203 278 10187 10858
subst 10715 10849 10791 10854 10859
subst 10715 10791 10789 10848 10860
subst 10790 9982 10789 10861 10858
+ 51 9508
+ 10863 674
+ 51 345
+ 10865 3688
= 10866 1
+ 9508 674
+ 51 10868
+ 345 3688
+ 51 10870
= 10871 278
= 10870 1
+ 9508 1
+ 1 10874
+ 345 5
+ 5 10876
= 10877 8
= 354 10809
spec 15 9508 1625
spec 10879 1 10880
refl 10875
law 10882
subst 10878 10874 10787 10881 10883
+ 345 8
+ 5 354
= 10885 10886
+ 450 8
+ 5 451
= 10888 10889
all 10890
spec 34 9508 1625
spec 10891 1 10892
spec 10887 1 10893
subst 10873 10875 10788 10884 10894
refl 10869
law 10896
subst 10872 10868 10788 10895 10897
+ 10865 1
+ 51 354
= 10899 10900
spec 2789 9508 2790
spec 10901 674 10902
subst 10867 10869 10789 10898 10903
+ 1 3688
= 10785 10905
= 346 1
+ 9508 51
spec 10879 51 10880
+ 345 51
= 1 10910
= 10910 1
+ 9508 0
s 10913
+ 345 0
s 10915
= 10916 203
add0 9508
law 10918
refl 10914
law 10920
subst 10917 10913 9508 10919 10921
addS 9508 0
law 10923
subst 10912 10914 10781 10922 10924
refl 10908
law 10926
subst 10911 10908 10781 10925 10927
subst 10907 10908 10863 10909 10928
refl 10782
law 10930
subst 10906 10781 10863 10929 10931
subst 10786 10864 10789 10904 10932
subst 10786 10789 9982 10862 10933
mp 10783 10784 10934
intro 10935
gen 10936
mp 353 10780 10937
intro 10938
mp 196 1625 3966
intro 10940
dne 10941
intro 10942
gen 10943
gen 10944
mp 344 10939 10945
intro 10946
spec 220 1 1625
spec 219 5 10948
mp 214 10949 8350
imp 786 131
spec 120 5 1625
spec 10951 1 10952
subst 241 1 5 1625 2671
mp 114 10953 10954
mp 118 1625 10955
intro 10956
mp 249 10950 10957
intro 10958
gen 10959
gen 10960
mp 340 10947 10961
intro 10962
+ 324 0
= 10964 0
spec 327 0 1625
= 10964 1
= 10964 2992
mul0 0
law 10969
refl 10964
law 10971
subst 10968 324 0 10970 10972
subst 10967 4891 0 4893 10973
mp 10965 10966 10974
intro 10975
mp 329 1625 10976
= 1909 330
spec 332 0 1625
= 1909 1
= 1 330
refl 330
law 10982
subst 10981 330 51 2802 10983
subst 10980 51 330 10984 1913
mp 10978 10979 10985
intro 10986
mp 334 10977 10987
intro 10988
mp 337 10963 10989
intro 10990
* 137 59
= 10992 17
spec 8114 59 1625
* 745 69
= 10995 1
* 721 1
* 4942 5
= 10998 1
= 10998 64
refl 10997
law 11001
subst 11000 721 122 1625 11002
subst 10999 310 17 1625 11003
= 1 10998
* 4942 1
* 745 70
= 11006 11007
* 991 1
* 990 59
= 11009 11010
all 11011
spec 86 137 1625
spec 11012 5 11013
spec 11008 1 11014
subst 11005 10997 10992 11015 11002
subst 10996 10997 17 11004 11016
mp 10993 10994 11017
intro 11018
mp 8116 1625 11019
intro 11020
gen 11021
mp 313 1625 11022
intro 11023
dne 11024
mp 8078 1625 11025
intro 11026
gen 11027
mp 313 1625 11028
intro 11029
dne 11030
intro 11031
intro 11032
gen 11033
gen 11034
gen 11035
mp 323 10991 11036
intro 11037
spec 260 1 1625
mp 234 11039 1625
mp 248 11040 1625
imp 557 89
imp 234 11042
imp 11043 89
imp 11044 89
imp 490 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
spec 11048 1 1625
spec 275 5 9661
mp 238 11052 1625
= 0 5
spec 3134 5 3135
spec 1897 5 1902
mp 652 11056 9678
mp 408 11057 1625
mp 423 11055 11058
subst 495 5 0 1625 3559
mp 11054 11059 11060
intro 11061
mp 273 11053 11062
mp 201 11063 8531
intro 11064
mp 3133 8530 11065
mp 282 9127 11066
mp 3094 11067 9133
mp 234 1625 11068
spec 291 5 3124
mp 238 11070 1625
mp 273 11071 11062
mp 214 10949 11072
mp 249 11073 1625
mp 297 11069 11074
intro 11075
mp 300 9169 11076
intro 11077
mp 303 11051 11078
intro 11079
intro 11080
mp 249 1625 1625
intro 11082
intro 11083
mp 251 1625 11084
intro 11085
dne 11086
mp 249 11081 11087
intro 11088
intro 2506
intro 11090
mp 251 1625 11091
intro 11092
dne 11093
mp 240 11089 11094
intro 11095
mp 252 1625 1625
intro 11097
intro 11098
mp 254 1625 11099
intro 11100
dne 11101
mp 252 11096 11102
intro 11103
mp 254 1625 9171
intro 11105
dne 11106
mp 238 11104 11107
intro 11108
mp 255 11109 1625
mp 11050 1625 11110
intro 11111
gen 11112
mp 257 11041 11113
intro 11114
dne 11115
intro 11116
intro 11117
gen 11118
mp 309 11038 11119
intro 11120
= 6970 17
imp 11122 89
all 11123
imp 11124 89
= 123 158
imp 11126 89
all 11127
imp 11128 89
= 138 156
imp 11130 89
all 11131
imp 11132 89
= 157 5
imp 11134 89
all 11135
imp 11136 89
imp 11137 6187
imp 11133 11138
imp 118 6395
imp 8156 11140
all 11141
spec 135 17 1625
spec 11142 70 11143
spec 11139 5 11144
= 138 721
imp 11146 89
all 11147
imp 11148 89
imp 282 11149
spec 288 17 1625
spec 11150 1 11151
mp 282 11152 8534
mp 11129 11145 11153
imp 6700 11137
spec 120 70 1625
spec 11155 5 11156
mp 268 11157 1625
mp 11125 11154 11158
intro 11159
= 158 310
subst 11161 1 0 1625 6719
subst 6700 4888 0 6724 11162
subst 786 70 0 11163 6720
mp 272 1625 11164
intro 11165
mp 202 11160 11166
mp 127 1625 11167
intro 11168
gen 11169
mp 270 1625 11170
intro 11171
dne 11172
intro 11173
intro 11174
gen 11175
gen 11176
mp 293 11121 11177
intro 11178
* 17 51
+ 11180 1
= 11181 69
imp 11182 89
all 11183
imp 11184 89
= 25 11180
imp 11186 89
all 11187
imp 11188 89
* 122 51
= 123 11190
imp 11191 89
all 11192
imp 11193 89
+ 11190 1
= 11195 5
imp 11196 89
all 11197
imp 11198 89
imp 11199 131
imp 11194 11200
spec 6331 10807 6332
spec 11201 59 11202
= 5 10807
spec 10951 10807 10952
= 1 11180
refl 10807
law 11207
subst 11206 10807 5 9694 11208
mp 11204 11205 11209
mp 11189 11203 11210
= 11195 158
imp 11212 89
all 11213
imp 11214 89
imp 282 11215
imp 6387 11216
= 157 721
imp 11218 89
all 11219
imp 11220 89
imp 118 11221
imp 6391 11222
all 11223
spec 9804 5 9805
spec 11224 51 11225
spec 11217 1 11226
mp 9775 11227 9816
mp 282 11228 1625
mp 11185 11211 11229
intro 11230
gen 11231
gen 11232
mp 289 11179 11233
intro 11234
spec 266 1 1625
subst 238 5 0 1625 1625
mp 265 11236 11237
mp 201 1625 11238
intro 11239
intro 11240
intro 11241
gen 11242
gen 11243
mp 277 11235 11244
intro 11245
= 1 937
refl 48
law 11248
subst 11247 48 5 1625 11249
subst 786 48 0 5604 11250
mp 272 1625 11251
intro 11252
gen 11253
mp 264 1625 11254
intro 11255
dne 11256
intro 11257
gen 11258
mp 267 11246 11259
intro 11260
imp 495 89
imp 11262 89
imp 240 11263
imp 11264 89
imp 11265 89
imp 490 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
spec 11269 1 1625
mp 249 2506 1625
intro 11273
mp 252 9169 11274
intro 11275
mp 255 11272 11276
intro 11277
mp 11271 1625 11278
intro 11279
dne 11280
intro 11281
intro 11282
gen 11283
mp 244 3258 11284
intro 11285
mp 247 1625 11286
intro 11287
dne 11288
intro 11289
intro 11290
gen 11291
mp 261 11261 11292
intro 11293
+ 3780 1
= 11295 3776
imp 11296 89
all 11297
imp 11298 89
= 6813 18
imp 11300 89
all 11301
imp 11302 89
imp 11303 6328
all 11304
spec 176 5 1625
spec 11305 1 11306
spec 174 51 11307
= 179 3776
imp 11309 89
all 11310
imp 11311 89
= 11295 178
imp 11313 89
all 11314
imp 11315 89
+ 10502 1
= 11317 374
imp 11318 89
all 11319
imp 11320 89
= 11317 5
imp 11322 89
all 11323
imp 11324 89
imp 3045 11325
imp 11321 11326
+ 10504 1
= 11328 17
imp 11329 89
all 11330
imp 11331 89
= 11328 5
imp 11333 89
all 11334
imp 11335 89
imp 118 11336
imp 11332 11337
all 11338
spec 135 3776 1625
spec 11339 6 11340
spec 11327 2793 11341
= 3776 6
imp 3782 11325
spec 120 3776 1625
spec 11344 6 11345
subst 2035 6 2785 3799 9024
subst 3782 2785 6 11347 3779
mp 11343 11346 11348
mp 11316 11342 11349
= 7 3776
imp 11351 89
all 11352
imp 11353 89
spec 9621 2793 9622
mp 183 11355 1625
= 203 2793
spec 10158 2793 10159
subst 10165 2793 278 10164 10178
subst 10157 278 2793 11359 10187
mp 11357 11358 11360
mp 11354 11356 11361
mp 11312 11350 11362
mp 11299 11308 11363
intro 11364
gen 11365
gen 11366
mp 228 11294 11367
intro 11368
spec 3058 1 3059
spec 6242 5 11370
imp 787 3045
imp 131 11372
spec 220 5 1625
spec 11373 1 11374
mp 118 11375 1625
mp 197 11376 1625
mp 196 11371 11377
mp 214 11378 1625
mp 3032 3033 11379
intro 11380
dne 11381
intro 11382
intro 11383
gen 11384
gen 11385
mp 225 11369 11386
intro 11387
mp 202 9080 1625
spec 417 1 1625
+ 414 5
= 11391 1
= 1 143
refl 145
law 11394
subst 11393 145 17 1625 11395
subst 610 17 145 11396 8123
= 11391 138
+ 51 5815
+ 122 203
+ 137 6
= 1 11401
= 11401 1
+ 122 278
+ 137 2785
= 11405 1
+ 51 123
+ 51 6396
= 11408 278
spec 6108 1 6109
refl 11407
law 11411
subst 11409 123 5815 11410 11412
+ 137 278
+ 51 138
= 11414 11415
+ 745 8
+ 5 5758
= 11417 11418
all 11419
spec 34 122 1625
spec 11420 51 11421
spec 11416 1 11422
subst 11406 11407 11399 11413 11423
= 11401 138
refl 11400
law 11426
subst 11425 203 278 10187 11427
subst 11403 11404 11399 11424 11428
subst 11402 11400 11399 11429 11427
+ 10474 1
+ 10476 5
= 11432 1
+ 10476 1
= 11434 11415
spec 2789 122 2790
spec 11435 1 11436
subst 11433 11407 11399 11413 11437
= 11391 13
refl 460
law 11440
subst 11439 374 10474 10519 11441
subst 11392 11431 11399 11438 11442
subst 11392 11399 11400 11430 11443
subst 11398 203 5 8759 11444
subst 11392 145 17 11397 11445
mp 4310 11390 11446
intro 11447
mp 419 1625 11448
intro 11449
gen 11450
mp 206 11389 11451
intro 11452
dne 11453
mp 4313 1625 11454
intro 11455
= 122 123
subst 11457 0 1 6522 6528
subst 6514 25 5 1625 11458
mp 37 1625 11459
intro 11460
dne 11461
mp 4313 1625 11462
intro 11463
mp 202 11456 11464
intro 11465
dne 11466
mp 4313 1625 11467
intro 11468
gen 11469
mp 117 1625 11470
intro 11471
dne 11472
intro 11473
intro 11474
gen 11475
gen 11476
mp 221 11388 11477
intro 11478
= 8 178
imp 11480 89
all 11481
imp 11482 89
imp 341 11483
all 11484
imp 216 11485
all 11486
imp 107 89
imp 11488 692
all 11489
ind 216
mp 107 1625 8451
intro 11492
dne 11493
intro 11494
gen 11495
mp 11490 11491 11496
= 25 374
imp 11498 89
all 11499
imp 11500 89
= 8 414
imp 11502 89
all 11503
imp 11504 89
spec 185 1 1625
spec 184 17 11506
spec 9811 1 1625
imp 6187 7356
spec 185 17 1625
spec 11509 1 11510
mp 131 11511 1625
subst 3055 203 5 8759 11512
mp 4313 1625 11513
intro 11514
mp 6298 11508 11515
mp 1257 11507 11516
subst 11505 203 5 8759 11517
mp 11501 1625 11518
intro 11519
gen 11520
mp 206 11389 11521
intro 11522
dne 11523
mp 11483 1625 11524
intro 11525
spec 107 6 1625
subst 10724 0 1 6522 11527
mp 11483 1625 11528
intro 11529
mp 202 11526 11530
intro 11531
dne 11532
intro 11533
gen 11534
intro 11535
gen 11536
mp 11487 11497 11537
mp 217 11479 11538
intro 11539
= 203 0
imp 11541 89
= 6 203
imp 11543 89
all 11544
imp 11545 89
imp 11542 11546
imp 208 11547
all 11548
imp 4829 89
= 0 203
imp 11551 89
all 11552
imp 11553 89
imp 11550 11554
ind 208
mp 4829 1625 4880
intro 11557
dne 11558
intro 11559
mp 11555 11556 11560
= 203 203
spec 11544 1 1625
refl 203
law 11564
mp 11562 11563 11565
intro 11566
intro 11567
intro 11568
gen 11569
mp 11549 11561 11570
mp 209 11540 11571
intro 11572
mp 196 11371 1625
spec 120 1 1625
spec 119 5 11575
mp 241 11576 5582
mp 214 11574 11577
mp 3032 3033 11578
intro 11579
intro 11580
gen 11581
gen 11582
mp 200 11573 11583
intro 11584
nz 1
law 11586
+ 5 203
= 11588 3783
+ 1 6
= 11590 2992
= 6 0
imp 11591 11592
+ 1 178
= 11594 13
= 178 5
imp 11595 11596
all 11597
spec 46 203 1625
spec 11598 0 11599
spec 11593 5 11600
+ 17 6
= 11602 1
+ 178 5
= 11604 1
subst 11605 5 3783 6621 1625
+ 51 13
= 1 11604
+ 3694 5
= 11609 1
+ 51 18
= 11611 278
refl 2787
law 11613
subst 11612 8 13 8100 11614
spec 3719 1 3720
subst 11610 2787 11607 11615 11616
= 11604 13
refl 7
law 11619
subst 11618 6 2785 3799 11620
subst 11605 2786 11607 11617 11621
subst 11608 7 11607 11622 11620
+ 5 278
+ 17 2785
= 11625 1
spec 3707 1 3713
subst 11626 2787 11607 11615 11627
= 11602 25
refl 11588
law 11630
subst 11629 203 278 10187 11631
subst 11603 11624 11607 11628 11632
subst 11603 11607 7 11623 11633
subst 11603 7 3783 11606 11634
mp 11589 11601 11635
mp 11541 11587 11636
mp 89 1625 11637
intro 11638
gen 11639
mp 189 1625 11640
intro 11641
dne 11642
intro 11643
gen 11644
mp 192 11585 11645
intro 11646
spec 7390 1 1625
+ 374 5
= 11649 203
subst 495 5 25 6500 3559
= 11649 1
+ 51 42
s 25
s 145
= 1 11655
= 11655 1
+ 42 51
+ 885 51
= 11659 1
+ 1 3694
= 11624 2787
spec 34 1 1625
spec 33 51 11663
spec 11662 17 11664
+ 1 3780
+ 5 10502
= 11667 8
spec 5816 51 5817
refl 11666
law 11670
subst 11668 3780 3694 11669 11671
= 6264 3709
spec 23 1 1625
spec 22 17 11674
spec 11673 51 11675
subst 11660 11666 11661 11672 11676
subst 11660 11661 11653 11665 11677
s 42
= 1 11659
+ 42 0
s 11681
+ 885 0
s 11683
= 11684 203
add0 42
law 11686
refl 11682
law 11688
subst 11685 11681 42 11687 11689
addS 42 0
law 11691
subst 11660 11682 11679 11690 11692
refl 11658
law 11694
subst 11680 11658 11679 11693 11695
= 11655 203
refl 11654
law 11698
subst 11697 25 42 5818 11699
subst 11657 11679 11658 11696 11700
subst 11657 11658 11653 11678 11701
subst 11656 11654 11653 11702 11699
+ 10474 5
= 11704 1
+ 51 145
= 11706 278
refl 3706
law 11708
subst 11707 25 42 5818 11709
= 11431 11407
spec 2789 17 2790
spec 11711 1 11712
subst 11705 3706 11653 11710 11713
= 11649 13
= 374 1
= 1 10502
= 10502 1
= 10507 203
refl 3786
law 11720
subst 11719 3785 17 5602 11721
addS 17 0
law 11723
subst 11718 3786 178 11722 11724
refl 3780
law 11726
subst 11717 3780 178 11725 11727
subst 11716 3780 3694 11669 11728
refl 179
law 11730
subst 11715 178 3694 11729 11731
subst 11652 3718 11653 11714 11732
subst 11652 11653 11654 11703 11733
subst 11650 25 5 11651 11734
mp 180 11648 11735
intro 11736
mp 7392 1625 11737
intro 11738
gen 11739
mp 117 1625 11740
intro 11741
dne 11742
intro 11743
gen 11744
gen 11745
mp 186 11647 11746
intro 11747
spec 140 1 1625
+ 123 5
= 11750 18
= 6813 123
= 6396 122
imp 11752 11753
= 6408 8
= 6407 5
imp 11755 11756
all 11757
spec 40 123 1625
spec 11758 17 11759
spec 11754 5 11760
+ 6396 17
= 11762 1
+ 1 885
+ 143 5
= 1 11765
= 11765 1
+ 823 5
= 11768 1
+ 5 5815
spec 3711 1 3712
spec 32 122 11771
+ 17 6396
= 11773 25
refl 3709
law 11775
subst 11774 123 5815 11410 11776
+ 17 138
= 6273 11778
spec 3832 122 3833
spec 11779 1 11780
subst 11769 3709 11770 11777 11781
subst 11769 11770 11764 11772 11782
= 11765 13
refl 169
law 11785
subst 11784 145 885 6110 11786
subst 11767 6264 11764 11783 11787
subst 11766 169 11764 11788 11786
+ 5815 5
+ 6161 17
= 11791 1
+ 1 145
+ 5 143
= 11794 8
refl 11793
law 11796
subst 11795 145 885 6110 11797
+ 6161 1
= 11799 6796
spec 22 122 11674
spec 11800 5 11801
subst 11792 11793 11764 11798 11802
= 11762 42
refl 11750
law 11805
subst 11804 123 5815 11410 11806
subst 11763 11790 11764 11803 11807
subst 11763 11764 169 11789 11808
subst 11763 169 18 1625 11809
mp 11751 11761 11810
mp 124 11749 11811
intro 11812
mp 142 1625 11813
intro 11814
gen 11815
mp 172 1625 11816
intro 11817
dne 11818
intro 11819
gen 11820
gen 11821
gen 11822
mp 177 11748 11823
intro 11824
= 10415 156
imp 11826 89
all 11827
imp 11828 89
= 10427 10260
imp 11830 89
all 11831
imp 11832 89
+ 2951 723
+ 10260 11834
= 11835 156
spec 11831 11834 1625
+ 10331 64
+ 10279 11838
= 11839 6707
= 1 6421
refl 6409
law 11842
subst 11841 6409 137 1625 11843
subst 3490 137 6409 11844 7516
* 6421 5
+ 10331 11846
+ 10279 11847
* 6421 1
= 11848 11849
= 1 6396
refl 123
law 11852
subst 11851 123 17 1625 11853
subst 610 17 123 11854 8123
= 11848 1
* 122 745
+ 2951 11857
+ 6781 11858
+ 64 11859
* 6409 123
* 6421 6396
= 1 11862
= 11862 1
* 6168 5815
+ 17 990
* 11866 6161
= 11867 1
+ 64 2951
+ 6781 11857
+ 11869 11870
+ 9665 10331
* 137 990
+ 1258 11873
+ 11872 11874
= 11875 1
+ 2951 11870
+ 64 11877
+ 10331 11874
+ 9665 11879
+ 9665 1
= 11880 11881
+ 10331 6791
+ 1258 10332
= 11883 11884
+ 11857 8
+ 11857 1
+ 5 11887
= 11886 11888
all 11889
spec 34 2951 1625
spec 11890 6781 11891
spec 11885 11857 11892
refl 11878
law 11894
subst 11882 11877 11859 11893 11895
+ 11872 1
+ 9665 10332
= 11897 11898
* 17 122
+ 11900 5
+ 11901 1
+ 11900 8
= 11902 11903
all 11904
spec 23 64 1625
spec 11905 2951 11906
spec 11899 11870 11907
subst 11876 11878 11860 11896 11908
* 5 5815
* 745 5815
+ 11910 11911
* 17 6161
* 990 6161
+ 11913 11914
= 11915 1
+ 11869 11911
+ 11872 11914
= 11918 11897
= 11914 1
+ 827 10260
+ 991 10279
= 11922 1
+ 6781 10260
+ 1258 10279
= 11925 6791
spec 6823 122 6824
refl 11924
law 11928
subst 11926 10260 11857 11927 11929
+ 1 10279
= 11922 11931
refl 11921
law 11933
subst 11932 827 6781 6825 11934
subst 11923 11924 11870 11930 11935
* 990 8
+ 991 993
= 11937 11938
spec 8401 1 8402
spec 11939 122 11940
subst 11920 11921 11870 11936 11941
refl 11917
law 11943
subst 11919 11911 11870 11942 11944
+ 1 11914
= 11915 11946
= 11913 1
+ 59 2951
+ 69 10331
= 11950 10333
refl 11949
law 11952
subst 11951 59 64 9670 11953
* 122 8
+ 158 310
= 11955 11956
all 11957
spec 74 5 1625
spec 11958 1 11959
spec 72 122 11960
subst 11948 11949 11869 11954 11961
refl 11912
law 11963
subst 11947 11910 11869 11962 11964
subst 11916 11917 11871 11945 11965
* 11866 1
+ 70 993
= 11967 11968
* 145 1
+ 310 59
= 11970 11971
all 11972
spec 80 5 1625
spec 11973 745 11974
spec 11969 5815 11975
subst 11868 11912 11871 11966 11976
subst 11868 11871 11860 11909 11977
* 6168 123
* 11866 6396
= 11980 11967
refl 11979
law 11982
subst 11981 123 5815 11410 11983
* 1 6396
= 11862 11985
spec 5887 5 5888
refl 11861
law 11988
subst 11986 6409 6168 11987 11989
subst 11864 11979 11865 11984 11990
subst 11864 11865 11860 11978 11991
subst 11863 11861 11860 11992 11989
+ 6781 2951
+ 64 11994
+ 11857 11995
+ 1258 10331
+ 9665 11997
+ 11873 11998
= 11999 1
+ 11857 11994
+ 64 12001
+ 11873 11997
+ 9665 12003
= 12004 11881
= 12003 1
+ 11857 2951
+ 6781 12007
+ 11873 10331
+ 1258 12009
= 12010 6791
+ 11873 1
+ 1 11873
= 12012 12013
spec 15 11857 1625
spec 12014 2951 12015
refl 12008
law 12017
subst 12011 12007 11858 12016 12018
+ 11873 6791
+ 1258 12012
= 12020 12021
* 745 1361
+ 12023 8
+ 12023 1
+ 5 12025
= 12024 12026
all 12027
spec 34 11857 1625
spec 12028 6781 12029
spec 12022 2951 12030
subst 12006 12008 11859 12019 12031
refl 12002
law 12033
subst 12005 12001 11859 12032 12034
+ 11873 11881
+ 9665 12012
= 12036 12037
spec 12028 64 12029
spec 12038 11994 12039
subst 12000 12002 11860 12035 12040
* 6409 1
+ 2951 12042
+ 11857 12043
+ 11873 11847
= 12045 12012
= 11847 1
+ 64 6781
+ 2951 12048
+ 9665 1258
+ 10331 12050
= 12051 1
+ 2951 6781
+ 64 12053
+ 10331 1258
+ 9665 12055
= 12056 11881
spec 10334 6781 10335
refl 12054
law 12059
subst 12057 12053 11994 12058 12060
+ 10331 11881
= 12062 11898
spec 11890 64 11891
spec 12063 6781 12064
subst 12052 12054 11995 12061 12065
= 11847 10332
= 11846 1
* 6168 1
* 11866 5
= 12070 1
+ 59 827
+ 69 991
= 12073 1
+ 64 827
+ 9665 991
= 12076 11881
refl 12075
law 12078
subst 12077 827 6781 6825 12079
= 12073 8370
refl 12072
law 12082
subst 12081 59 64 9670 12083
subst 12074 12075 12048 12080 12084
spec 11969 1 11975
subst 12071 12072 12048 12085 12086
= 11846 64
refl 12042
law 12089
subst 12088 6409 6168 11987 12090
subst 12068 12069 12048 12087 12091
refl 12043
law 12093
subst 12067 12042 12048 12092 12094
subst 12047 12049 11995 12066 12095
refl 12044
law 12097
subst 12046 12043 11995 12096 12098
+ 1 11847
= 11848 12100
+ 10260 12043
refl 12102
law 12103
subst 12101 10260 11857 11927 12104
subst 11856 12044 11996 12099 12105
subst 11856 11996 11860 12041 12106
subst 11856 11860 11861 11993 12107
subst 11850 123 17 11855 12108
subst 11840 6409 137 11845 12109
mp 11836 11837 12110
intro 12111
mp 11833 1625 12112
intro 12113
gen 12114
mp 126 1625 12115
intro 12116
dne 12117
mp 11829 1625 12118
intro 12119
gen 12120
mp 141 1625 12121
intro 12122
dne 12123
intro 12124
intro 12125
gen 12126
gen 12127
gen 12128
gen 12129
mp 168 11825 12130
intro 12131
+ 745 122
+ 12133 1
= 12134 143
imp 12135 89
all 12136
imp 12137 89
+ 990 137
+ 12139 1
= 12140 12133
imp 12141 89
all 12142
imp 12143 89
+ 12133 8
= 12145 143
spec 12142 8 1625
+ 12139 18
= 12148 5815
= 12148 6422
= 12148 1
+ 5 6745
+ 1 12152
+ 6409 123
+ 6421 6396
= 1 12155
= 12155 1
+ 6168 5815
+ 11866 6161
= 12159 1
+ 1 6745
+ 5 12161
spec 32 6745 11771
+ 745 5815
+ 5 12164
+ 990 6161
+ 17 12166
= 12167 25
= 12166 1
+ 1 12133
+ 5 12139
= 12171 8
spec 5887 122 5888
refl 12170
law 12174
subst 12172 12133 6745 12173 12175
+ 1361 8
+ 5 6017
= 12177 12178
all 12179
spec 34 745 1625
spec 12180 1 12181
spec 5772 122 12182
subst 12169 12170 12161 12176 12183
refl 12165
law 12185
subst 12168 12164 12161 12184 12186
+ 11866 1
+ 17 5770
= 12188 12189
spec 3832 745 3833
spec 12190 5815 12191
subst 12160 12165 12162 12187 12192
subst 12160 12162 12153 12163 12193
+ 6168 123
+ 11866 6396
= 12196 12188
refl 12195
law 12198
subst 12197 123 5815 11410 12199
+ 1 6396
= 12155 12201
refl 12154
law 12203
subst 12202 6409 6168 11987 12204
subst 12157 12195 12158 12200 12205
subst 12157 12158 12153 12194 12206
subst 12156 12154 12153 12207 12204
+ 6745 13
+ 6755 6240
= 12210 1
+ 1 6168
+ 122 12212
+ 5 11866
+ 137 12214
= 12215 1
+ 122 6168
+ 1 12217
+ 137 11866
+ 5 12219
= 12220 8
+ 137 25
= 12222 11778
spec 11420 5 11421
spec 12223 745 12224
refl 12218
law 12226
subst 12221 12217 12152 12225 12227
spec 11420 1 11421
spec 6797 6168 12229
subst 12216 12218 12153 12228 12230
+ 745 13
+ 122 12232
+ 990 6240
+ 137 12234
= 12235 138
= 12234 1
+ 1 6409
+ 5 6421
= 12239 8
refl 12238
law 12241
subst 12240 6409 6168 11987 12242
spec 5772 5 12182
subst 12237 12238 12212 12243 12244
refl 12233
law 12246
subst 12236 12232 12212 12245 12247
+ 6755 1
+ 137 5770
= 12249 12250
= 8148 11417
all 12252
spec 23 122 1625
spec 12253 745 12254
spec 12251 13 12255
subst 12211 12233 12213 12248 12256
subst 12211 12213 12153 12231 12257
+ 6745 8
+ 6755 18
= 12260 12249
refl 12259
law 12262
subst 12261 8 13 8100 12263
+ 1 18
= 12148 12265
refl 12145
law 12267
subst 12266 12133 6745 12173 12268
subst 12151 12259 12209 12264 12269
subst 12151 12209 12153 12258 12270
subst 12151 12153 12154 12208 12271
subst 12150 123 17 11855 12272
subst 12149 6409 137 11845 12273
mp 12146 12147 12274
intro 12275
mp 12144 1625 12276
intro 12277
gen 12278
mp 126 1625 12279
intro 12280
dne 12281
mp 12138 1625 12282
intro 12283
gen 12284
mp 141 1625 12285
intro 12286
dne 12287
intro 12288
intro 12289
gen 12290
gen 12291
gen 12292
gen 12293
mp 155 12132 12294
intro 12295
= 6795 17
spec 7374 8 1625
+ 745 18
= 12299 1
= 12299 13
= 1 6407
refl 6396
law 12303
subst 12302 6396 122 1625 12304
refl 122
law 12306
subst 1788 122 6396 12305 12307
+ 1 6161
+ 6407 5
= 1 12310
= 12310 1
+ 6285 5
= 12313 1
+ 5 6107
spec 32 137 11771
+ 17 6409
= 12317 25
spec 5760 1 5761
refl 6796
law 12320
subst 12318 138 6107 12319 12321
+ 17 5758
= 6286 12323
spec 3832 137 3833
spec 12324 1 12325
subst 12314 6796 12315 12322 12326
subst 12314 12315 12309 12316 12327
= 12310 13
spec 5760 5 5761
refl 6813
law 12331
subst 12329 6396 6161 12330 12332
subst 12312 11799 12309 12328 12333
subst 12311 6813 12309 12334 12332
+ 137 13
+ 745 6240
= 12337 1
+ 5 6407
= 12339 8
refl 12201
law 12341
subst 12340 6396 6161 12330 12342
spec 5773 1 5774
spec 11419 5 12344
subst 12338 12201 12309 12343 12345
= 12299 5758
refl 6795
law 12348
subst 12347 8 13 8100 12349
subst 12300 12336 12309 12346 12350
subst 12300 12309 6813 12335 12351
subst 12301 6396 122 12308 12352
subst 12300 123 17 11855 12353
mp 12297 12298 12354
intro 12355
mp 7376 1625 12356
intro 12357
gen 12358
mp 126 1625 12359
intro 12360
dne 12361
mp 6328 1625 12362
intro 12363
gen 12364
mp 126 1625 12365
intro 12366
dne 12367
intro 12368
intro 12369
gen 12370
gen 12371
gen 12372
mp 136 12296 12373
intro 12374
= 3783 1
spec 116 0 1625
= 3785 1
subst 12378 5 1 1625 3789
mp 12376 12377 12379
intro 12380
intro 12381
gen 12382
gen 12383
mp 121 12375 12384
intro 12385
= 2793 203
spec 110 51 1625
subst 2020 203 278 10187 11565
subst 10166 278 203 12389 10164
mp 12387 12388 12390
intro 12391
gen 12392
mp 113 12386 12393
intro 12394
spec 105 1 1625
mp 3 12396 7188
intro 12397
gen 12398
mp 108 12395 12399
intro 12400
= 2992 1
spec 100 0 1625
mp 12402 12403 10170
intro 12404
gen 12405
mp 103 12401 12406
intro 12407
* 1 0
= 12409 0
spec 95 0 1625
mul0 1
law 12412
mp 12410 12411 12413
intro 12414
gen 12415
mp 98 12408 12416
intro 12417
spec 90 51 1625
mp 53 12419 10811
intro 12420
gen 12421
mp 93 12418 12422
intro 12423
* 69 203
* 5 203
* 17 12426
= 12425 12427
imp 84 12428
all 12429
* 59 0
* 5 12409
= 12431 12432
ind 84
* 69 0
= 12435 1
= 4888 70
= 1 4884
refl 12409
law 12439
subst 12438 12409 0 12413 12440
refl 4884
law 12442
subst 12437 0 12409 12441 12443
= 1 4888
subst 12445 4884 0 4896 12443
subst 3132 4884 12432 12444 12446
mul0 59
law 12448
subst 12436 0 12432 12447 12449
mp 12433 12434 12450
* 582 6
= 12452 1
+ 82 69
* 582 5
+ 12455 582
= 12456 1
+ 83 69
* 122 69
+ 12459 582
= 12460 1
+ 59 5
* 17 12462
+ 69 17
* 122 12464
= 12465 310
* 17 6
= 1 12467
mulS 5 1
law 12469
refl 12426
law 12471
subst 12468 12426 12462 12470 12472
refl 12463
law 12474
subst 12466 12462 12426 12473 12475
= 1 12465
* 122 558
+ 12459 310
= 12478 12479
* 137 8
+ 721 723
= 12481 12482
all 12483
spec 74 17 1625
spec 12484 59 12485
spec 12480 5 12486
subst 12477 12463 12458 12487 12475
subst 12461 12463 12427 12476 12488
+ 1 582
= 12456 12490
refl 12454
law 12492
subst 12491 82 83 1625 12493
subst 12457 12458 12427 12489 12494
mulS 69 1
law 12496
subst 12453 12454 12427 12495 12497
intro 12498
gen 12499
mp 12430 12451 12500
gen 12501
gen 12502
mp 87 12424 12503
intro 12504
* 858 5
= 12506 1
* 1 18
* 5 858
= 12509 1
+ 3887 64
+ 2951 9665
= 12512 1
+ 70 64
+ 158 9665
= 12515 6970
spec 66 1 1625
spec 65 5 12517
refl 12514
law 12519
subst 12516 64 59 12518 12520
+ 1 9665
= 12512 12522
spec 65 17 12517
refl 12511
law 12525
subst 12523 3887 70 12524 12526
subst 12513 12514 77 12521 12527
* 5 123
+ 2951 59
= 12529 12530
spec 73 17 10818
spec 12531 5 12532
subst 12510 12511 77 12528 12533
* 858 1
* 1 858
= 12535 12536
spec 66 18 1625
spec 12537 1 12538
subst 12507 12508 77 12534 12539
gen 12540
gen 12541
gen 12542
mp 81 12505 12543
intro 12544
* 17 11588
* 17 203
+ 69 12547
= 12546 12548
imp 72 12549
all 12550
* 5 2992
+ 59 4884
= 12552 12553
ind 72
* 17 3783
= 12556 1
= 69 1
+ 59 0
+ 69 0
= 12560 558
refl 12559
law 12562
subst 12561 0 4884 12446 12563
= 1 12560
add0 59
law 12566
subst 12565 12559 59 12567 12563
subst 12558 12559 12553 12564 12568
= 12556 70
refl 12552
law 12571
subst 12570 2992 1 10170 12572
subst 12557 59 12553 12569 12573
mp 12554 12555 12574
* 122 11602
= 12576 1
* 17 9
s 18
* 122 12579
= 12580 1
+ 68 17
* 122 18
+ 12583 122
= 12584 1
+ 71 17
+ 582 158
+ 12587 122
= 12588 1
+ 70 17
+ 69 12590
+ 158 122
+ 582 12592
= 12593 583
* 122 6
= 1 12595
mulS 17 1
law 12597
refl 12547
law 12599
subst 12596 12547 12590 12598 12600
refl 12591
law 12602
subst 12594 12590 12547 12601 12603
+ 12587 1
+ 582 6970
= 12605 12606
+ 7234 1
+ 770 8
= 12608 12609
all 12610
spec 23 69 1625
spec 12611 70 12612
spec 12607 17 12613
subst 12589 12591 12548 12604 12614
= 12584 5815
refl 12582
law 12617
subst 12616 68 71 1625 12618
subst 12585 12586 12548 12615 12619
mulS 17 8
law 12621
subst 12581 12582 12548 12620 12622
= 12576 310
addS 5 1
law 12625
refl 12546
law 12627
subst 12624 11588 9 12626 12628
subst 12577 12578 12548 12623 12629
intro 12630
gen 12631
mp 12551 12575 12632
gen 12633
gen 12634
mp 75 12545 12635
intro 12636
* 203 5
= 12426 12638
imp 65 12639
all 12640
= 12409 48
ind 65
= 4884 1
subst 11247 48 0 5604 11249
subst 12644 0 48 12645 12413
mp 12642 12643 12646
= 12467 1
= 12464 1
+ 64 5
* 6 17
= 1 12651
spec 62 1 1625
spec 61 5 12653
refl 12638
law 12655
subst 12652 12638 12650 12654 12656
= 12464 42
refl 12462
law 12659
subst 12658 59 64 1625 12660
subst 12649 12650 12638 12657 12661
subst 12648 12462 12638 12662 12470
intro 12663
gen 12664
mp 12641 12647 12665
gen 12666
mp 67 12637 12667
intro 12668
* 6 203
+ 12426 203
= 12670 12671
imp 61 12672
all 12673
+ 12409 0
= 8897 12675
ind 61
= 8901 1
= 1 4885
add0 12409
law 12680
refl 12675
law 12682
subst 12679 12675 12409 12681 12683
subst 3132 12409 12675 12684 12441
subst 12678 0 12675 12685 8905
mp 12676 12677 12686
* 178 6
= 12688 1
+ 7409 178
= 12690 1
+ 60 6
+ 69 5
+ 12693 178
= 12694 1
+ 60 5
s 12696
+ 12693 17
s 12698
= 12699 1
+ 12462 1
s 12701
+ 12464 5
s 12703
= 12704 1
+ 12462 203
+ 12464 6
= 12707 11590
refl 12706
law 12709
subst 12708 12462 12426 12473 12710
= 1 12707
addS 12462 1
law 12713
subst 12712 12706 12702 12714 12710
subst 12705 12706 12671 12711 12715
= 12699 203
+ 12693 1
+ 558 5
= 12718 12719
+ 7186 1
+ 583 5
= 12721 12722
all 12723
spec 29 59 1625
spec 12724 1 12725
spec 12720 5 12726
refl 12697
law 12728
subst 12717 12696 12701 12727 12729
subst 12700 12702 12671 12716 12730
addS 60 5
law 12732
subst 12695 12697 12671 12731 12733
= 12690 11594
subst 12735 58 60 1625 9031
subst 12691 12692 12671 12734 12736
mulS 6 1
law 12738
subst 12689 9029 12671 12737 12739
intro 12740
gen 12741
mp 12674 12687 12742
gen 12743
mp 63 12669 12744
intro 12745
* 51 203
= 12747 203
imp 56 12748
all 12749
* 51 0
= 12751 0
ind 56
mul0 51
law 12754
mp 12752 12753 12755
* 51 6
= 12757 1
+ 55 51
+ 1180 51
= 12760 1
+ 55 0
s 12762
+ 1180 0
s 12764
= 12765 1
subst 10180 55 1 1625 10182
= 12765 203
add0 55
law 12769
refl 12763
law 12771
subst 12768 12762 55 12770 12772
subst 12766 10153 203 12767 12773
addS 55 0
law 12775
subst 12761 12763 203 12774 12776
mulS 51 1
law 12778
subst 12758 12759 203 12777 12779
intro 12780
gen 12781
mp 12750 12756 12782
mp 57 12746 12783
intro 12784
= 10807 1
+ 12409 1
+ 4884 5
= 12788 1
= 12788 13
refl 12787
law 12791
subst 12790 12409 0 12413 12792
subst 12789 2 1 7188 12793
mulS 1 0
law 12795
subst 12786 12787 1 12794 12796
gen 12797
mp 54 12785 12798
intro 12799
* 0 203
= 12801 0
imp 49 12802
all 12803
= 324 0
ind 49
mp 12805 12806 10970
* 0 6
= 12808 1
+ 48 0
+ 937 0
= 12811 1
add0 48
law 12813
subst 12812 48 0 1625 12814
mulS 0 1
law 12816
subst 12809 12810 0 12815 12817
intro 12818
gen 12819
mp 12804 12807 12820
mp 50 12800 12821
intro 12822
= 123 25
imp 12824 4924
= 138 8
imp 12826 5000
all 12827
spec 40 17 1625
spec 12828 5 12829
spec 12825 1 12830
= 885 1
spec 14 5 10163
subst 12832 13 8 12833 1625
subst 6507 42 8 12834 5818
mp 36 12831 12835
intro 12836
gen 12837
gen 12838
gen 12839
mp 47 12823 12840
intro 12841
+ 17 203
= 12843 11588
imp 12844 37
imp 38 12845
all 12846
= 3783 2992
imp 12848 114
ind 38
subst 12378 2992 1 10170 1625
subst 786 3783 1 12851 6621
intro 12852
mp 12849 12850 12853
= 11654 9
inj 25 8
law 12856
+ 122 6
= 12858 1
subst 12859 11588 9 12626 1625
= 1 12858
addS 17 1
law 12862
refl 12843
law 12864
subst 12861 12843 11654 12863 12865
subst 11657 12843 9 12860 12866
mp 12855 12857 12867
mp 36 1625 12868
intro 12869
intro 12870
gen 12871
mp 12847 12854 12872
gen 12873
gen 12874
mp 41 12842 12875
intro 12876
+ 122 18
= 12878 1
+ 858 5
= 12880 1
+ 6240 1
+ 17 123
= 875 12883
spec 3832 17 3833
spec 12884 1 12885
= 12880 13
refl 19
law 12888
subst 12887 18 6240 6250 12889
subst 12881 12882 31 12886 12890
= 1 12880
+ 858 1
+ 122 25
= 12893 12894
spec 6815 5 6816
spec 12895 1 12896
subst 12892 19 20 12897 12889
subst 12879 19 31 12891 12898
gen 12899
gen 12900
gen 12901
mp 35 12877 12902
intro 12903
+ 17 13
+ 145 17
= 1 12906
spec 6815 1 6816
spec 3831 5 12908
refl 26
law 12910
subst 12907 26 12905 12909 12911
= 12878 123
refl 20
law 12914
subst 12913 8 13 8100 12915
subst 12879 12905 26 12912 12916
subst 12881 20 26 12917 12897
gen 12918
gen 12919
gen 12920
mp 30 12904 12921
intro 12922
+ 18 203
+ 17 11588
= 12924 12925
imp 21 12926
all 12927
+ 8 0
+ 5 2992
= 12929 12930
ind 21
+ 18 0
= 12933 1
= 18 25
= 1 3783
refl 2992
law 12937
subst 12936 2992 1 10170 12938
subst 12935 1 2992 12939 6623
add0 8
law 12941
subst 12934 8 12930 12940 12942
mp 12931 12932 12943
+ 858 6
= 12945 1
s 19
s 12880
= 12948 1
s 20
s 12878
= 12951 1
+ 17 9
+ 122 12579
= 12954 123
= 1 11602
subst 12956 11588 9 12626 11631
refl 12953
law 12958
subst 12955 9 11588 12957 12959
= 1 12954
addS 17 8
law 12962
subst 12961 12953 12950 12963 12959
subst 12952 12953 12925 12960 12964
= 12948 203
refl 12947
law 12967
subst 12966 19 20 1625 12968
subst 12949 12950 12925 12965 12969
addS 18 1
law 12971
subst 12946 12947 12925 12970 12972
intro 12973
gen 12974
mp 12928 12944 12975
gen 12976
gen 12977
mp 24 12923 12978
intro 12979
+ 203 5
= 11588 12981
imp 14 12982
all 12983
= 2992 2
ind 14
= 1 8138
refl 2
law 12988
subst 12987 2 1 7188 12989
subst 12376 1 2 12990 10170
mp 12985 12986 12991
= 12579 1
s 13
+ 6 17
= 1 12995
spec 11 1 1625
spec 10 5 12997
refl 12981
law 12999
subst 12996 12981 12994 12998 13000
= 12579 203
refl 9
law 13003
subst 13002 8 13 1625 13004
subst 12993 12994 12981 13001 13005
subst 11603 9 12981 13006 12626
intro 13007
gen 13008
mp 12984 12992 13009
gen 13010
mp 16 12980 13011
intro 13012
+ 6 203
s 11588
= 13014 13015
imp 10 13016
all 13017
+ 203 0
= 13019 10167
ind 10
+ 6 0
= 13022 1
subst 11543 1 2992 12939 11565
add0 203
law 13025
subst 13023 203 10167 13024 13026
mp 13020 13021 13027
+ 178 6
= 13029 1
s 7
s 11604
= 13032 1
s 9
s 12579
= 13035 203
refl 13034
law 13037
subst 13036 9 11588 12957 13038
= 13032 203
refl 13031
law 13041
subst 13040 7 9 1625 13042
subst 13033 13034 13015 13039 13043
addS 6 1
law 13045
subst 13030 13031 13015 13044 13046
intro 13047
gen 13048
mp 13018 13028 13049
gen 13050
mp 12 13013 13051
intro 13052
+ 0 203
= 13054 203
imp 3 13055
all 13056
= 4891 0
ind 3
mp 13058 13059 4893
+ 0 6
= 13061 1
s 2
s 8138
= 13064 203
refl 13063
law 13066
subst 13065 2 1 1625 13067
addS 0 1
law 13069
subst 13062 13063 203 13068 13070
intro 13071
gen 13072
mp 13057 13060 13073
mp 4 13053 13074"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n5 * n6) + (n2 * n7)) = ((Nat.succ 0) + (n2 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n2 * n9)) = (n5 + (n2 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n5 * n6) + (n2 * n7)) = ((Nat.succ 0) + (n2 * n8))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((n8 + (n2 * n9)) = (n5 + (n2 * n10))))))))))))))))))))) → ((∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))))))) → (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))))))) :=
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
