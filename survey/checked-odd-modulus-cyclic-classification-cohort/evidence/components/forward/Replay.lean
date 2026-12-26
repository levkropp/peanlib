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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
* 1 4
s 12
= 11 13
imp 14 6
all 15
imp 16 6
v n2
* 2 13
+ 19 1
= 18 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 17 25
imp 26 6
s 18
+ 28 2
v n6
= 29 30
imp 31 6
all 32
imp 33 6
s 4
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 4
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
v n7
* 4 54
s 55
+ 56 2
s 28
* 58 37
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 44 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 53 73
imp 34 74
all 75
all 76
s 37
+ 78 2
s 44
* 80 4
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 37
= 18 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 77 96
imp 97 6
imp 98 6
imp 27 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
v n5
* 108 4
+ 18 109
* 108 2
+ 1 111
= 110 112
imp 113 6
all 114
imp 115 6
imp 116 6
all 117
imp 118 6
imp 119 6
imp 107 120
imp 121 6
imp 122 6
all 123
imp 124 6
v n9
* 4 126
s 127
+ 128 2
= 129 60
imp 130 6
all 131
imp 132 6
+ 65 127
= 44 134
imp 135 6
all 136
imp 137 6
imp 138 6
imp 133 139
imp 140 6
imp 53 141
imp 34 142
all 143
all 144
imp 145 96
imp 146 6
imp 147 6
imp 27 148
imp 149 6
imp 150 6
all 151
imp 152 6
imp 153 6
all 154
imp 155 6
* 54 4
+ 18 157
* 54 2
+ 1 159
= 158 160
imp 161 6
all 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
imp 156 168
imp 169 6
imp 170 6
all 171
imp 172 6
* 18 2
= 174 4
imp 175 6
all 176
imp 177 6
imp 173 178
imp 178 173
imp 180 6
imp 179 181
imp 182 6
all 183
imp 184 6
imp 9 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 125 190
imp 9 191
all 192
all 193
all 194
= 3 18
imp 196 6
all 197
imp 198 6
v n10
* 4 200
s 201
+ 202 2
= 203 60
imp 204 6
all 205
imp 206 6
+ 65 201
= 44 208
imp 209 6
all 210
imp 211 6
imp 212 6
imp 207 213
imp 214 6
imp 53 215
imp 34 216
all 217
all 218
imp 219 96
imp 220 6
imp 221 6
imp 27 222
imp 223 6
imp 224 6
all 225
imp 226 6
imp 227 6
all 228
imp 229 6
v n8
* 231 4
+ 18 232
* 231 2
+ 1 234
= 233 235
imp 236 6
all 237
imp 238 6
imp 239 6
all 240
imp 241 6
imp 242 6
imp 230 243
imp 244 6
imp 245 6
all 246
imp 247 6
* 37 2
= 249 4
imp 250 6
all 251
imp 252 6
imp 248 253
imp 253 248
imp 255 6
imp 254 256
imp 257 6
all 258
imp 259 6
imp 199 260
imp 261 6
imp 156 243
imp 263 6
imp 264 6
all 265
imp 266 6
imp 267 178
imp 178 267
imp 269 6
imp 268 270
imp 271 6
all 272
imp 273 6
imp 9 274
imp 275 6
* 4 2
= 277 37
imp 278 6
all 279
imp 280 6
= 277 18
imp 282 6
all 283
imp 284 6
= 2 1
imp 285 286
imp 281 287
all 288
* 18 4
= 3 290
imp 291 6
all 292
imp 293 6
* 200 126
* 4 295
s 296
+ 297 2
= 298 60
imp 299 6
all 300
imp 301 6
+ 65 296
= 44 303
imp 304 6
all 305
imp 306 6
imp 307 6
imp 302 308
imp 309 6
imp 53 310
imp 34 311
all 312
all 313
imp 314 96
imp 315 6
imp 316 6
imp 27 317
imp 318 6
imp 319 6
all 320
imp 321 6
imp 322 6
all 323
imp 324 6
imp 325 243
imp 326 6
imp 327 6
all 328
imp 329 6
* 37 18
* 331 2
= 332 4
imp 333 6
all 334
imp 335 6
imp 330 336
imp 336 330
imp 338 6
imp 337 339
imp 340 6
all 341
imp 342 6
imp 294 343
imp 344 6
imp 289 345
imp 276 346
imp 262 347
all 348
all 349
all 350
all 351
all 352
= 29 54
imp 354 6
all 355
imp 356 6
* 4 231
s 358
+ 359 2
= 360 60
imp 361 6
all 362
imp 363 6
+ 65 358
= 44 365
imp 366 6
all 367
imp 368 6
imp 369 6
imp 364 370
imp 371 6
imp 53 372
imp 357 373
all 374
all 375
+ 80 2
s 108
* 378 4
s 379
= 377 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 44
= 18 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 27 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
imp 107 168
imp 406 6
imp 407 6
all 408
imp 409 6
* 231 30
= 29 411
imp 412 6
all 413
imp 414 6
imp 415 142
all 416
all 417
* 30 44
s 419
* 420 4
s 421
= 79 422
imp 423 6
all 424
imp 425 6
* 2 422
+ 427 37
= 18 428
imp 429 6
all 430
imp 431 6
imp 432 6
imp 426 433
imp 434 6
imp 435 6
imp 418 436
imp 437 6
imp 438 6
imp 27 439
imp 440 6
imp 441 6
all 442
imp 443 6
imp 444 6
all 445
imp 446 6
imp 447 168
imp 448 6
imp 449 6
all 450
imp 451 6
imp 410 452
imp 452 410
imp 454 6
imp 453 455
imp 456 6
imp 405 457
all 458
all 459
all 460
all 461
all 462
= 11 4
imp 464 6
all 465
imp 466 6
imp 286 6
= 2 4
imp 468 469
imp 285 470
all 471
imp 472 6
imp 467 473
imp 474 6
= 79 380
imp 476 6
all 477
imp 478 6
+ 385 37
= 18 480
imp 481 6
all 482
imp 483 6
imp 484 6
imp 479 485
imp 486 6
imp 487 6
imp 376 488
imp 489 6
imp 490 6
imp 27 491
imp 492 6
imp 493 6
all 494
imp 495 6
imp 496 6
all 497
imp 498 6
+ 4 2
= 500 44
imp 501 6
all 502
imp 503 6
= 37 2
imp 230 505
all 506
imp 507 6
imp 504 508
imp 509 6
imp 510 6
all 511
imp 512 6
imp 178 513
imp 499 514
all 515
all 516
all 517
imp 475 518
all 519
= 11 108
imp 521 6
all 522
imp 523 6
= 277 30
imp 525 6
all 526
imp 527 6
= 2 108
imp 468 529
imp 528 530
all 531
imp 532 6
imp 524 533
imp 534 6
s 231
= 29 536
imp 537 6
all 538
imp 539 6
imp 540 142
all 541
all 542
+ 378 2
s 30
s 545
* 546 4
s 547
= 544 548
imp 549 6
all 550
imp 551 6
* 2 548
+ 553 108
= 18 554
imp 555 6
all 556
imp 557 6
imp 558 6
imp 552 559
imp 560 6
imp 561 6
imp 543 562
imp 563 6
imp 564 6
imp 27 565
imp 566 6
imp 567 6
all 568
imp 569 6
imp 570 6
all 571
imp 572 6
= 29 231
imp 574 6
all 575
imp 576 6
imp 577 142
all 578
all 579
* 545 4
s 581
= 377 582
imp 583 6
all 584
imp 585 6
* 2 582
+ 587 44
= 18 588
imp 589 6
all 590
imp 591 6
imp 592 6
imp 586 593
imp 594 6
imp 595 6
imp 580 596
imp 597 6
imp 598 6
imp 27 599
imp 600 6
imp 601 6
all 602
imp 603 6
imp 604 6
all 605
imp 606 6
= 2 18
imp 608 6
imp 609 285
imp 281 610
imp 607 611
imp 573 612
imp 535 613
all 614
all 615
all 616
all 617
all 618
imp 357 142
all 620
all 621
imp 622 394
imp 623 6
imp 624 6
imp 27 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
= 37 277
= 111 4
imp 635 6
all 636
imp 637 6
imp 638 6
imp 639 6
imp 634 640
imp 641 6
imp 642 6
imp 633 643
imp 644 6
imp 645 6
all 646
imp 647 6
imp 648 6
all 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 9 654
all 655
imp 475 656
all 657
imp 658 6
imp 619 659
imp 660 6
imp 661 6
imp 520 662
imp 663 6
imp 664 6
imp 463 665
imp 666 6
imp 667 6
imp 353 668
imp 669 6
imp 670 6
imp 195 671
imp 672 6
s 10
+ 674 2
= 675 18
imp 676 6
all 677
imp 678 6
= 675 4
imp 680 6
all 681
imp 682 6
* 44 37
= 29 684
imp 685 6
all 686
imp 687 6
= 36 684
imp 689 6
all 690
imp 691 6
* 108 44
* 693 4
+ 331 694
* 693 2
+ 1 696
= 695 697
imp 698 6
all 699
imp 700 6
imp 701 6
all 702
imp 703 6
imp 704 6
imp 692 705
imp 706 6
imp 707 6
imp 688 708
imp 709 6
= 36 693
imp 711 6
all 712
imp 713 6
* 18 18
* 30 108
* 716 4
+ 715 717
* 716 2
+ 1 719
= 718 720
imp 721 6
all 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
imp 714 728
imp 729 6
imp 730 6
imp 714 731
imp 732 6
* 231 54
* 734 4
+ 18 735
* 734 2
+ 44 737
= 736 738
imp 739 6
all 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 745 6
imp 156 746
imp 34 373
all 748
all 749
imp 750 96
imp 751 6
imp 752 6
imp 27 753
imp 754 6
imp 755 6
all 756
imp 757 6
imp 758 6
all 759
imp 760 6
imp 761 746
imp 762 6
imp 747 763
imp 764 6
all 765
all 766
imp 767 6
imp 733 768
imp 769 6
imp 770 6
all 771
imp 772 6
imp 710 773
all 774
all 775
imp 289 776
imp 683 777
imp 679 778
all 779
all 780
+ 18 2
= 782 4
imp 783 6
all 784
imp 785 6
imp 107 786
all 787
all 788
imp 467 789
all 790
* 10 2
+ 792 1
= 4 793
imp 794 6
all 795
imp 796 6
= 29 37
imp 798 6
all 799
imp 800 6
= 36 37
imp 802 6
all 803
imp 804 6
* 44 4
+ 331 806
* 44 2
+ 1 808
= 807 809
imp 810 6
all 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
imp 805 817
imp 818 6
imp 819 6
imp 801 820
imp 821 6
= 29 108
imp 823 6
all 824
imp 825 6
= 36 108
imp 827 6
all 828
imp 829 6
* 30 4
+ 331 831
* 30 2
+ 1 833
= 832 834
imp 835 6
all 836
imp 837 6
imp 838 6
all 839
imp 840 6
imp 841 6
imp 830 842
imp 843 6
imp 844 6
imp 826 845
imp 846 6
+ 108 234
= 233 848
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 855 6
imp 230 856
imp 857 6
imp 858 6
imp 156 856
imp 860 6
imp 859 861
imp 862 6
all 863
imp 864 6
imp 865 6
all 866
imp 867 6
imp 847 868
all 869
all 870
imp 871 6
imp 822 872
imp 873 6
imp 874 6
all 875
imp 876 6
imp 877 6
all 878
imp 879 6
= 782 37
imp 881 6
all 882
imp 883 6
= 500 37
imp 885 6
all 886
imp 887 6
= 11 18
imp 889 6
all 890
imp 891 6
imp 468 608
imp 281 893
all 894
imp 895 6
imp 892 896
imp 897 6
= 18 793
imp 899 6
all 900
imp 901 6
* 4 30
s 903
+ 904 2
= 905 60
imp 906 6
all 907
imp 908 6
+ 65 903
= 44 910
imp 911 6
all 912
imp 913 6
imp 914 6
imp 909 915
imp 916 6
imp 53 917
imp 826 918
all 919
all 920
* 78 4
s 922
= 544 923
imp 924 6
all 925
imp 926 6
* 2 923
+ 928 108
= 18 929
imp 930 6
all 931
imp 932 6
imp 933 6
imp 927 934
imp 935 6
imp 936 6
imp 921 937
imp 938 6
imp 939 6
imp 27 940
imp 941 6
imp 942 6
all 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
imp 902 949
imp 950 6
imp 951 6
imp 898 952
imp 953 6
imp 954 6
imp 888 955
imp 956 6
imp 957 6
imp 884 958
imp 959 6
imp 960 6
all 961
imp 962 6
imp 963 6
all 964
imp 965 6
imp 468 966
imp 880 967
imp 797 968
all 969
imp 791 970
imp 781 971
imp 673 972"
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
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
* 51 5
s 549
= 250 550
imp 551 89
all 552
imp 553 89
* 1 550
+ 555 51
= 17 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
v n6
= 184 564
imp 565 89
all 566
imp 567 89
* 183 127
s 569
= 7 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 5
= 142 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
v n7
* 5 584
s 585
+ 586 1
s 183
* 588 127
s 589
= 587 590
imp 591 89
all 592
imp 593 89
* 1 590
+ 595 585
= 142 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 594 601
imp 602 89
imp 583 603
imp 568 604
all 605
all 606
* 434 5
s 608
= 480 609
imp 610 89
all 611
imp 612 89
* 1 609
+ 614 127
= 17 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 613 620
imp 621 89
imp 622 89
imp 607 623
imp 624 89
imp 625 89
imp 563 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
v n5
* 635 5
+ 17 636
* 635 1
+ 51 638
= 637 639
imp 640 89
all 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
imp 634 647
imp 648 89
imp 649 89
all 650
imp 651 89
v n9
* 5 653
s 654
+ 655 1
= 656 590
imp 657 89
all 658
imp 659 89
+ 595 654
= 142 661
imp 662 89
all 663
imp 664 89
imp 665 89
imp 660 666
imp 667 89
imp 583 668
imp 568 669
all 670
all 671
imp 672 623
imp 673 89
imp 674 89
imp 563 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
* 584 5
+ 17 684
* 584 1
+ 51 686
= 685 687
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 694 89
imp 683 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 291
imp 291 700
imp 702 89
imp 701 703
imp 704 89
all 705
imp 706 89
imp 302 707
imp 708 89
imp 709 89
all 710
imp 711 89
imp 652 712
imp 302 713
all 714
all 715
all 716
v n10
* 5 718
s 719
+ 720 1
= 721 590
imp 722 89
all 723
imp 724 89
+ 595 719
= 142 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 725 731
imp 732 89
imp 583 733
imp 568 734
all 735
all 736
imp 737 623
imp 738 89
imp 739 89
imp 563 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
v n8
* 749 5
+ 17 750
* 749 1
+ 51 752
= 751 753
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
imp 760 89
imp 748 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 338
imp 338 766
imp 768 89
imp 767 769
imp 770 89
all 771
imp 772 89
imp 443 773
imp 774 89
imp 683 761
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 291
imp 291 780
imp 782 89
imp 781 783
imp 784 89
all 785
imp 786 89
imp 302 787
imp 788 89
imp 258 259
imp 510 790
all 791
= 298 69
imp 793 89
all 794
imp 795 89
* 718 653
* 5 797
s 798
+ 799 1
= 800 590
imp 801 89
all 802
imp 803 89
+ 595 798
= 142 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
imp 583 812
imp 568 813
all 814
all 815
imp 816 623
imp 817 89
imp 818 89
imp 563 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
imp 827 761
imp 828 89
imp 829 89
all 830
imp 831 89
* 127 17
* 833 1
= 834 5
imp 835 89
all 836
imp 837 89
imp 832 838
imp 838 832
imp 840 89
imp 839 841
imp 842 89
all 843
imp 844 89
imp 796 845
imp 846 89
imp 792 847
imp 789 848
imp 775 849
all 850
all 851
all 852
all 853
all 854
= 184 584
imp 856 89
all 857
imp 858 89
* 5 749
s 860
+ 861 1
= 862 590
imp 863 89
all 864
imp 865 89
+ 595 860
= 142 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 866 872
imp 873 89
imp 583 874
imp 859 875
all 876
all 877
s 635
* 879 5
s 880
= 435 881
imp 882 89
all 883
imp 884 89
* 1 881
+ 886 142
= 17 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 885 892
imp 893 89
imp 894 89
imp 878 895
imp 896 89
imp 897 89
imp 563 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 634 695
imp 907 89
imp 908 89
all 909
imp 910 89
* 749 564
= 184 912
imp 913 89
all 914
imp 915 89
imp 916 669
all 917
all 918
* 564 142
s 920
* 921 5
s 922
= 480 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 127
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 936 89
imp 919 937
imp 938 89
imp 939 89
imp 563 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 695
imp 949 89
imp 950 89
all 951
imp 952 89
imp 911 953
imp 953 911
imp 955 89
imp 954 956
imp 957 89
imp 906 958
all 959
all 960
all 961
all 962
all 963
= 480 881
imp 965 89
all 966
imp 967 89
+ 886 127
= 17 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 968 974
imp 975 89
imp 976 89
imp 878 977
imp 978 89
imp 979 89
imp 563 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
= 8 142
imp 989 89
all 990
imp 991 89
= 127 1
imp 748 993
all 994
imp 995 89
imp 992 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 291 1001
imp 988 1002
all 1003
all 1004
all 1005
imp 267 1006
all 1007
= 250 635
imp 1009 89
all 1010
imp 1011 89
= 59 564
imp 1013 89
all 1014
imp 1015 89
= 1 635
imp 260 1017
imp 1016 1018
all 1019
imp 1020 89
imp 1012 1021
imp 1022 89
s 749
= 184 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 669
all 1029
all 1030
+ 879 1
s 564
s 1033
* 1034 5
s 1035
= 1032 1036
imp 1037 89
all 1038
imp 1039 89
* 1 1036
+ 1041 635
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1040 1047
imp 1048 89
imp 1049 89
imp 1031 1050
imp 1051 89
imp 1052 89
imp 563 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
= 184 749
imp 1062 89
all 1063
imp 1064 89
imp 1065 669
all 1066
all 1067
* 1033 5
s 1069
= 435 1070
imp 1071 89
all 1072
imp 1073 89
* 1 1070
+ 1075 142
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1074 1081
imp 1082 89
imp 1083 89
imp 1068 1084
imp 1085 89
imp 1086 89
imp 563 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 515 89
imp 1096 258
imp 510 1097
imp 1095 1098
imp 1061 1099
imp 1023 1100
all 1101
all 1102
all 1103
all 1104
all 1105
imp 859 669
all 1107
all 1108
imp 1109 895
imp 1110 89
imp 1111 89
imp 563 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
= 127 59
= 638 5
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1126 89
imp 1121 1127
imp 1128 89
imp 1129 89
imp 1120 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 302 1141
all 1142
imp 267 1143
all 1144
imp 1145 89
imp 1106 1146
imp 1147 89
imp 1148 89
imp 1008 1149
imp 1150 89
imp 1151 89
imp 964 1152
imp 1153 89
imp 1154 89
imp 855 1155
imp 1156 89
imp 1157 89
imp 717 1158
imp 1159 89
s 249
+ 1161 1
= 1162 17
imp 1163 89
all 1164
imp 1165 89
= 1162 5
imp 1167 89
all 1168
imp 1169 89
* 142 127
= 184 1171
imp 1172 89
all 1173
imp 1174 89
= 7 1171
imp 1176 89
all 1177
imp 1178 89
* 635 142
* 1180 5
+ 833 1181
* 1180 1
+ 51 1183
= 1182 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1179 1192
imp 1193 89
imp 1194 89
imp 1175 1195
imp 1196 89
= 7 1180
imp 1198 89
all 1199
imp 1200 89
* 564 635
* 1202 5
+ 470 1203
* 1202 1
+ 51 1205
= 1204 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1201 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
* 749 584
* 1220 5
+ 17 1221
* 1220 1
+ 142 1223
= 1222 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 683 1232
imp 568 875
all 1234
all 1235
imp 1236 623
imp 1237 89
imp 1238 89
imp 563 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 1232
imp 1248 89
imp 1233 1249
imp 1250 89
all 1251
all 1252
imp 1253 89
imp 1219 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1197 1259
all 1260
all 1261
imp 792 1262
imp 1170 1263
imp 1166 1264
all 1265
all 1266
imp 634 123
all 1268
all 1269
imp 254 1270
all 1271
imp 1272 1144
imp 1267 1273
imp 1160 1274
all 1275
* 249 1
+ 1277 51
= 5 1278
imp 1279 89
all 1280
imp 1281 89
imp 260 1170
imp 1282 1283
all 1284
= 435 879
imp 1286 89
all 1287
imp 1288 89
+ 608 127
= 1290 635
* 434 1
+ 1292 17
= 1293 635
imp 1294 219
imp 1291 1295
imp 1289 1296
all 1297
all 1298
all 1299
all 1300
all 1301
all 1302
= 184 394
imp 1304 89
all 1305
imp 1306 89
* 394 1
+ 1308 17
= 1309 142
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
= 7 394
imp 1317 89
all 1318
imp 1319 89
+ 1308 5
= 1321 142
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1328 119
imp 1316 1329
all 1330
all 1331
all 1332
all 1333
* 570 1
+ 1335 5
= 1336 142
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 574 1341
imp 1342 89
imp 583 1343
all 1344
all 1345
all 1346
all 1347
* 394 142
s 1349
= 184 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 17
= 635 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
= 7 1350
imp 1364 89
all 1365
imp 1366 89
+ 1355 5
= 635 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1367 1373
imp 1374 89
imp 1375 119
imp 1363 1376
all 1377
all 1378
all 1379
all 1380
all 1381
= 184 0
imp 1383 89
all 1384
imp 1385 89
* 5 564
s 1387
+ 1388 1
= 1389 590
imp 1390 89
all 1391
imp 1392 89
+ 595 1387
= 142 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1393 1399
imp 1400 89
imp 583 1401
imp 1386 1402
all 1403
all 1404
= 480 550
imp 1406 89
all 1407
imp 1408 89
+ 555 127
= 17 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
imp 1417 89
imp 1405 1418
imp 1419 89
imp 1420 89
imp 563 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 259
all 1430
all 1431
imp 302 212
all 1433
= 298 6
imp 1435 89
all 1436
imp 1437 89
all 1438
= 1321 17
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1320 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
all 1449
all 1450
= 7 127
imp 1452 89
all 1453
imp 1454 89
+ 69 1
= 1456 127
imp 1457 89
imp 1455 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 302 1466
all 1467
all 1468
= 17 0
imp 1470 292
= 298 127
imp 1472 89
all 1473
imp 1474 89
= 7 142
imp 1476 89
all 1477
imp 1478 89
+ 833 1
= 1480 142
imp 1481 89
imp 1479 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1475 1487
imp 1488 89
imp 1471 1489
imp 1490 89
imp 1460 1491
all 1492
all 1493
all 1494
all 1495
imp 292 206
imp 443 1463
imp 1498 89
imp 1497 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
all 1504
all 1505
= 1 127
imp 1470 1507
+ 330 5
= 1509 142
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1455 1514
imp 1515 89
imp 1475 1516
imp 1517 89
imp 1508 1518
imp 1519 89
imp 1460 1520
all 1521
all 1522
all 1523
all 1524
imp 292 515
+ 70 5
= 1527 127
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 317 1532
imp 1533 89
imp 443 1534
imp 1535 89
imp 1526 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
all 1541
all 1542
= 249 0
imp 1544 261
= 298 249
imp 1546 89
all 1547
imp 1548 89
= 7 249
imp 1550 89
all 1551
imp 1552 89
+ 1277 5
= 1554 17
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1560 89
imp 1549 1561
imp 1562 89
imp 1545 1563
imp 1564 89
imp 207 259
imp 1565 1566
all 1567
all 1568
+ 1 1
= 5 1570
imp 1571 89
all 1572
imp 1573 89
= 1277 5
imp 1575 89
all 1576
imp 1577 89
imp 1574 1578
imp 1578 1574
imp 1580 89
imp 1579 1581
imp 1582 89
all 1583
imp 231 89
all 1585
imp 1586 89
imp 1587 206
all 1588
= 330 18
imp 1590 89
all 1591
imp 1592 89
imp 1593 338
imp 334 1594
all 1595
all 1596
all 1597
imp 1593 334
imp 338 1599
all 1600
all 1601
all 1602
+ 17 163
+ 0 330
= 1604 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 291
all 1613
all 1614
* 142 5
+ 127 1616
* 142 1
+ 17 1618
= 1617 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
+ 17 1616
+ 127 1618
= 1627 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1626 1635
all 1636
all 1637
all 1638
= 480 635
imp 1640 89
all 1641
imp 1642 89
+ 1171 17
= 1644 635
imp 1645 89
imp 1643 1646
imp 1647 89
= 7 635
imp 1649 89
all 1650
imp 1651 89
+ 1616 1
= 1653 635
imp 1654 89
imp 1652 1655
imp 1656 89
= 127 5
= 17 1
imp 1659 89
imp 1658 1660
imp 1661 89
imp 1657 1662
imp 1648 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
imp 1520 1460
imp 1491 1671
imp 1475 1672
all 1673
all 1674
all 1675
all 1676
imp 1520 1457
imp 1491 1678
all 1679
all 1680
all 1681
all 1682
+ 142 330
= 1604 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1538 1691
all 1692
all 1693
all 1694
+ 17 142
+ 1696 636
+ 17 127
+ 1698 638
= 1697 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
+ 142 636
+ 127 638
= 1707 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1706 1715
all 1716
all 1717
all 1718
all 1719
imp 1715 1706
all 1721
all 1722
all 1723
all 1724
imp 291 1612
all 1726
all 1727
+ 127 17
+ 1729 1618
= 1617 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 338
imp 338 1737
imp 1739 89
imp 1738 1740
imp 1741 89
all 1742
all 1743
all 1744
+ 1698 1
= 1746 5
imp 1747 89
all 1748
imp 1749 89
imp 201 1750
imp 1626 1751
all 1752
all 1753
all 1754
+ 5 127
= 184 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 123
imp 1626 1761
all 1762
all 1763
all 1764
= 184 127
imp 1766 89
all 1767
imp 1768 89
imp 1455 119
imp 1769 1770
imp 1626 1771
all 1772
all 1773
all 1774
+ 127 636
+ 17 638
= 1776 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
= 1707 1777
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1784 1791
imp 1715 1792
all 1793
all 1794
all 1795
all 1796
+ 17 330
= 1604 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
all 1805
all 1806
* 0 5
+ 127 1808
+ 17 48
= 1809 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 119
imp 119 1817
imp 1819 89
imp 1818 1820
imp 1821 89
all 1822
all 1823
= 142 0
= 5 127
imp 1825 1826
= 298 635
imp 1828 89
all 1829
imp 1830 89
= 184 635
imp 1832 89
all 1833
imp 1834 89
+ 638 17
= 1836 142
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1831 1843
imp 1844 89
imp 1827 1845
imp 1846 89
imp 1825 515
+ 638 5
= 1849 127
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1652 1854
imp 1855 89
imp 1831 1856
imp 1857 89
imp 1848 1858
imp 1859 89
* 564 5
+ 635 1861
* 564 1
+ 142 1863
= 1862 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 119
imp 119 1871
imp 1873 89
imp 1872 1874
imp 1875 89
imp 1860 1876
imp 1847 1877
all 1878
all 1879
all 1880
all 1881
all 1882
imp 1470 1826
+ 330 17
= 1885 142
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1769 1890
imp 1891 89
imp 1475 1892
imp 1893 89
imp 1884 1894
imp 1895 89
imp 1520 119
imp 1896 1897
all 1898
all 1899
all 1900
all 1901
= 1527 0
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 317 1907
imp 1908 89
imp 443 1909
imp 1910 89
imp 1497 1911
imp 1912 89
imp 1913 206
all 1914
all 1915
= 70 127
imp 1917 89
all 1918
imp 1919 89
imp 206 1920
imp 1920 206
imp 1922 89
imp 1921 1923
imp 1924 89
imp 1538 1925
all 1926
all 1927
all 1928
+ 142 69
+ 127 70
= 1930 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 292 1507
= 1527 142
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 317 1944
imp 1945 89
imp 443 1946
imp 1947 89
imp 1939 1948
imp 1949 89
imp 1950 515
all 1951
imp 201 1952
imp 1938 1953
all 1954
all 1955
all 1956
imp 1565 206
all 1958
imp 1574 1959
imp 1959 1574
imp 1961 89
imp 1960 1962
imp 1963 89
all 1964
imp 1574 89
imp 1565 259
all 1967
imp 1966 1968
imp 1968 1966
imp 1970 89
imp 1969 1971
imp 1972 89
all 1973
* 249 5
+ 1975 51
= 1277 1976
imp 1977 89
all 1978
all 1979
imp 1979 89
imp 1981 89
all 1982
= 1976 1570
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1966 1282
imp 1282 1966
imp 1991 89
imp 1990 1992
imp 1993 89
all 1994
imp 1578 89
imp 1282 1996
all 1997
= 17 1278
imp 1999 89
all 2000
imp 2001 89
imp 291 2002
imp 1282 2003
all 2004
all 2005
+ 833 1616
+ 51 1618
= 2007 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 1455 2016
imp 2017 89
imp 2018 89
imp 1769 2019
imp 2020 89
+ 470 636
= 2022 639
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 1479 2030
imp 2031 89
imp 2032 89
imp 1479 2033
imp 2034 89
+ 142 686
= 685 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 683 2044
imp 1247 2044
imp 2046 89
imp 2045 2047
imp 2048 89
all 2049
all 2050
imp 2051 89
imp 2035 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2021 2057
all 2058
all 2059
+ 833 1861
+ 51 1863
= 2061 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 1652 2070
imp 2071 89
imp 2072 89
imp 1835 2073
imp 2074 89
+ 635 752
= 751 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 748 2084
imp 2085 89
imp 2086 89
imp 683 2084
imp 2088 89
imp 2087 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2075 2096
all 2097
all 2098
imp 2099 89
imp 2021 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2060 2109
all 2110
imp 1272 1265
imp 1267 2112
imp 1160 2113
all 2114
all 2115
= 5 249
imp 2117 89
imp 291 2118
imp 1282 2119
all 2120
all 2121
imp 535 89
imp 2123 1282
imp 267 2124
all 2125
imp 1282 1170
imp 1170 1282
imp 2128 89
imp 2127 2129
imp 2130 89
imp 267 2131
all 2132
* 5 635
s 2134
+ 2135 1
= 2136 590
imp 2137 89
all 2138
imp 2139 89
+ 595 2134
= 142 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
imp 583 2148
imp 1386 2149
all 2150
all 2151
imp 563 89
imp 2152 2153
imp 2154 89
imp 2155 89
imp 563 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
all 2164
imp 302 796
imp 443 2166
all 2167
all 2168
= 330 69
imp 2170 89
all 2171
imp 2172 89
imp 334 2173
all 2174
all 2175
all 2176
= 8 127
imp 2178 89
all 2179
imp 2180 89
imp 2181 258
imp 302 2182
all 2183
imp 136 89
imp 2184 2185
imp 2186 89
imp 2187 89
imp 302 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
all 2193
all 2194
imp 1343 583
all 2196
all 2197
all 2198
all 2199
imp 583 89
all 2201
imp 2202 89
all 2203
all 2204
all 2205
* 5 365
s 2207
= 58 2208
imp 2209 89
all 2210
imp 2211 89
imp 302 2212
all 2213
* 833 59
* 163 70
= 2215 2216
all 2217
all 2218
all 2219
all 2220
= 298 142
imp 2222 89
all 2223
imp 2224 89
= 59 635
imp 2226 89
all 2227
imp 2228 89
imp 992 2229
imp 302 2230
all 2231
= 25 127
imp 2233 89
all 2234
imp 2235 89
* 183 635
s 2237
* 2238 5
* 394 635
s 2240
* 2241 1
s 2242
= 2239 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 317 2250
imp 2236 2251
imp 2232 2252
imp 2225 2253
all 2254
all 2255
all 2256
all 2257
s 70
* 5 2259
+ 2260 1
* 17 2261
s 2262
s 69
* 2264 2259
= 2263 2265
all 2266
all 2267
all 2268
imp 219 510
imp 302 2270
all 2271
* 6 142
s 2273
* 2274 1
* 1350 17
s 2276
= 2275 2277
imp 2278 89
all 2279
imp 2280 89
imp 1455 2281
all 2282
imp 2283 89
all 2284
imp 2285 89
imp 2272 2286
imp 443 2287
all 2288
all 2289
s 1308
+ 833 5
* 2291 2292
+ 17 2293
* 1 2292
+ 2295 17
* 2296 394
+ 2297 5
= 2294 2298
all 2299
all 2300
all 2301
all 2302
* 1350 1
= 2304 5
imp 2305 89
all 2306
imp 2307 89
+ 635 5
= 2309 1356
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 1354 2314
imp 2315 89
imp 2308 2316
imp 1363 2317
all 2318
all 2319
all 2320
all 2321
all 2322
= 59 142
imp 2324 89
all 2325
imp 2326 89
imp 2181 2327
imp 302 2328
all 2329
= 5 1356
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 1354 2335
imp 2336 89
* 183 564
s 2338
= 7 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 5
= 584 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
= 127 2345
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2343 2357
imp 2358 89
imp 2352 2359
imp 1835 2360
all 2361
all 2362
imp 2363 89
imp 2337 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2181 2369
imp 2330 2370
imp 1475 2371
all 2372
all 2373
all 2374
all 2375
imp 583 992
all 2377
all 2378
all 2379
all 2380
= 143 5
imp 2382 89
all 2383
imp 2384 89
* 183 142
s 2386
= 7 2387
imp 2388 89
all 2389
imp 2390 89
* 1 2387
+ 2392 5
= 127 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 2352 2400
imp 1835 2401
all 2402
all 2403
imp 2404 89
all 2405
imp 2406 89
imp 2385 2407
imp 2184 2408
imp 302 2409
all 2410
all 2411
all 2412
all 2413
* 183 584
s 2415
= 7 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 5
= 749 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 583
imp 568 2430
all 2431
all 2432
imp 2433 89
imp 622 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
all 2442
all 2443
all 2444
all 2445
* 183 749
s 2447
= 7 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 5
= 653 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
imp 2461 2352
imp 1835 2462
all 2463
all 2464
= 635 2393
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2391 2470
imp 2471 89
imp 2472 2352
imp 1769 2473
imp 2465 2474
all 2475
all 2476
all 2477
all 2478
all 2479
all 2480
all 2481
= 184 1033
imp 2483 89
all 2484
imp 2485 89
imp 2486 604
all 2487
all 2488
* 127 635
s 2490
+ 2491 1
s 434
* 2493 5
s 2494
= 2492 2495
imp 2496 89
all 2497
imp 2498 89
* 1 2495
+ 2500 2490
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2499 2506
imp 2507 89
imp 2508 89
imp 2489 2509
imp 2510 89
imp 2511 89
imp 563 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 634 2520
all 2521
all 2522
all 2523
imp 634 89
all 2525
imp 2526 89
all 2527
all 2528
= 480 2495
imp 2530 89
all 2531
imp 2532 89
+ 2500 127
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 2541 89
imp 2489 2542
imp 2543 89
imp 2544 89
imp 563 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
* 1 127
= 5 2554
imp 2555 89
imp 988 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2553 2561
all 2562
all 2563
all 2564
imp 988 119
imp 906 2566
all 2567
all 2568
all 2569
all 2570
+ 749 564
= 184 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 669
all 2577
all 2578
* 635 127
s 2580
+ 2581 1
+ 564 142
s 2583
* 2584 5
s 2585
= 2582 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 2580
= 17 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
imp 2599 89
imp 2579 2600
imp 2601 89
imp 2602 89
imp 563 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 683 2611
all 2612
all 2613
imp 634 2614
all 2615
all 2616
all 2617
imp 1109 977
imp 2619 89
imp 2620 89
imp 563 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 291
imp 1095 2630
imp 147 2631
all 2632
all 2633
all 2634
all 2635
all 2636
imp 634 302
all 2638
all 2639
imp 302 2640
all 2641
imp 2629 123
imp 1095 2643
imp 147 2644
imp 1831 2645
all 2646
all 2647
all 2648
all 2649
all 2650
= 184 51
imp 2652 89
all 2653
imp 2654 89
imp 2655 2149
all 2656
all 2657
s 1975
= 480 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 127
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2658 2673
imp 2674 89
imp 2675 89
imp 563 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
all 2684
imp 510 259
imp 258 2686
all 2687
imp 792 2688
all 2689
all 2690
imp 258 119
imp 291 2692
all 2693
all 2694
= 59 51
imp 2696 89
all 2697
imp 2698 89
imp 2699 259
all 2700
imp 258 258
imp 102 2702
all 2703
imp 2704 89
imp 92 2705
imp 2706 89
imp 2707 89
imp 102 2708
imp 2709 89
all 2710
imp 510 258
imp 2327 2712
all 2713
imp 2714 89
imp 258 2715
imp 2716 89
imp 2717 89
imp 510 2718
imp 2719 89
imp 2327 258
imp 510 2721
all 2722
imp 2723 89
imp 510 2724
imp 2725 89
imp 2726 89
imp 258 2727
imp 2728 89
imp 2720 2729
all 2730
all 2731
all 2732
= 1618 127
imp 2734 89
all 2735
imp 2736 89
imp 1626 1784
imp 2737 2738
all 2739
all 2740
all 2741
all 2742
imp 2229 258
imp 2327 2744
all 2745
imp 2746 89
imp 2327 2747
imp 2748 89
imp 2749 89
imp 510 2750
imp 2751 89
imp 510 2744
all 2753
imp 2754 89
imp 2327 2755
imp 2756 89
imp 2757 89
imp 258 2758
imp 2759 89
imp 2752 2760
imp 1715 2761
all 2762
all 2763
all 2764
all 2765
= 127 0
= 5 17
imp 2767 2768
= 184 142
imp 2770 89
all 2771
imp 2772 89
+ 1618 17
= 2774 127
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
imp 2225 2781
imp 2782 89
imp 2769 2783
imp 2784 89
imp 2229 2721
all 2786
imp 2787 89
imp 510 2788
imp 2789 89
imp 2790 89
imp 2327 2791
imp 2792 89
imp 2760 2793
imp 2785 2794
all 2795
all 2796
all 2797
all 2798
imp 2720 89
all 2800
imp 2801 89
imp 2236 2802
all 2803
all 2804
all 2805
all 2802
all 2807
= 834 163
imp 2809 89
all 2810
imp 2811 89
imp 291 2812
all 2813
all 2814
all 2815
imp 1470 89
imp 2812 291
imp 2817 2818
all 2819
all 2820
all 2821
= 330 635
imp 2823 89
all 2824
imp 2825 89
= 330 142
imp 2827 89
all 2828
imp 2829 89
imp 2229 2327
imp 1016 2831
all 2832
imp 2833 89
imp 2830 2834
imp 2835 89
imp 2836 89
imp 2826 2837
imp 2838 89
* 17 635
= 59 2840
imp 2841 89
all 2842
imp 2843 89
* 17 142
= 59 2845
imp 2846 89
all 2847
imp 2848 89
* 17 127
= 59 2850
imp 2851 89
all 2852
imp 2853 89
imp 2849 2854
imp 2844 2855
imp 2839 2856
all 2857
all 2858
all 2859
all 2860
all 2861
imp 119 291
all 2863
all 2864
= 55 17
imp 2866 89
all 2867
imp 2868 89
imp 258 2699
imp 510 2870
all 2871
imp 2872 89
imp 97 2873
imp 2874 89
imp 2875 89
imp 2869 2876
imp 2877 89
imp 792 2878
all 2879
all 2880
= 59 833
imp 2882 89
all 2883
imp 2884 89
imp 2885 510
imp 510 2885
imp 2887 89
imp 2886 2888
imp 2889 89
imp 2688 2890
all 2891
all 2892
all 2893
imp 2327 790
all 2895
imp 792 2896
imp 334 2897
all 2898
all 2899
all 2900
imp 2229 790
all 2902
imp 634 2903
all 2904
all 2905
imp 792 2906
all 2907
all 2908
imp 1272 1271
imp 1267 2910
imp 1160 2911
all 2912
imp 1835 1402
all 2914
all 2915
* 394 5
s 2917
= 1032 2918
imp 2919 89
all 2920
imp 2921 89
* 1 2918
+ 2923 635
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2922 2929
imp 2930 89
imp 2931 89
imp 2916 2932
imp 2933 89
imp 2934 89
imp 563 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2002 2944
imp 2945 89
imp 2946 89
imp 521 2947
imp 2948 89
imp 2949 89
imp 2181 2950
imp 2951 89
imp 2952 89
imp 2236 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 260 2961
imp 2108 2962
imp 1282 2963
imp 1272 2964
imp 1267 2965
imp 1160 2966
all 2967
hyp
spec 2967 1 2969
mp 1160 2970 2969
mp 1267 2971 2969
mp 1272 2972 2969
gen 2973
intro 2974
intro 2975
intro 2976
intro 2977
spec 547 1 2969
mp 260 2979 2969
= 25 142
imp 2981 89
all 2982
imp 2983 89
+ 1033 1
= 2985 2918
imp 2986 89
all 2987
imp 2988 89
+ 2923 564
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
imp 2916 2998
imp 2999 89
imp 3000 89
imp 563 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 2002 3010
imp 3011 89
imp 3012 89
imp 521 3013
imp 3014 89
imp 3015 89
imp 992 3016
imp 3017 89
imp 3018 89
imp 2984 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 419 3027
= 142 59
= 1618 5
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 3037 89
imp 906 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
spec 1275 1 2969
mp 1160 3049 2969
mp 1267 3050 2969
mp 1272 3051 2969
mp 267 3052 2969
spec 1142 5 3053
imp 254 302
imp 1549 3055
imp 123 302
imp 443 3057
all 3058
spec 140 51 2969
spec 3059 249 3060
spec 3056 5 3061
+ 51 51
= 3063 249
spec 1547 51 2969
= 1 3063
= 3063 1
+ 51 0
s 3068
= 3069 208
add0 51
law 3071
refl 3069
law 3073
subst 3070 3068 51 3072 3074
addS 51 0
law 3076
subst 3067 3069 249 3075 3077
refl 3063
law 3079
subst 3066 3063 249 3078 3080
refl 249
law 3082
subst 535 249 3063 3081 3083
mp 3064 3065 3084
intro 3085
mp 1549 3062 3086
= 250 1161
imp 3088 89
all 3089
imp 3090 89
imp 1170 254
imp 3091 3092
imp 123 254
imp 428 3094
all 3095
spec 140 249 2969
spec 3096 1161 3097
spec 3093 5 3098
spec 117 249 2969
mp 3091 3099 3100
spec 1284 5 2969
mp 2002 3102 2969
mp 419 3103 2969
mp 1166 3101 3104
mp 428 3087 3105
mp 443 3054 3106
= 17 51
imp 3108 89
= 25 635
imp 3110 89
all 3111
imp 3112 89
= 8 635
imp 3114 89
all 3115
imp 3116 89
s 584
+ 3118 1
= 3119 2918
imp 3120 89
all 3121
imp 3122 89
+ 2923 584
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3123 3129
imp 3130 89
imp 3131 89
imp 2916 3132
imp 3133 89
imp 3134 89
imp 563 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 2002 3144
imp 3145 89
imp 3146 89
imp 521 3147
imp 3148 89
imp 3149 89
imp 3117 3150
imp 3151 89
imp 3152 89
imp 3113 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3109 3161
= 127 51
imp 3163 89
= 25 564
imp 3165 89
all 3166
imp 3167 89
= 8 564
imp 3169 89
all 3170
imp 3171 89
+ 1024 1
= 3173 2918
imp 3174 89
all 3175
imp 3176 89
+ 2923 749
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3177 3183
imp 3184 89
imp 3185 89
imp 2916 3186
imp 3187 89
imp 3188 89
imp 563 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 2002 3198
imp 3199 89
imp 3200 89
imp 521 3201
imp 3202 89
imp 3203 89
imp 3172 3204
imp 3205 89
imp 3206 89
imp 3168 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3164 3215
= 142 51
imp 3217 89
= 25 584
imp 3219 89
all 3220
imp 3221 89
= 8 584
imp 3223 89
all 3224
imp 3225 89
s 653
+ 3227 1
= 3228 2918
imp 3229 89
all 3230
imp 3231 89
+ 2923 653
= 17 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3240 89
imp 2916 3241
imp 3242 89
imp 3243 89
imp 563 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 2002 3253
imp 3254 89
imp 3255 89
imp 521 3256
imp 3257 89
imp 3258 89
imp 3226 3259
imp 3260 89
imp 3261 89
imp 3222 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3218 3270
= 142 1278
imp 3272 89
all 3273
imp 3274 89
= 184 1202
imp 3276 89
all 3277
imp 3278 89
= 7 1202
imp 3280 89
all 3281
imp 3282 89
* 584 564
* 3284 5
+ 833 3285
* 3284 1
+ 51 3287
= 3286 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3283 3296
imp 3297 89
imp 3298 89
imp 3279 3299
imp 3300 89
* 653 749
* 3302 5
+ 17 3303
* 3302 1
+ 635 3305
= 3304 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 748 3314
imp 3315 89
imp 3316 89
imp 683 3314
imp 3318 89
imp 3317 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3301 3326
all 3327
all 3328
imp 3329 89
imp 1197 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
spec 2110 59 2969
= 1162 127
imp 3340 89
all 3341
imp 3342 89
= 184 2580
imp 3344 89
all 3345
imp 3346 89
= 7 2580
imp 3348 89
all 3349
imp 3350 89
* 920 5
+ 833 3352
* 920 1
+ 51 3354
= 3353 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3351 3363
imp 3364 89
imp 3365 89
imp 3347 3366
imp 3367 89
= 7 920
imp 3369 89
all 3370
imp 3371 89
* 584 635
* 3373 5
+ 470 3374
* 3373 1
+ 51 3376
= 3375 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3372 3385
imp 3386 89
imp 3387 89
imp 3372 3388
imp 3389 89
* 653 584
* 3391 5
+ 17 3392
* 3391 1
+ 142 3394
= 3393 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 683 3403
imp 1247 3403
imp 3405 89
imp 3404 3406
imp 3407 89
all 3408
all 3409
imp 3410 89
imp 3390 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3368 3416
all 3417
all 3418
imp 2896 3419
imp 1170 3420
imp 3343 3421
imp 1272 3422
imp 1267 3423
imp 1160 3424
spec 2115 5 2969
spec 3425 1 3426
mp 1160 3427 2969
mp 1267 3428 2969
mp 1272 3429 2969
= 143 17
imp 3431 89
all 3432
imp 3433 89
= 1162 142
imp 3435 89
all 3436
imp 3437 89
= 1162 635
imp 3439 89
all 3440
imp 3441 89
+ 635 1
= 3443 5
imp 3444 89
all 3445
imp 3446 89
imp 3447 1170
imp 3442 3448
imp 123 1170
imp 1166 3450
all 3451
spec 140 1161 2969
spec 3452 127 3453
spec 3449 5 3454
imp 3275 3438
imp 3438 3275
imp 3457 89
imp 3456 3458
= 250 142
imp 3460 89
all 3461
imp 3462 89
= 1 142
imp 260 3464
imp 2229 3465
all 3466
imp 3467 89
imp 3463 3468
imp 3469 89
spec 2132 127 2969
mp 3470 3471 2969
mp 3456 2969 2969
intro 3473
intro 3474
mp 3459 3472 3475
intro 3476
dne 3477
mp 3275 3478 2969
mp 3438 3455 3479
imp 2655 875
all 3481
all 3482
= 2985 2659
imp 3484 89
all 3485
imp 3486 89
+ 2664 564
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3487 3493
imp 3494 89
imp 3495 89
imp 3483 3496
imp 3497 89
imp 3498 89
imp 563 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 2655 669
all 3508
all 3509
= 3119 2659
imp 3511 89
all 3512
imp 3513 89
+ 2664 584
= 17 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3514 3520
imp 3521 89
imp 3522 89
imp 3510 3523
imp 3524 89
imp 3525 89
imp 563 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
= 480 1070
imp 3535 89
all 3536
imp 3537 89
+ 1075 127
= 17 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3538 3544
imp 3545 89
imp 3546 89
imp 1068 3547
imp 3548 89
imp 3549 89
imp 563 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 3447
imp 3534 3559
imp 2225 3560
imp 1831 3561
= 298 564
imp 3563 89
all 3564
imp 3565 89
imp 2655 734
all 3567
all 3568
= 435 2659
imp 3570 89
all 3571
imp 3572 89
+ 2664 142
= 17 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3573 3579
imp 3580 89
imp 3581 89
imp 3569 3582
imp 3583 89
imp 3584 89
imp 563 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
= 184 653
imp 3594 89
all 3595
imp 3596 89
imp 3597 734
all 3598
all 3599
* 3118 5
s 3601
= 480 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 127
= 17 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
imp 3615 89
imp 3600 3616
imp 3617 89
imp 3618 89
imp 563 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 123
imp 3593 3628
imp 1831 3629
imp 3566 3630
all 3631
= 298 584
imp 3633 89
all 3634
imp 3635 89
v n11
* 5 3637
s 3638
+ 3639 1
= 3640 590
imp 3641 89
all 3642
imp 3643 89
+ 595 3638
= 142 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3644 3650
imp 3651 89
imp 583 3652
imp 2655 3653
all 3654
all 3655
imp 3656 3582
imp 3657 89
imp 3658 89
imp 563 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 859 3653
all 3668
all 3669
imp 3670 977
imp 3671 89
imp 3672 89
imp 563 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 123
imp 3667 3682
imp 1475 3683
imp 3636 3684
all 3685
all 3686
= 298 749
imp 3688 89
all 3689
imp 3690 89
v n12
* 5 3692
s 3693
+ 3694 1
= 3695 590
imp 3696 89
all 3697
imp 3698 89
+ 595 3693
= 142 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3699 3705
imp 3706 89
imp 583 3707
imp 1065 3708
all 3709
all 3710
imp 3711 1084
imp 3712 89
imp 3713 89
imp 563 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 859 3708
all 3723
all 3724
imp 3725 977
imp 3726 89
imp 3727 89
imp 563 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 123
imp 3722 3737
imp 147 3738
imp 3691 3739
all 3740
all 3741
all 3742
spec 2650 127 2969
spec 3743 51 3744
spec 3687 17 3745
spec 3632 127 3746
spec 3562 5 3747
spec 3056 127 3061
mp 1549 3749 3086
mp 3463 2969 2969
intro 3751
intro 3752
mp 3469 2969 3753
intro 3754
dne 3755
mp 3463 3750 3756
mp 2225 3748 3757
= 0 17
imp 3759 89
= 2 127
imp 3761 89
all 3762
imp 3763 89
= 0 1
imp 3765 89
imp 3766 302
imp 112 3767
spec 225 0 2969
spec 3768 17 3769
spec 112 17 2969
mp 3764 3770 3771
refl 0
law 3773
subst 206 0 17 2969 3774
mp 1470 2969 3775
intro 3776
mp 3760 3772 3777
mp 1475 3758 3778
spec 2684 127 2969
mp 3507 3779 3780
mp 906 3781 2969
mp 3434 3480 3782
mp 1166 3430 3783
spec 1284 1 2969
= 635 1278
imp 3786 89
all 3787
imp 3788 89
spec 2005 1 2969
spec 2004 142 3790
mp 3789 3791 2969
= 64 142
spec 2227 5 2969
* 5 17
= 3795 1
refl 142
law 3797
subst 1017 142 59 2969 3798
= 1 69
* 1 17
= 70 3801
spec 66 5 2969
spec 3802 1 3803
refl 59
law 3805
subst 3800 59 64 3804 3806
subst 3796 59 142 3799 3807
mp 3793 3794 3808
intro 3809
mp 2229 3792 3810
mp 1282 3785 3811
mp 260 3812 2969
mp 1170 3784 3813
spec 2690 1 2969
spec 2689 5 3815
imp 3558 792
imp 748 2896
all 3818
imp 2229 259
imp 258 3820
all 3821
spec 2908 1 2969
spec 2907 127 3823
imp 1016 790
all 3825
imp 1016 259
imp 258 3827
all 3828
imp 3826 3829
spec 2690 127 2969
spec 3830 1 3831
= 638 17
imp 3833 89
all 3834
imp 3835 89
mp 1020 2969 2969
intro 3837
intro 3838
mp 1022 2969 3839
intro 3840
dne 3841
spec 1019 1 3842
mp 2229 3843 2969
mp 260 3844 2969
subst 510 1 142 3845 2969
mp 3836 2969 3846
intro 3847
dne 3848
intro 3849
intro 3850
gen 3851
mp 2903 3832 3852
mp 3822 3824 3853
spec 3819 17 3854
spec 3817 5 3855
mp 906 3856 2969
mp 2688 3816 3857
mp 792 3814 3858
mp 1262 3339 3859
subst 2108 142 59 2969 2969
mp 3338 3860 3861
intro 3862
dne 3863
mp 3271 2969 3864
intro 3865
= 3443 564
imp 3867 89
all 3868
imp 3869 89
imp 1835 669
all 3871
all 3872
imp 3873 3186
imp 3874 89
imp 3875 89
imp 563 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3789 3885
imp 3886 89
imp 3887 89
imp 1023 3888
imp 3889 89
imp 3890 89
imp 3172 3891
imp 3892 89
imp 3893 89
imp 3870 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
spec 3268 127 2969
= 143 635
imp 3901 89
all 3902
imp 3903 89
= 128 635
imp 3905 89
all 3906
imp 3907 89
= 3119 881
imp 3909 89
all 3910
imp 3911 89
+ 886 584
= 17 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
imp 3920 89
imp 878 3921
imp 3922 89
imp 3923 89
imp 563 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3275 3933
imp 3934 89
imp 3935 89
imp 3470 3936
imp 3937 89
imp 3938 89
imp 3908 3939
imp 3940 89
imp 3941 89
imp 3904 3942
imp 3943 89
spec 3897 17 2969
= 635 1
= 69 1
* 5 51
spec 53 5 2969
= 69 70
subst 3950 1 51 2969 3806
subst 3947 3948 5 3949 3951
subst 3946 59 5 3952 2969
subst 1017 142 5 3953 3798
subst 3447 5 142 3954 3782
mp 3904 2969 3955
imp 3558 2385
imp 748 123
all 3958
spec 2912 127 2969
mp 1160 3960 2969
mp 1267 3961 2969
mp 1272 3962 2969
mp 3463 3963 3756
spec 3959 17 3964
spec 3957 5 3965
mp 906 3966 2969
subst 2385 5 142 3954 3967
mp 3908 2969 3968
mp 3470 2969 2969
mp 3275 2969 2969
subst 3558 5 142 3954 2969
mp 3932 3971 3972
intro 3973
mp 3935 3970 3974
intro 3975
mp 3938 3969 3976
intro 3977
mp 3941 3956 3978
intro 3979
mp 3944 3945 3980
intro 3981
mp 3899 3900 3982
intro 3983
intro 3984
mp 3271 2969 3985
intro 3986
mp 260 3866 3987
intro 3988
dne 3989
intro 3990
= 1618 635
imp 3992 89
all 3993
imp 3994 89
imp 1125 3789
imp 1282 3996
spec 2005 127 2969
spec 3997 142 3998
mp 3789 3999 2969
mp 3995 4000 2969
mp 3275 3991 4001
intro 4002
spec 56 1 2969
= 69 64
imp 1386 875
all 4006
all 4007
= 435 550
imp 4009 89
all 4010
imp 4011 89
+ 555 142
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 4020 89
imp 4008 4021
imp 4022 89
imp 4023 89
imp 563 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 1386 669
all 4033
all 4034
imp 4035 1418
imp 4036 89
imp 4037 89
imp 563 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 259
spec 1431 127 2969
spec 4047 5 4048
imp 3873 2932
imp 4050 89
imp 4051 89
imp 563 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
subst 4060 17 0 2969 2969
mp 4032 4049 4061
subst 4005 5 51 4062 3806
subst 3947 55 1 4004 4063
subst 3946 59 1 4064 2969
subst 1125 142 1 4065 2969
mp 3033 2969 4066
intro 4067
mp 2817 4003 4068
intro 4069
mp 3034 2969 2969
intro 4071
intro 4072
mp 3036 2969 4073
intro 4074
dne 4075
mp 3034 4070 4076
intro 4077
mp 3029 2969 2969
intro 4079
intro 4080
mp 3036 2969 4081
intro 4082
dne 4083
mp 3029 4078 4084
intro 4085
mp 3037 2969 2969
intro 4087
intro 4088
mp 3039 2969 4089
intro 4090
dne 4091
mp 3037 4086 4092
intro 4093
mp 906 2969 2969
intro 4095
intro 4096
mp 3039 2969 4097
intro 4098
dne 4099
mp 906 4094 4100
intro 4101
mp 3040 4102 2969
mp 3271 2969 4103
intro 4104
gen 4105
mp 3042 2969 4106
intro 4107
dne 4108
mp 3216 2969 4109
intro 4110
gen 4111
mp 3045 2969 4112
intro 4113
dne 4114
mp 3162 2969 4115
intro 4116
gen 4117
mp 3048 3107 4118
intro 4119
dne 4120
intro 4121
mp 258 2969 2969
intro 4123
intro 4124
mp 542 2969 4125
intro 4126
dne 4127
mp 258 4122 4128
intro 4129
mp 267 2969 2969
intro 4131
intro 4132
mp 542 2969 4133
intro 4134
dne 4135
mp 267 4130 4136
intro 4137
mp 543 4138 2969
mp 3028 2969 4139
intro 4140
gen 4141
mp 545 2980 4142
intro 4143
dne 4144
mp 2962 2969 4145
intro 4146
mp 259 2969 2969
intro 4148
dne 4149
intro 4150
mp 2962 2969 4151
intro 4152
mp 260 4147 4153
intro 4154
dne 4155
intro 4156
intro 4157
intro 4158
intro 4159
intro 4160
gen 4161
mp 2968 2978 4162
intro 4163
spec 1271 1 2969
intro 4165
intro 4166
intro 4167
gen 4168
mp 2913 4164 4169
intro 4170
imp 2553 2903
all 4172
imp 2905 4173
all 4174
imp 1429 2896
all 4176
ind 2905
spec 2700 1 2969
imp 1386 604
all 4180
all 4181
imp 4182 4021
imp 4183 89
imp 4184 89
imp 563 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4008 1418
imp 4194 89
imp 4195 89
imp 563 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 259
spec 1431 17 2969
spec 4205 5 4206
mp 4193 4207 2969
subst 291 5 51 4208 2969
mp 2699 4179 4209
intro 4210
intro 4211
gen 4212
intro 4213
gen 4214
mp 4177 4178 4215
= 184 3118
imp 4217 89
all 4218
imp 4219 89
imp 4220 875
all 4221
all 4222
s 879
* 4224 5
s 4225
= 480 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 127
= 17 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 89
imp 4223 4240
imp 4241 89
imp 4242 89
imp 563 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
* 1 142
= 5 4252
imp 4253 89
imp 3558 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4251 4259
imp 2486 669
all 4261
all 4262
imp 4263 2542
imp 4264 89
imp 4265 89
imp 563 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 859 734
all 4275
all 4276
imp 4277 977
imp 4278 89
imp 4279 89
imp 563 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
* 1 635
= 5 4289
imp 4290 89
imp 4288 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4274 4296
all 4297
spec 2564 17 2969
spec 4298 5 4299
spec 4260 1 4300
mp 2553 4301 2969
imp 1016 2686
all 4303
= 59 584
imp 4305 89
all 4306
imp 4307 89
imp 4308 2686
spec 4309 1 2969
mp 1016 4310 2969
imp 2844 258
imp 258 2844
imp 4313 89
imp 4312 4314
imp 4308 259
imp 258 4316
all 4317
* 127 564
= 59 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 510
imp 510 4323
imp 4325 89
imp 4324 4326
imp 4327 89
imp 4318 4328
= 59 161
imp 4330 89
all 4331
imp 4332 89
imp 4333 2327
imp 2327 4333
imp 4335 89
imp 4334 4336
imp 4337 89
imp 2688 4338
all 4339
spec 2893 5 2969
spec 4340 142 4341
spec 4329 1 4342
imp 4308 3827
all 4344
= 70 584
imp 4346 89
all 4347
imp 4348 89
= 59 749
imp 4350 89
all 4351
imp 4352 89
imp 4353 790
all 4354
imp 4355 792
imp 4349 4356
spec 2900 1 2969
spec 2899 635 4358
spec 4357 142 4359
mp 1016 4360 2969
mp 4345 4361 2969
mp 3829 4343 4362
mp 4312 2969 2969
intro 4364
intro 4365
mp 4315 4363 4366
intro 4367
dne 4368
* 5 142
subst 291 17 4370 2969 2969
mp 2844 4369 4371
mp 258 4311 4372
intro 4373
intro 4374
gen 4375
intro 4376
imp 4308 790
all 4378
imp 3558 4379
spec 4380 1 2969
mp 988 4381 2969
mp 3826 4377 4382
intro 4383
mp 2555 2969 2969
intro 4385
intro 4386
mp 2557 2969 4387
intro 4388
dne 4389
mp 2555 4384 4390
intro 4391
mp 988 2969 2969
intro 4393
intro 4394
mp 2557 2969 4395
intro 4396
dne 4397
mp 988 4392 4398
intro 4399
mp 2558 4400 2969
mp 4304 2969 4401
intro 4402
gen 4403
mp 2560 4302 4404
intro 4405
dne 4406
intro 4407
gen 4408
intro 4409
gen 4410
mp 4175 4216 4411
intro 4412
gen 4413
gen 4414
mp 2909 4171 4415
intro 4416
imp 2327 2686
spec 4418 1 2969
= 70 635
imp 4420 89
all 4421
imp 4422 89
imp 1125 291
imp 4423 4424
spec 342 1 2969
spec 341 127 4426
spec 4425 17 4427
mp 2327 4428 2969
mp 2737 4429 2969
mp 510 4419 4430
mp 258 4431 2969
intro 4432
intro 4433
gen 4434
intro 4435
intro 4436
gen 4437
gen 4438
gen 4439
mp 2901 4417 4440
intro 4441
* 17 51
spec 53 17 2969
= 59 163
imp 4445 89
all 4446
imp 4447 89
imp 510 2699
imp 258 4449
all 4450
imp 4451 89
imp 2869 4452
imp 4453 89
imp 4454 89
imp 97 4455
imp 4456 89
= 55 127
imp 4458 89
all 4459
imp 4460 89
imp 2327 2699
imp 510 4462
all 4463
imp 4464 89
imp 4461 4465
imp 4466 89
imp 4467 89
imp 2869 4468
imp 4469 89
= 59 1171
imp 4471 89
all 4472
imp 4473 89
* 142 51
= 59 4475
imp 4476 89
all 4477
imp 4478 89
imp 4474 4479
imp 4333 4480
imp 4470 4481
= 55 142
imp 4483 89
all 4484
imp 4485 89
imp 2229 2699
imp 2327 4487
all 4488
imp 4489 89
imp 4486 4490
imp 4491 89
imp 4492 89
imp 4461 4493
imp 4494 89
= 59 4443
imp 4496 89
all 4497
imp 4498 89
imp 2849 4499
imp 2854 4500
imp 4495 4501
all 4502
imp 1016 2327
imp 2229 4504
all 4505
imp 4506 89
imp 2826 4507
imp 4508 89
imp 4509 89
imp 2830 4510
imp 4511 89
imp 2844 2854
imp 2849 4513
imp 4512 4514
all 4515
all 4516
spec 2861 1 2969
spec 2860 5 4518
spec 4517 51 4519
spec 4503 17 4520
spec 4482 1 4521
spec 2880 1 2969
spec 2879 5 4523
mp 2688 4524 2969
mp 4457 4522 4525
= 3801 70
spec 4446 17 2969
= 1 163
= 330 2554
spec 66 17 2969
spec 4530 1 4531
refl 70
law 4533
subst 4529 70 3801 4532 4534
mp 4527 4528 4535
intro 4536
mp 4448 4526 4537
mp 2885 4538 2969
subst 291 4443 17 4444 4539
intro 4540
mp 2886 2969 4541
= 70 142
imp 4543 89
all 4544
imp 4545 89
= 70 1616
imp 4547 89
all 4548
imp 4549 89
imp 4546 4550
spec 2176 1 2969
spec 2175 17 4552
spec 4551 5 4553
mp 510 4554 2969
intro 4555
mp 2887 4542 4556
intro 4557
intro 4558
gen 4559
gen 4560
gen 4561
mp 2894 4442 4562
intro 4563
spec 97 5 2969
mp 2869 2969 4565
spec 97 1 2969
mp 97 2969 4567
spec 2864 1 2969
spec 2863 51 4569
mp 510 4419 2969
mp 258 4571 2969
mp 259 4570 4572
intro 4573
intro 4574
gen 4575
mp 2872 4568 4576
intro 4577
mp 2875 4566 4578
intro 4579
intro 4580
gen 4581
gen 4582
mp 2881 4564 4583
intro 4584
spec 92 5 2969
subst 338 5 1 2969 4586
intro 4587
gen 4588
gen 4589
mp 2865 4585 4590
intro 4591
= 59 2490
imp 4593 89
all 4594
imp 4595 89
* 142 584
= 59 4597
imp 4598 89
all 4599
imp 4600 89
* 142 564
= 59 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 258
imp 4601 4607
all 4608
imp 4609 89
imp 4596 4610
imp 4611 89
imp 4612 89
imp 4323 4613
imp 4614 89
imp 4615 89
all 4616
* 635 749
= 59 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 2712
all 4623
imp 4624 89
imp 258 4625
imp 4626 89
imp 4627 89
imp 4601 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
* 5 127
spec 2807 4370 2969
spec 4633 4634 4635
* 127 142
= 70 4637
imp 4638 89
all 4639
imp 4640 89
= 330 2490
imp 4642 89
all 4643
imp 4644 89
= 330 4319
imp 4646 89
all 4647
imp 4648 89
mp 4612 2969 2969
intro 4650
intro 4651
mp 4614 2969 4652
intro 4653
dne 4654
mp 4609 2969 2969
intro 4656
intro 4657
mp 4611 4655 4658
intro 4659
dne 4660
spec 4608 17 4661
= 2840 2840
spec 4647 635 2969
refl 2840
law 4665
mp 4663 4664 4666
intro 4667
mp 4649 4662 4668
= 2845 2845
spec 4643 142 2969
refl 2845
law 4672
mp 4670 4671 4673
intro 4674
mp 4645 4669 4675
* 142 635
= 330 4677
imp 4678 89
all 4679
imp 4680 89
= 70 4677
imp 4682 89
all 4683
imp 4684 89
imp 338 3033
imp 2737 4686
imp 291 1125
imp 3836 4688
all 4689
spec 342 17 2969
spec 4690 5 4691
spec 4687 4637 4692
= 330 4602
imp 4694 89
all 4695
imp 4696 89
= 330 4597
imp 4698 89
all 4699
imp 4700 89
* 635 584
= 59 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 510
imp 4622 4707
= 70 4602
imp 4709 89
all 4710
imp 4711 89
all 4708
imp 4713 89
imp 4712 4714
= 70 4597
imp 4716 89
all 4717
imp 4718 89
imp 4715 89
imp 4720 89
imp 4719 4721
mp 4720 2969 2969
intro 4723
intro 4724
mp 4722 2969 4725
intro 4726
dne 4727
mp 4713 2969 2969
intro 4729
intro 4730
mp 4715 4728 4731
intro 4732
dne 4733
spec 4708 17 4734
mp 4701 4735 2969
mp 4697 4736 2969
mp 334 4693 4737
* 635 564
= 59 4739
imp 4740 89
all 4741
imp 4742 89
* 635 17
* 4744 1
= 4745 636
imp 4746 89
all 4747
imp 4748 89
imp 291 4749
* 564 17
* 4751 1
= 4752 1861
imp 4753 89
all 4754
imp 4755 89
imp 291 4756
all 4757
spec 2815 127 2969
spec 4758 1 4759
spec 4750 142 4760
imp 4308 1016
imp 4353 4762
= 638 564
imp 4764 89
all 4765
imp 4766 89
all 4763
imp 4768 89
imp 4767 4769
= 638 584
imp 4771 89
all 4772
imp 4773 89
imp 4770 89
imp 4775 89
imp 4774 4776
mp 4775 2969 2969
intro 4778
intro 4779
mp 4777 2969 4780
intro 4781
dne 4782
mp 4768 2969 2969
intro 4784
intro 4785
mp 4770 4783 4786
intro 4787
dne 4788
spec 4763 1 4789
* 1616 1
= 4791 4597
imp 4792 89
all 4793
imp 4794 89
imp 2767 89
imp 1825 89
imp 4749 291
imp 4797 4798
= 635 0
imp 4800 89
imp 4756 291
imp 4801 4802
all 4803
spec 2821 127 2969
spec 4804 1 4805
spec 4799 564 4806
mp 4796 4807 2969
= 1 1616
refl 330
law 4810
subst 4809 330 5 2969 4811
mp 4719 2969 2969
intro 4813
intro 4814
mp 4722 2969 4815
intro 4816
dne 4817
subst 4622 5 330 4812 4818
mp 4795 4808 4819
mp 4308 4790 4820
= 4791 4602
imp 4822 89
all 4823
imp 4824 89
spec 4799 635 4806
mp 4796 4826 2969
mp 4712 2969 2969
intro 4828
intro 4829
mp 4715 4728 4830
intro 4831
dne 4832
subst 4706 5 330 4812 4833
mp 4825 4827 4834
mp 1016 4821 4835
mp 2229 4761 4836
subst 4743 330 5 2969 4837
mp 4685 4738 4838
mp 4681 2969 4839
intro 4840
gen 4841
mp 337 4676 4842
intro 4843
dne 4844
mp 4641 2969 4845
intro 4846
gen 4847
mp 4617 4636 4848
intro 4849
dne 4850
mp 2854 2969 4851
intro 4852
= 1 2850
= 2554 0
refl 5
law 4856
subst 515 5 0 2969 4857
spec 49 17 2969
subst 4855 0 5 4858 4859
refl 3795
law 4861
subst 4854 3795 0 4860 4862
spec 102 1 2969
subst 291 0 3795 4863 4864
mp 2854 2969 4865
intro 4866
mp 293 4853 4867
intro 4868
dne 4869
intro 4870
intro 4871
intro 4872
gen 4873
gen 4874
gen 4875
gen 4876
gen 4877
mp 2862 4592 4878
intro 4879
spec 332 1 2969
= 142 208
imp 4882 89
all 4883
spec 213 127 2969
mp 4796 4885 2969
= 163 17
* 163 208
= 4888 235
* 161 208
* 127 208
= 4890 4891
= 161 127
imp 4892 4893
* 2580 208
= 4895 236
= 2580 5
imp 4896 4897
all 4898
spec 244 163 2969
spec 4899 17 4900
spec 4894 1 4901
* 161 1
= 4903 330
* 161 635
= 4905 1
* 1171 5
* 1180 17
= 4908 1
= 638 4289
spec 66 142 2969
spec 4910 17 4911
subst 4909 161 2845 4912 2969
* 5 4637
= 1 4908
* 4637 5
* 4677 17
= 4917 1
* 127 4370
* 142 2840
= 4920 1
* 4634 142
* 2845 1
* 17 1618
= 4923 4924
* 163 1
* 127 59
= 4926 4927
all 4928
spec 86 5 2969
spec 4929 127 4930
spec 4925 142 4931
* 163 142
= 4905 4289
= 1618 4252
spec 66 127 2969
spec 4935 5 4936
refl 4933
law 4938
subst 4934 163 4634 4937 4939
= 1 4905
* 142 70
= 4903 4942
* 636 1
* 635 59
= 4944 4945
all 4946
spec 86 127 2969
spec 4947 5 4948
spec 4943 142 4949
subst 4941 4933 4919 4950 4939
subst 4921 4933 4922 4940 4951
subst 4921 4922 4914 4932 4952
* 127 1616
* 142 4744
= 4955 1618
spec 4910 5 4911
refl 4954
law 4958
subst 4956 1616 4370 4957 4959
* 4677 1
* 142 638
= 4961 4962
spec 4947 142 4948
spec 4963 5 4964
subst 4918 4954 4919 4960 4965
subst 4918 4919 4914 4953 4966
= 4908 3801
spec 4910 127 4911
refl 4907
law 4970
subst 4968 1171 4637 4969 4971
subst 4909 4916 4914 4967 4972
subst 4915 4907 4914 4973 4971
subst 4906 4922 4914 4932 4940
subst 4906 4914 4907 4974 4975
subst 4906 4907 2845 4913 4976
subst 4904 142 208 2969 4977
mp 4889 4902 4978
mp 4887 2969 4979
intro 4980
gen 4981
mp 4884 4886 4982
intro 4983
dne 4984
mp 288 4881 4985
intro 4986
mp 334 2969 4987
intro 4988
gen 4989
mp 2811 2969 4990
intro 4991
dne 4992
intro 4993
intro 4994
gen 4995
gen 4996
gen 4997
mp 2822 4880 4998
intro 4999
* 1171 1
= 5001 161
imp 5002 89
all 5003
imp 5004 89
spec 5003 1 2969
= 4907 1
* 127 70
* 142 163
= 5009 1618
refl 5008
law 5011
subst 5010 70 5 2969 5012
* 1 2850
= 1 5009
= 5009 1
* 127 3801
* 142 4634
= 5018 1
* 1 833
* 5 1171
= 5021 59
spec 4935 17 4936
refl 5020
law 5024
subst 5022 833 2850 5023 5025
* 2554 17
* 4370 1
* 5 1618
= 5028 5029
spec 86 1 2969
spec 85 127 5031
spec 5030 17 5032
* 330 17
* 1616 127
= 5035 2554
spec 4935 1 4936
refl 5034
law 5038
subst 5036 330 2554 5037 5039
= 1 5035
* 142 59
= 4791 5042
spec 4947 1 4948
spec 5043 17 5044
subst 5041 5034 5017 5045 5039
subst 5019 5034 5027 5040 5046
subst 5019 5027 5020 5033 5047
subst 5019 5020 5014 5026 5048
subst 5010 70 3801 4532 5012
subst 5016 5017 5014 5049 5050
subst 5015 5008 5014 5051 5012
* 2850 1
= 4916 1
* 17 2554
= 4919 1
* 3801 127
* 4634 1
* 5 330
= 5058 5059
spec 85 17 5031
spec 5060 127 5061
* 70 127
= 4933 4252
refl 5063
law 5065
subst 5064 70 3801 4532 5066
= 1 4933
all 5043
spec 86 17 2969
spec 5069 1 5070
spec 4928 127 5071
subst 5068 5063 5055 5072 5066
subst 5056 5063 5057 5067 5073
subst 5056 5057 5014 5062 5074
* 17 330
= 4954 330
refl 5076
law 5078
subst 5077 330 2554 5037 5079
* 4637 1
* 127 1618
= 5081 5082
spec 5069 127 5070
spec 5083 1 5084
subst 5054 5076 5055 5080 5085
subst 5054 5055 5014 5075 5086
= 4907 64
refl 834
law 5089
subst 5088 833 2850 5023 5090
subst 5007 5053 5014 5087 5091
subst 5007 5014 5008 5052 5092
subst 5007 5008 163 5013 5093
mp 2809 5006 5094
intro 5095
mp 5005 2969 5096
intro 5097
gen 5098
mp 290 2969 5099
intro 5100
dne 5101
intro 5102
gen 5103
gen 5104
gen 5105
mp 2816 5000 5106
intro 5107
= 25 17
imp 5109 89
all 5110
imp 5111 89
= 128 127
imp 5113 89
all 5114
imp 5115 89
imp 2229 2712
all 5117
imp 5118 89
imp 258 5119
imp 5120 89
imp 5121 89
imp 2327 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5116 5127
imp 2984 2802
all 5129
spec 2805 5 2969
spec 5130 5 5131
spec 5128 1 5132
spec 107 5 2969
mp 5112 5133 5134
gen 5135
gen 5136
mp 2808 5108 5137
intro 5138
= 25 394
imp 5140 89
all 5141
imp 5142 89
imp 5143 2802
all 5144
all 5145
imp 2805 5146
all 5147
= 25 0
imp 5149 89
all 5150
imp 5151 89
imp 5152 2802
all 5153
all 5154
ind 2805
imp 510 2702
all 5157
imp 5158 89
imp 92 5159
imp 5160 89
imp 5161 89
imp 258 5162
imp 5163 89
spec 2800 1 2969
= 70 17
imp 5166 89
all 5167
imp 5168 89
imp 510 510
imp 258 5170
all 5171
imp 5172 89
imp 5169 5173
imp 5174 89
imp 5175 89
imp 291 5176
imp 5177 89
spec 1588 5 2969
mp 5152 5179 2969
subst 515 5 0 5180 4857
spec 2710 1 2969
subst 5178 0 5 5181 5182
mp 5164 5165 5183
intro 5184
intro 5185
gen 5186
gen 5187
mp 5155 5156 5188
imp 1470 261
= 1509 17
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 1455 5195
imp 5196 89
imp 1475 5197
imp 5198 89
imp 5190 5199
imp 5200 89
imp 5201 89
all 5202
spec 1542 1 2969
spec 1541 5 5204
imp 2793 89
all 5206
imp 5207 89
imp 2760 89
all 5209
imp 3113 2802
imp 3168 2802
all 5212
spec 5213 1 2969
spec 5211 17 5214
= 7 434
imp 5216 89
all 5217
imp 5218 89
spec 247 1 2969
spec 246 127 5220
= 128 434
imp 5222 89
all 5223
imp 5224 89
imp 2385 201
imp 2773 5226
= 480 17
imp 5228 89
all 5229
imp 5230 89
= 480 5
imp 5232 89
all 5233
imp 5234 89
imp 123 5235
imp 5231 5236
all 5237
spec 140 208 2969
spec 5238 17 5239
spec 5227 394 5240
mp 5198 2969 2969
intro 5242
intro 5243
mp 5200 2969 5244
intro 5245
dne 5246
mp 1475 5247 3778
mp 1455 2969 2969
intro 5249
intro 5250
mp 5196 5248 5251
intro 5252
dne 5253
mp 1455 5241 5254
mp 5225 5255 2969
mp 5219 5221 5256
mp 992 5215 5257
imp 1016 2744
all 5259
imp 5260 89
imp 2327 5261
imp 5262 89
imp 5263 89
imp 2229 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
spec 5267 1 2969
= 17 127
imp 1825 5271
+ 638 127
= 5273 142
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 1643 5278
imp 5279 89
imp 1831 5280
imp 5281 89
imp 5272 5282
imp 5283 89
imp 1016 258
imp 2327 5285
all 5286
imp 5287 89
imp 2229 5288
imp 5289 89
imp 5290 89
imp 510 5291
imp 5292 89
imp 5293 5266
imp 5284 5294
= 5 142
imp 4800 5296
+ 1863 17
= 5298 635
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 568 5303
imp 5304 89
imp 3566 5305
imp 5306 89
imp 5297 5307
imp 5308 89
imp 4308 258
imp 510 5310
all 5311
imp 5312 89
imp 1016 5313
imp 5314 89
imp 5315 89
imp 258 5316
imp 5317 89
imp 4308 5285
all 5319
imp 5320 89
imp 2229 5321
imp 5322 89
imp 5323 89
imp 1016 5324
imp 5325 89
imp 5318 5326
imp 5309 5327
all 5328
= 564 0
imp 5330 2768
+ 686 17
= 5332 127
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 859 5337
imp 5338 89
imp 3636 5339
imp 5340 89
imp 5331 5341
imp 5342 89
imp 4353 258
imp 510 5344
all 5345
imp 5346 89
imp 4308 5347
imp 5348 89
imp 5349 89
imp 258 5350
imp 5351 89
imp 4353 2721
all 5353
imp 5354 89
imp 510 5355
imp 5356 89
imp 5357 89
imp 4308 5358
imp 5359 89
imp 5352 5360
imp 5343 5361
all 5362
all 5363
spec 2798 127 2969
spec 5364 17 5365
spec 5329 5 5366
spec 5295 1 5367
mp 2785 5368 2969
mp 2760 5369 2969
mp 2793 5270 5370
intro 5371
mp 5269 2969 5372
intro 5373
gen 5374
mp 5210 5258 5375
intro 5376
dne 5377
mp 5208 2969 5378
intro 5379
gen 5380
mp 5203 5205 5381
intro 5382
dne 5383
mp 2802 2969 5384
intro 5385
subst 5178 0 5 4858 5182
mp 5164 5165 5387
intro 5388
mp 2802 2969 5389
intro 5390
mp 293 5386 5391
intro 5392
dne 5393
intro 5394
gen 5395
gen 5396
intro 5397
gen 5398
mp 5148 5189 5399
mp 2806 5139 5400
intro 5401
imp 2229 5285
all 5403
imp 5404 89
imp 2229 5405
imp 5406 89
imp 5407 89
imp 2327 5408
imp 5409 89
imp 5410 5266
imp 1016 2712
all 5412
imp 5413 89
imp 258 5414
imp 5415 89
imp 5416 89
imp 2229 5417
imp 5418 89
imp 510 5285
all 5420
imp 5421 89
imp 2229 5422
imp 5423 89
imp 5424 89
imp 258 5425
imp 5426 89
imp 5419 5427
all 5428
spec 2732 17 2969
spec 5429 127 5430
spec 5411 1 5431
+ 142 638
= 1776 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
+ 142 1861
+ 635 1863
= 5441 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5293 5410
imp 5449 5450
+ 635 684
+ 127 686
= 5452 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 2229 5310
all 5461
imp 5462 89
imp 1016 5463
imp 5464 89
imp 5465 89
imp 2327 5466
imp 5467 89
imp 5468 5318
imp 5460 5469
all 5470
+ 142 750
+ 127 752
= 5472 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 2327 5344
all 5481
imp 5482 89
imp 4308 5483
imp 5484 89
imp 5485 89
imp 510 5486
imp 5487 89
imp 5488 5352
imp 5480 5489
all 5490
all 5491
spec 2765 127 2969
spec 5492 5 5493
spec 5471 17 5494
spec 5451 1 5495
imp 1825 1507
= 1849 142
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 1652 5502
imp 5503 89
imp 1831 5504
imp 5505 89
imp 5497 5506
imp 5507 89
+ 17 1861
= 5509 5442
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5508 5516
imp 292 3464
= 1527 635
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 317 5523
imp 5524 89
imp 443 5525
imp 5526 89
imp 5518 5527
imp 5528 89
+ 564 330
= 1604 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5529 5537
all 5538
spec 1694 17 2969
spec 5539 127 5540
spec 5517 5 5541
mp 2785 5542 2969
mp 5440 5496 5543
mp 2760 5544 2969
mp 2752 5432 5545
intro 5546
intro 5547
gen 5548
gen 5549
gen 5550
gen 5551
mp 2799 5402 5552
intro 5553
+ 127 69
+ 0 70
= 5555 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
spec 1614 1 2969
spec 1613 5 5564
= 1930 5556
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
+ 142 70
= 5555 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
+ 142 163
+ 635 330
= 5581 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
+ 635 163
= 5590 1798
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
= 5581 1798
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5597 5604
imp 5589 5605
+ 635 1616
= 5607 1628
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
= 5607 1619
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 1626 5621
imp 5614 5622
all 5623
spec 1796 1 2969
spec 1795 5 5625
spec 5624 17 5626
spec 5606 0 5627
= 1604 5582
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5597 5635
spec 1638 1 2969
spec 1637 17 5637
spec 5636 5 5638
+ 17 1863
= 1862 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 5597
imp 4423 5648
= 330 564
imp 5650 89
all 5651
imp 5652 89
+ 127 684
+ 17 686
= 5654 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 1626
imp 5653 5663
all 5664
spec 2742 1 2969
spec 2741 127 5666
spec 5665 17 5667
spec 5649 5 5668
mp 2749 2969 2969
intro 5670
intro 5671
mp 2751 2969 5672
intro 5673
dne 5674
mp 2327 2969 2969
intro 5676
intro 5677
mp 2748 5675 5678
intro 5679
dne 5680
mp 2327 5669 5681
mp 1715 5682 2969
mp 1938 5639 5683
mp 5580 5628 5684
spec 1727 1 2969
spec 1726 17 5686
mp 510 2969 2969
intro 5688
intro 5689
mp 2751 2969 5690
intro 5691
dne 5692
mp 510 5687 5693
mp 5572 5685 5694
mp 5563 5565 5695
mp 258 2969 5696
mp 2327 2969 5681
imp 1016 510
imp 2229 5699
all 5700
imp 5701 89
imp 4423 5702
imp 5703 89
imp 5704 89
imp 4546 5705
mp 5704 2969 2969
intro 5707
intro 5708
mp 5706 2969 5709
intro 5710
dne 5711
mp 5701 2969 2969
intro 5713
intro 5714
mp 5703 5712 5715
intro 5716
dne 5717
spec 5700 1 5718
+ 635 69
= 5720 5556
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
spec 1613 127 5564
= 5720 5573
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
+ 564 163
= 5736 5582
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
= 5736 1798
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5597 5750
imp 5743 5751
+ 584 1616
= 5753 1628
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
= 5753 1619
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 1626 5767
imp 5760 5768
all 5769
spec 1795 127 5625
spec 5770 17 5771
spec 5752 0 5772
+ 635 70
= 1930 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
spec 5636 127 5638
= 70 564
imp 5783 89
all 5784
imp 5785 89
= 5452 5655
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 5597
imp 5786 5794
= 330 584
imp 5796 89
all 5797
imp 5798 89
+ 127 750
+ 17 752
= 5800 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 1626
imp 5799 5809
all 5810
spec 2741 142 5666
spec 5811 17 5812
spec 5795 127 5813
mp 2229 5814 2969
+ 564 684
= 5816 5655
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
+ 564 686
= 685 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5823 5831
= 751 5473
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5808 5839
all 5840
spec 1638 142 2969
spec 5841 127 5842
spec 5832 17 5843
mp 1871 5844 2969
mp 5449 5815 5845
mp 5781 5782 5846
mp 5735 5773 5847
mp 510 5687 2969
mp 5572 5848 5849
mp 5727 5728 5850
mp 2327 5719 5851
mp 2229 5852 2969
intro 5853
intro 5854
gen 5855
mp 2754 5698 5856
intro 5857
mp 2757 5697 5858
intro 5859
intro 5860
intro 5861
gen 5862
gen 5863
gen 5864
gen 5865
mp 2766 5554 5866
intro 5867
+ 127 1863
= 5441 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
= 5452 2036
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
+ 564 750
= 5884 2076
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
* 584 833
+ 635 5892
= 5893 2036
imp 5894 89
all 5895
imp 5896 89
spec 5889 69 2969
* 564 69
+ 142 5899
* 564 70
+ 127 5901
= 5900 5902
spec 5895 70 2969
= 5893 1
* 4751 5
+ 142 5906
* 584 127
* 5908 17
+ 635 5909
= 5910 1
+ 635 4751
= 5912 1
= 5441 1
+ 127 4752
* 5908 5
+ 142 5916
= 5917 1
* 17 564
* 1 5919
+ 5920 127
* 584 163
+ 142 5922
= 1 5923
= 5923 1
+ 127 5920
+ 1 142
= 143 5927
spec 15 127 2969
spec 5928 5920 5929
= 5923 143
= 5922 1
* 564 3801
* 584 4634
= 5934 1
* 1 4751
* 5 5908
= 5937 59
* 1 584
= 686 5939
spec 66 564 2969
spec 5940 17 5941
refl 5936
law 5943
subst 5938 4751 5919 5942 5944
* 1 564
* 5946 17
* 585 1
* 5 686
= 5948 5949
spec 85 564 5031
spec 5950 17 5951
* 1863 17
* 684 127
= 5954 2554
spec 5940 1 5941
refl 5953
law 5957
subst 5955 1863 5946 5956 5958
= 1 5954
* 684 1
* 584 59
= 5961 5962
* 750 1
* 749 59
= 5964 5965
all 5966
spec 86 564 2969
spec 5967 1 5968
spec 5963 17 5969
subst 5960 5953 5933 5970 5958
subst 5935 5953 5947 5959 5971
subst 5935 5947 5936 5952 5972
subst 5935 5936 5920 5945 5973
= 5922 686
refl 5901
law 5976
subst 5975 70 3801 4532 5977
subst 5932 5933 5920 5974 5978
refl 5902
law 5980
subst 5931 5901 5920 5979 5981
subst 5925 5926 5921 5930 5982
subst 5924 5902 5921 5983 5981
= 5917 143
= 5916 1
* 5919 1
* 127 584
* 5988 5
= 5989 1
* 17 5946
* 127 585
= 5992 1
* 3801 564
spec 5060 564 5061
* 70 564
* 163 584
= 5997 5939
refl 5996
law 5999
subst 5998 70 3801 4532 6000
= 1 5997
spec 4928 564 5071
subst 6002 5996 5991 6003 6000
subst 5993 5996 5994 6001 6004
subst 5993 5994 5920 5995 6005
* 17 1863
* 127 684
= 6008 330
refl 6007
law 6010
subst 6009 1863 5946 5956 6011
* 5988 1
* 127 686
= 6013 6014
spec 5069 564 5070
spec 6015 1 6016
subst 5990 6007 5991 6012 6017
subst 5990 5991 5920 6006 6018
= 5916 64
refl 4752
law 6021
subst 6020 4751 5919 5942 6022
subst 5986 5987 5920 6019 6023
refl 5915
law 6025
subst 5985 4752 5920 6024 6026
subst 5918 5926 5921 5930 6027
subst 5918 5921 5902 5984 6028
+ 142 64
= 5441 6030
= 1 5908
refl 4751
law 6033
subst 6032 4751 635 2969 6034
refl 1708
law 6036
subst 6031 635 4751 6035 6037
subst 5914 5915 5902 6029 6038
subst 5913 1708 5902 6039 2969
+ 635 3801
= 5910 6041
refl 5907
law 6043
subst 6042 4751 635 2969 6044
subst 5911 1707 5902 6040 6045
* 5 5919
+ 6047 142
= 1 5910
+ 142 6047
+ 1 635
= 3443 6051
spec 15 142 2969
spec 6052 6047 6053
= 5910 3443
= 5909 1
* 5919 5
* 5988 17
= 6058 1
* 17 1387
* 17 584
* 127 6061
= 6062 1
* 3795 564
= 5053 5076
spec 4929 17 4930
spec 6065 564 6066
* 69 564
* 833 584
= 6069 5939
spec 4530 5 4531
refl 6068
law 6072
subst 6070 69 3795 6071 6073
= 1 6069
= 834 5008
spec 5069 5 5070
spec 6076 564 6077
subst 6075 6068 6060 6078 6073
subst 6063 6068 6064 6074 6079
subst 6063 6064 6047 6067 6080
* 17 1861
* 584 17
* 127 6083
= 6084 330
spec 5940 5 5941
refl 6082
law 6087
subst 6085 1861 1387 6086 6088
spec 6015 5 6016
subst 6059 6082 6060 6089 6090
subst 6059 6060 6047 6081 6091
= 5909 3801
refl 5906
law 6094
subst 6093 4751 5919 5942 6095
subst 6056 6057 6047 6092 6096
subst 6055 5906 6047 6097 6044
subst 5911 6050 6048 6054 6098
subst 6049 5907 6048 6099 6044
= 5893 3443
= 5892 1
* 564 3795
* 584 2850
= 6104 1
* 5 4751
* 17 5908
= 6107 70
refl 6106
law 6109
subst 6108 4751 5919 5942 6110
* 1387 17
* 6061 1
* 17 686
= 6113 6114
spec 4929 564 4930
spec 6115 17 6116
* 1861 17
* 6083 127
= 6119 2554
refl 6118
law 6121
subst 6120 1861 1387 6086 6122
= 1 6119
* 6083 1
* 584 70
= 6125 6126
spec 5967 5 5968
spec 6127 17 6128
subst 6124 6118 6103 6129 6122
subst 6105 6118 6112 6123 6130
subst 6105 6112 6106 6117 6131
subst 6105 6106 6047 6111 6132
= 5892 686
refl 5899
law 6135
subst 6134 69 3795 6071 6136
subst 6102 6103 6047 6133 6137
refl 5900
law 6139
subst 6101 5899 6047 6138 6140
subst 5905 6050 6048 6054 6141
subst 5905 6048 5907 6100 6142
subst 5905 5907 5902 6046 6143
mp 5903 5904 6144
intro 6145
mp 5897 5898 6146
intro 6147
mp 5891 2969 6148
intro 6149
gen 6150
mp 1711 2969 6151
intro 6152
dne 6153
mp 5883 2969 6154
intro 6155
gen 6156
mp 1714 2969 6157
intro 6158
dne 6159
mp 5876 2969 6160
intro 6161
gen 6162
mp 2736 2969 6163
intro 6164
dne 6165
intro 6166
intro 6167
gen 6168
gen 6169
gen 6170
gen 6171
mp 2743 5868 6172
intro 6173
mp 2717 2969 2969
intro 6175
intro 6176
mp 2719 2969 6177
intro 6178
dne 6179
mp 2716 6180 4125
intro 6181
dne 6182
mp 258 2969 6183
mp 2719 2969 5690
intro 6185
dne 6186
mp 510 2969 6187
imp 2327 510
imp 2229 6189
all 6190
imp 6191 89
imp 1920 6192
imp 6193 89
imp 6194 89
imp 4546 6195
mp 6194 2969 2969
intro 6197
intro 6198
mp 6196 2969 6199
intro 6200
dne 6201
mp 6191 2969 2969
intro 6203
intro 6204
mp 6193 6202 6205
intro 6206
dne 6207
spec 6190 1 6208
mp 2327 6209 2969
mp 510 6210 2969
intro 6211
intro 6212
gen 6213
mp 2723 6188 6214
intro 6215
mp 2726 6184 6216
intro 6217
intro 6218
gen 6219
gen 6220
gen 6221
mp 2733 6174 6222
intro 6223
mp 102 2969 4864
spec 92 1 2969
mp 92 2969 6226
intro 2969
intro 6228
gen 6229
mp 2704 6227 6230
intro 6231
mp 2707 6225 6232
intro 6233
gen 6234
mp 2711 6224 6235
intro 6236
spec 2694 1 2969
spec 2693 51 6238
mp 2699 6239 2969
mp 97 6240 4567
intro 6241
gen 6242
mp 2701 6237 6243
intro 6244
imp 2181 1659
imp 136 6246
spec 229 5 2969
spec 6247 1 6248
imp 207 136
imp 338 6250
spec 312 5 2969
spec 6251 1 6252
mp 291 6253 2969
mp 207 6254 2969
mp 123 6249 6255
spec 312 1 2969
spec 311 5 6257
mp 258 6258 2969
mp 293 6259 2969
mp 219 6256 6260
mp 119 2969 6261
intro 6262
subst 119 0 5 4858 2969
intro 6264
= 48 17
imp 6266 89
all 6267
imp 6268 89
spec 286 5 2969
subst 510 1 0 2969 2969
mp 6269 6270 6271
mp 292 6265 6272
refl 1
law 6274
subst 261 1 5 6273 6275
mp 119 2969 6276
intro 6277
mp 207 6263 6278
intro 6279
dne 6280
mp 119 2969 6281
intro 6282
subst 261 1 0 2969 6275
subst 1659 0 1 6284 2969
intro 6285
spec 286 1 2969
subst 258 5 0 2969 2969
mp 285 6287 6288
mp 206 6286 6289
mp 119 2969 6290
intro 6291
mp 293 6283 6292
intro 6293
dne 6294
intro 6295
intro 6296
gen 6297
gen 6298
mp 2695 6245 6299
intro 6300
intro 4572
intro 6302
gen 6303
intro 6304
gen 6305
gen 6306
mp 2691 6301 6307
intro 6308
imp 2655 1402
all 6310
all 6311
imp 6312 2673
imp 6313 89
imp 6314 89
imp 563 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
s 4637
+ 6324 1
= 6325 2659
imp 6326 89
all 6327
imp 6328 89
+ 2664 4637
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 89
imp 6312 6338
imp 6339 89
imp 6340 89
imp 563 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 1429 6349
spec 2523 1 2969
spec 2522 0 6351
spec 6350 51 6352
spec 2164 1 2969
mp 2164 6353 6354
subst 6323 55 1 4004 6355
gen 6356
mp 2685 6309 6357
intro 6358
= 3443 142
imp 6360 89
all 6361
imp 6362 89
= 1032 3602
imp 6364 89
all 6365
imp 6366 89
+ 3607 635
= 17 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6367 6373
imp 6374 89
imp 6375 89
imp 3600 6376
imp 6377 89
imp 6378 89
imp 563 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 1065 734
all 6388
all 6389
imp 6390 3547
imp 6391 89
imp 6392 89
imp 563 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 338
imp 6387 6402
imp 6363 6403
+ 564 1
= 6405 635
imp 6406 89
all 6407
imp 6408 89
= 184 718
imp 6410 89
all 6411
imp 6412 89
imp 6413 3653
all 6414
all 6415
* 1024 5
s 6417
= 435 6418
imp 6419 89
all 6420
imp 6421 89
* 1 6418
+ 6423 142
= 17 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6422 6429
imp 6430 89
imp 6431 89
imp 6416 6432
imp 6433 89
imp 6434 89
imp 563 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 3597 3653
all 6444
all 6445
imp 6446 3616
imp 6447 89
imp 6448 89
imp 563 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 291
imp 6443 6458
imp 6409 6459
all 6460
+ 584 1
= 6462 127
imp 6463 89
all 6464
imp 6465 89
= 184 3637
imp 6467 89
all 6468
imp 6469 89
imp 6470 3708
all 6471
all 6472
* 3227 5
s 6474
= 435 6475
imp 6476 89
all 6477
imp 6478 89
* 1 6475
+ 6480 142
= 17 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6479 6486
imp 6487 89
imp 6488 89
imp 6473 6489
imp 6490 89
imp 6491 89
imp 563 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 3736 291
imp 6500 6501
imp 6466 6502
all 6503
all 6504
v n13
* 5 6506
s 6507
+ 6508 1
= 6509 590
imp 6510 89
all 6511
imp 6512 89
+ 595 6507
= 142 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6513 6519
imp 6520 89
imp 583 6521
imp 1065 6522
all 6523
all 6524
imp 6525 1084
imp 6526 89
imp 6527 89
imp 563 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 859 6522
all 6537
all 6538
imp 6539 977
imp 6540 89
imp 6541 89
imp 563 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 291
imp 6536 6551
imp 147 6552
all 6553
all 6554
all 6555
spec 2636 142 2969
spec 6556 127 6557
spec 6505 17 6558
spec 6461 5 6559
spec 6404 1 6560
mp 147 6561 2969
mp 1095 6562 2969
mp 2629 6563 2969
mp 291 6253 6564
imp 302 3766
spec 204 0 2969
spec 6566 1 6567
imp 6401 302
imp 568 3653
all 6570
all 6571
imp 6572 623
imp 6573 89
imp 6574 89
imp 563 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 302
all 6584
spec 2641 142 2969
mp 1831 6586 2969
spec 6585 17 6587
spec 6569 1 6588
mp 2629 6589 2969
mp 302 6568 6590
mp 3765 6591 6284
intro 6592
mp 207 6565 6593
intro 6594
intro 6595
intro 6596
intro 6597
gen 6598
gen 6599
gen 6600
gen 6601
gen 6602
mp 2651 6359 6603
intro 6604
imp 2553 302
all 6606
imp 2639 6607
all 6608
imp 1429 302
all 6610
ind 2639
imp 4182 1418
imp 6613 89
imp 6614 89
imp 563 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 259
spec 1431 5 2969
spec 6624 1 6625
mp 1429 6626 2969
subst 261 1 51 6627 6275
spec 107 51 2969
subst 302 51 1 6628 6629
intro 6630
gen 6631
mp 6611 6612 6632
subst 515 5 2554 4390 4857
spec 2168 1 2969
spec 2167 127 6635
imp 3558 302
spec 6637 1 2969
mp 988 6638 4398
mp 302 6636 6639
mp 2225 6640 2969
subst 302 2554 5 6634 6641
mp 443 2969 6642
intro 6643
gen 6644
mp 2560 4302 6645
intro 6646
dne 6647
intro 6648
gen 6649
intro 6650
gen 6651
mp 6609 6633 6652
intro 6653
gen 6654
mp 2642 6605 6655
intro 6656
imp 6583 89
all 6658
imp 568 3708
all 6660
all 6661
imp 6662 623
imp 6663 89
imp 6664 89
imp 563 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
spec 2528 635 2969
spec 6676 1 6677
imp 6446 6376
imp 6679 89
imp 6680 89
imp 563 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
* 564 127
s 6690
+ 6691 1
= 6692 3602
imp 6693 89
all 6694
imp 6695 89
+ 3607 6690
= 17 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6696 6702
imp 6703 89
imp 6704 89
imp 6446 6705
imp 6706 89
imp 6707 89
imp 563 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6413 3708
all 6717
all 6718
* 584 142
s 6720
+ 6721 1
= 6722 6418
imp 6723 89
all 6724
imp 6725 89
+ 6423 6720
= 17 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6726 6732
imp 6733 89
imp 6734 89
imp 6719 6735
imp 6736 89
imp 6737 89
imp 563 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
= 480 6418
imp 6747 89
all 6748
imp 6749 89
+ 6423 127
= 17 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6750 6756
imp 6757 89
imp 6758 89
imp 6719 6759
imp 6760 89
imp 6761 89
imp 563 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
= 1616 1
imp 6770 6771
imp 6746 6772
imp 6470 6522
all 6774
all 6775
imp 6776 6489
imp 6777 89
imp 6778 89
imp 563 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
= 480 6475
imp 6788 89
all 6789
imp 6790 89
+ 6480 127
= 17 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6791 6797
imp 6798 89
imp 6799 89
imp 6776 6800
imp 6801 89
imp 6802 89
imp 563 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 119
imp 6787 6812
all 6813
v n14
* 5 6815
s 6816
+ 6817 1
= 6818 590
imp 6819 89
all 6820
imp 6821 89
+ 595 6816
= 142 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 583 6830
imp 859 6831
all 6832
all 6833
imp 6834 895
imp 6835 89
imp 6836 89
imp 563 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6834 977
imp 6846 89
imp 6847 89
imp 563 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 119
imp 6845 6857
all 6858
all 6859
spec 2570 564 2969
spec 6860 142 6861
spec 6814 330 6862
spec 6773 17 6863
imp 1835 3708
all 6865
all 6866
= 6722 2918
imp 6868 89
all 6869
imp 6870 89
+ 2923 6720
= 17 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6871 6877
imp 6878 89
imp 6879 89
imp 6867 6880
imp 6881 89
imp 6882 89
imp 563 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
+ 3637 584
= 184 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 3708
all 6897
all 6898
s 5908
+ 6900 1
+ 653 635
s 6902
* 6903 5
s 6904
= 6901 6905
imp 6906 89
all 6907
imp 6908 89
* 1 6905
+ 6910 5908
= 17 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6909 6916
imp 6917 89
imp 6918 89
imp 6899 6919
imp 6920 89
imp 6921 89
imp 563 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 3736 6930
imp 568 6522
all 6932
all 6933
imp 6934 623
imp 6935 89
imp 6936 89
imp 563 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
+ 3692 564
= 184 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 6522
all 6951
all 6952
* 749 127
s 6954
+ 6955 1
+ 718 142
s 6957
* 6958 5
s 6959
= 6956 6960
imp 6961 89
all 6962
imp 6963 89
* 1 6960
+ 6965 6954
= 17 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6964 6971
imp 6972 89
imp 6973 89
imp 6953 6974
imp 6975 89
imp 6976 89
imp 563 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6945 6985
all 6986
= 2985 6418
imp 6988 89
all 6989
imp 6990 89
+ 6423 564
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 89
imp 6416 7000
imp 7001 89
imp 7002 89
imp 563 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 6473 6800
imp 7012 89
imp 7013 89
imp 563 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 568 6831
all 7023
all 7024
imp 7025 623
imp 7026 89
imp 7027 89
imp 563 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
+ 6506 564
= 184 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 6831
all 7042
all 7043
+ 3637 142
s 7045
* 7046 5
s 7047
= 2582 7048
imp 7049 89
all 7050
imp 7051 89
* 1 7048
+ 7053 2580
= 17 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7052 7059
imp 7060 89
imp 7061 89
imp 7044 7062
imp 7063 89
imp 7064 89
imp 563 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7036 7073
all 7074
all 7075
imp 7022 7076
v n15
* 5 7078
s 7079
+ 7080 1
= 7081 590
imp 7082 89
all 7083
imp 7084 89
+ 595 7079
= 142 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7085 7091
imp 7092 89
imp 583 7093
imp 568 7094
all 7095
all 7096
imp 7097 623
imp 7098 89
imp 7099 89
imp 563 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 2576 7094
all 7109
all 7110
imp 7111 2600
imp 7112 89
imp 7113 89
imp 563 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7108 7122
all 7123
all 7124
imp 6945 7125
all 7126
spec 2617 564 2969
spec 7127 635 7128
spec 7077 127 7129
mp 7011 7130 2969
spec 6987 5 7131
spec 6931 1 7132
mp 6583 7133 2969
subst 6891 2309 142 2969 7134
mp 6716 6864 7135
mp 6689 7136 2969
= 330 330
= 1618 1616
imp 7139 89
spec 7140 1 2969
mp 7138 7141 4811
intro 7142
subst 1125 330 17 7137 7143
mp 2737 2969 7144
intro 7145
gen 7146
mp 6659 6678 7147
intro 7148
dne 7149
mp 334 2969 7150
intro 7151
gen 7152
mp 146 2969 7153
intro 7154
dne 7155
intro 7156
intro 7157
intro 7158
gen 7159
gen 7160
gen 7161
gen 7162
gen 7163
mp 2637 6657 7164
intro 7165
+ 749 1033
= 184 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 669
all 7172
all 7173
+ 564 434
s 7175
* 7176 5
s 7177
= 2582 7178
imp 7179 89
all 7180
imp 7181 89
* 1 7178
+ 7183 2580
= 17 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7182 7189
imp 7190 89
imp 7191 89
imp 7174 7192
imp 7193 89
imp 7194 89
imp 563 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 4274 7203
all 7204
imp 2613 7205
all 7206
+ 584 0
= 184 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 875
all 7213
all 7214
s 1171
+ 7216 1
+ 635 0
s 7218
* 7219 5
s 7220
= 7217 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 1171
= 17 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
imp 7234 89
imp 7215 7235
imp 7236 89
imp 7237 89
imp 563 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 4204 7246
all 7247
ind 2613
+ 749 0
= 184 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 669
all 7255
all 7256
+ 564 0
s 7258
* 7259 5
s 7260
= 480 7261
imp 7262 89
all 7263
imp 7264 89
* 1 7261
+ 7266 127
= 17 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7265 7272
imp 7273 89
imp 7274 89
imp 7257 7275
imp 7276 89
imp 7277 89
imp 563 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
spec 4047 1 4048
mp 4204 7287 2969
subst 261 1 51 7288 6275
subst 5166 51 1 7289 3949
subst 3800 59 5 7290 3806
+ 17 0
+ 127 0
= 1 7293
add0 17
law 7295
refl 7292
law 7297
subst 7294 7292 17 7296 7298
subst 4060 17 7292 7299 2969
subst 7286 5 59 7291 7300
intro 7301
gen 7302
mp 7248 7249 7303
imp 4220 734
all 7305
all 7306
imp 7307 4240
imp 7308 89
imp 7309 89
imp 563 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 1065 3653
all 7319
all 7320
imp 7321 3547
imp 7322 89
imp 7323 89
imp 563 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
= 5 5946
imp 7333 89
imp 7332 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7318 7339
imp 2486 3653
all 7341
all 7342
imp 7343 2542
imp 7344 89
imp 7345 89
imp 563 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
= 5 5939
imp 7355 89
imp 3736 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7354 7361
all 7362
spec 2564 142 2969
spec 7363 5 7364
spec 7340 1 7365
mp 4274 7366 2969
+ 653 3118
= 184 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 734
all 7373
all 7374
+ 921 1
+ 584 879
s 7377
* 7378 5
s 7379
= 7376 7380
imp 7381 89
all 7382
imp 7383 89
* 1 7380
+ 7385 920
= 17 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
imp 7393 89
imp 7375 7394
imp 7395 89
imp 7396 89
imp 563 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
+ 718 1024
= 184 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 3653
all 7411
all 7412
s 7167
* 7414 5
s 7415
= 480 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 127
= 17 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
imp 7429 89
imp 7413 7430
imp 7431 89
imp 7432 89
imp 563 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
* 330 635
* 1616 564
= 7443 1
* 127 4289
* 142 1387
= 7446 1618
subst 515 5 4289 2969 4857
refl 7445
law 7449
subst 7447 4289 5 7448 7450
* 1 2490
= 1 7446
= 7446 1
* 2554 635
spec 5030 635 5032
= 7443 5946
refl 7442
law 7458
subst 7457 330 2554 5037 7459
= 1 7443
spec 5043 635 5044
subst 7461 7442 7445 7462 7459
subst 7454 7442 7455 7460 7463
subst 7454 7455 7452 7456 7464
subst 7453 7445 7452 7465 7450
subst 7444 7455 7452 7456 7460
subst 7444 7452 7445 7466 7467
subst 7444 7445 163 7451 7468
imp 1835 3653
all 7470
all 7471
* 6720 653
s 7473
+ 7474 1
= 7475 2918
imp 7476 89
all 7477
imp 7478 89
+ 2923 7473
= 17 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7479 7485
imp 7486 89
imp 7487 89
imp 7472 7488
imp 7489 89
imp 7490 89
imp 563 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
s 148
+ 142 183
+ 635 127
s 7502
= 7503 1
+ 51 1696
+ 635 394
= 1 7506
= 7506 1
+ 51 17
+ 142 7509
+ 51 127
+ 635 7511
= 7512 1
+ 51 148
+ 51 7502
= 7515 298
spec 6052 17 6053
refl 7514
law 7518
subst 7516 148 1696 7517 7519
+ 635 298
+ 51 3443
= 7521 7522
+ 564 8
+ 5 6405
= 7524 7525
all 7526
spec 34 142 2969
spec 7527 51 7528
spec 7523 17 7529
subst 7513 7514 7505 7520 7530
= 7506 3443
= 394 1
+ 17 51
+ 1 127
= 128 7535
spec 15 17 2969
spec 7536 51 7537
+ 127 51
= 1 7539
= 7539 1
s 7292
s 7293
= 7543 208
refl 7542
law 7545
subst 7544 7292 17 7296 7546
addS 17 0
law 7548
subst 7541 7542 183 7547 7549
refl 7534
law 7551
subst 7540 7534 183 7550 7552
subst 7533 7534 7509 7538 7553
refl 7501
law 7555
subst 7532 183 7509 7554 7556
subst 7508 7510 7505 7531 7557
subst 7507 7501 7505 7558 7556
+ 1696 51
+ 127 635
+ 7561 51
= 7562 1
+ 51 142
+ 17 7564
+ 127 298
+ 51 128
= 7566 7567
+ 142 8
+ 5 143
= 7569 7570
all 7571
spec 34 17 2969
spec 7572 51 7573
spec 7568 142 7574
+ 142 51
+ 17 7576
+ 635 51
+ 127 7578
= 7579 128
spec 6052 51 6053
refl 7577
law 7582
subst 7580 7576 7564 7581 7583
+ 7561 1
+ 127 3443
= 7585 7586
+ 142 5
+ 7588 1
= 7589 7569
all 7590
spec 23 17 2969
spec 7591 142 7592
spec 7587 51 7593
subst 7563 7577 7565 7584 7594
subst 7563 7565 7505 7575 7595
s 1696
= 1 7562
+ 1696 0
s 7599
+ 7561 0
s 7601
= 7602 208
add0 1696
law 7604
refl 7600
law 7606
subst 7603 7599 1696 7605 7607
addS 1696 0
law 7609
subst 7563 7600 7597 7608 7610
refl 7560
law 7612
subst 7598 7560 7597 7611 7613
= 7503 208
refl 7500
law 7616
subst 7615 148 1696 7517 7617
subst 7504 7597 7560 7614 7618
subst 7504 7560 7505 7596 7619
subst 7504 7505 7501 7559 7620
+ 653 584
= 184 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 734
all 7627
all 7628
+ 584 635
s 7630
* 7631 5
s 7632
= 6692 7633
imp 7634 89
all 7635
imp 7636 89
* 1 7633
+ 7638 6690
= 17 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7637 7644
imp 7645 89
imp 7646 89
imp 7629 7647
imp 7648 89
imp 7649 89
imp 563 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
+ 718 749
= 184 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 3653
all 7664
all 7665
s 2572
* 7667 5
s 7668
= 480 7669
imp 7670 89
all 7671
imp 7672 89
* 1 7669
+ 7674 127
= 17 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7673 7680
imp 7681 89
imp 7682 89
imp 7666 7683
imp 7684 89
imp 7685 89
imp 563 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
s 7659
= 184 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 3653
all 7700
all 7701
* 127 653
s 7703
+ 7704 1
s 7667
* 7706 5
s 7707
= 7705 7708
imp 7709 89
all 7710
imp 7711 89
* 1 7708
+ 7713 7703
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7712 7719
imp 7720 89
imp 7721 89
imp 7702 7722
imp 7723 89
imp 7724 89
imp 563 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7694 7733
imp 2486 3708
all 7735
all 7736
* 127 718
s 7738
+ 7739 1
= 7740 2495
imp 7741 89
all 7742
imp 7743 89
+ 2500 7738
= 17 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
imp 7752 89
imp 7737 7753
imp 7754 89
imp 7755 89
imp 563 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 6673 7764
all 7765
spec 2523 635 2969
spec 7766 148 7767
spec 7734 330 7768
= 6901 7669
imp 7770 89
all 7771
imp 7772 89
+ 7674 5908
= 17 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
imp 7781 89
imp 7666 7782
imp 7783 89
imp 7784 89
imp 563 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7332 7793
spec 7794 1 2969
mp 4288 7795 2969
mp 7658 7769 7796
subst 7499 7500 7501 7621 7797
subst 7441 7442 163 7469 7798
intro 7799
mp 4290 2969 2969
intro 7801
intro 7802
mp 4292 2969 7803
intro 7804
dne 7805
mp 4290 7800 7806
intro 7807
mp 4288 2969 2969
intro 7809
intro 7810
mp 4292 2969 7811
intro 7812
dne 7813
mp 4288 7808 7814
intro 7815
mp 4293 7816 2969
mp 7405 2969 7817
intro 7818
gen 7819
mp 4295 7367 7820
intro 7821
dne 7822
intro 7823
gen 7824
intro 7825
gen 7826
mp 7207 7304 7827
intro 7828
gen 7829
gen 7830
gen 7831
mp 2618 7166 7832
intro 7833
= 435 4226
imp 7835 89
all 7836
imp 7837 89
+ 4231 142
= 17 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7838 7844
imp 7845 89
imp 7846 89
imp 4223 7847
imp 7848 89
imp 7849 89
imp 563 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 4251 119
imp 7858 7859
all 7860
all 7861
imp 2569 7862
all 7863
imp 6623 119
imp 4193 7865
all 7866
all 7867
ind 2569
spec 4205 1 4206
mp 6623 7870 2969
subst 261 1 51 7871 6275
subst 1659 51 1 7872 4208
intro 7873
intro 7874
gen 7875
gen 7876
mp 7868 7869 7877
= 17 4252
imp 7879 89
imp 3558 7880
imp 7881 89
imp 7882 89
all 7883
= 480 1036
imp 7885 89
all 7886
imp 7887 89
+ 1041 127
= 17 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7888 7894
imp 7895 89
imp 7896 89
imp 1031 7897
imp 7898 89
imp 7899 89
imp 563 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 3627 4291
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7908 7913
imp 2486 734
all 7915
all 7916
imp 7917 2542
imp 7918 89
imp 7919 89
imp 563 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 3681 7334
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7928 7933
all 7934
spec 2564 127 2969
spec 7935 17 7936
spec 7914 5 7937
mp 7858 7938 2969
= 17 4289
imp 7940 89
imp 3627 7941
imp 7942 89
imp 7943 89
all 7944
= 435 1036
imp 7946 89
all 7947
imp 7948 89
+ 1041 142
= 17 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7949 7955
imp 7956 89
imp 7957 89
imp 1031 7958
imp 7959 89
imp 7960 89
imp 563 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
= 184 3227
imp 7970 89
all 7971
imp 7972 89
imp 7973 734
all 7974
all 7975
s 3118
* 7977 5
s 7978
= 480 7979
imp 7980 89
all 7981
imp 7982 89
* 1 7979
+ 7984 127
= 17 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7983 7990
imp 7991 89
imp 7992 89
imp 7976 7993
imp 7994 89
imp 7995 89
imp 563 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 6416 6759
imp 8005 89
imp 8006 89
imp 563 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 7334
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8004 8020
spec 7363 127 7364
spec 8021 5 8022
mp 7969 8023 2969
= 127 17
= 142 1
= 5919 1
mp 7940 2969 2969
intro 8028
intro 8029
mp 7942 2969 8030
intro 8031
dne 8032
refl 17
law 8034
subst 1507 17 4289 8033 8035
= 5919 5946
= 435 3602
imp 8038 89
all 8039
imp 8040 89
+ 3607 142
= 17 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8041 8047
imp 8048 89
imp 8049 89
imp 3600 8050
imp 8051 89
imp 8052 89
imp 563 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
= 1032 6418
imp 8062 89
all 8063
imp 8064 89
+ 6423 635
= 17 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8065 8071
imp 8072 89
imp 8073 89
imp 6416 8074
imp 8075 89
imp 8076 89
imp 563 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8015 1659
imp 8085 8086
imp 7022 119
imp 6500 8088
all 8089
spec 8090 5 2969
spec 8087 1 8091
= 127 2134
imp 8093 89
imp 8061 8094
mp 8061 2969 2969
intro 8096
intro 8097
mp 8095 2969 8098
intro 8099
dne 8100
mp 8061 8092 8101
mp 3627 2969 2969
intro 8103
intro 8104
mp 7942 2969 8105
intro 8106
dne 8107
mp 3627 8102 8108
refl 2134
law 8110
subst 8037 5 1 8109 8111
subst 8027 4289 17 8036 8112
mp 8093 2969 2969
intro 8114
intro 8115
mp 8095 2969 8116
intro 8117
dne 8118
subst 8026 2134 17 8113 8119
mp 8025 2969 8120
intro 8121
gen 8122
mp 7945 8024 8123
intro 8124
dne 8125
mp 37 2969 8126
intro 8127
gen 8128
mp 7884 7939 8129
intro 8130
dne 8131
intro 8132
intro 8133
gen 8134
gen 8135
intro 8136
gen 8137
mp 7864 7878 8138
gen 8139
mp 2571 7834 8140
intro 8141
imp 7884 89
= 127 4289
imp 8144 89
imp 3627 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
* 879 17
s 8151
= 7 8152
imp 8153 89
all 8154
imp 8155 89
* 1 8152
+ 8157 5
= 127 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8156 8163
imp 8164 89
imp 8165 89
all 8166
= 635 576
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 574 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
all 8177
spec 2205 5 2969
spec 8178 1 8179
spec 2203 127 8180
= 142 5946
imp 8182 89
imp 8015 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
spec 8186 1 2969
= 142 556
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 554 8194
imp 8195 89
= 564 576
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 574 8201
imp 8202 89
= 564 661
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 660 8208
imp 8209 89
imp 8203 8210
imp 1065 8211
all 8212
all 8213
= 184 1070
imp 8215 89
all 8216
imp 8217 89
+ 1075 17
= 142 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
imp 8226 89
imp 8214 8227
imp 8228 89
imp 8229 89
imp 8196 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
spec 3625 17 2969
* 51 17
s 8237
= 250 8238
imp 8239 89
all 8240
imp 8241 89
* 1 8238
+ 8243 51
= 127 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
* 588 142
s 8252
= 862 8253
imp 8254 89
all 8255
imp 8256 89
* 1 8253
+ 8258 860
= 635 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8257 8264
imp 8265 89
imp 2472 8266
imp 859 8267
all 8268
all 8269
imp 8270 8166
imp 8271 89
imp 8272 89
imp 8251 8273
imp 8274 89
spec 8233 5 2969
mp 8251 2969 2969
= 480 1024
imp 8278 89
all 8279
imp 8280 89
= 7 2241
imp 8282 89
all 8283
imp 8284 89
* 1 2241
+ 8286 5
= 564 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8285 8292
imp 8293 89
* 399 635
s 8295
= 656 8296
imp 8297 89
all 8298
imp 8299 89
* 1 8296
+ 8301 654
= 564 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8300 8307
imp 8308 89
imp 8294 8309
imp 8281 8310
* 588 564
s 8312
= 721 8313
imp 8314 89
all 8315
imp 8316 89
* 1 8313
+ 8318 719
= 584 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
imp 2352 8326
imp 7973 8327
all 8328
spec 8329 5 2969
spec 8311 1 8330
= 6462 3118
imp 8332 89
all 8333
imp 8334 89
= 480 749
imp 8336 89
all 8337
imp 8338 89
+ 749 1
= 8340 5
imp 8341 89
all 8342
imp 8343 89
imp 8344 5235
imp 8339 8345
= 435 17
imp 8347 89
all 8348
imp 8349 89
= 435 5
imp 8351 89
all 8352
imp 8353 89
imp 123 8354
imp 8350 8355
all 8356
spec 140 6 2969
spec 8357 564 8358
spec 8346 1033 8359
mp 859 8360 2969
spec 117 564 2969
mp 8335 8361 8362
mp 4220 8331 8363
mp 2472 8364 2969
intro 8365
intro 8366
gen 8367
gen 8368
mp 8270 2969 8369
mp 8165 8370 2969
intro 8371
mp 8272 8277 8372
intro 8373
mp 8275 8276 8374
intro 8375
mp 8235 8236 8376
intro 8377
mp 3627 2969 8378
* 4224 17
s 8380
= 1389 8381
imp 8382 89
all 8383
imp 8384 89
* 1 8381
+ 8386 1387
= 127 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8385 8392
imp 8393 89
= 435 8381
imp 8395 89
all 8396
imp 8397 89
+ 8386 142
= 127 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 8398 8404
imp 8405 89
* 1034 127
s 8407
= 1032 8408
imp 8409 89
all 8410
imp 8411 89
* 1 8408
+ 8413 635
= 142 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8412 8419
imp 8420 89
= 7 8408
imp 8422 89
all 8423
imp 8424 89
+ 8413 5
= 142 8426
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 8425 8431
imp 8432 89
imp 8433 8026
imp 8421 8434
* 7977 142
s 8436
= 184 8437
imp 8438 89
all 8439
imp 8440 89
* 1 8437
+ 8442 17
= 635 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 8441 8448
imp 8449 89
= 7 8437
imp 8451 89
all 8452
imp 8453 89
+ 8442 5
= 635 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8454 8460
imp 8461 89
imp 8462 119
imp 8450 8463
all 8464
= 184 2241
imp 8466 89
all 8467
imp 8468 89
+ 8286 17
= 564 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8469 8475
imp 8476 89
imp 8294 119
imp 8477 8478
all 8479
all 8480
= 584 1356
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 1354 8486
imp 8487 89
= 584 1368
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 1367 8493
imp 8494 89
imp 8495 119
imp 8488 8496
all 8497
all 8498
all 8499
spec 1381 17 2969
spec 8500 5 8501
spec 8481 434 8502
spec 8465 127 8503
spec 8435 4289 8504
mp 8406 8505 2969
= 1032 879
imp 8507 89
all 8508
imp 8509 89
= 2985 1033
imp 8511 89
all 8512
imp 8513 89
* 1033 127
s 8515
= 7 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 5
= 142 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
= 587 8408
imp 8530 89
all 8531
imp 8532 89
+ 8413 585
= 142 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8533 8539
imp 8540 89
imp 8529 8541
imp 8514 8542
imp 4220 8267
all 8544
spec 8545 142 2969
spec 8543 1 8546
spec 107 434 2969
mp 8510 8547 8548
mp 8165 8549 2969
mp 8394 8506 8550
mp 8144 8379 8551
intro 8552
mp 8147 8189 8553
intro 8554
mp 8188 2969 8555
intro 8556
gen 8557
mp 8167 8181 8558
intro 8559
dne 8560
intro 8561
mp 2541 2969 2969
intro 8563
intro 8564
mp 2543 2969 8565
intro 8566
dne 8567
mp 2541 8562 8568
intro 8569
mp 2489 2969 2969
intro 8571
intro 8572
mp 2543 2969 8573
intro 8574
dne 8575
mp 2489 8570 8576
intro 8577
mp 2544 2969 2969
intro 8579
intro 8580
mp 2546 2969 8581
intro 8582
dne 8583
mp 2544 8578 8584
intro 8585
mp 563 2969 2969
intro 8587
intro 8588
mp 2546 2969 8589
intro 8590
dne 8591
mp 563 8586 8592
intro 8593
mp 2547 8594 2969
mp 8150 2969 8595
intro 8596
gen 8597
mp 2549 2969 8598
intro 8599
dne 8600
mp 8143 2969 8601
intro 8602
gen 8603
mp 2552 2969 8604
intro 8605
dne 8606
intro 8607
gen 8608
gen 8609
gen 8610
mp 2565 8142 8611
intro 8612
imp 2553 89
all 8614
imp 8615 89
imp 2527 8616
all 8617
imp 1429 89
all 8619
imp 8620 89
ind 2527
spec 8619 51 2969
mp 2164 8623 6354
intro 8624
mp 8621 8622 8625
imp 4251 89
all 8627
imp 8628 89
spec 8627 3801 2969
s 4319
+ 8631 1
= 8632 4226
imp 8633 89
all 8634
imp 8635 89
+ 4231 4319
= 17 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8636 8642
imp 8643 89
imp 8644 89
imp 4223 8645
imp 8646 89
imp 8647 89
imp 563 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 988 8656
s 5988
+ 8658 1
= 8659 2495
imp 8660 89
all 8661
imp 8662 89
+ 2500 5988
= 17 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8663 8669
imp 8670 89
imp 8671 89
imp 4263 8672
imp 8673 89
imp 8674 89
imp 563 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 683 8683
all 8684
spec 2523 17 2969
spec 8685 5 8686
spec 8657 1 8687
mp 634 8688 2969
mp 2520 8630 8689
intro 8690
mp 8629 2969 8691
intro 8692
gen 8693
mp 2526 2969 8694
intro 8695
dne 8696
intro 8697
gen 8698
mp 8618 8626 8699
gen 8700
mp 2529 8613 8701
intro 8702
s 4602
+ 8704 1
= 8705 4226
imp 8706 89
all 8707
imp 8708 89
+ 4231 4602
= 17 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8709 8715
imp 8716 89
imp 8717 89
imp 4223 8718
imp 8719 89
imp 8720 89
imp 563 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
s 4702
+ 8730 1
= 8731 1036
imp 8732 89
all 8733
imp 8734 89
+ 1041 4702
= 17 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8735 8741
imp 8742 89
imp 8743 89
imp 1031 8744
imp 8745 89
imp 8746 89
imp 563 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
= 7 2238
imp 8756 89
all 8757
imp 8758 89
* 1 2238
+ 8760 5
= 564 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8759 8766
imp 8767 89
imp 8768 583
imp 1028 8769
all 8770
all 8771
imp 8772 89
imp 8743 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 2352 583
imp 7973 8781
all 8782
all 8783
imp 8784 89
imp 7992 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
= 653 2422
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 2420 8798
imp 8799 89
imp 8800 583
imp 568 8801
all 8802
all 8803
imp 8804 89
imp 622 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
all 8813
all 8814
spec 2445 5 2969
spec 8815 1 8816
spec 2443 394 8817
spec 8793 2845 8818
* 564 749
s 8820
+ 8821 1
= 8822 7979
imp 8823 89
all 8824
imp 8825 89
+ 7984 8820
= 17 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8826 8832
imp 8833 89
imp 8834 89
imp 7976 8835
imp 8836 89
imp 8837 89
imp 563 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
s 718
= 184 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 3653
all 8852
all 8853
* 584 653
s 8855
+ 8856 1
s 1024
* 8858 5
s 8859
= 8857 8860
imp 8861 89
all 8862
imp 8863 89
* 1 8860
+ 8865 8855
= 17 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
imp 8873 89
imp 8854 8874
imp 8875 89
imp 8876 89
imp 563 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
= 127 556
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 554 8890
imp 8891 89
= 635 726
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 725 8897
imp 8898 89
imp 8174 8899
imp 7973 8900
all 8901
all 8902
= 127 8827
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8826 8908
imp 8909 89
imp 8910 89
imp 8903 8911
imp 8912 89
imp 8913 89
imp 8892 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
spec 8883 5 2969
spec 8917 1 2969
* 51 127
s 8922
= 250 8923
imp 8924 89
all 8925
imp 8926 89
* 1 8923
+ 8928 51
= 142 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 8927 8934
imp 8935 89
= 298 1033
imp 8937 89
all 8938
imp 8939 89
= 298 3118
imp 8941 89
all 8942
imp 8943 89
* 51 142
s 8945
= 7 8946
imp 8947 89
all 8948
imp 8949 89
* 1 8946
+ 8951 5
= 635 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8950 8957
imp 8958 89
= 7 8238
imp 8960 89
all 8961
imp 8962 89
+ 8243 5
= 127 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8963 8969
imp 8970 89
imp 8959 8971
imp 8944 8972
spec 8771 0 2969
spec 8973 51 8974
spec 1438 635 2969
mp 8940 8975 8976
mp 8936 8977 2969
mp 563 2969 8978
= 5 584
imp 8980 89
* 588 635
s 8982
= 656 8983
imp 8984 89
all 8985
imp 8986 89
* 1 8983
+ 8988 654
= 564 8989
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 8987 8994
imp 8995 89
+ 588 1
= 8997 1024
imp 8998 89
all 8999
imp 9000 89
= 400 3227
imp 9002 89
all 9003
imp 9004 89
* 399 564
s 9006
= 7 9007
imp 9008 89
all 9009
imp 9010 89
* 1 9007
+ 9012 5
= 584 9013
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 9011 9018
imp 9019 89
* 399 142
s 9021
= 7 9022
imp 9023 89
all 9024
imp 9025 89
* 1 9022
+ 9027 5
= 635 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9026 9033
imp 9034 89
imp 9020 9035
imp 9005 9036
* 1 749
imp 2429 8768
imp 8851 9039
all 9040
spec 9041 6 2969
spec 9037 9038 9042
= 400 6
imp 9044 89
all 9045
imp 9046 89
imp 5235 9047
spec 190 6 2969
spec 9048 584 9049
mp 1065 9050 2969
mp 9001 9043 9051
= 480 653
imp 9053 89
all 9054
imp 9055 89
* 394 564
s 9057
= 7 9058
imp 9059 89
all 9060
imp 9061 89
* 1 9058
+ 9063 5
= 584 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 9062 9069
imp 9070 89
= 721 9007
imp 9072 89
all 9073
imp 9074 89
+ 9012 719
= 584 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 9075 9081
imp 9082 89
imp 9071 9083
imp 9056 9084
* 588 584
s 9086
= 3640 9087
imp 9088 89
all 9089
imp 9090 89
* 1 9087
+ 9092 3638
= 749 9093
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 9091 9098
imp 9099 89
imp 2429 9100
imp 6413 9101
all 9102
spec 9103 5 2969
spec 9085 1 9104
mp 1065 9105 2969
all 9041
s 3637
= 184 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 2462
all 9113
all 9114
= 480 3227
imp 9116 89
all 9117
imp 9118 89
imp 1375 9071
imp 9119 9120
imp 9115 9121
s 3692
= 184 9123
imp 9124 89
all 9125
imp 9126 89
* 183 653
s 9128
= 7 9129
imp 9130 89
all 9131
imp 9132 89
* 1 9129
+ 9134 5
= 718 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9133 9140
imp 9141 89
imp 9142 2429
imp 9127 9143
all 9144
all 9145
imp 8768 2429
imp 8851 9147
imp 9146 9148
all 9149
* 183 718
s 9151
= 7 9152
imp 9153 89
all 9154
imp 9155 89
* 1 9152
+ 9157 5
= 3637 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9156 9163
imp 9164 89
imp 9165 2461
imp 1835 9166
all 9167
all 9168
imp 2352 2461
imp 1769 9170
imp 9169 9171
all 9172
all 9173
* 183 3637
s 9175
= 7 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 5
= 3692 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
= 718 2345
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 2343 9194
imp 9195 89
imp 9189 9196
imp 1835 9197
all 9198
all 9199
= 749 2393
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 2391 9205
imp 9206 89
imp 9207 9142
imp 1769 9208
imp 9200 9209
all 9210
all 9211
all 9212
* 183 3692
s 9214
= 7 9215
imp 9216 89
all 9217
imp 9218 89
* 1 9215
+ 9220 5
= 6506 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 9219 9226
imp 9227 89
imp 9228 2352
imp 1835 9229
all 9230
all 9231
imp 2472 9165
imp 1769 9233
imp 9232 9234
all 9235
all 9236
all 9237
all 9238
= 6815 2454
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 2452 9244
imp 9245 89
imp 9246 2352
imp 1835 9247
all 9248
all 9249
= 3692 2345
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 2343 9255
imp 9256 89
imp 2472 9257
imp 1769 9258
imp 9250 9259
all 9260
all 9261
all 9262
all 9263
all 9264
spec 2481 635 2969
spec 9265 142 9266
spec 9239 127 9267
spec 9213 17 9268
spec 9174 3118 9269
spec 9150 5 9270
spec 9122 1 9271
mp 9107 9272 2969
mp 1028 9273 2969
mp 583 9274 2969
mp 8768 9106 9275
mp 8996 9052 9276
intro 9277
= 25 749
imp 9279 89
all 9280
imp 9281 89
imp 1660 5235
imp 136 9283
spec 225 5 2969
spec 9284 584 9285
= 480 6
imp 9287 89
all 9288
imp 9289 89
imp 9290 136
spec 247 5 2969
spec 9291 584 9292
mp 1028 9293 2969
mp 9282 9286 9294
mp 8981 9295 2969
mp 1065 9278 9296
mp 668 2969 9297
intro 9298
* 17 718
s 9300
+ 9301 1
s 6
* 9303 142
s 9304
= 9302 9305
imp 9306 89
all 9307
imp 9308 89
* 1 9305
+ 9310 9300
= 635 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9309 9316
imp 9317 89
subst 515 5 584 2969 4857
s 3227
* 9320 142
s 9321
= 721 9322
imp 9323 89
all 9324
imp 9325 89
* 1 9322
+ 9327 719
= 635 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9326 9333
imp 9334 89
* 1024 127
s 9336
= 7 9337
imp 9338 89
all 9339
imp 9340 89
* 1 9337
+ 9342 5
= 142 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9341 9348
imp 9349 89
= 3119 9337
imp 9351 89
all 9352
imp 9353 89
+ 9342 584
= 142 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 9354 9360
imp 9361 89
* 3227 142
s 9363
= 3173 9364
imp 9365 89
all 9366
imp 9367 89
* 1 9364
+ 9369 749
= 635 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 9368 9375
imp 9376 89
= 7 9364
imp 9378 89
all 9379
imp 9380 89
+ 9369 5
= 635 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9381 9387
imp 9388 89
= 584 1
imp 9389 9390
imp 9377 9391
* 8847 635
s 9393
= 184 9394
imp 9395 89
all 9396
imp 9397 89
* 1 9394
+ 9399 17
= 564 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9398 9405
imp 9406 89
= 7 9394
imp 9408 89
all 9409
imp 9410 89
+ 9399 5
= 564 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9411 9417
imp 9418 89
imp 9419 119
imp 9407 9420
all 9421
= 184 9058
imp 9423 89
all 9424
imp 9425 89
+ 9063 17
= 584 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9426 9432
imp 9433 89
imp 9071 119
imp 9434 9435
all 9436
all 9437
= 749 1356
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 1354 9443
imp 9444 89
= 749 1368
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 1367 9450
imp 9451 89
imp 9452 119
imp 9445 9453
all 9454
all 9455
all 9456
spec 1381 127 2969
spec 9457 17 9458
spec 9438 584 9459
spec 9422 564 9460
spec 9392 1 9461
* 1024 635
s 9463
= 3119 9464
imp 9465 89
all 9466
imp 9467 89
* 1 9464
+ 9469 584
= 564 9470
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 9468 9475
imp 9476 89
= 3173 1024
imp 9478 89
all 9479
imp 9480 89
= 3228 3227
imp 9482 89
all 9483
imp 9484 89
* 3227 564
s 9486
= 7 9487
imp 9488 89
all 9489
imp 9490 89
* 1 9487
+ 9492 5
= 584 9493
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 9491 9498
imp 9499 89
imp 9500 9389
imp 9485 9501
spec 9041 584 2969
spec 9502 564 9503
spec 107 3118 2969
mp 9481 9504 9505
mp 9477 9506 2969
mp 9362 9462 9507
= 184 2274
imp 9509 89
all 9510
imp 9511 89
* 1 2274
+ 9513 17
= 635 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9512 9519
imp 9520 89
subst 9521 5 584 2969 2969
mp 9350 9508 9522
subst 9335 564 1 9523 2969
subst 9318 584 5 9319 9524
mp 668 2969 9525
intro 9526
mp 8981 9299 9527
intro 9528
dne 9529
intro 9530
intro 9531
gen 9532
gen 9533
mp 1031 2969 9534
mp 8743 9535 2969
intro 9536
mp 8746 8979 9537
intro 9538
mp 8749 8921 9539
intro 9540
mp 8919 8920 9541
intro 9542
intro 9543
mp 8772 2969 2969
intro 9545
intro 9546
mp 8774 2969 9547
intro 9548
dne 9549
mp 8772 9544 9550
intro 9551
mp 8743 2969 2969
intro 9553
intro 9554
mp 8774 2969 9555
intro 9556
dne 9557
mp 8743 9552 9558
intro 9559
mp 8775 9560 2969
mp 8885 2969 9561
intro 9562
gen 9563
mp 8777 2969 9564
intro 9565
dne 9566
mp 8846 2969 9567
intro 9568
gen 9569
mp 8780 8819 9570
intro 9571
dne 9572
intro 9573
mp 622 2969 2969
intro 9575
intro 9576
mp 624 2969 9577
intro 9578
dne 9579
mp 622 9574 9580
intro 9581
mp 607 2969 2969
intro 9583
intro 9584
mp 624 2969 9585
intro 9586
dne 9587
mp 607 9582 9588
intro 9589
mp 625 2969 2969
intro 9591
intro 9592
mp 627 2969 9593
intro 9594
dne 9595
mp 625 9590 9596
intro 9597
mp 627 2969 8589
intro 9599
dne 9600
mp 563 9598 9601
intro 9602
mp 628 9603 2969
mp 8755 2969 9604
intro 9605
gen 9606
mp 630 2969 9607
intro 9608
dne 9609
mp 8729 2969 9610
intro 9611
gen 9612
mp 633 2969 9613
intro 9614
dne 9615
intro 9616
gen 9617
gen 9618
gen 9619
mp 2524 8703 9620
intro 9621
* 394 584
s 9623
= 7 9624
imp 9625 89
all 9626
imp 9627 89
* 1 9624
+ 9629 5
= 749 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 9628 9635
imp 9636 89
imp 9637 89
all 9638
imp 2461 89
all 9640
imp 9641 89
= 718 576
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 574 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
all 9652
spec 2205 564 2969
spec 9653 635 9654
spec 9642 5 9655
= 184 9624
imp 9657 89
all 9658
imp 9659 89
+ 9629 17
= 749 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9660 9666
imp 9667 89
* 434 749
s 9669
= 7 9670
imp 9671 89
all 9672
imp 9673 89
* 1 9670
+ 9675 5
= 653 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 9674 9681
imp 9682 89
* 434 564
s 9684
= 184 9685
imp 9686 89
all 9687
imp 9688 89
* 1 9685
+ 9690 17
= 584 9691
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 9689 9696
imp 9697 89
= 7 9685
imp 9699 89
all 9700
imp 9701 89
+ 9690 5
= 584 9703
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 9702 9708
imp 9709 89
imp 9710 119
imp 9698 9711
* 879 584
s 9713
= 184 9714
imp 9715 89
all 9716
imp 9717 89
* 1 9714
+ 9719 17
= 749 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9718 9725
imp 9726 89
= 7 9714
imp 9728 89
all 9729
imp 9730 89
+ 9719 5
= 749 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9731 9737
imp 9738 89
imp 9739 119
imp 9727 9740
all 9741
* 394 749
s 9743
= 184 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 17
= 653 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
= 7 9744
imp 9758 89
all 9759
imp 9760 89
+ 9749 5
= 653 9762
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 9761 9767
imp 9768 89
imp 9769 119
imp 9757 9770
all 9771
all 9772
= 718 1356
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 1354 9778
imp 9779 89
= 718 1368
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 1367 9785
imp 9786 89
imp 9787 119
imp 9780 9788
all 9789
all 9790
all 9791
spec 1381 635 2969
spec 9792 142 9793
spec 9773 17 9794
spec 9742 1 9795
spec 9712 5 9796
= 480 142
imp 9798 89
all 9799
imp 9800 89
= 435 635
imp 9802 89
all 9803
imp 9804 89
imp 9683 9710
imp 9805 9806
imp 568 9143
all 9808
spec 9809 17 2969
spec 9807 1 9810
mp 9801 9811 2969
mp 9637 9812 2969
mp 8294 9797 9813
mp 8477 9814 2969
subst 9683 1 5 9815 2969
mp 9668 2969 9816
intro 9817
gen 9818
mp 9639 9656 9819
intro 9820
dne 9821
intro 9822
intro 9823
intro 9824
gen 9825
gen 9826
gen 9827
gen 9828
gen 9829
gen 9830
gen 9831
mp 2482 9622 9832
intro 9833
imp 992 258
imp 302 9835
all 9836
+ 635 17
+ 9838 1
= 9839 5
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
imp 9846 89
imp 302 9847
imp 9848 89
imp 9849 89
all 9850
+ 564 127
+ 9852 1
= 9853 5
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 2184 9858
imp 9859 89
imp 9860 89
imp 302 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
spec 2194 128 2969
spec 9866 5 9867
imp 2461 583
imp 859 9869
all 9870
all 9871
imp 9872 89
imp 894 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 2429 2400
imp 568 9882
all 9883
all 9884
imp 9885 89
all 9886
imp 3117 258
imp 302 9888
all 9889
= 6405 5
imp 9891 89
all 9892
imp 9893 89
imp 2461 2400
imp 859 9895
all 9896
all 9897
imp 9898 89
all 9899
imp 9900 89
imp 9894 9901
imp 9890 9902
imp 302 9903
= 6462 5
imp 9905 89
all 9906
imp 9907 89
imp 9142 2400
imp 1835 9909
all 9910
all 9911
imp 9912 89
all 9913
imp 9914 89
imp 9908 9915
imp 2184 9916
imp 302 9917
all 9918
= 3637 2345
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 2343 9924
imp 9925 89
imp 9926 2400
imp 1835 9927
all 9928
all 9929
imp 9930 89
all 9931
imp 9932 89
imp 8344 9933
imp 2184 9934
imp 302 9935
all 9936
all 9937
spec 2413 142 2969
spec 9938 127 9939
spec 9919 17 9940
spec 9904 1 9941
mp 302 9942 2969
mp 9837 9943 2969
= 3443 9838
imp 9945 89
all 9946
imp 9947 89
= 6405 9852
imp 9949 89
all 9950
imp 9951 89
imp 9857 9894
imp 9952 9953
= 6462 17
imp 9955 89
all 9956
imp 9957 89
imp 123 9908
imp 9958 9959
all 9960
spec 140 142 2969
spec 9961 7588 9962
spec 9954 1 9963
= 7588 7588
spec 9946 5 2969
refl 7588
law 9967
mp 9965 9966 9968
intro 9969
mp 9948 9964 9970
mp 9843 9971 2969
mp 3447 9944 9972
= 1032 1070
imp 9974 89
all 9975
imp 9976 89
+ 1075 635
= 17 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 9977 9983
imp 9984 89
imp 9142 583
imp 1065 9986
all 9987
all 9988
imp 9989 89
imp 9985 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
* 879 127
s 9999
= 435 10000
imp 10001 89
all 10002
imp 10003 89
* 1 10000
+ 10005 142
= 5 10006
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
imp 10004 10011
imp 10012 89
= 142 8761
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 8759 10018
imp 10019 89
= 127 8761
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 8759 10025
imp 10026 89
imp 10020 10027
imp 859 10028
all 10029
all 10030
imp 10031 89
imp 10013 10032
imp 10033 89
imp 10034 89
all 10035
imp 3117 510
imp 302 10037
all 10038
imp 3172 2327
imp 302 10040
all 10041
* 1033 142
s 10043
= 184 10044
imp 10045 89
all 10046
imp 10047 89
* 1 10044
+ 10049 17
= 5 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 10048 10055
imp 10056 89
= 635 2345
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 2343 10062
imp 10063 89
imp 10064 2359
imp 1065 10065
all 10066
all 10067
imp 10068 89
imp 10057 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 2181 10074
imp 10042 10075
imp 1475 10076
imp 2181 2229
imp 302 10078
all 10079
= 5 8470
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 8469 10085
imp 10086 89
= 564 2422
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 2420 10092
imp 10093 89
= 127 2422
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 2420 10099
imp 10100 89
imp 10094 10101
imp 1835 10102
all 10103
all 10104
imp 10105 89
imp 10087 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 992 10111
imp 10080 10112
imp 2225 10113
all 10114
spec 2375 1 2969
spec 2374 5 10116
spec 10115 127 10117
spec 10077 17 10118
mp 443 10119 2969
mp 10039 10120 2969
= 9853 17
imp 10122 89
all 10123
imp 10124 89
= 128 9852
imp 10126 89
all 10127
imp 10128 89
+ 584 142
= 143 10130
imp 10131 89
all 10132
imp 10133 89
+ 10130 1
= 10135 5
imp 10136 89
all 10137
imp 10138 89
imp 10139 2385
imp 10134 10140
= 3443 17
imp 10142 89
all 10143
imp 10144 89
imp 123 3447
imp 10145 10146
all 10147
spec 140 17 2969
spec 10148 9838 10149
spec 10141 5 10150
+ 17 635
= 10152 9838
spec 10127 635 2969
spec 7536 635 7537
mp 10153 10154 10155
intro 10156
mp 10129 10151 10157
mp 10125 10158 2969
mp 132 10121 10159
= 2985 3602
imp 10161 89
all 10162
imp 10163 89
+ 3607 564
= 17 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
imp 9165 583
imp 3597 10173
all 10174
all 10175
imp 10176 89
imp 10172 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
spec 10183 1 2969
imp 2461 10027
imp 859 10187
all 10188
all 10189
imp 10190 89
imp 10013 10191
imp 10192 89
spec 9993 17 2969
mp 10013 2969 2969
= 635 9064
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 9062 10200
imp 10201 89
= 142 9064
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 9062 10207
imp 10208 89
imp 10202 10209
imp 8339 10210
= 635 2422
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 2420 10216
imp 10217 89
imp 10094 10218
imp 3597 10219
all 10220
spec 10221 5 2969
spec 10211 1 10222
mp 859 10223 2969
* 394 653
s 10225
= 7 10226
imp 10227 89
all 10228
imp 10229 89
* 1 10226
+ 10231 5
= 718 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10230 10237
imp 10238 89
imp 10239 10202
imp 8339 10240
imp 9165 10094
imp 3597 10242
all 10243
spec 10244 5 2969
spec 10241 1 10245
mp 859 10246 2969
mp 2461 10247 2969
mp 10020 10224 10248
intro 10249
intro 10250
gen 10251
gen 10252
mp 10190 10195 10253
intro 10254
mp 10193 10194 10255
intro 10256
mp 9995 10186 10257
intro 10258
intro 10259
mp 10031 2969 2969
intro 10261
intro 10262
mp 10033 2969 10263
intro 10264
dne 10265
mp 10031 10260 10266
intro 10267
intro 10195
intro 10269
mp 10033 2969 10270
intro 10271
dne 10272
mp 10013 10268 10273
intro 10274
mp 10034 10275 2969
mp 10185 2969 10276
intro 10277
gen 10278
mp 10036 10160 10279
intro 10280
dne 10281
mp 9998 2969 10282
intro 10283
gen 10284
mp 9887 9973 10285
intro 10286
dne 10287
intro 10288
mp 9843 2969 2969
intro 10290
intro 10291
mp 9845 2969 10292
intro 10293
dne 10294
mp 9843 10289 10295
intro 10296
mp 9837 2969 2969
intro 10298
intro 10299
mp 9845 2969 10300
intro 10301
dne 10302
mp 9837 10297 10303
intro 10304
mp 9846 2969 2969
intro 10306
intro 10307
mp 9848 2969 10308
intro 10309
dne 10310
mp 9846 10305 10311
intro 10312
mp 302 2969 2969
intro 10314
intro 10315
mp 9848 2969 10316
intro 10317
dne 10318
mp 302 10313 10319
intro 10320
mp 9849 10321 2969
mp 9881 2969 10322
intro 10323
gen 10324
mp 9851 9868 10325
intro 10326
dne 10327
gen 10328
gen 10329
gen 10330
gen 10331
mp 2446 9834 10332
intro 10333
imp 2429 10027
imp 2773 10335
all 10336
all 10337
imp 10338 89
all 10339
imp 10340 89
imp 2181 10341
all 10342
spec 10342 5 2969
mp 5112 10344 5134
intro 10345
= 184 434
imp 10347 89
all 10348
imp 10349 89
imp 10350 10335
all 10351
all 10352
imp 10353 89
all 10354
imp 10355 89
imp 1455 10356
imp 10342 10357
all 10358
= 2 17
imp 10360 89
all 10361
imp 10362 89
imp 1386 2401
all 10364
all 10365
imp 10366 89
all 10367
imp 10368 89
imp 10363 10369
ind 10342
= 0 576
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 574 10376
imp 10377 89
imp 8768 10378
imp 1386 10379
all 10380
all 10381
spec 10367 0 2969
= 184 17
imp 10384 89
all 10385
imp 10386 89
spec 196 5 2969
= 480 0
imp 10389 89
all 10390
imp 10391 89
imp 112 5235
imp 10392 10393
spec 8357 0 8358
spec 10394 5 10395
mp 1386 10396 2969
spec 112 5 2969
mp 10363 10397 10398
mp 10387 10388 10399
intro 10400
dne 10401
intro 10402
intro 10403
gen 10404
gen 10405
mp 10382 10383 10406
intro 10407
intro 10408
mp 10370 10371 10409
mp 2181 2969 2969
= 184 879
imp 10412 89
all 10413
imp 10414 89
imp 2461 2359
imp 10415 10416
all 10417
all 10418
imp 10419 89
all 10420
imp 10421 89
imp 9071 89
all 10423
imp 2429 89
all 10425
imp 10426 89
= 653 576
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 574 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
all 10437
spec 2205 635 2969
spec 10438 142 10439
spec 10427 5 10440
imp 9142 10101
imp 2486 10442
all 10443
all 10444
imp 10445 89
all 10446
imp 10447 89
* 434 635
s 10449
= 184 10450
imp 10451 89
all 10452
imp 10453 89
* 1 10450
+ 10455 17
= 5 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10454 10461
imp 10462 89
imp 10218 10101
imp 568 10464
all 10465
all 10466
imp 10467 89
imp 10463 10468
imp 10469 89
imp 10470 89
all 10471
imp 3117 1016
imp 302 10473
all 10474
* 879 564
s 10476
= 184 10477
imp 10478 89
all 10479
imp 10480 89
* 1 10477
+ 10482 17
= 5 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10481 10488
imp 10489 89
= 564 2454
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 2452 10495
imp 10496 89
= 127 2454
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 2452 10502
imp 10503 89
imp 10497 10504
imp 859 10505
all 10506
all 10507
imp 10508 89
imp 10490 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 3117 10514
imp 10475 10515
imp 1831 10516
imp 2181 4308
imp 302 10518
all 10519
= 5 9661
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 9660 10525
imp 10526 89
= 584 9135
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 9133 10532
imp 10533 89
= 127 9135
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 9133 10539
imp 10540 89
imp 10534 10541
imp 1835 10542
all 10543
all 10544
imp 10545 89
imp 10527 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 3172 10551
imp 10520 10552
imp 3566 10553
all 10554
= 749 2345
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 2343 10560
imp 10561 89
imp 10562 2359
imp 1835 10563
all 10564
all 10565
imp 10566 89
imp 2337 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 2181 10572
imp 2330 10573
imp 1475 10574
all 10575
all 10576
spec 2375 5 2969
spec 10577 127 10578
spec 10555 17 10579
spec 10517 1 10580
mp 2225 10581 2969
imp 3226 1016
imp 302 10583
spec 10584 1 2969
mp 302 10585 2969
= 143 564
imp 10587 89
all 10588
imp 10589 89
imp 3447 123
imp 3113 10591
spec 140 1 2969
spec 139 127 10593
spec 10592 635 10594
mp 992 10595 2969
mp 10590 10596 2969
mp 3172 10586 10597
intro 10598
intro 10599
gen 10600
mp 2232 10582 10601
= 6462 142
imp 10603 89
all 10604
imp 10605 89
imp 8344 123
imp 9282 10607
spec 139 564 10593
spec 10608 127 10609
* 434 584
s 10611
= 7 10612
imp 10613 89
all 10614
imp 10615 89
* 1 10612
+ 10617 5
= 749 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10616 10623
imp 10624 89
= 8 749
imp 10626 89
all 10627
imp 10628 89
imp 10625 10629
= 8 653
imp 10631 89
all 10632
imp 10633 89
imp 2461 10634
all 10635
= 8 718
imp 10637 89
all 10638
imp 10639 89
imp 9649 10640
all 10641
all 10642
spec 2380 564 2969
spec 10643 635 10644
spec 10636 17 10645
spec 10630 1 10646
mp 9071 10647 2969
mp 3226 10610 10648
mp 10606 10649 2969
mp 992 10602 10650
imp 9165 10504
imp 4220 10652
all 10653
all 10654
imp 10655 89
all 10656
imp 10657 89
spec 10656 1 2969
= 5 635
imp 10660 89
= 480 584
imp 10662 89
all 10663
imp 10664 89
= 564 9762
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 9761 10670
imp 10671 89
= 142 9762
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 9761 10677
imp 10678 89
imp 10672 10679
imp 10665 10680
= 635 9135
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 9133 10686
imp 10687 89
imp 10534 10688
imp 1065 10689
all 10690
spec 10691 5 2969
spec 10681 1 10692
mp 568 10693 2969
* 394 718
s 10695
= 7 10696
imp 10697 89
all 10698
imp 10699 89
* 1 10696
+ 10701 5
= 3637 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10700 10707
imp 10708 89
imp 10709 10672
imp 10665 10710
imp 9189 10534
imp 1065 10712
all 10713
spec 10714 5 2969
spec 10711 1 10715
mp 568 10716 2969
mp 9142 10717 2969
mp 10218 10694 10718
intro 10719
spec 9284 635 9285
spec 9291 635 9292
mp 2486 10722 2969
mp 3168 10721 10723
mp 10661 10724 2969
mp 568 10720 10725
mp 10101 2969 10726
intro 10727
* 6 749
s 10729
= 184 10730
imp 10731 89
all 10732
imp 10733 89
* 1 10730
+ 10735 17
= 142 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 10734 10741
imp 10742 89
subst 515 5 635 2969 4857
* 1033 653
s 10745
= 7 10746
imp 10747 89
all 10748
imp 10749 89
* 1 10746
+ 10751 5
= 718 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10750 10757
imp 10758 89
* 3118 749
s 10760
= 7 10761
imp 10762 89
all 10763
imp 10764 89
* 1 10761
+ 10766 5
= 142 10767
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 10765 10772
imp 10773 89
= 435 10746
imp 10775 89
all 10776
imp 10777 89
+ 10751 142
= 718 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10778 10784
imp 10785 89
* 3118 718
s 10787
= 1032 10788
imp 10789 89
all 10790
imp 10791 89
* 1 10788
+ 10793 635
= 3637 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
= 7 10788
imp 10802 89
all 10803
imp 10804 89
+ 10793 5
= 3637 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
imp 10813 8026
imp 10801 10814
* 1024 3637
s 10816
= 184 10817
imp 10818 89
all 10819
imp 10820 89
* 1 10817
+ 10822 17
= 3692 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 10821 10828
imp 10829 89
= 7 10817
imp 10831 89
all 10832
imp 10833 89
+ 10822 5
= 3692 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10834 10840
imp 10841 89
imp 10842 119
imp 10830 10843
all 10844
* 394 3692
s 10846
= 184 10847
imp 10848 89
all 10849
imp 10850 89
* 1 10847
+ 10852 17
= 6506 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10851 10858
imp 10859 89
= 7 10847
imp 10861 89
all 10862
imp 10863 89
+ 10852 5
= 6506 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10864 10870
imp 10871 89
imp 10872 119
imp 10860 10873
all 10874
all 10875
= 6815 1356
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 1354 10881
imp 10882 89
= 6815 1368
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 1367 10888
imp 10889 89
imp 10890 119
imp 10883 10891
all 10892
all 10893
all 10894
spec 1381 653 2969
spec 10895 749 10896
spec 10876 635 10897
spec 10845 127 10898
spec 10815 1 10899
mp 10786 10900 2969
mp 10759 10901 2969
subst 10774 127 1 10902 2969
intro 10903
* 6 718
s 10905
= 184 10906
imp 10907 89
all 10908
imp 10909 89
* 1 10906
+ 10911 17
= 3637 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10910 10917
imp 10918 89
= 1 564
refl 635
law 10921
subst 10920 635 5 10744 10922
subst 10919 5 635 10923 2969
mp 10759 10904 10924
subst 10743 635 5 10744 10925
mp 10101 2969 10926
intro 10927
mp 10661 10728 10928
intro 10929
dne 10930
intro 10931
intro 10932
gen 10933
gen 10934
mp 10445 10659 10935
intro 10936
intro 10937
mp 10467 2969 2969
intro 10939
intro 10940
mp 10469 2969 10941
intro 10942
dne 10943
mp 10467 10938 10944
intro 10945
mp 10463 2969 2969
intro 10947
intro 10948
mp 10469 2969 10949
intro 10950
dne 10951
mp 10463 10946 10952
intro 10953
mp 10470 10954 2969
mp 10658 2969 10955
intro 10956
gen 10957
mp 10472 10651 10958
intro 10959
dne 10960
mp 10448 2969 10961
intro 10962
gen 10963
mp 10424 10441 10964
intro 10965
dne 10966
mp 10422 2969 10967
intro 10968
gen 10969
mp 10340 10411 10970
intro 10971
dne 10972
intro 10973
= 25 183
imp 10975 89
all 10976
imp 10977 89
imp 201 123
imp 10978 10979
spec 139 208 10593
spec 10980 17 10981
spec 117 1 2969
mp 117 10982 10983
mp 1455 10984 2969
mp 2181 10974 10985
intro 10986
intro 10987
gen 10988
mp 10359 10410 10989
mp 10343 10346 10990
intro 10991
intro 10992
intro 10993
gen 10994
gen 10995
gen 10996
gen 10997
mp 2414 10334 10998
intro 10999
mp 580 2969 2969
intro 11001
intro 11002
mp 582 2969 11003
intro 11004
dne 11005
+ 5 575
= 11007 142
spec 3111 575 2969
* 5 1350
+ 17 11010
= 11011 1
subst 1017 142 576 2969 3798
= 25 42
spec 15 5 2969
spec 11014 575 11015
subst 11012 576 142 11013 11016
mp 11008 11009 11017
intro 11018
mp 3113 2969 11019
intro 11020
gen 11021
mp 579 11006 11022
intro 11023
dne 11024
intro 11025
gen 11026
gen 11027
gen 11028
gen 11029
mp 2381 11000 11030
intro 11031
* 6 635
s 11033
* 11034 1
* 10450 17
s 11036
= 11035 11037
imp 11038 89
all 11039
imp 11040 89
imp 1479 11041
all 11042
imp 11043 89
all 11044
imp 219 2229
imp 302 11046
all 11047
* 6 564
s 11049
* 11050 1
* 9058 17
s 11052
= 11051 11053
imp 11054 89
all 11055
imp 11056 89
imp 1455 11057
all 11058
imp 11059 89
all 11060
imp 11061 89
imp 11048 11062
imp 2225 11063
spec 2289 17 2969
spec 11064 5 11065
mp 1475 11066 2969
mp 2330 11067 2969
= 480 10450
imp 11069 89
all 11070
imp 11071 89
+ 10455 127
= 5 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11072 11078
imp 11079 89
imp 2429 10101
imp 568 11081
all 11082
all 11083
imp 11084 89
imp 11080 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
* 1350 5
s 11091
* 1349 635
+ 11093 17
* 11092 11094
+ 635 11095
= 11096 1356
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 1354 11101
imp 11102 89
* 10477 127
s 11104
* 10476 584
+ 11106 142
* 11105 11107
+ 584 11108
= 11109 2345
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 2343 11114
imp 11115 89
imp 2352 11116
imp 1835 11117
all 11118
all 11119
imp 11120 89
imp 11103 11121
imp 11122 89
s 1335
* 569 142
+ 11125 5
* 11124 11126
+ 142 11127
spec 11088 11128 2969
= 25 1349
imp 11130 89
all 11131
imp 11132 89
imp 136 9290
spec 190 5 2969
spec 11134 569 11135
= 143 1349
imp 11137 89
all 11138
imp 11139 89
imp 3447 136
imp 3908 11141
imp 123 2385
imp 3434 11143
all 11144
spec 140 5 2969
spec 11145 127 11146
spec 11142 569 11147
mp 2984 11148 2969
+ 8945 1
= 11150 1349
imp 11151 89
all 11152
imp 11153 89
= 143 8945
imp 11155 89
all 11156
imp 11157 89
* 51 635
= 3443 11159
imp 11160 89
all 11161
imp 11162 89
+ 11159 1
= 11164 5
imp 11165 89
all 11166
imp 11167 89
imp 11168 3447
imp 11163 11169
= 6405 17
imp 11171 89
all 11172
imp 11173 89
imp 123 9894
imp 11174 11175
all 11176
spec 140 127 2969
spec 11177 8922 11178
spec 11170 569 11179
= 127 8922
imp 8026 3447
spec 125 127 2969
spec 11182 8922 11183
= 1 8945
spec 56 127 2969
refl 8922
law 11187
subst 11185 8922 127 11186 11188
mp 11181 11184 11189
mp 11158 11180 11190
= 143 142
imp 11192 89
all 11193
imp 11194 89
= 298 394
imp 11196 89
all 11197
imp 11198 89
= 298 434
imp 11200 89
all 11201
imp 11202 89
= 11164 608
imp 11204 89
all 11205
imp 11206 89
imp 3447 11207
imp 11203 11208
= 298 879
imp 11210 89
all 11211
imp 11212 89
+ 8237 1
= 11214 880
imp 11215 89
all 11216
imp 11217 89
imp 123 11218
imp 11213 11219
all 11220
= 11214 163
imp 11222 89
all 11223
imp 11224 89
imp 123 11225
imp 1475 11226
all 11227
all 11228
spec 172 51 2969
spec 11229 183 11230
spec 11221 127 11231
spec 11209 127 11232
spec 1438 17 2969
mp 11199 11233 11234
spec 107 127 2969
mp 11195 11235 11236
mp 11154 11191 11237
mp 11140 11149 11238
mp 11133 11136 11239
mp 1354 2969 11240
* 1 11126
+ 11242 142
* 11243 570
+ 11244 5
= 11128 11245
spec 11098 11243 2969
s 2304
* 11248 11094
+ 635 11249
* 1 11094
+ 11251 635
* 11252 1350
+ 11253 17
= 11250 11254
* 10450 1
s 11256
* 10449 564
+ 11258 5
* 11257 11259
+ 564 11260
* 1 11259
+ 11262 564
* 11263 10450
+ 11264 5
= 11261 11265
all 11266
* 10477 1
s 11268
* 10476 17
+ 11270 5
* 11269 11271
+ 17 11272
* 1 11271
+ 11274 17
* 11275 10477
+ 11276 5
= 11273 11277
all 11278
all 11279
spec 2302 569 2969
spec 11280 142 11281
spec 11267 5 11282
spec 11255 1 11283
mp 11246 11247 11284
intro 11285
mp 11100 11241 11286
intro 11287
mp 11103 2969 11288
* 2339 1
= 11290 11108
imp 11291 89
all 11292
imp 11293 89
* 9624 1
= 11295 5
imp 11296 89
all 11297
imp 11298 89
+ 749 5
= 11300 9661
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 9660 11305
imp 11306 89
imp 11299 11307
imp 9668 11308
+ 11258 127
* 11037 11310
= 184 9670
imp 11312 89
all 11313
imp 11314 89
+ 9675 17
= 653 11316
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 11315 11321
imp 11322 89
* 9670 1
= 11324 5
imp 11325 89
all 11326
imp 11327 89
+ 653 5
= 11329 11316
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11315 11334
imp 11335 89
imp 11328 11336
imp 11323 11337
all 11338
= 184 10226
imp 11340 89
all 11341
imp 11342 89
+ 10231 17
= 718 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11343 11349
imp 11350 89
* 10226 1
= 11352 5
imp 11353 89
all 11354
imp 11355 89
+ 718 5
= 11357 11344
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 11343 11362
imp 11363 89
imp 11356 11364
imp 11351 11365
all 11366
all 11367
= 3637 1356
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 1354 11373
imp 11374 89
+ 3637 5
= 11376 1356
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 1354 11381
imp 11382 89
imp 2308 11383
imp 11375 11384
all 11385
all 11386
all 11387
spec 2322 564 2969
spec 11388 635 11389
spec 11368 5 11390
spec 11339 1 11391
spec 11309 11311 11392
mp 2352 11393 2969
= 11290 11105
imp 11395 89
all 11396
imp 11397 89
* 1033 584
s 11399
* 11400 142
s 11401
= 11295 11402
imp 11403 89
all 11404
imp 11405 89
* 11402 5
= 11295 11407
imp 11408 89
all 11409
imp 11410 89
imp 11406 11411
= 11324 17
imp 11413 89
all 11414
imp 11415 89
= 11324 69
imp 11417 89
all 11418
imp 11419 89
imp 11416 11420
all 11421
spec 2176 11034 2969
spec 11422 11037 11423
spec 11412 11310 11424
= 7 564
imp 11426 89
all 11427
imp 11428 89
* 6 584
s 11430
* 11431 1
= 11432 11402
imp 11433 89
all 11434
imp 11435 89
imp 11429 11436
spec 11437 5 2969
mp 1835 11438 2969
mp 11398 11425 11439
mp 11294 11394 11440
intro 11441
intro 11442
gen 11443
gen 11444
mp 11120 11289 11445
intro 11446
mp 11123 11129 11447
intro 11448
mp 11090 2969 11449
intro 11450
gen 11451
mp 11045 11068 11452
intro 11453
dne 11454
intro 11455
intro 11456
intro 11457
gen 11458
gen 11459
gen 11460
gen 11461
mp 2376 11032 11462
intro 11463
mp 1354 2969 2969
intro 11465
intro 11466
mp 1362 2969 11467
intro 11468
dne 11469
mp 1354 2969 11470
mp 1360 2969 2969
intro 11472
intro 11473
mp 1362 2969 11474
intro 11475
dne 11476
+ 564 17
= 11478 11073
imp 11479 89
all 11480
imp 11481 89
= 11256 17
imp 11483 89
all 11484
+ 584 127
+ 10482 142
= 11486 11487
imp 11488 89
all 11489
imp 11490 89
* 8 10450
+ 11492 127
= 11478 11493
spec 11489 8 2969
* 18 10477
+ 11496 142
= 7535 11497
* 5 10450
+ 11499 127
= 1 584
refl 564
law 11502
subst 11501 564 11500 2969 11503
* 17 10477
+ 11505 142
+ 11506 1
= 11507 11497
* 10477 5
= 1 11509
refl 11256
law 11511
subst 11510 11256 17 2969 11512
subst 1507 17 11256 11513 8035
+ 11506 11509
= 11515 1
* 1 4677
* 5 4677
+ 2134 127
+ 11518 11519
+ 5 11520
+ 4289 11521
+ 11517 11522
+ 1 11523
= 1 11497
= 11497 1
+ 11518 2134
+ 5 11527
+ 4289 11528
+ 11517 11529
+ 1 11530
+ 11531 127
* 5 4739
* 17 4739
+ 11534 5919
+ 17 11535
+ 1387 11536
+ 11533 11537
+ 5 11538
+ 11539 142
= 11540 1
+ 11530 127
+ 1 11542
+ 11538 142
+ 5 11544
= 11545 8
= 11544 1
+ 11529 127
+ 11517 11548
+ 11537 142
+ 11533 11550
+ 11533 1
= 11551 11552
= 11550 1
+ 11528 127
+ 4289 11555
+ 11536 142
+ 1387 11557
+ 1387 1
= 11558 11559
= 11557 1
+ 11527 127
+ 5 11562
+ 11535 142
+ 17 11564
= 11565 25
+ 11535 1
+ 5919 1
+ 11534 11568
= 11567 11569
* 564 584
* 127 11571
+ 11572 5
+ 11573 1
+ 11572 8
= 11574 11575
all 11576
spec 23 11518 2969
spec 11577 2134 11578
spec 11570 127 11579
refl 11563
law 11581
subst 11566 11562 11520 11580 11582
+ 11536 1
+ 17 11567
= 11584 11585
+ 127 8
= 174 11587
all 11588
spec 23 5 2969
spec 11589 11527 11590
spec 11586 127 11591
subst 11561 11563 11521 11583 11592
refl 11556
law 11594
subst 11560 11555 11521 11593 11595
+ 11537 1
+ 1387 11584
= 11597 11598
+ 6061 5
+ 11600 1
+ 6061 8
= 11601 11602
all 11603
spec 23 4289 2969
spec 11604 11528 11605
spec 11599 127 11606
subst 11554 11556 11522 11596 11607
refl 11549
law 11609
subst 11553 11548 11522 11608 11610
+ 11538 1
+ 11533 11597
= 11612 11613
* 17 11571
+ 11615 5
+ 11616 1
+ 11615 8
= 11617 11618
all 11619
spec 23 11517 2969
spec 11620 11529 11621
spec 11614 127 11622
subst 11547 11549 11523 11611 11623
refl 11543
law 11625
subst 11546 11542 11523 11624 11626
+ 11539 1
+ 5 11612
= 11628 11629
spec 23 1 2969
spec 22 11530 11631
spec 11630 127 11632
subst 11541 11543 11524 11627 11633
= 11497 5927
= 11496 1
+ 4677 635
+ 51 11637
* 13 11638
+ 5 17
+ 4739 564
+ 51 11641
* 11640 11642
= 11643 1
+ 11517 4289
+ 1 11645
+ 11646 11528
+ 11533 1387
+ 5 11648
+ 11649 11536
= 11650 1
+ 11645 11528
+ 1 11652
+ 11648 11536
+ 5 11654
= 11655 8
+ 11648 1
+ 11533 11559
= 11657 11658
spec 11620 4289 11621
spec 11659 11528 11660
refl 11653
law 11662
subst 11656 11652 11530 11661 11663
+ 11649 1
+ 5 11657
= 11665 11666
spec 22 11645 11631
spec 11667 11528 11668
subst 11651 11653 11531 11664 11669
* 1 11638
* 5 11638
+ 11671 11672
* 5 11642
* 17 11642
+ 11674 11675
= 11676 1
+ 11646 11672
+ 11649 11675
= 11679 11665
= 11675 1
* 5 11637
+ 3948 11682
* 17 11641
+ 4443 11684
= 11685 1
+ 5 11682
+ 17 11684
= 11688 25
+ 4739 1
* 17 11690
+ 11534 70
= 11691 11692
* 127 8
+ 163 330
= 11694 11695
all 11696
spec 74 5 2969
spec 11697 4677 11698
spec 11693 635 11699
refl 11687
law 11701
subst 11689 11682 11527 11700 11702
+ 1 11684
= 11685 11704
refl 11683
law 11706
subst 11705 3948 5 3949 11707
subst 11686 11687 11528 11703 11708
* 17 298
+ 4443 70
= 11710 11711
spec 11697 51 11698
spec 11712 11637 11713
subst 11681 11683 11528 11709 11714
refl 11678
law 11716
subst 11680 11672 11528 11715 11717
+ 1 11675
= 11676 11719
= 11674 1
* 1 11637
+ 52 11722
* 5 11641
+ 3948 11724
= 11725 1
+ 1 11722
+ 5 11724
= 11728 8
* 5 11690
+ 11533 59
= 11730 11731
spec 74 1 2969
spec 73 4677 11733
spec 11732 635 11734
refl 11727
law 11736
subst 11729 11722 11645 11735 11737
+ 1 11724
= 11725 11739
spec 53 1 2969
refl 11723
law 11742
subst 11740 52 1 11741 11743
subst 11726 11727 11646 11738 11744
* 5 298
+ 3948 59
= 11746 11747
spec 73 51 11733
spec 11748 11637 11749
subst 11721 11723 11646 11745 11750
refl 11673
law 11752
subst 11720 11671 11646 11751 11753
subst 11677 11678 11647 11718 11754
* 11640 1
+ 59 70
= 11756 11757
spec 80 1 2969
spec 79 5 11759
spec 11758 11638 11760
subst 11644 11673 11647 11755 11761
subst 11644 11647 11531 11670 11762
* 13 10450
* 11640 10477
= 11765 11756
= 10477 1
+ 11637 51
+ 11641 51
= 11769 1
+ 51 635
+ 4677 11771
+ 4739 298
+ 51 11690
= 11773 11774
+ 11571 8
+ 11571 1
+ 5 11777
= 11776 11778
all 11779
spec 34 4677 2969
spec 11780 51 11781
spec 11775 635 11782
+ 4677 7578
+ 564 51
+ 4739 11785
= 11786 11690
+ 1 564
= 6405 11788
spec 15 635 2969
spec 11789 51 11790
refl 11784
law 11792
subst 11787 7578 11771 11791 11793
+ 11641 1
+ 4739 6405
= 11795 11796
+ 11571 5
+ 11798 1
= 11799 11776
all 11800
spec 23 4677 2969
spec 11801 635 11802
spec 11797 51 11803
subst 11770 11784 11772 11794 11804
subst 11770 11772 11638 11783 11805
s 11637
= 1 11769
+ 11637 0
s 11809
+ 11641 0
s 11811
= 11812 208
add0 11637
law 11814
refl 11810
law 11816
subst 11813 11809 11637 11815 11817
addS 11637 0
law 11819
subst 11770 11810 11807 11818 11820
refl 11768
law 11822
subst 11808 11768 11807 11821 11823
= 10477 208
= 10476 1
* 7564 635
* 11771 564
= 11828 1
+ 635 4677
spec 11789 4677 11790
+ 11159 4677
* 51 564
+ 11833 4739
+ 1 4739
= 11834 11835
spec 56 635 2969
refl 11832
law 11838
subst 11836 11159 635 11837 11839
* 11771 1
+ 55 638
= 11841 11842
+ 51 5
* 11844 1
+ 55 59
= 11845 11846
all 11847
spec 80 51 2969
spec 11848 142 11849
spec 11843 635 11850
subst 11829 11832 11830 11840 11851
subst 11829 11830 11637 11831 11852
= 10476 5946
= 879 1
= 1 7578
= 7578 1
+ 142 0
s 11858
= 7219 208
add0 142
law 11861
refl 11859
law 11863
subst 11860 11858 142 11862 11864
addS 142 0
law 11866
subst 11857 11859 434 11865 11867
refl 7576
law 11869
subst 11856 7576 434 11868 11870
subst 11855 7576 7564 7581 11871
refl 10449
law 11873
subst 11854 434 7564 11872 11874
subst 11826 11827 11637 11853 11875
refl 10450
law 11877
subst 11825 10449 11637 11876 11878
subst 11767 11807 11768 11824 11879
subst 11767 11768 11638 11806 11880
refl 11764
law 11882
subst 11766 10450 11638 11881 11883
= 11496 10482
spec 11014 1 11015
refl 11492
law 11887
subst 11885 8 13 11886 11888
subst 11636 11764 11639 11884 11889
subst 11636 11639 11531 11763 11890
refl 11493
law 11892
subst 11635 11492 11531 11891 11893
subst 11526 11532 11524 11634 11894
subst 11525 11493 11524 11895 11893
+ 11521 11646
+ 5919 142
+ 11534 11898
+ 17 11899
+ 11900 11649
= 11901 1
+ 4289 11520
+ 11517 11903
+ 1 11904
+ 5 11905
+ 1387 11899
+ 11533 11907
+ 5 11908
+ 17 11909
= 11910 1
+ 5 11904
+ 1 11912
+ 17 11908
+ 5 11914
= 11915 8
= 11914 1
+ 5 11903
+ 11517 11918
+ 17 11907
+ 11533 11920
= 11921 11552
+ 17 11559
+ 1387 25
= 11923 11924
+ 5 128
= 11587 11926
all 11927
spec 34 5 2969
spec 11928 4289 11929
spec 11925 11520 11930
refl 11919
law 11932
subst 11922 11918 11522 11931 11933
+ 17 11552
+ 11533 25
= 11935 11936
spec 11928 11517 11929
spec 11937 11903 11938
subst 11917 11919 11523 11934 11939
refl 11913
law 11941
subst 11916 11912 11523 11940 11942
spec 11928 1 11929
spec 32 11904 11944
subst 11911 11913 11524 11943 11945
+ 11520 11646
+ 5 11947
+ 11899 11649
+ 17 11949
= 11950 25
= 11949 1
+ 4289 11519
+ 11517 11953
+ 1 11954
+ 11518 11955
+ 1387 11898
+ 11533 11957
+ 5 11958
+ 11534 11959
= 11960 1
+ 11518 11954
+ 1 11962
+ 11534 11958
+ 5 11964
= 11965 8
= 11964 1
+ 11518 11953
+ 11517 11968
+ 11534 11957
+ 11533 11970
= 11971 11552
+ 11534 11559
+ 11534 1
+ 1387 11974
= 11973 11975
+ 11572 1
+ 5 11977
= 11575 11978
all 11979
spec 34 11518 2969
spec 11980 4289 11981
spec 11976 11519 11982
refl 11969
law 11984
subst 11972 11968 11903 11983 11985
+ 11534 11552
+ 11533 11974
= 11987 11988
spec 11980 11517 11981
spec 11989 11953 11990
subst 11967 11969 11904 11986 11991
refl 11963
law 11993
subst 11966 11962 11904 11992 11994
+ 11534 8
+ 5 11974
= 11996 11997
spec 11980 1 11981
spec 11998 11954 11999
subst 11961 11963 11905 11995 12000
+ 11519 11646
+ 11518 12002
+ 11898 11649
+ 11534 12004
= 12005 11974
= 12004 1
+ 4289 127
+ 11517 12008
+ 1 12009
+ 2134 12010
+ 1387 142
+ 11533 12012
+ 5 12013
+ 5919 12014
= 12015 1
+ 2134 12009
+ 1 12017
+ 5919 12013
+ 5 12019
= 12020 8
= 12019 1
+ 2134 12008
+ 11517 12023
+ 5919 12012
+ 11533 12025
= 12026 11552
+ 5919 11559
+ 1387 11568
= 12028 12029
+ 5988 8
+ 5988 1
+ 5 12032
= 12031 12033
all 12034
spec 34 2134 2969
spec 12035 4289 12036
spec 12030 127 12037
refl 12024
law 12039
subst 12027 12023 11953 12038 12040
+ 5919 11552
+ 11533 11568
= 12042 12043
spec 12035 11517 12036
spec 12044 12008 12045
subst 12022 12024 11954 12041 12046
refl 12018
law 12048
subst 12021 12017 11954 12047 12049
+ 5919 8
+ 5 11568
= 12051 12052
spec 12035 1 12036
spec 12053 12009 12054
subst 12016 12018 11955 12050 12055
+ 127 11646
+ 2134 12057
+ 142 11649
+ 5919 12059
= 12060 11568
= 12059 1
+ 127 11645
+ 1 12063
+ 142 11648
+ 5 12065
= 12066 8
= 12065 1
+ 127 4289
+ 11517 12069
+ 142 1387
+ 11533 12071
= 12072 11552
spec 5928 4289 5929
refl 12070
law 12075
subst 12073 12069 12008 12074 12076
+ 142 11552
+ 11533 143
= 12078 12079
+ 635 8
+ 5 3443
= 12081 12082
all 12083
spec 34 127 2969
spec 12084 11517 12085
spec 12080 4289 12086
subst 12068 12070 12009 12077 12087
refl 12064
law 12089
subst 12067 12063 12009 12088 12090
spec 12084 1 12085
spec 7571 11645 12092
subst 12062 12064 12010 12091 12093
refl 12058
law 12095
subst 12061 12057 12010 12094 12096
+ 11898 1
+ 5919 143
= 12098 12099
+ 5988 5
+ 12101 1
= 12102 12031
all 12103
spec 23 2134 2969
spec 12104 127 12105
spec 12100 11646 12106
subst 12007 12058 12011 12097 12107
subst 12007 12011 11955 12056 12108
refl 12003
law 12110
subst 12006 12002 11955 12109 12111
+ 11899 1
+ 11534 12098
= 12113 12114
spec 11577 11519 11578
spec 12115 11646 12116
subst 11952 12003 11956 12112 12117
subst 11952 11956 11905 12001 12118
refl 11948
law 12120
subst 11951 11947 11905 12119 12121
+ 11900 1
+ 17 12113
= 12123 12124
spec 11589 11520 11590
spec 12125 11646 12126
subst 11902 11948 11906 12122 12127
subst 11902 11906 11524 11946 12128
+ 11521 11256
+ 11900 11509
= 12131 12123
= 11509 1
* 11638 1
* 11642 5
= 12135 1
* 11637 1
+ 55 12137
* 11641 5
+ 549 12139
= 12140 1
+ 1 12137
+ 5 12139
= 12143 8
= 12139 1
+ 4961 638
* 4739 5
+ 12147 1861
= 12148 1
+ 11517 638
+ 11533 1861
= 12151 11552
= 1863 5946
spec 66 635 2969
spec 12153 1 12154
refl 12150
law 12156
subst 12152 638 4289 12155 12157
+ 1 1861
= 12148 12159
= 12147 1
* 142 4289
* 635 1387
= 12163 1
* 4252 635
* 2134 1
* 5 638
= 12166 12167
spec 85 142 5031
spec 12168 635 12169
* 1618 635
* 636 564
= 12172 5946
spec 4910 1 4911
refl 12171
law 12175
subst 12173 1618 4252 12174 12176
= 1 12172
* 1861 1
* 564 59
= 12179 12180
all 12181
spec 86 142 2969
spec 12182 1 12183
spec 4946 635 12184
subst 12178 12171 12162 12185 12176
subst 12164 12171 12165 12177 12186
subst 12164 12165 11517 12170 12187
* 635 1861
= 12189 638
refl 4962
law 12191
subst 12190 638 4289 12155 12192
* 4739 1
* 635 1863
= 12194 12195
spec 12182 635 12183
spec 12196 1 12197
subst 12161 4962 12162 12193 12198
subst 12161 12162 11517 12188 12199
refl 12146
law 12201
subst 12160 4961 11517 12200 12202
subst 12149 12150 11645 12158 12203
* 11641 1
+ 12194 1863
= 12205 12206
* 11798 1
* 11571 1
+ 12209 59
= 12208 12210
all 12211
spec 80 4677 2969
spec 12212 635 12213
spec 12207 1 12214
subst 12145 12146 11645 12204 12215
refl 12142
law 12217
subst 12144 12137 11645 12216 12218
+ 1 12139
= 12140 12220
refl 12138
law 12222
subst 12221 55 1 4004 12223
subst 12141 12142 11646 12219 12224
* 11642 1
+ 55 12205
= 12226 12227
spec 11848 11637 11849
spec 12228 1 12229
subst 12136 12138 11646 12225 12230
= 11509 64
subst 12232 10450 11638 11881 11512
subst 12133 12134 11646 12231 12233
refl 12130
law 12235
subst 12132 11256 11646 12234 12236
+ 1 11509
= 11515 12238
= 11506 1
= 11506 5927
= 11505 1
= 11505 70
refl 11499
law 12244
subst 12243 10450 11638 11881 12245
subst 12242 11672 11528 11715 12246
refl 11500
law 12248
subst 12241 11499 11528 12247 12249
subst 12240 11555 11521 11593 12250
+ 11500 11256
refl 12252
law 12253
subst 12239 11500 11521 12251 12254
subst 11516 12130 11897 12237 12255
subst 11516 11897 11524 12129 12256
subst 11516 11524 11493 11896 12257
subst 11508 11256 17 11514 12258
subst 11498 11500 564 11504 12259
mp 11494 11495 12260
intro 12261
mp 11491 2969 12262
intro 12263
gen 12264
mp 11485 2969 12265
intro 12266
dne 12267
mp 11482 2969 12268
intro 12269
gen 12270
mp 1359 11477 12271
intro 12272
dne 12273
mp 2313 11471 12274
intro 12275
intro 12276
intro 12277
gen 12278
gen 12279
gen 12280
gen 12281
gen 12282
mp 2323 11464 12283
intro 12284
* 609 1644
+ 127 12286
= 12287 1
* 1 4634
* 127 127
* 17 12290
* 1 12291
+ 17 2850
+ 5 12293
+ 12292 12294
+ 5014 12295
+ 12289 12296
+ 64 12297
* 5 1644
+ 12299 127
* 12300 434
+ 12301 17
= 1 12302
= 12302 1
+ 12292 12293
+ 5014 12305
+ 12289 12306
+ 64 12307
+ 12308 5
* 5 2845
* 142 142
* 127 12311
* 5 12312
+ 127 4637
+ 12313 12314
+ 4914 12315
+ 12310 12316
+ 3795 12317
+ 12318 17
= 12319 1
+ 12307 5
+ 64 12321
+ 12317 17
+ 3795 12323
+ 3795 1
= 12324 12325
= 12323 1
+ 12306 5
+ 12289 12328
+ 12316 17
+ 12310 12330
+ 12310 1
= 12331 12332
= 12330 1
+ 12305 5
+ 5014 12335
+ 12315 17
+ 4914 12337
+ 4914 1
= 12338 12339
= 12337 1
+ 12293 5
+ 12292 12342
+ 12314 17
+ 12313 12344
+ 12313 1
= 12345 12346
= 12344 1
+ 5 2850
+ 17 12349
+ 127 25
+ 17 128
= 12351 12352
spec 7572 5 7573
spec 12353 2850 12354
+ 2850 5
+ 17 12356
+ 4637 17
+ 127 12358
= 12359 128
+ 4637 1
+ 1 4637
= 12361 12362
spec 15 2850 2969
spec 12363 5 12364
refl 12357
law 12366
subst 12360 12356 12349 12365 12367
+ 12314 1
+ 127 12361
= 12369 12370
spec 7591 2850 7592
spec 12371 5 12372
subst 12348 12357 12350 12368 12373
subst 12348 12350 12294 12355 12374
refl 12343
law 12376
subst 12347 12342 12294 12375 12377
+ 12315 1
+ 12313 12369
= 12379 12380
* 635 635
* 142 12382
* 17 12383
+ 12384 5
+ 12385 1
+ 12384 8
= 12386 12387
all 12388
spec 23 12292 2969
spec 12389 12293 12390
spec 12381 5 12391
subst 12341 12343 12295 12378 12392
refl 12336
law 12394
subst 12340 12335 12295 12393 12395
+ 12316 1
+ 4914 12379
= 12397 12398
* 17 4677
+ 12400 5
+ 12401 1
+ 12400 8
= 12402 12403
all 12404
spec 23 5014 2969
spec 12405 12305 12406
spec 12399 5 12407
subst 12334 12336 12296 12396 12408
refl 12329
law 12410
subst 12333 12328 12296 12409 12411
+ 12317 1
+ 12310 12397
= 12413 12414
* 17 2490
+ 12416 5
+ 12417 1
+ 12416 8
= 12418 12419
all 12420
spec 23 12289 2969
spec 12421 12306 12422
spec 12415 5 12423
subst 12327 12329 12297 12412 12424
refl 12322
law 12426
subst 12326 12321 12297 12425 12427
+ 12318 1
+ 3795 12413
= 12429 12430
+ 12356 1
+ 2850 8
= 12432 12433
all 12434
spec 23 64 2969
spec 12435 12307 12436
spec 12431 5 12437
subst 12320 12322 12298 12428 12438
= 12302 42
= 12301 1
+ 5014 17
+ 64 12442
* 12443 7511
+ 4914 127
+ 3795 12445
* 12446 7564
= 12447 1
+ 64 12289
+ 12449 12306
+ 3795 12310
+ 12451 1
+ 3795 12332
= 12452 12453
spec 12435 12289 12436
spec 12454 12306 12455
* 64 7511
* 12442 7511
+ 12457 12458
* 3795 7564
* 12445 7564
+ 12460 12461
= 12462 1
+ 12449 12458
+ 12451 12461
= 12465 12452
= 12461 1
+ 5014 12292
+ 12468 12293
+ 4914 12313
+ 12470 1
+ 4914 12346
= 12471 12472
spec 12405 12292 12406
spec 12473 12293 12474
* 5014 7511
* 17 7511
+ 12476 12477
* 4914 7564
* 127 7564
+ 12479 12480
= 12481 1
+ 12468 12477
+ 12470 12480
= 12484 12471
= 12480 1
+ 4443 2850
* 127 51
+ 12488 4637
= 12489 12362
refl 12487
law 12491
subst 12490 4443 17 4444 12492
* 127 298
+ 12488 330
= 12494 12495
* 142 8
+ 1616 1618
= 12497 12498
all 12499
spec 74 17 2969
spec 12500 51 12501
spec 12496 127 12502
subst 12486 12487 12293 12493 12503
refl 12483
law 12505
subst 12485 12477 12293 12504 12506
+ 1 12480
= 12481 12508
= 12479 1
* 5014 51
* 5014 127
+ 12511 12512
* 4914 51
* 4914 142
+ 12514 12515
= 12516 1
+ 5014 12512
+ 4914 12515
= 12519 12339
= 12515 1
* 2850 127
* 1 12522
* 4637 142
* 5 12524
= 12525 59
spec 5083 127 5084
refl 12523
law 12528
subst 12526 12522 12291 12527 12529
* 4914 1
* 5 5081
= 12531 12532
spec 85 2850 5031
spec 12533 127 12534
subst 12521 12523 12292 12530 12535
refl 12518
law 12537
subst 12520 12512 12292 12536 12538
+ 1 12515
= 12516 12540
spec 53 5014 2969
refl 12513
law 12543
subst 12541 12511 5014 12542 12544
subst 12517 12518 12468 12539 12545
* 4914 298
+ 12514 12531
= 12547 12548
* 12400 8
* 12400 5
* 12400 1
+ 12551 12552
= 12550 12553
all 12554
spec 74 5014 2969
spec 12555 51 12556
spec 12549 127 12557
subst 12510 12513 12468 12546 12558
refl 12478
law 12560
subst 12509 12476 12468 12559 12561
subst 12482 12483 12469 12507 12562
* 12445 1
+ 12531 330
= 12564 12565
* 12401 1
+ 12552 59
= 12567 12568
all 12569
spec 80 5014 2969
spec 12570 17 12571
spec 12566 7511 12572
subst 12467 12478 12469 12563 12573
subst 12467 12469 12306 12475 12574
refl 12464
law 12576
subst 12466 12458 12306 12575 12577
+ 1 12461
= 12462 12579
= 12460 1
* 64 51
* 64 127
+ 12582 12583
* 3795 51
* 3795 142
+ 12585 12586
= 12587 1
+ 64 12583
+ 3795 12586
= 12590 12325
* 3795 1
* 5 70
= 12592 12593
spec 85 5 5031
spec 12594 127 12595
refl 12589
law 12597
subst 12591 12583 12289 12596 12598
+ 1 12586
= 12587 12600
spec 53 64 2969
refl 12584
law 12603
subst 12601 12582 64 12602 12604
subst 12588 12589 12449 12599 12605
* 3795 298
+ 12585 12592
= 12607 12608
* 2850 8
* 2850 5
+ 12611 5053
= 12610 12612
all 12613
spec 74 64 2969
spec 12614 51 12615
spec 12609 127 12616
subst 12581 12584 12449 12606 12617
refl 12459
law 12619
subst 12580 12457 12449 12618 12620
subst 12463 12464 12450 12578 12621
* 12446 1
+ 12592 12564
= 12623 12624
* 12356 1
+ 5053 59
= 12626 12627
all 12628
spec 80 64 2969
spec 12629 12442 12630
spec 12625 7511 12631
subst 12448 12459 12450 12622 12632
subst 12448 12450 12308 12456 12633
* 12443 394
* 12446 434
= 12636 12623
= 434 1
spec 5928 51 5929
= 1 7576
= 7576 1
= 11859 208
add0 127
law 12643
refl 7543
law 12645
subst 12642 7293 127 12644 12646
addS 127 0
law 12648
subst 12641 7543 394 12647 12649
refl 7539
law 12651
subst 12640 7539 394 12650 12652
subst 12638 7539 7511 12639 12653
refl 12635
law 12655
subst 12637 394 7511 12654 12656
* 1 434
= 12301 12658
= 12300 1
+ 64 5014
+ 12661 17
+ 3795 4914
+ 12663 1
+ 3795 12339
= 12664 12665
spec 12435 5014 12436
spec 12666 17 12667
= 12300 7535
= 12299 1
* 1 12349
* 5 25
+ 3795 59
= 12672 12673
spec 73 5 11733
spec 12674 2850 12675
= 12299 59
= 1644 1
= 1644 42
refl 2292
law 12680
subst 12679 833 2850 5023 12681
subst 12678 12356 12349 12365 12682
refl 2295
law 12684
subst 12677 2292 12349 12683 12685
subst 12670 12671 12661 12676 12686
refl 2296
law 12688
subst 12669 2295 12661 12687 12689
subst 12660 12662 12443 12668 12690
refl 2297
law 12692
subst 12659 2296 12443 12691 12693
subst 12441 12635 12444 12657 12694
subst 12441 12444 12308 12634 12695
refl 2298
law 12697
subst 12440 2297 12308 12696 12698
subst 12304 12309 12298 12439 12699
subst 12303 2298 12298 12700 12698
+ 12292 12349
+ 5014 12702
+ 12289 12703
+ 64 12704
+ 17 12705
+ 17 4637
+ 12313 12707
+ 4914 12708
+ 12310 12709
+ 3795 12710
+ 127 12711
= 12712 1
+ 17 12704
+ 64 12714
+ 127 12710
+ 3795 12716
= 12717 12325
= 12716 1
+ 17 12703
+ 12289 12720
+ 127 12709
+ 12310 12722
= 12723 12332
= 12722 1
+ 17 12702
+ 5014 12726
+ 127 12708
+ 4914 12728
= 12729 12339
= 12728 1
+ 12292 12350
+ 127 12707
+ 12313 12733
= 12734 12346
refl 12732
law 12736
subst 12735 12350 12294 12355 12737
+ 127 12346
+ 12313 128
= 12739 12740
spec 7572 12292 7573
spec 12741 12349 12742
subst 12731 12732 12295 12738 12743
refl 12727
law 12745
subst 12730 12726 12295 12744 12746
+ 127 12339
+ 4914 128
= 12748 12749
spec 7572 5014 7573
spec 12750 12702 12751
subst 12725 12727 12296 12747 12752
refl 12721
law 12754
subst 12724 12720 12296 12753 12755
+ 127 12332
+ 12310 128
= 12757 12758
spec 7572 12289 7573
spec 12759 12703 12760
subst 12719 12721 12297 12756 12761
refl 12715
law 12763
subst 12718 12714 12297 12762 12764
+ 127 12325
+ 3795 128
= 12766 12767
spec 7572 64 7573
spec 12768 12704 12769
subst 12713 12715 12298 12765 12770
= 12287 128
= 12286 1
+ 1 2554
+ 51 12774
* 12775 12349
+ 5 4370
+ 51 12777
* 12778 12707
= 12779 1
+ 12289 12468
+ 64 12781
+ 12349 12782
+ 12310 12470
+ 3795 12784
+ 12707 12785
= 12786 1
+ 12292 2850
+ 5014 12788
+ 12289 12789
+ 64 12790
+ 5 12791
+ 12313 4637
+ 4914 12793
+ 12310 12794
+ 3795 12795
+ 17 12796
= 12797 1
+ 5 12790
+ 64 12799
+ 17 12795
+ 3795 12801
= 12802 12325
= 12801 1
+ 5 12789
+ 12289 12805
+ 17 12794
+ 12310 12807
= 12808 12332
= 12807 1
+ 5 12788
+ 5014 12811
+ 17 12793
+ 4914 12813
= 12814 12339
+ 17 12346
+ 12313 25
= 12816 12817
spec 11928 12292 11929
spec 12818 2850 12819
refl 12812
law 12821
subst 12815 12811 12702 12820 12822
+ 17 12339
+ 4914 25
= 12824 12825
spec 11928 5014 11929
spec 12826 12788 12827
subst 12810 12812 12703 12823 12828
refl 12806
law 12830
subst 12809 12805 12703 12829 12831
+ 17 12332
+ 12310 25
= 12833 12834
spec 11928 12289 11929
spec 12835 12789 12836
subst 12804 12806 12704 12832 12837
refl 12800
law 12839
subst 12803 12799 12704 12838 12840
+ 17 12325
+ 3795 25
= 12842 12843
spec 11928 64 11929
spec 12844 12790 12845
subst 12798 12800 12705 12841 12846
+ 2850 12782
+ 5 12848
+ 4637 12785
+ 17 12850
= 12851 25
= 12850 1
+ 2850 12781
+ 64 12854
+ 4637 12784
+ 3795 12856
= 12857 12325
= 12856 1
+ 2850 12468
+ 12289 12860
+ 4637 12470
+ 12310 12862
= 12863 12332
= 12862 1
+ 2850 12292
+ 5014 12866
+ 4637 12313
+ 4914 12868
= 12869 12339
spec 12363 12292 12364
refl 12867
law 12872
subst 12870 12866 12788 12871 12873
+ 4637 12339
+ 4914 12361
= 12875 12876
+ 4677 8
+ 4677 1
+ 5 12879
= 12878 12880
all 12881
spec 34 2850 2969
spec 12882 5014 12883
spec 12877 12292 12884
subst 12865 12867 12789 12874 12885
refl 12861
law 12887
subst 12864 12860 12789 12886 12888
+ 4637 12332
+ 12310 12361
= 12890 12891
spec 12882 12289 12883
spec 12892 12468 12893
subst 12859 12861 12790 12889 12894
refl 12855
law 12896
subst 12858 12854 12790 12895 12897
+ 4637 12325
+ 3795 12361
= 12899 12900
spec 12882 64 12883
spec 12901 12781 12902
subst 12853 12855 12791 12898 12903
refl 12849
law 12905
subst 12852 12848 12791 12904 12906
+ 12707 1
+ 17 12361
= 12908 12909
spec 11589 2850 11590
spec 12910 12782 12911
subst 12787 12849 12792 12907 12912
subst 12787 12792 12705 12847 12913
* 51 12349
* 12774 12349
+ 12915 12916
* 51 12707
* 12777 12707
+ 12918 12919
= 12920 1
+ 12349 12916
+ 12707 12919
= 12923 12908
= 12919 1
+ 12289 12292
+ 12661 12926
+ 12310 12313
+ 12663 12928
= 12929 1
+ 5014 12926
+ 64 12931
+ 4914 12928
+ 3795 12933
= 12934 12325
+ 4914 12332
+ 12310 12339
= 12936 12937
+ 12400 1
+ 5 12939
= 12403 12940
all 12941
spec 34 5014 2969
spec 12942 12289 12943
spec 12938 12292 12944
refl 12932
law 12946
subst 12935 12931 12781 12945 12947
spec 12666 12926 12667
subst 12930 12932 12782 12948 12949
* 2554 12349
+ 12671 12951
* 5 12707
* 4370 12707
+ 12953 12954
= 12955 1
+ 12661 12951
+ 12663 12954
= 12958 12664
= 12954 1
* 2554 5
* 2554 2850
+ 12961 12962
* 4370 17
* 4370 4637
+ 12964 12965
= 12966 1
+ 12289 12962
+ 12310 12965
= 12969 12332
= 12965 1
* 127 2850
* 1 12972
* 142 4637
* 5 12974
= 12975 59
= 12974 1
* 833 127
* 1171 142
= 12979 4252
refl 12978
law 12981
subst 12980 833 2850 5023 12982
= 1 12979
* 142 330
= 5001 12985
spec 4947 17 4948
spec 12986 127 12987
subst 12984 12978 12972 12988 12982
subst 12977 12978 12522 12983 12989
subst 12977 12522 12291 12527 12990
refl 12973
law 12992
subst 12976 12972 12291 12991 12993
spec 5030 2850 5032
subst 12971 12973 12292 12994 12995
refl 12968
law 12997
subst 12970 12962 12292 12996 12998
+ 1 12965
= 12966 13000
= 12964 1
* 1 163
* 5 161
= 13004 59
refl 13003
law 13006
subst 13005 163 4634 4937 13007
spec 5030 5 5032
subst 13002 13003 12289 13008 13009
refl 12963
law 13011
subst 13001 12961 12289 13010 13012
subst 12967 12968 12926 12999 13013
* 4370 25
+ 12964 5028
= 13015 13016
* 2840 8
* 2840 5
* 2840 1
+ 13019 13020
= 13018 13021
all 13022
spec 74 2554 2969
spec 13023 5 13024
spec 13017 2850 13025
subst 12960 12963 12926 13014 13026
refl 12957
law 13028
subst 12959 12951 12926 13027 13029
+ 1 12954
= 12955 13031
refl 12952
law 13033
subst 13032 12671 12661 12676 13034
subst 12956 12957 12927 13030 13035
* 12777 1
+ 59 5028
= 13037 13038
spec 79 2554 11759
spec 13039 12349 13040
subst 12925 12952 12927 13036 13041
subst 12925 12927 12782 12950 13042
refl 12922
law 13044
subst 12924 12916 12782 13043 13045
+ 1 12919
= 12920 13047
= 12918 1
* 51 2850
+ 549 13050
* 51 4637
+ 8237 13052
= 13053 1
+ 5 13050
+ 17 13052
= 13056 25
spec 56 2850 2969
refl 13055
law 13059
subst 13057 13050 2850 13058 13060
+ 1 13052
= 13053 13062
spec 56 5 2969
refl 13051
law 13065
subst 13063 549 5 13064 13066
subst 13054 13055 12349 13061 13067
* 51 25
+ 8237 55
= 13069 13070
* 51 8
+ 549 55
= 13072 13073
all 13074
spec 74 51 2969
spec 13075 5 13076
spec 13071 2850 13077
subst 13049 13051 12349 13068 13078
refl 12917
law 13080
subst 13048 12915 12349 13079 13081
subst 12921 12922 12783 13046 13082
* 12778 1
+ 55 13037
= 13084 13085
spec 11848 12774 11849
spec 13086 12349 13087
subst 12780 12917 12783 13083 13088
subst 12780 12783 12705 12914 13089
* 12775 2292
* 12778 1644
= 13092 13084
refl 13091
law 13094
subst 13093 2292 12349 12683 13095
* 1 1644
= 12286 13097
= 609 1
+ 12774 51
+ 12777 51
= 13101 1
+ 51 2554
+ 1 13103
+ 5 298
+ 51 8
= 13105 13106
spec 34 1 2969
spec 33 51 13108
spec 13107 2554 13109
+ 2554 51
+ 1 13111
+ 4370 51
+ 5 13113
= 13114 8
+ 4370 1
+ 1 4370
= 13116 13117
spec 15 2554 2969
spec 13118 51 13119
refl 13112
law 13121
subst 13115 13111 13103 13120 13122
+ 12777 1
+ 5 13116
= 13124 13125
spec 22 2554 11631
spec 13126 51 13127
subst 13102 13112 13104 13123 13128
subst 13102 13104 12775 13110 13129
s 12774
= 1 13101
+ 12774 0
s 13133
+ 12777 0
s 13135
= 13136 208
add0 12774
law 13138
refl 13134
law 13140
subst 13137 13133 12774 13139 13141
addS 12774 0
law 13143
subst 13102 13134 13131 13142 13144
refl 13100
law 13146
subst 13132 13100 13131 13145 13147
= 609 208
= 608 1
* 7511 1
* 7564 5
= 13152 1
+ 55 330
+ 549 1616
= 13155 1
+ 1 330
+ 5 1616
= 13158 8
refl 13157
law 13160
subst 13159 330 2554 5037 13161
+ 1 1616
= 13155 13163
refl 13154
law 13165
subst 13164 55 1 4004 13166
subst 13156 13157 12774 13162 13167
* 7564 1
+ 55 1618
= 13169 13170
spec 11848 127 11849
spec 13171 1 13172
subst 13153 13154 12774 13168 13173
= 608 64
refl 1308
law 13176
subst 13175 394 7511 12654 13177
subst 13150 13151 12774 13174 13178
refl 2291
law 13180
subst 13149 1308 12774 13179 13181
subst 13099 13131 13100 13148 13182
subst 13099 13100 12775 13130 13183
refl 2293
law 13185
subst 13098 2291 12775 13184 13186
subst 12773 13091 12776 13096 13187
subst 12773 12776 12705 13090 13188
refl 2294
law 13190
subst 12772 2293 12705 13189 13191
subst 12288 12706 12298 12771 13192
subst 12288 12298 2298 12701 13193
gen 13194
gen 13195
gen 13196
gen 13197
mp 2303 12285 13198
intro 13199
imp 1455 11041
all 13201
imp 13202 89
all 13203
imp 13204 89
imp 219 13205
all 13206
spec 13206 1 2969
spec 107 1 2969
mp 107 13208 13209
intro 13210
imp 1320 11041
all 13212
imp 13213 89
all 13214
imp 13215 89
imp 317 13216
imp 13206 13217
all 13218
= 7 0
imp 13220 89
all 13221
imp 13222 89
imp 13223 2281
all 13224
imp 13225 89
all 13226
imp 13227 89
imp 112 13228
ind 13206
* 6 127
s 13231
* 13232 1
* 570 0
s 13234
= 13233 13235
imp 13236 89
all 13237
imp 13238 89
imp 13223 13239
all 13240
spec 13226 0 2969
spec 196 1 2969
imp 112 201
imp 1386 13244
spec 5238 0 5239
spec 13245 1 13246
mp 13223 13247 2969
spec 112 1 2969
mp 112 13248 13249
mp 195 13243 13250
intro 13251
dne 13252
intro 13253
gen 13254
mp 13241 13242 13255
intro 13256
intro 13257
mp 13229 13230 13258
spec 10980 5 10981
mp 117 13260 10983
mp 317 13261 2969
mp 219 2969 13262
* 10477 17
s 13264
= 11051 13265
imp 13266 89
all 13267
imp 13268 89
imp 5219 13269
all 13270
imp 13271 89
all 13272
imp 13273 89
* 2241 5
= 13275 11257
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
all 13280
* 2339 5
= 13282 11269
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 1479 13289
imp 11195 13290
imp 10475 13291
imp 1831 13292
imp 3172 4308
imp 302 13294
all 13295
* 2416 5
s 11295
= 13297 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 317 13305
imp 3113 13306
imp 13296 13307
imp 3566 13308
all 13309
imp 992 4353
imp 302 13311
all 13312
* 2448 5
* 9744 1
s 13315
= 13314 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 317 13323
imp 2236 13324
imp 13313 13325
imp 3636 13326
all 13327
all 13328
spec 2257 127 2969
spec 13329 17 13330
spec 13310 17 13331
spec 13293 5 13332
mp 2225 13333 2969
mp 2232 13334 2969
spec 107 17 2969
mp 5116 13335 13336
mp 1769 13337 2969
= 7 879
imp 13339 89
all 13340
imp 13341 89
* 11400 17
s 13343
= 11432 13344
imp 13345 89
all 13346
imp 13347 89
imp 13342 13348
all 13349
imp 13350 89
all 13351
imp 13352 89
= 7 1033
imp 13354 89
all 13355
imp 13356 89
* 10730 1
* 10761 17
s 13359
= 13358 13360
imp 13361 89
all 13362
imp 13363 89
imp 13357 13364
all 13365
imp 13366 89
all 13367
imp 13368 89
* 142 13344
+ 13370 17
* 11400 13371
s 13372
= 11432 13373
imp 13374 89
all 13375
imp 13376 89
imp 13342 13377
all 13378
* 17 11257
+ 13380 1
spec 13367 13381 2969
* 2448 1
= 13383 5
imp 13384 89
all 13385
imp 13386 89
s 11509
* 11105 13388
* 127 13388
+ 13390 5
* 10477 13391
s 13392
= 1 13373
* 11400 1
s 13395
* 142 13396
+ 13397 1
* 11400 13398
s 13399
* 11402 13396
= 13400 13401
* 10761 1
s 13403
* 5 13404
+ 13405 1
* 10761 13406
s 13407
* 10761 5
s 13409
* 13410 13404
= 13408 13411
all 13412
spec 2268 10477 2969
spec 13413 127 13414
spec 13402 5 13415
refl 13393
law 13417
subst 13394 13393 13389 13416 13418
imp 3464 89
* 11402 13344
= 11432 13421
imp 13422 89
all 13423
imp 13424 89
* 10761 635
s 13426
= 13383 13427
imp 13428 89
all 13429
imp 13430 89
* 13427 5
= 13383 13432
imp 13433 89
all 13434
imp 13435 89
imp 13431 13436
= 11352 17
imp 13438 89
all 13439
imp 13440 89
= 11352 69
imp 13442 89
all 13443
imp 13444 89
imp 13441 13445
all 13446
* 208 564
s 13448
spec 2176 13449 2969
spec 13447 11105 13450
spec 13437 13388 13451
= 13358 13427
imp 13453 89
all 13454
imp 13455 89
imp 11429 13456
spec 13457 1 2969
spec 225 1 2969
spec 224 142 13459
spec 246 142 5220
mp 13342 13461 2969
mp 3117 13460 13462
mp 13420 13463 2969
mp 1652 13458 13464
mp 11436 13452 13465
mp 13425 2969 13466
intro 13467
* 10761 127
s 13469
* 13427 13470
= 13358 13471
imp 13472 89
all 13473
imp 13474 89
subst 261 1 142 2969 6275
* 1033 749
s 13477
* 13478 1
= 13479 5
imp 13480 89
all 13481
imp 13482 89
* 13388 11105
= 1 13421
* 11402 1
* 1 11402
= 13486 13487
spec 66 11105 2969
spec 13488 13388 13489
refl 13389
law 13491
subst 13485 13389 13484 13490 13492
* 9714 1
= 13494 13344
imp 13495 89
all 13496
imp 13497 89
= 13479 13470
imp 13499 89
all 13500
imp 13501 89
* 13470 5
= 13479 13503
imp 13504 89
all 13505
imp 13506 89
imp 13502 13507
* 3118 653
s 13509
* 13510 1
= 13511 17
imp 13512 89
all 13513
imp 13514 89
= 13511 69
imp 13516 89
all 13517
imp 13518 89
imp 13515 13519
all 13520
spec 2176 9685 2969
spec 13521 13388 13522
spec 13508 11105 13523
* 9685 17
= 13525 13388
spec 13496 17 2969
mp 13526 13527 2969
intro 13528
mp 13498 13524 13529
subst 13483 13484 13389 13493 13530
subst 13475 142 1 13476 13531
mp 13425 2969 13532
intro 13533
mp 13420 13468 13534
intro 13535
dne 13536
subst 13387 13389 13393 13419 13537
intro 13538
gen 13539
mp 13379 13382 13540
intro 13541
mp 13369 2969 13542
intro 13543
gen 13544
mp 13278 2969 13545
intro 13546
dne 13547
mp 13353 2969 13548
intro 13549
gen 13550
mp 13281 13338 13551
intro 13552
dne 13553
mp 13274 2969 13554
intro 13555
gen 13556
mp 13204 13263 13557
intro 13558
dne 13559
intro 13560
intro 13561
gen 13562
mp 13219 13259 13563
mp 13207 13211 13564
intro 13565
intro 13566
gen 13567
gen 13568
mp 2290 13200 13569
intro 13570
s 163
* 17 13572
+ 13573 5
* 127 13574
s 13575
= 13576 1
* 5 470
* 1 13578
+ 3801 3795
+ 13579 13580
+ 51 13581
s 833
* 13583 13572
= 1 13584
= 13584 1
+ 51 3795
+ 51 3801
* 13587 13588
+ 51 2850
+ 51 4634
* 13590 13591
= 13592 1
+ 13579 3795
+ 13588 13594
* 5 12291
+ 13596 2850
+ 13591 13597
= 13598 1
+ 3801 13594
+ 51 13600
+ 4634 13597
+ 51 13602
= 13603 298
+ 13596 1
+ 4634 13605
+ 4634 1
+ 13596 13607
= 13606 13608
+ 2845 8
+ 2845 1
+ 5 13611
= 13610 13612
all 13613
spec 34 3801 2969
spec 13614 13579 13615
spec 13609 3795 13616
refl 13601
law 13618
subst 13604 13600 13581 13617 13619
+ 13591 1
+ 51 13607
= 13621 13622
+ 11844 1
= 13624 13106
all 13625
spec 23 51 2969
spec 13626 3801 13627
spec 13623 13594 13628
subst 13599 13601 13582 13620 13629
* 51 13588
* 3795 13588
+ 13631 13632
* 51 13591
* 2850 13591
+ 13634 13635
= 13636 1
+ 13588 13632
+ 13591 13635
= 13639 13621
= 13635 1
+ 3795 13579
+ 2850 1
+ 1 2850
= 13643 13644
spec 15 3795 2969
spec 13645 13579 13646
* 3795 3801
+ 12585 13648
* 2850 51
* 2850 4634
+ 13650 13651
= 13652 1
+ 3795 13648
+ 2850 13651
= 13655 13643
= 13651 1
* 1 470
* 5 13658
* 5 12290
* 17 13660
= 13661 1
* 64 470
spec 12594 470 12595
* 59 470
* 69 12290
* 1 12290
= 13666 13667
refl 13665
law 13669
subst 13668 59 64 3804 13670
= 1 13666
spec 4929 1 4930
spec 84 470 13673
subst 13672 13665 13659 13674 13670
subst 13662 13665 13663 13671 13675
subst 13662 13663 13579 13664 13676
* 17 3801
* 5 13678
* 127 4634
* 17 13680
= 13681 70
= 13680 1
* 3801 17
spec 5060 17 5061
* 70 17
* 163 127
= 13687 2554
refl 13686
law 13689
subst 13688 70 3801 4532 13690
= 1 13687
spec 4928 17 5071
subst 13692 13686 13678 13693 13690
subst 13683 13686 13684 13691 13694
subst 13683 13684 13658 13685 13695
refl 13679
law 13697
subst 13682 13678 13658 13696 13698
spec 6065 3801 6066
subst 13657 13679 13659 13699 13700
subst 13657 13659 13579 13677 13701
refl 13654
law 13703
subst 13656 13648 13579 13702 13704
+ 1 13651
= 13652 13706
spec 53 3795 2969
refl 13649
law 13709
subst 13707 12585 3795 13708 13710
subst 13653 13654 13642 13705 13711
* 2850 298
+ 13650 5053
= 13713 13714
* 4637 8
+ 4916 5081
= 13716 13717
all 13718
spec 74 3795 2969
spec 13719 51 13720
spec 13715 3801 13721
subst 13641 13649 13642 13712 13722
subst 13641 13642 13594 13647 13723
refl 13638
law 13725
subst 13640 13632 13594 13724 13726
+ 1 13635
= 13636 13728
= 13634 1
* 51 3801
+ 350 13731
* 51 4634
+ 350 13733
= 13734 1
+ 51 13731
+ 51 13733
= 13737 298
spec 56 3801 2969
refl 13736
law 13740
subst 13738 13731 3801 13739 13741
+ 1 13733
= 13734 13743
spec 56 51 2969
refl 13732
law 13746
subst 13744 350 51 13745 13747
subst 13735 13736 13588 13742 13748
* 51 298
+ 350 55
= 13750 13751
spec 13075 51 13076
spec 13752 3801 13753
subst 13730 13732 13588 13749 13754
refl 13633
law 13756
subst 13729 13631 13588 13755 13757
subst 13637 13638 13595 13727 13758
* 13590 1
+ 55 5053
= 13760 13761
spec 11848 3795 11849
spec 13762 13588 13763
subst 13593 13633 13595 13759 13764
subst 13593 13595 13582 13630 13765
* 13587 2259
* 13590 13572
= 13768 13760
= 13572 1
+ 3801 51
+ 1 4634
= 13607 13772
spec 15 3801 2969
spec 13773 51 13774
s 3801
+ 4634 51
= 1 13777
= 13777 1
+ 3801 0
s 13780
+ 4634 0
s 13782
= 13783 208
add0 3801
law 13785
refl 13781
law 13787
subst 13784 13780 3801 13786 13788
addS 3801 0
law 13790
subst 13779 13781 13776 13789 13791
refl 13771
law 13793
subst 13778 13771 13776 13792 13794
= 13572 208
refl 2259
law 13797
subst 13796 70 3801 4532 13798
subst 13770 13776 13771 13795 13799
subst 13770 13771 13588 13775 13800
refl 13767
law 13802
subst 13769 2259 13588 13801 13803
* 1 13572
= 13584 13805
= 13583 1
+ 3795 51
spec 13645 51 13646
s 3795
+ 2850 51
= 1 13811
= 13811 1
+ 3795 0
s 13814
+ 2850 0
s 13816
= 13817 208
add0 3795
law 13819
refl 13815
law 13821
subst 13818 13814 3795 13820 13822
addS 3795 0
law 13824
subst 13813 13815 13810 13823 13825
refl 13808
law 13827
subst 13812 13808 13810 13826 13828
= 13583 208
refl 2264
law 13831
subst 13830 69 3795 6071 13832
subst 13807 13810 13808 13829 13833
subst 13807 13808 13587 13809 13834
refl 2265
law 13836
subst 13806 2264 13587 13835 13837
subst 13586 13767 13589 13804 13838
subst 13586 13589 13582 13766 13839
subst 13585 2265 13582 13840 13837
+ 13581 51
+ 4634 2850
+ 13596 13843
+ 13844 51
= 13845 1
+ 51 13580
+ 13579 13847
+ 13596 298
+ 51 13605
= 13849 13850
* 17 12312
+ 13852 8
+ 13852 1
+ 5 13854
= 13853 13855
all 13856
spec 34 13579 2969
spec 13857 51 13858
spec 13851 13580 13859
+ 13580 51
+ 13579 13861
+ 13843 51
+ 13596 13863
= 13864 13605
= 13863 1
+ 3801 13587
+ 4634 298
= 13868 13622
spec 13614 51 13615
spec 13869 3795 13870
+ 3801 13808
+ 4634 13811
= 13873 13607
refl 13872
law 13875
subst 13874 13808 13587 13809 13876
+ 13843 1
+ 4634 13643
= 13878 13879
+ 2845 5
+ 13881 1
= 13882 13610
all 13883
spec 23 3801 2969
spec 13884 3795 13885
spec 13880 51 13886
subst 13866 13872 13867 13877 13887
subst 13866 13867 13847 13871 13888
refl 13862
law 13890
subst 13865 13861 13847 13889 13891
+ 13844 1
+ 13596 13878
= 13893 13894
+ 13852 5
+ 13896 1
= 13897 13853
all 13898
spec 23 13579 2969
spec 13899 13580 13900
spec 13895 51 13901
subst 13846 13862 13848 13892 13902
subst 13846 13848 13582 13860 13903
s 13581
= 1 13845
+ 13581 0
s 13907
+ 13844 0
s 13909
= 13910 208
add0 13581
law 13912
refl 13908
law 13914
subst 13911 13907 13581 13913 13915
addS 13581 0
law 13917
subst 13846 13908 13905 13916 13918
refl 13842
law 13920
subst 13906 13842 13905 13919 13921
= 13576 208
= 13575 1
* 1 3795
+ 13925 5
+ 1 13926
* 17 13927
* 5 2850
+ 13929 17
+ 5 13930
* 127 13931
= 13932 1
* 17 13926
+ 70 13934
* 127 13930
+ 163 13936
= 13937 1
+ 3801 13934
+ 4634 13936
= 13940 13607
= 13936 1
* 17 13925
+ 13943 69
* 127 13929
+ 13945 833
= 13946 1
+ 13579 69
+ 13596 833
= 13949 13605
refl 13948
law 13951
subst 13950 69 3795 6071 13952
+ 1 833
= 13946 13954
= 13945 1
* 17 3795
* 1 13957
* 5 12972
= 13959 59
= 12972 1
* 3795 17
spec 6065 17 6066
* 69 17
= 12978 2554
refl 13964
law 13966
subst 13965 69 3795 6071 13967
= 1 12978
spec 6076 17 6077
subst 13969 13964 13957 13970 13967
subst 13961 13964 13962 13968 13971
subst 13961 13962 13578 13963 13972
refl 13958
law 13974
subst 13960 13957 13578 13973 13975
* 3801 3795
spec 5060 3795 5061
* 70 3795
* 163 2850
= 13980 5014
refl 13979
law 13982
subst 13981 70 3801 4532 13983
= 1 13980
spec 4928 3795 5071
subst 13985 13979 13943 13986 13983
subst 13956 13979 13977 13984 13987
subst 13956 13977 13958 13978 13988
subst 13956 13958 13579 13976 13989
refl 13944
law 13991
subst 13955 13943 13579 13990 13992
subst 13947 13948 13594 13953 13993
+ 13929 1
* 127 13995
+ 13945 330
= 13996 13997
spec 12500 13925 12501
spec 13998 5 13999
subst 13942 13944 13594 13994 14000
refl 13939
law 14002
subst 13941 13934 13594 14001 14003
+ 1 13936
= 13937 14005
refl 13935
law 14007
subst 14006 70 3801 4532 14008
subst 13938 13939 13600 14004 14009
spec 12500 1 12501
spec 11696 13926 14011
subst 13933 13935 13600 14010 14012
subst 13933 13600 13581 13617 14013
= 13575 330
= 13574 1
+ 13926 1
+ 13930 5
= 14018 1
+ 13925 13
+ 13929 8
+ 5 13995
= 14021 14022
* 17 4637
+ 14024 8
+ 14024 1
+ 5 14026
= 14025 14027
all 14028
spec 34 13925 2969
spec 14029 1 14030
spec 14023 5 14031
+ 13925 8
+ 13929 18
= 14034 13995
refl 14033
law 14036
subst 14035 8 13 11886 14037
+ 13930 1
+ 13929 25
= 14039 14040
+ 14024 5
+ 14042 1
= 14043 14025
all 14044
spec 23 13925 2969
spec 14045 5 14046
spec 14041 1 14047
subst 14019 14033 14020 14038 14048
subst 14019 14020 13927 14032 14049
= 13574 13
= 13573 1
* 5 13588
* 17 13591
= 14054 1
+ 5 13925
spec 11014 13925 11015
* 5 3801
+ 3948 14058
* 17 4634
+ 4443 14060
= 14061 1
+ 5 14058
+ 17 14060
= 14064 25
= 14060 1
* 64 17
spec 12594 17 12595
* 59 17
* 69 127
= 14070 2554
refl 14069
law 14072
subst 14071 59 64 3804 14073
= 1 14070
spec 84 17 13673
subst 14075 14069 14058 14076 14073
subst 14066 14069 14067 14074 14077
subst 14066 14067 13925 14068 14078
refl 14063
law 14080
subst 14065 14058 13925 14079 14081
+ 1 14060
= 14061 14083
refl 14059
law 14085
subst 14084 3948 5 3949 14086
subst 14062 14063 14056 14082 14087
spec 11712 3801 11713
subst 14055 14059 14056 14088 14089
subst 14055 14056 13926 14057 14090
= 13573 70
refl 2260
law 14093
subst 14092 2259 13588 13801 14094
subst 14052 14053 13926 14091 14095
refl 2261
law 14097
subst 14051 2260 13926 14096 14098
subst 14016 14017 13927 14050 14099
refl 2262
law 14101
subst 14015 2261 13927 14100 14102
subst 13924 13928 13581 14014 14103
refl 2263
law 14105
subst 13923 2262 13581 14104 14106
subst 13577 13905 13842 13922 14107
subst 13577 13842 13582 13904 14108
subst 13577 13582 2265 13841 14109
gen 14110
gen 14111
gen 14112
mp 2269 13571 14113
intro 14114
* 9058 5
* 9685 1
s 14117
= 14116 14118
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
= 58 635
imp 14126 89
all 14127
spec 10474 208 2969
spec 1438 1 2969
mp 1438 14129 14130
= 128 142
imp 14132 89
all 14133
imp 14134 89
spec 5227 127 5240
+ 208 5
= 14137 17
spec 1453 5 2969
+ 6 17
= 14140 1
+ 51 13
+ 183 5
= 1 14143
= 14143 1
+ 7509 5
= 14146 1
+ 51 18
= 14148 298
refl 13106
law 14150
subst 14149 8 13 11886 14151
+ 7509 1
+ 51 25
= 14153 14154
spec 13626 5 13627
spec 14155 1 14156
subst 14147 13106 14142 14152 14157
= 14143 13
= 183 1
+ 5 51
spec 11014 51 11015
= 1 7534
= 7534 1
+ 5 0
s 14165
= 7542 208
add0 5
law 14168
refl 14166
law 14170
subst 14167 14165 5 14169 14171
addS 5 0
law 14173
subst 14164 14166 6 14172 14174
refl 14161
law 14176
subst 14163 14161 6 14175 14177
subst 14160 14161 11844 14162 14178
refl 7
law 14180
subst 14159 6 11844 14179 14181
subst 14145 13624 14142 14158 14182
subst 14144 7 14142 14183 14181
+ 298 5
spec 13626 1 13627
spec 13625 5 14186
= 14140 42
= 6 1
+ 1 51
spec 15 1 2969
spec 14 51 14191
= 1 14161
= 14161 1
+ 1 0
s 14195
= 14166 208
add0 1
law 14198
refl 14196
law 14200
subst 14197 14195 1 14199 14201
addS 1 0
law 14203
subst 14194 14196 208 14202 14204
refl 14190
law 14206
subst 14193 14190 208 14205 14207
subst 14189 14190 298 14192 14208
refl 14137
law 14210
subst 14188 208 298 14209 14211
subst 14141 14185 14142 14187 14212
subst 14141 14142 7 14184 14213
subst 14141 7 17 2969 14214
mp 14138 14139 14215
intro 14216
mp 1455 14136 14217
mp 14135 14218 2969
mp 1479 14131 14219
* 10612 5
s 13494
= 14221 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
* 9058 1
* 9057 9057
* 9057 14231
s 14232
= 14230 14233
imp 14234 89
all 14235
= 298 9057
imp 14237 89
all 14238
imp 14239 89
spec 2213 2237 2969
= 298 608
imp 14242 89
all 14243
imp 14244 89
imp 302 14245
imp 11203 14246
spec 2168 183 2969
spec 14247 635 14248
mp 11199 14249 11234
mp 3566 14250 2969
mp 14240 14241 14251
* 879 749
s 14253
* 14254 5
s 13479
= 14255 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
* 434 17
* 434 10611
* 14264 14265
+ 14266 5
* 10612 14267
= 14268 14222
imp 14269 89
all 14270
imp 14271 89
* 394 9057
* 2917 14273
+ 14274 1
spec 14261 14275 2969
* 9058 14275
* 9685 14274
s 14278
= 14277 14279
spec 14270 14274 2969
= 14268 1
* 9058 14274
+ 14283 14230
* 10612 14266
+ 14285 14221
= 14286 1
+ 14283 14233
* 10611 10611
* 10611 14289
s 14290
+ 14285 14291
= 14292 1
* 2338 14274
s 14294
+ 14283 14295
* 9623 14266
s 14297
+ 14285 14298
= 14299 1
+ 9058 2338
* 14301 14274
s 14302
+ 10612 9623
* 14304 14266
s 14305
* 1 14266
s 14307
= 14306 14308
= 1 9714
= 9714 1
+ 394 183
* 14312 564
s 14313
+ 434 394
* 14315 584
s 14316
= 14317 1
+ 9057 2338
s 14319
= 1 14304
+ 10612 1
+ 10611 1
s 14323
= 14322 14324
spec 11 9057 2969
spec 14325 2338 14326
refl 14301
law 14328
subst 14321 14301 14320 14327 14329
= 14317 208
* 14315 1
+ 1292 1308
= 14332 14333
+ 879 5
* 14335 1
* 879 1
+ 14337 59
= 14336 14338
all 14339
spec 80 394 2969
spec 14340 183 14341
spec 14334 564 14342
refl 14314
law 14344
subst 14331 14313 14319 14343 14345
subst 14318 14320 14301 14330 14346
s 5939
= 9714 14348
+ 394 17
s 14350
= 1 14315
addS 394 17
law 14353
refl 14312
law 14355
subst 14352 14312 14351 14354 14356
= 879 208
+ 434 127
= 1 14359
refl 14350
law 14361
subst 14360 14350 142 2969 14362
refl 434
law 14364
subst 14358 142 14350 14363 14365
subst 11855 14351 14312 14357 14366
refl 9685
law 14368
subst 14349 434 14312 14367 14369
subst 14311 14314 14301 14347 14370
subst 14310 9685 14301 14371 14369
refl 14303
law 14373
subst 14309 14301 9685 14372 14374
+ 14283 14294
s 14376
+ 14285 14297
s 14378
= 14379 208
= 1 14305
* 14304 1
* 10612 1
* 9623 1
+ 14383 14384
= 14382 14385
+ 14254 5
* 14387 1
* 14254 1
+ 14389 59
= 14388 14390
all 14391
spec 80 9058 2969
spec 14392 2338 14393
spec 14386 14274 14394
refl 14302
law 14396
subst 14381 14302 14376 14395 14397
refl 14377
law 14399
subst 14380 14376 14302 14398 14400
addS 14283 14294
law 14402
subst 14300 14377 14303 14401 14403
subst 14300 14303 14279 14375 14404
+ 14285 208
= 14292 14406
= 1 14297
= 14297 1
* 183 2917
* 564 14273
* 14410 14411
* 584 14265
* 1 14413
= 14414 14290
* 394 14264
= 1 14416
= 14416 1
* 183 5
* 394 14419
* 394 17
* 434 14421
= 14422 1292
refl 14420
law 14424
subst 14423 14419 564 2969 14425
+ 13929 4634
+ 3795 14427
+ 5 14428
= 1 14422
= 14422 1
+ 5 3795
* 7511 14432
* 7564 12293
= 14434 1
+ 14432 14427
+ 12293 1
+ 17 13643
= 14437 14438
spec 11589 3795 11590
spec 14439 14427 14440
* 51 14432
* 127 14432
+ 14442 14443
* 51 12293
* 142 12293
+ 14445 14446
= 14447 1
+ 14432 14443
+ 12293 14446
= 14450 14437
= 14446 1
+ 4634 13929
+ 1 2845
= 13611 14454
spec 15 4634 2969
spec 14455 13929 14456
* 127 3795
+ 163 14458
* 142 2850
+ 161 14460
= 14461 1
+ 4634 14458
+ 2845 14460
= 14464 13611
= 14460 1
* 5 833
* 17 1171
= 14468 70
refl 14467
law 14470
subst 14469 833 2850 5023 14471
* 4634 17
spec 4925 17 4931
* 163 17
* 161 127
= 14476 2554
refl 14475
law 14478
subst 14477 163 4634 4937 14479
= 1 14476
spec 4943 17 4949
subst 14481 14475 14458 14482 14479
subst 14466 14475 14473 14480 14483
subst 14466 14473 14467 14474 14484
subst 14466 14467 13929 14472 14485
refl 14463
law 14487
subst 14465 14458 13929 14486 14488
+ 1 14460
= 14461 14490
refl 14459
law 14492
subst 14491 163 4634 4937 14493
subst 14462 14463 14453 14489 14494
* 142 25
+ 161 1618
= 14496 14497
* 635 8
+ 636 638
= 14499 14500
all 14501
spec 74 127 2969
spec 14502 5 14503
spec 14498 3795 14504
subst 14452 14459 14453 14495 14505
subst 14452 14453 14427 14457 14506
refl 14449
law 14508
subst 14451 14443 14427 14507 14509
+ 1 14446
= 14447 14511
= 14445 1
* 51 3795
+ 549 14514
+ 8237 13050
= 14516 1
+ 5 14514
+ 17 13050
= 14519 25
spec 56 3795 2969
refl 14518
law 14522
subst 14520 14514 3795 14521 14523
+ 1 13050
= 14516 14525
refl 14515
law 14527
subst 14526 549 5 13064 14528
subst 14517 14518 14432 14524 14529
spec 13071 3795 13077
subst 14513 14515 14432 14530 14531
refl 14444
law 14533
subst 14512 14442 14432 14532 14534
subst 14448 14449 14436 14510 14535
spec 13171 14432 13172
subst 14435 14444 14436 14536 14537
subst 14435 14436 14429 14441 14538
* 7511 14419
* 7564 14421
= 14541 13169
= 14421 1
* 7509 5
* 7511 17
= 14545 1
+ 549 69
+ 8237 833
= 14548 1
+ 5 69
+ 17 833
= 14551 25
refl 14550
law 14553
subst 14552 69 3795 6071 14554
= 14548 13954
refl 14547
law 14557
subst 14556 549 5 13064 14558
subst 14549 14550 14432 14555 14559
= 13151 13154
spec 11848 17 11849
spec 14561 5 14562
subst 14546 14547 14432 14560 14563
= 14421 3801
refl 14419
law 14566
subst 14565 183 7509 7554 14567
subst 14543 14544 14432 14564 14568
refl 14540
law 14570
subst 14542 14419 14432 14569 14571
* 1 14421
= 14422 14573
subst 14574 394 7511 12654 14425
subst 14431 14540 14433 14572 14575
subst 14431 14433 14429 14539 14576
subst 14430 14420 14429 14577 14425
+ 5 4634
* 7509 14579
+ 17 2845
* 7511 14581
= 14582 1
+ 3795 13929
+ 14579 14584
+ 2850 14024
+ 14581 14586
= 14587 1
+ 4634 14584
+ 5 14589
+ 2845 14586
+ 17 14591
= 14592 25
= 14591 1
+ 3795 14453
+ 2845 14024
+ 2850 14596
= 14597 13643
refl 14595
law 14599
subst 14598 14453 14427 14457 14600
+ 2845 13643
+ 2850 13611
= 14602 14603
+ 2490 8
+ 2490 1
+ 5 14606
= 14605 14607
all 14608
spec 34 4634 2969
spec 14609 3795 14610
spec 14604 13929 14611
subst 14594 14595 14428 14601 14612
refl 14590
law 14614
subst 14593 14589 14428 14613 14615
+ 14581 1
+ 17 13611
= 14617 14618
spec 11589 4634 11590
spec 14619 14584 14620
subst 14588 14590 14429 14616 14621
* 51 14579
* 17 14579
+ 14623 14624
* 51 14581
* 127 14581
+ 14626 14627
= 14628 1
+ 14579 14624
+ 14581 14627
= 14631 14617
= 14627 1
+ 69 14060
* 127 2845
+ 833 14635
= 14636 1
+ 3795 14060
+ 2850 14635
= 14639 13643
= 14635 1
* 3795 127
spec 6065 127 6066
* 833 142
= 14644 4252
refl 14070
law 14646
subst 14645 69 3795 6071 14647
= 1 14644
spec 6076 127 6077
subst 14649 14070 14060 14650 14647
subst 14641 14070 14642 14648 14651
subst 14641 14642 13929 14643 14652
refl 14638
law 14654
subst 14640 14060 13929 14653 14655
+ 1 14635
= 14636 14657
refl 14634
law 14659
subst 14658 69 3795 6071 14660
subst 14637 14638 14584 14656 14661
* 127 25
+ 833 330
= 14663 14664
spec 12500 5 12501
spec 14665 4634 14666
subst 14633 14634 14584 14662 14667
refl 14630
law 14669
subst 14632 14624 14584 14668 14670
+ 1 14627
= 14628 14672
= 14626 1
+ 549 13733
* 51 2845
+ 8237 14676
= 14677 1
+ 5 13733
+ 17 14676
= 14680 25
spec 56 4634 2969
refl 14679
law 14683
subst 14681 13733 4634 14682 14684
+ 1 14676
= 14677 14686
refl 14675
law 14688
subst 14687 549 5 13064 14689
subst 14678 14679 14579 14685 14690
spec 13071 4634 13077
subst 14674 14675 14579 14691 14692
refl 14625
law 14694
subst 14673 14623 14579 14693 14695
subst 14629 14630 14585 14671 14696
spec 14561 14579 14562
subst 14583 14625 14585 14697 14698
subst 14583 14585 14429 14622 14699
* 7509 2917
* 7511 14264
= 14702 13151
= 14264 1
* 7511 5
* 7564 17
= 14706 1
+ 549 163
+ 8237 161
= 14709 1
+ 5 163
+ 17 161
= 14712 25
refl 14711
law 14714
subst 14713 163 4634 4937 14715
+ 1 161
= 14709 14717
refl 14708
law 14719
subst 14718 549 5 13064 14720
subst 14710 14711 14579 14716 14721
spec 13171 5 13172
subst 14707 14708 14579 14722 14723
= 14264 3801
refl 2917
law 14726
subst 14725 394 7511 12654 14727
subst 14704 14705 14579 14724 14728
refl 14701
law 14730
subst 14703 2917 14579 14729 14731
* 1 14264
= 14416 14733
refl 14410
law 14735
subst 14734 183 7509 7554 14736
subst 14418 14701 14580 14732 14737
subst 14418 14580 14429 14700 14738
subst 14418 14429 14420 14578 14739
subst 14418 14420 9057 14426 14740
subst 14417 14410 9057 14741 14736
* 10611 1
= 14743 14290
= 1 14413
= 14413 1
* 564 394
* 14747 9057
* 584 434
* 14749 10611
* 1 10611
= 14750 14751
spec 5940 394 5941
refl 14748
law 14754
subst 14752 14747 9057 14753 14755
= 1 14750
* 14749 1
* 584 1292
= 14758 14759
spec 5967 394 5968
spec 14760 9057 14761
subst 14757 14748 14411 14762 14755
subst 14746 14748 14231 14756 14763
refl 14411
law 14765
subst 14745 14411 14231 14764 14766
refl 14232
law 14768
subst 14744 14231 14411 14767 14769
subst 14415 9057 14410 14742 14770
* 14264 1
* 9623 14772
* 14416 686
= 14773 14774
* 9669 59
* 608 752
= 14776 14777
all 14778
* 8151 59
* 880 70
= 14780 14781
all 14782
all 14783
spec 2220 183 2969
spec 14784 564 14785
spec 14779 2917 14786
spec 14775 14273 14787
subst 14409 14412 14232 14771 14788
refl 14294
law 14790
subst 14408 14294 14232 14789 14791
refl 14288
law 14793
subst 14407 14232 14294 14792 14794
subst 14293 14296 14279 14405 14795
+ 14285 1
= 14286 14797
refl 14284
law 14799
subst 14798 14230 14233 2969 14800
subst 14287 14288 14279 14796 14801
+ 14266 1
* 10612 14803
+ 14285 14383
= 14804 14805
* 14254 8
+ 14255 14389
= 14807 14808
all 14809
spec 74 9058 2969
spec 14810 14274 14811
spec 14806 1 14812
subst 14282 14284 14279 14802 14813
mp 14280 14281 14814
intro 14815
mp 14272 14276 14816
intro 14817
mp 14263 2969 14818
intro 14819
gen 14820
mp 14236 14252 14821
intro 14822
dne 14823
mp 14229 2969 14824
intro 14825
gen 14826
mp 14128 14220 14827
intro 14828
dne 14829
mp 14125 2969 14830
intro 14831
gen 14832
mp 316 2969 14833
intro 14834
dne 14835
intro 14836
intro 14837
intro 14838
intro 14839
gen 14840
gen 14841
gen 14842
gen 14843
mp 2258 14115 14844
intro 14845
* 1171 69
= 14847 1
* 127 83
* 127 69
* 142 14850
= 14851 1
* 127 12593
* 161 163
= 1 14854
spec 4943 70 4949
refl 2216
law 14857
subst 14855 2216 14853 14856 14858
= 14851 1618
= 14850 1
* 17 163
= 1 14862
= 14862 1
= 14862 70
refl 12593
law 14866
subst 14865 70 3801 4532 14867
subst 14864 14058 13925 14079 14868
subst 14863 12593 13925 14869 14867
* 17 64
= 14458 1
* 1 69
= 14467 59
refl 14873
law 14875
subst 14874 69 3795 6071 14876
* 3801 5
spec 5060 5 5061
* 70 5
= 14475 3801
refl 14880
law 14882
subst 14881 70 3801 4532 14883
= 1 14475
spec 4928 5 5071
subst 14885 14880 14871 14886 14883
subst 14872 14880 14878 14884 14887
subst 14872 14878 14873 14879 14888
subst 14872 14873 13925 14877 14889
= 14850 330
refl 83
law 14892
subst 14891 59 64 3804 14893
subst 14861 14871 13925 14890 14894
subst 14861 13925 12593 14870 14895
refl 14849
law 14897
subst 14860 83 12593 14896 14898
subst 14852 14853 2216 14859 14899
spec 12986 59 12987
subst 14848 14849 2216 14900 14901
gen 14902
gen 14903
gen 14904
gen 14905
mp 2221 14846 14906
intro 14907
spec 1433 1 2969
mp 302 14909 2969
* 183 1
* 17 470
s 14912
= 14911 14913
imp 14914 89
all 14915
imp 14916 89
s 59
* 6 14918
= 14919 2208
spec 14915 14918 2969
s 64
* 208 14922
* 1 1
* 1 14924
s 14925
= 14923 14926
subst 515 5 208 2969 4857
* 6 5
s 14929
* 9303 14930
= 14931 1
+ 14924 14925
+ 14924 14933
+ 14924 14934
+ 1 14935
+ 1 14936
+ 1 14937
+ 51 14938
+ 51 14939
* 208 208
* 208 14941
s 14942
* 6 368
s 14944
= 1 14945
= 14945 1
+ 14939 51
+ 365 2207
+ 365 14949
+ 365 14950
+ 5 14951
+ 5 14952
+ 5 14953
+ 51 14954
+ 14955 51
= 14956 1
+ 14938 51
+ 51 14958
+ 14954 51
+ 51 14960
= 14961 298
= 14960 1
+ 51 14937
+ 1 14964
spec 13107 14937 13109
+ 14937 51
+ 1 14967
+ 14953 51
+ 5 14969
= 14970 8
= 14969 1
+ 51 14936
+ 1 14973
spec 13107 14936 13109
+ 14936 51
+ 1 14976
+ 14952 51
+ 5 14978
= 14979 8
= 14978 1
+ 51 14935
+ 1 14982
spec 13107 14935 13109
+ 14935 51
+ 1 14985
+ 14951 51
+ 5 14987
= 14988 8
= 14987 1
+ 51 14934
+ 14924 14991
+ 365 298
+ 51 374
= 14993 14994
+ 470 8
+ 5 471
= 14996 14997
all 14998
spec 34 14924 2969
spec 14999 51 15000
spec 14995 14934 15001
+ 14934 51
+ 14924 15003
+ 14950 51
+ 365 15005
= 15006 374
= 15005 1
+ 51 14933
+ 14924 15009
spec 14995 14933 15001
+ 14933 51
+ 14924 15012
+ 14949 51
+ 365 15014
= 15015 374
= 15014 1
+ 51 14925
+ 14924 15018
spec 14995 14925 15001
+ 14925 51
+ 14924 15021
+ 2207 51
+ 365 15023
= 15024 374
+ 2207 1
+ 1 2207
= 15026 15027
spec 15 14925 2969
spec 15028 51 15029
refl 15022
law 15031
subst 15025 15021 15018 15030 15032
+ 14949 1
+ 365 15026
= 15034 15035
+ 470 5
+ 15037 1
= 15038 14996
all 15039
spec 23 14924 2969
spec 15040 14925 15041
spec 15036 51 15042
subst 15017 15022 15019 15033 15043
subst 15017 15019 15009 15020 15044
refl 15013
law 15046
subst 15016 15012 15009 15045 15047
+ 14950 1
+ 365 15034
= 15049 15050
spec 15040 14933 15041
spec 15051 51 15052
subst 15008 15013 15010 15048 15053
subst 15008 15010 14991 15011 15054
refl 15004
law 15056
subst 15007 15003 14991 15055 15057
+ 14951 1
+ 365 15049
= 15059 15060
spec 15040 14934 15041
spec 15061 51 15062
subst 14990 15004 14992 15058 15063
subst 14990 14992 14982 15002 15064
refl 14986
law 15066
subst 14989 14985 14982 15065 15067
+ 14952 1
+ 5 15059
= 15069 15070
spec 22 14935 11631
spec 15071 51 15072
subst 14981 14986 14983 15068 15073
subst 14981 14983 14973 14984 15074
refl 14977
law 15076
subst 14980 14976 14973 15075 15077
+ 14953 1
+ 5 15069
= 15079 15080
spec 22 14936 11631
spec 15081 51 15082
subst 14972 14977 14974 15078 15083
subst 14972 14974 14964 14975 15084
refl 14968
law 15086
subst 14971 14967 14964 15085 15087
+ 14954 1
+ 5 15079
= 15089 15090
spec 22 14937 11631
spec 15091 51 15092
subst 14963 14968 14965 15088 15093
subst 14963 14965 14939 14966 15094
refl 14959
law 15096
subst 14962 14958 14939 15095 15097
+ 14955 1
+ 51 15089
= 15099 15100
spec 13626 14938 13627
spec 15101 51 15102
subst 14957 14959 14940 15098 15103
s 14939
= 1 14956
+ 14939 0
s 15107
+ 14955 0
s 15109
= 15110 208
add0 14939
law 15112
refl 15108
law 15114
subst 15111 15107 14939 15113 15115
addS 14939 0
law 15117
subst 14957 15108 15105 15116 15118
refl 14948
law 15120
subst 15106 14948 15105 15119 15121
= 14945 208
= 14944 1
+ 1 14924
+ 1 15125
+ 51 15126
* 298 15127
+ 5 365
+ 5 15129
+ 51 15130
* 11844 15131
= 15132 1
+ 1 14934
+ 15127 15134
+ 5 14950
+ 15131 15136
= 15137 1
+ 15126 15134
+ 51 15139
+ 15130 15136
+ 51 15141
= 15142 298
= 15141 1
+ 15125 15134
+ 1 15145
+ 15129 15136
+ 5 15147
= 15148 8
= 15147 1
+ 14924 15134
+ 1 15151
+ 365 15136
+ 5 15153
= 15154 8
+ 365 8
+ 5 374
= 15156 15157
spec 14999 1 15000
spec 15158 14934 15159
refl 15152
law 15161
subst 15155 15151 14936 15160 15162
+ 15129 1
= 15164 15157
spec 22 14924 11631
spec 15165 15134 15166
subst 15150 15152 14937 15163 15167
refl 15146
law 15169
subst 15149 15145 14937 15168 15170
+ 15130 1
+ 5 15164
= 15172 15173
spec 22 15125 11631
spec 15174 15134 15175
subst 15144 15146 14938 15171 15176
refl 15140
law 15178
subst 15143 15139 14938 15177 15179
+ 15131 1
+ 51 15172
= 15181 15182
spec 13626 15126 13627
spec 15183 15134 15184
subst 15138 15140 14939 15180 15185
* 51 15127
* 1 15127
+ 15187 15188
* 51 15131
* 5 15131
+ 15190 15191
= 15192 1
+ 15127 15188
+ 15131 15191
= 15195 15181
= 15191 1
* 1 15126
+ 52 15198
* 5 15130
+ 3948 15200
= 15201 1
+ 1 15198
+ 5 15200
= 15204 8
= 15200 1
* 1 15125
+ 14924 15207
* 5 15129
+ 365 15209
= 15210 374
* 5 8
+ 365 59
= 15212 15213
spec 73 1 11733
spec 15214 14924 15215
refl 15208
law 15217
subst 15211 15207 14933 15216 15218
spec 15214 15125 15215
subst 15206 15208 14934 15219 15220
refl 15203
law 15222
subst 15205 15198 14934 15221 15223
+ 1 15200
= 15201 15225
refl 15199
law 15227
subst 15226 52 1 11741 15228
subst 15202 15203 15134 15224 15229
spec 11748 15126 11749
subst 15197 15199 15134 15230 15231
refl 15194
law 15233
subst 15196 15188 15134 15232 15234
+ 1 15191
= 15192 15236
= 15190 1
* 51 15126
+ 350 15239
* 51 15130
+ 350 15241
= 15242 1
+ 51 15239
+ 51 15241
= 15245 298
= 15241 1
* 51 15125
+ 55 15248
* 51 15129
+ 549 15250
= 15251 1
+ 1 15248
+ 5 15250
= 15254 8
= 15250 1
* 51 14924
+ 55 15257
* 51 365
+ 549 15259
= 15260 1
+ 1 15257
+ 5 15259
= 15263 8
spec 56 14924 2969
refl 15262
law 15266
subst 15264 15257 14924 15265 15267
+ 1 15259
= 15260 15269
refl 15258
law 15271
subst 15270 55 1 4004 15272
subst 15261 15262 15125 15268 15273
spec 13075 1 13076
spec 13074 14924 15275
subst 15256 15258 15125 15274 15276
refl 15253
law 15278
subst 15255 15248 15125 15277 15279
+ 1 15250
= 15251 15281
refl 15249
law 15283
subst 15282 55 1 4004 15284
subst 15252 15253 15126 15280 15285
spec 13074 15125 15275
subst 15247 15249 15126 15286 15287
refl 15244
law 15289
subst 15246 15239 15126 15288 15290
+ 1 15241
= 15242 15292
refl 15240
law 15294
subst 15293 350 51 13745 15295
subst 15243 15244 15127 15291 15296
spec 13752 15126 13753
subst 15238 15240 15127 15297 15298
refl 15189
law 15300
subst 15237 15187 15127 15299 15301
subst 15193 15194 15135 15235 15302
spec 11848 1 11849
spec 11847 15127 15304
subst 15133 15189 15135 15303 15305
subst 15133 15135 14939 15186 15306
* 298 14941
* 11844 368
= 15309 11845
= 368 1
* 298 298
* 11844 11844
= 15313 1
+ 298 15125
spec 13625 15125 14186
* 1 298
+ 13750 15317
* 51 11844
* 5 11844
+ 15319 15320
= 15321 1
+ 298 15317
+ 11844 15320
= 15324 13624
= 15320 1
+ 52 14924
+ 3948 365
+ 1 365
= 15328 15329
refl 15327
law 15331
subst 15330 52 1 11741 15332
spec 11748 1 11749
subst 15326 15327 15125 15333 15334
refl 15323
law 15336
subst 15325 15317 15125 15335 15337
+ 1 15320
= 15321 15339
= 15319 1
+ 350 549
= 15342 1
+ 51 55
+ 51 549
= 15345 298
refl 15344
law 15347
subst 15346 55 1 4004 15348
+ 1 549
= 15342 15350
refl 13751
law 15352
subst 15351 350 51 13745 15353
subst 15343 15344 298 15349 15354
spec 13752 1 13753
subst 15341 13751 298 15355 15356
refl 15318
law 15358
subst 15340 13750 298 15357 15359
subst 15322 15323 15315 15338 15360
spec 11847 298 15304
subst 15314 15318 15315 15361 15362
subst 15314 15315 15127 15316 15363
* 298 208
* 11844 6
= 15366 11845
refl 15365
law 15368
subst 15367 208 298 14209 15369
* 1 6
= 368 15371
refl 14941
law 15373
subst 15372 208 298 14209 15374
subst 15311 15365 15312 15370 15375
subst 15311 15312 15127 15364 15376
refl 15308
law 15378
subst 15310 14941 15127 15377 15379
* 1 368
= 14944 15381
refl 14942
law 15383
subst 15382 208 298 14209 15384
subst 15124 15308 15128 15380 15385
subst 15124 15128 14939 15307 15386
refl 14943
law 15388
subst 15123 14942 14939 15387 15389
subst 14947 15105 14948 15122 15390
subst 14947 14948 14940 15104 15391
subst 14946 14943 14940 15392 15389
+ 51 298
+ 51 15125
* 15394 15395
+ 51 11844
+ 51 15129
* 15397 15398
= 15399 1
+ 1 15134
+ 51 15401
+ 15395 15402
+ 5 15136
+ 51 15404
+ 15398 15405
= 15406 1
+ 15125 15402
+ 51 15408
+ 15129 15405
+ 51 15410
= 15411 298
= 15410 1
+ 14924 15402
+ 1 15414
+ 365 15405
+ 5 15416
= 15417 8
= 15416 1
+ 14924 15401
+ 51 15420
+ 365 15404
+ 51 15422
= 15423 298
= 15422 1
spec 15158 15134 15159
subst 15425 15152 14937 15163 15426
refl 15421
law 15428
subst 15424 15420 14937 15427 15429
spec 14995 15401 15001
subst 15419 15421 14964 15430 15431
refl 15415
law 15433
subst 15418 15414 14964 15432 15434
spec 15165 15402 15166
subst 15413 15415 14965 15435 15436
subst 15413 14965 14939 14966 15437
refl 15409
law 15439
subst 15412 15408 14939 15438 15440
+ 15398 1
+ 51 15164
= 15442 15443
spec 13626 15125 13627
spec 15444 15402 15445
subst 15407 15409 14940 15441 15446
* 51 15395
* 298 15395
+ 15448 15449
* 51 15398
* 11844 15398
+ 15451 15452
= 15453 1
+ 15395 15449
+ 15398 15452
= 15456 15442
= 15452 1
+ 1 14933
+ 15395 15459
+ 5 14949
+ 15398 15461
= 15462 1
+ 15125 15459
+ 51 15464
+ 15129 15461
+ 51 15466
= 15467 298
= 15466 1
+ 14924 15459
+ 1 15470
+ 365 15461
+ 5 15472
= 15473 8
spec 15158 14933 15159
refl 15471
law 15476
subst 15474 15470 15134 15475 15477
spec 15165 15459 15166
subst 15469 15471 15401 15478 15479
refl 15465
law 15481
subst 15468 15464 15401 15480 15482
spec 15444 15459 15445
subst 15463 15465 15402 15483 15484
* 1 15395
+ 15448 15486
* 5 15398
+ 15451 15488
= 15489 1
+ 15395 15486
+ 15398 15488
= 15492 15442
= 15488 1
+ 52 15207
+ 3948 15209
= 15496 1
+ 1 15207
+ 5 15209
= 15499 8
refl 15498
law 15501
subst 15500 15207 14933 15216 15502
+ 1 15209
= 15496 15504
refl 15495
law 15506
subst 15505 52 1 11741 15507
subst 15497 15498 15459 15503 15508
spec 11748 15125 11749
subst 15494 15495 15459 15509 15510
refl 15491
law 15512
subst 15493 15486 15459 15511 15513
+ 1 15488
= 15489 15515
= 15451 1
+ 350 15248
+ 350 15250
= 15519 1
+ 51 15248
+ 51 15250
= 15522 298
refl 15521
law 15524
subst 15523 15248 15125 15277 15525
= 15519 15281
refl 15518
law 15528
subst 15527 350 51 13745 15529
subst 15520 15521 15395 15526 15530
spec 13752 15125 13753
subst 15517 15518 15395 15531 15532
refl 15487
law 15534
subst 15516 15448 15395 15533 15535
subst 15490 15491 15460 15514 15536
spec 11847 15395 15304
subst 15458 15487 15460 15537 15538
subst 15458 15460 15402 15485 15539
refl 15455
law 15541
subst 15457 15449 15402 15540 15542
+ 1 15452
= 15453 15544
refl 15450
law 15546
subst 15545 15448 15395 15533 15547
subst 15454 15455 15403 15543 15548
* 15397 1
+ 55 11845
= 15550 15551
spec 11848 298 11849
spec 15552 15395 15553
subst 15400 15450 15403 15549 15554
subst 15400 15403 14940 15447 15555
* 208 1
s 15557
* 15394 15558
* 15397 14930
= 15560 15550
= 14930 1
+ 15125 51
+ 15129 51
= 15564 1
+ 51 14924
+ 1 15566
spec 13107 14924 13109
+ 14924 51
+ 1 15569
+ 365 51
+ 5 15571
= 15572 8
= 374 15329
spec 15 14924 2969
spec 15574 51 15575
refl 15570
law 15577
subst 15573 15569 15566 15576 15578
spec 15165 51 15166
subst 15565 15570 15567 15579 15580
subst 15565 15567 15395 15568 15581
s 15125
= 1 15564
+ 15125 0
s 15585
+ 15129 0
s 15587
= 15588 208
add0 15125
law 15590
refl 15586
law 15592
subst 15589 15585 15125 15591 15593
addS 15125 0
law 15595
subst 15565 15586 15583 15594 15596
refl 15563
law 15598
subst 15584 15563 15583 15597 15599
= 14930 208
= 14929 1
* 298 1
* 11844 5
= 15604 1
+ 55 14924
+ 549 365
= 15607 15329
refl 15606
law 15609
subst 15608 55 1 4004 15610
spec 11847 1 15304
subst 15605 15606 15125 15611 15612
= 14929 64
refl 15557
law 15615
subst 15614 208 298 14209 15616
subst 15602 15603 15125 15613 15617
refl 15558
law 15619
subst 15601 15557 15125 15618 15620
subst 15562 15583 15563 15600 15621
subst 15562 15563 15395 15582 15622
refl 15559
law 15624
subst 15561 15558 15395 15623 15625
* 1 14930
= 14931 15627
s 208
= 9303 1
+ 298 51
+ 11844 51
= 15632 1
+ 51 14190
+ 51 14161
= 15635 298
refl 15634
law 15637
subst 15636 14190 298 14192 15638
spec 13625 51 14186
subst 15633 15634 15394 15639 15640
s 298
= 1 15632
+ 298 0
s 15644
+ 11844 0
s 15646
= 15647 208
add0 298
law 15649
refl 15645
law 15651
subst 15648 15644 298 15650 15652
addS 298 0
law 15654
subst 15633 15645 15642 15653 15655
refl 15631
law 15657
subst 15643 15631 15642 15656 15658
= 9303 208
refl 15629
law 15661
subst 15660 208 298 14209 15662
subst 15630 15642 15631 15659 15663
subst 15630 15631 15394 15641 15664
* 15629 15558
refl 15666
law 15667
subst 15628 15629 15394 15665 15668
subst 14932 15559 15396 15626 15669
subst 14932 15396 14940 15556 15670
subst 14932 14940 14943 15393 15671
subst 14927 208 5 14928 15672
mp 14920 14921 15673
intro 15674
mp 14917 2969 15675
intro 15676
gen 15677
mp 211 14910 15678
intro 15679
dne 15680
intro 15681
gen 15682
mp 2214 14908 15683
intro 15684
imp 1343 89
all 15686
+ 2304 5
= 15688 17
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
imp 1367 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
* 208 5
spec 1450 15699 2969
spec 15698 17 15700
imp 1375 89
all 15702
imp 15703 89
spec 15702 1 2969
= 15688 635
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 1367 15710
imp 15711 89
imp 15712 1375
* 2238 1
+ 15714 5
= 15715 564
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 8759 15720
imp 15721 89
imp 15722 8768
all 15723
= 1336 584
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 574 15729
imp 15730 89
= 584 576
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 574 15736
imp 15737 89
imp 15731 15738
all 15739
all 15740
spec 2199 127 2969
spec 15741 17 15742
spec 15724 5 15743
spec 15713 1 15744
mp 1343 15745 2969
mp 583 15705 15746
intro 15747
mp 15704 2969 15748
intro 15749
gen 15750
mp 15687 15701 15751
intro 15752
dne 15753
gen 15754
gen 15755
gen 15756
mp 2206 15685 15757
intro 15758
mp 574 2969 2969
intro 15760
intro 15761
mp 1342 2969 15762
intro 15763
dne 15764
mp 574 2969 15765
mp 1340 2969 2969
intro 15767
intro 15768
mp 1342 2969 15769
intro 15770
dne 15771
spec 1358 1 2969
+ 11091 17
= 15774 42
= 2304 1355
spec 66 570 2969
spec 15776 1 15777
refl 1336
law 15779
subst 15775 1335 575 15778 15780
= 1 15774
subst 15782 1336 142 2969 15780
subst 3946 1336 576 15781 15783
mp 577 15773 15784
intro 15785
mp 1360 2969 15786
intro 15787
gen 15788
mp 1339 15772 15789
intro 15790
dne 15791
mp 580 15766 15792
intro 15793
intro 15794
gen 15795
gen 15796
gen 15797
gen 15798
mp 2200 15759 15799
intro 15800
= 8 394
imp 15802 89
all 15803
imp 15804 89
imp 15805 258
imp 302 15806
all 15807
imp 15808 2185
imp 15809 89
imp 15810 89
imp 302 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 2193 15816
all 15817
imp 1587 258
imp 302 15819
all 15820
imp 15821 215
imp 15822 89
imp 15823 89
imp 302 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
ind 2193
= 59 183
imp 15831 89
all 15832
imp 15833 89
imp 1587 15834
imp 302 15835
all 15836
imp 117 89
imp 15837 15838
imp 15839 89
imp 15840 89
imp 1438 15841
imp 15842 89
spec 15827 208 2969
mp 1438 2969 14130
= 298 0
imp 15846 89
all 15847
imp 15848 89
spec 196 0 2969
spec 3059 1 3060
spec 3058 0 15851
mp 302 15852 2969
mp 1587 15853 2969
mp 15849 15850 15854
intro 15855
dne 15856
intro 15857
intro 15858
gen 15859
mp 15837 2969 15860
mp 117 15861 10983
intro 15862
mp 15840 15845 15863
intro 15864
mp 15843 15844 15865
intro 15866
mp 15829 15830 15867
= 8 434
imp 15869 89
all 15870
imp 15871 89
imp 15872 258
imp 302 15873
all 15874
imp 2385 89
imp 15875 15876
imp 15877 89
imp 15878 89
imp 302 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
* 5 183
= 298 15885
imp 15886 89
all 15887
imp 15888 89
* 17 394
= 59 15890
imp 15891 89
all 15892
imp 15893 89
imp 15805 15894
imp 302 15895
all 15896
= 128 15885
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
imp 15897 15902
imp 15903 89
imp 15904 89
imp 15889 15905
imp 15906 89
spec 15882 15371 2969
= 298 183
imp 15909 89
all 15910
imp 15911 89
spec 2167 6 6635
mp 302 15913 2969
spec 1438 5 2969
mp 15912 15914 15915
mp 15889 2969 15916
= 1 183
imp 15918 89
= 70 163
imp 15920 89
all 15921
imp 15922 89
imp 1920 15923
spec 2175 5 4552
spec 15924 183 15925
imp 992 510
imp 302 15927
spec 15928 1 2969
mp 302 15929 2969
spec 246 17 5220
spec 224 183 13459
mp 15805 15932 2969
mp 15919 15933 2969
mp 1320 15931 15934
mp 2181 15930 15935
mp 258 15926 15936
mp 15894 2969 15937
intro 15938
= 64 15885
spec 15892 5 2969
= 3801 15890
subst 261 1 183 2969 6275
* 1 394
= 1308 15944
spec 66 183 2969
spec 15945 5 15946
subst 15942 183 1 15943 15947
mp 15940 15941 15948
intro 15949
mp 15894 2969 15950
intro 15951
mp 15919 15939 15952
intro 15953
dne 15954
intro 15955
intro 15956
gen 15957
mp 15897 2969 15958
= 8 15885
imp 15960 89
all 15961
imp 15962 89
spec 10148 1 10149
spec 11144 15371 15964
mp 136 15965 2969
spec 308 1 2969
spec 307 6 15967
mp 15912 15968 15915
mp 15963 15966 15969
mp 15901 15959 15970
intro 15971
mp 15904 15917 15972
intro 15973
mp 15907 15908 15974
intro 15975
intro 15976
mp 136 2969 2969
intro 15978
intro 15979
mp 2186 2969 15980
intro 15981
dne 15982
mp 136 15977 15983
intro 15984
mp 2184 2969 2969
intro 15986
intro 15987
mp 2186 2969 15988
intro 15989
dne 15990
mp 2184 15985 15991
intro 15992
mp 2187 2969 2969
intro 15994
intro 15995
mp 2189 2969 15996
intro 15997
dne 15998
mp 2187 15993 15999
intro 16000
mp 2189 2969 10316
intro 16002
dne 16003
mp 302 16001 16004
intro 16005
mp 2190 16006 2969
mp 15884 2969 16007
intro 16008
gen 16009
mp 2192 2969 16010
intro 16011
dne 16012
intro 16013
gen 16014
mp 15818 15868 16015
gen 16016
mp 2195 15801 16017
intro 16018
= 1618 833
imp 16020 89
all 16021
imp 16022 89
* 127 64
= 16024 69
spec 16021 64 2969
* 142 3795
= 16027 1
* 330 5
* 1616 17
= 16030 3801
refl 16029
law 16032
subst 16031 330 17 2969 16033
= 1 16030
spec 5043 5 5044
subst 16035 16029 16024 16036 16033
subst 16028 16029 69 16034 16037
mp 16025 16026 16038
intro 16039
mp 16023 2969 16040
intro 16041
gen 16042
mp 333 2969 16043
intro 16044
dne 16045
intro 16046
gen 16047
gen 16048
gen 16049
mp 2177 16019 16050
intro 16051
+ 350 1
= 16053 69
imp 16054 89
all 16055
imp 16056 89
= 16053 5
imp 16058 89
all 16059
imp 16060 89
imp 16061 302
imp 354 16062
spec 3059 350 3060
spec 16063 59 16064
= 51 350
= 51 1
imp 16067 302
spec 125 51 2969
spec 16068 350 16069
= 1 350
refl 350
law 16072
subst 16071 350 51 13745 16073
mp 16066 16070 16074
mp 354 16065 16075
= 16053 163
imp 16077 89
all 16078
imp 16079 89
imp 302 16080
imp 1475 16081
= 11214 1616
imp 16083 89
all 16084
imp 16085 89
imp 123 16086
imp 2225 16087
all 16088
spec 11229 5 11230
spec 16089 51 16090
spec 16082 1 16091
mp 443 16092 2969
mp 302 16093 2969
mp 16057 16076 16094
intro 16095
intro 16096
gen 16097
gen 16098
mp 2169 16052 16099
intro 16100
= 51 556
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 554 16106
imp 16107 89
= 51 576
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 574 16113
imp 16114 89
s 4370
+ 16116 1
= 16117 590
imp 16118 89
all 16119
imp 16120 89
+ 595 4370
= 51 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16121 16127
imp 16128 89
imp 16115 16129
imp 1386 16130
all 16131
all 16132
imp 16108 89
imp 16133 16134
imp 16135 89
imp 16136 89
imp 16108 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
spec 2162 51 2969
s 350
= 250 16144
imp 16145 89
all 16146
imp 16147 89
* 1 16144
+ 16149 51
= 51 16150
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 16148 16155
imp 16156 89
* 183 51
s 16158
= 7 16159
imp 16160 89
all 16161
imp 16162 89
* 1 16159
+ 16164 5
= 51 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
imp 16163 16170
imp 16171 89
s 4634
+ 16173 1
* 588 51
s 16175
= 16174 16176
imp 16177 89
all 16178
imp 16179 89
* 1 16176
+ 16181 4634
= 51 16182
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 16180 16187
imp 16188 89
imp 16172 16189
imp 1386 16190
all 16191
all 16192
imp 16157 89
imp 16193 16194
imp 16195 89
imp 16196 89
imp 16157 16197
imp 16198 89
spec 16140 51 2969
+ 249 0
= 16201 16144
spec 16146 0 2969
= 16201 1
= 1 16144
= 16144 1
= 16144 208
refl 16144
law 16208
subst 16207 350 51 13745 16209
subst 16206 249 3063 3081 16210
subst 16205 16144 3063 16211 16209
+ 3063 0
add0 3063
law 16214
= 16201 14195
refl 16201
law 16217
subst 16216 249 3063 3081 16218
subst 16204 16213 3063 16215 16219
subst 16204 3063 16144 16212 16220
mp 16202 16203 16221
intro 16222
mp 16148 2969 16223
* 0 16144
+ 16225 51
= 51 16226
spec 16152 0 2969
= 1 16226
= 16226 1
+ 0 51
spec 3 51 2969
= 16226 14190
= 16225 1
* 0 3063
spec 49 3063 2969
= 16225 48
refl 16225
law 16238
subst 16237 16144 3063 16211 16239
subst 16234 16235 0 16236 16240
refl 16226
law 16242
subst 16233 16225 0 16241 16243
subst 16230 16231 51 16232 16244
subst 16229 16226 51 16245 16243
mp 16227 16228 16246
intro 16247
mp 16154 16224 16248
intro 16249
mp 16157 2969 16250
mp 16193 2969 10406
mp 16157 16252 16250
intro 16253
mp 16196 16251 16254
intro 16255
mp 16199 16200 16256
intro 16257
mp 16142 16143 16258
intro 16259
gen 16260
mp 2165 16101 16261
intro 16262
= 249 1
imp 16264 89
imp 16265 1170
imp 254 16266
spec 225 249 2969
spec 16267 1 16268
mp 254 2969 2969
intro 16270
intro 16271
mp 266 2969 16272
intro 16273
dne 16274
mp 254 16269 16275
spec 2121 1 2969
spec 2120 1 16277
mp 1282 16278 2969
mp 92 16279 6226
subst 535 249 1 2969 3083
mp 535 16280 16281
intro 16282
mp 16265 16276 16283
intro 16284
mp 2127 2969 16285
spec 2125 1 2969
mp 267 16287 2969
imp 1170 16265
spec 204 249 2969
spec 16289 1 16290
mp 1170 16291 2969
subst 261 1 249 2969 6275
mp 16264 16292 16293
intro 16294
mp 2123 16288 16295
intro 16296
mp 2128 16286 16297
intro 16298
intro 16299
gen 16300
mp 2133 16263 16301
intro 16302
spec 1994 1 2969
mp 1990 2969 2969
intro 16305
intro 16306
mp 1993 16304 16307
intro 16308
dne 16309
= 249 51
imp 16311 89
mp 264 2969 2969
intro 16313
intro 16314
mp 266 2969 16315
intro 16316
dne 16317
spec 263 249 16318
spec 1583 1 2969
mp 1579 2969 2969
intro 16321
intro 16322
mp 1582 16320 16323
intro 16324
dne 16325
mp 1574 16326 2969
mp 1578 16319 16327
= 51 249
imp 16067 89
imp 254 16330
spec 204 51 2969
spec 16331 249 16332
mp 530 2969 2969
intro 16334
intro 16335
mp 540 2969 16336
intro 16337
dne 16338
mp 530 16333 16339
subst 535 249 51 2969 3083
mp 16329 16340 16341
intro 16342
mp 16312 16328 16343
subst 535 249 1 16344 3083
mp 535 2969 16345
intro 16346
mp 1966 16310 16347
intro 16348
intro 16349
gen 16350
mp 2126 16303 16351
intro 16352
spec 1997 1 2969
mp 1282 16354 2969
subst 258 5 249 2969 2969
mp 1578 16355 16356
intro 16357
intro 16358
intro 16359
gen 16360
gen 16361
mp 2122 16353 16362
intro 16363
spec 1266 5 2969
spec 3422 1 16365
intro 16366
intro 16367
intro 16368
gen 16369
gen 16370
mp 2116 16364 16371
intro 16372
+ 161 636
= 16374 639
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 1479 16382
imp 16383 89
imp 16384 89
imp 9801 16385
imp 16386 89
+ 470 1861
= 16388 2062
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 1652 16396
imp 16397 89
imp 16398 89
imp 1652 16399
imp 16400 89
+ 142 752
= 751 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
imp 748 16410
imp 1247 16410
imp 16412 89
imp 16411 16413
imp 16414 89
all 16415
all 16416
imp 16417 89
imp 16401 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 16387 16423
+ 470 684
= 16425 687
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 11429 16433
imp 16434 89
imp 16435 89
imp 11429 16436
imp 16437 89
* 653 5
+ 17 16439
* 653 1
+ 142 16441
= 16440 16442
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 683 16450
imp 1247 16450
imp 16452 89
imp 16451 16453
imp 16454 89
all 16455
all 16456
imp 16457 89
imp 16438 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 2075 16463
all 16464
spec 16465 5 2969
spec 16424 1 16466
mp 2021 16467 2969
imp 2045 89
imp 16469 89
imp 16470 2047
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
+ 833 684
= 16477 687
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 11429 16485
imp 16486 89
imp 16487 89
imp 568 16488
imp 16489 89
+ 635 16441
= 16440 16491
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 6583 16499
imp 16500 89
imp 16501 89
imp 748 16499
imp 16503 89
imp 16502 16504
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 16490 16511
all 16512
spec 16513 1 2969
spec 2097 1 16514
mp 2035 16515 2969
imp 4288 2084
imp 2629 2084
imp 16518 89
imp 16517 16519
imp 16520 89
+ 564 16441
= 16440 16522
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 6583 16530
imp 748 16530
imp 16532 89
imp 16531 16533
imp 16534 89
all 16535
spec 16536 5 2969
spec 16521 1 16537
mp 2046 2969 2969
intro 16539
intro 16540
mp 2048 16538 16541
intro 16542
dne 16543
mp 1247 2969 2969
intro 16545
intro 16546
mp 2046 2969 16547
intro 16548
dne 16549
mp 1247 16544 16550
mp 2043 2969 2969
intro 16552
intro 16553
mp 2046 2969 16554
intro 16555
dne 16556
mp 2043 16551 16557
intro 16558
mp 16470 2969 2969
mp 2047 16559 16560
mp 89 2969 16561
intro 16562
mp 2045 2969 2969
intro 16564
intro 16565
mp 2048 16538 16566
intro 16567
dne 16568
mp 683 2969 2969
intro 16570
intro 16571
mp 2045 2969 16572
intro 16573
dne 16574
mp 683 16569 16575
mp 2045 2969 16554
intro 16577
dne 16578
mp 2043 16576 16579
mp 89 2969 16580
intro 16581
mp 16470 16563 16582
intro 16583
dne 16584
mp 89 2969 16585
intro 16586
gen 16587
mp 16473 2969 16588
intro 16589
dne 16590
mp 89 2969 16591
intro 16592
gen 16593
mp 16476 16516 16594
intro 16595
dne 16596
intro 16597
mp 2051 2969 2969
intro 16599
intro 16600
mp 2053 2969 16601
intro 16602
dne 16603
mp 2051 16598 16604
intro 16605
mp 2035 2969 2969
intro 16607
intro 16608
mp 2053 2969 16609
intro 16610
dne 16611
mp 2035 16606 16612
intro 16613
mp 2054 16614 2969
mp 89 2969 16615
intro 16616
gen 16617
mp 2056 16468 16618
intro 16619
dne 16620
intro 16621
mp 2099 2969 2969
intro 16623
intro 16624
mp 2101 2969 16625
intro 16626
dne 16627
mp 2099 16622 16628
intro 16629
mp 2021 2969 2969
intro 16631
intro 16632
mp 2101 2969 16633
intro 16634
dne 16635
mp 2021 16630 16636
intro 16637
mp 2102 16638 2969
mp 89 2969 16639
intro 16640
gen 16641
mp 2104 2969 16642
intro 16643
dne 16644
mp 89 2969 16645
intro 16646
gen 16647
mp 2107 2969 16648
intro 16649
dne 16650
intro 16651
intro 16652
gen 16653
mp 2111 16373 16654
intro 16655
= 17 1570
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 16661 2002
imp 2002 16661
imp 16663 89
imp 16662 16664
spec 1994 5 2969
mp 16662 2969 2969
intro 16667
intro 16668
mp 16665 16666 16669
intro 16670
dne 16671
= 1277 17
imp 16673 89
all 16674
imp 16675 89
= 1277 127
imp 16677 89
all 16678
imp 16679 89
imp 338 1578
imp 16680 16681
imp 291 1578
imp 16676 16683
all 16684
spec 342 249 2969
spec 16685 5 16686
spec 16682 1 16687
imp 16660 16676
imp 16676 16660
imp 16690 89
imp 16689 16691
spec 1583 5 2969
mp 16689 2969 2969
intro 16694
intro 16695
mp 16692 16693 16696
intro 16697
dne 16698
mp 16660 16699 2969
mp 16676 16688 16700
mp 291 16701 2969
mp 1578 16355 16702
intro 16703
mp 16661 16672 16704
intro 16705
intro 16706
gen 16707
gen 16708
mp 2006 16656 16709
intro 16710
mp 1991 2969 2969
intro 16712
intro 16713
mp 1993 16304 16714
intro 16715
dne 16716
mp 1282 16717 2969
mp 1580 2969 2969
intro 16719
intro 16720
mp 1582 16320 16721
intro 16722
dne 16723
mp 1578 16724 2969
mp 1574 16718 16725
intro 16726
intro 16727
gen 16728
mp 1998 16711 16729
intro 16730
imp 1544 206
+ 1975 1
= 16733 17
imp 16734 89
imp 1553 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 1549 16740
imp 16741 89
imp 16732 16742
imp 16743 89
imp 16744 89
all 16745
spec 1505 1 2969
spec 1504 249 16747
imp 1544 515
= 1554 127
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 1553 16754
imp 16755 89
imp 1549 16756
imp 16757 89
imp 16749 16758
imp 16759 89
imp 16760 89
all 16761
imp 1950 89
all 16763
imp 16764 89
spec 1542 5 2969
spec 16765 249 16766
= 127 1278
imp 16768 89
all 16769
imp 16770 89
= 17 1976
spec 16769 5 2969
* 249 17
+ 16774 51
= 1 16775
= 16775 1
imp 1544 292
+ 16774 1
= 16779 127
imp 16780 89
imp 1553 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 1549 16786
imp 16787 89
imp 16778 16788
imp 16789 89
imp 1544 1470
* 249 127
+ 16792 1
= 16793 142
imp 16794 89
imp 1553 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 1549 16800
imp 16801 89
imp 16791 16802
imp 16803 89
imp 1544 1507
= 1554 142
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 1553 16810
imp 16811 89
imp 1549 16812
imp 16813 89
imp 16805 16814
imp 16815 89
imp 16816 16780
imp 16804 16817
= 16779 635
imp 16819 89
imp 1553 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 1549 16825
imp 16826 89
imp 16778 16827
imp 16828 89
imp 1544 3464
= 1554 635
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 1553 16835
imp 16836 89
imp 1549 16837
imp 16838 89
imp 16830 16839
imp 16840 89
= 16733 142
imp 16841 16842
imp 16829 16843
all 16844
= 1480 564
imp 16846 89
imp 1479 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 1475 16852
imp 16853 89
imp 1471 16854
imp 16855 89
imp 1470 1017
= 1509 564
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
imp 1455 16862
imp 16863 89
imp 1475 16864
imp 16865 89
imp 16857 16866
imp 16867 89
= 1456 635
imp 16868 16869
imp 16856 16870
all 16871
all 16872
spec 1682 17 2969
spec 16873 249 16874
spec 16845 5 16875
spec 16818 1 16876
mp 16790 16877 2969
mp 16760 16878 2969
= 16775 16779
imp 16816 259
= 127 1570
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16881
imp 16886 16887
imp 16887 16886
imp 16889 89
imp 16888 16890
spec 1973 17 2969
mp 16888 2969 2969
intro 16893
intro 16894
mp 16891 16892 16895
intro 16896
dne 16897
mp 16886 16898 2969
spec 16881 1 16899
mp 16760 16900 2969
subst 261 1 51 16901 6275
refl 1976
law 16903
subst 16880 51 1 16902 16904
subst 16777 16733 17 16879 16905
subst 16776 1976 17 16906 16904
mp 16772 16773 16907
intro 16908
mp 16771 2969 16909
intro 16910
gen 16911
mp 16762 16767 16912
intro 16913
dne 16914
mp 2002 2969 16915
intro 16916
gen 16917
mp 16746 16748 16918
intro 16919
dne 16920
intro 16921
mp 1990 2969 16922
subst 515 5 1278 2969 4857
spec 1988 1 2969
subst 1966 1278 5 16924 16925
mp 16661 2969 16926
intro 16927
gen 16928
mp 1281 2969 16929
intro 16930
dne 16931
intro 16932
mp 1991 16923 16933
intro 16934
gen 16935
mp 1995 16731 16936
intro 16937
spec 1982 1 2969
imp 1987 1981
imp 1981 1987
imp 16941 89
imp 16940 16942
spec 1583 1278 2969
mp 16940 2969 2969
intro 16945
intro 16946
mp 16943 16944 16947
intro 16948
dne 16949
mp 1987 16950 2969
mp 1981 16939 16951
intro 16952
gen 16953
mp 1989 16938 16954
intro 16955
= 1277 16775
imp 16957 89
spec 1979 5 2969
spec 16958 1 16959
mp 1977 16960 2969
mp 89 2969 16961
intro 16962
gen 16963
mp 1979 2969 16964
intro 16965
dne 16966
intro 16967
gen 16968
mp 1983 16956 16969
intro 16970
imp 219 89
s 16775
+ 16973 1
= 16974 16775
imp 16975 89
all 16976
imp 16977 89
spec 196 1976 2969
+ 16775 1
= 16980 16775
imp 16981 89
all 16982
imp 16983 89
+ 16792 51
s 16985
+ 16986 1
= 16987 16985
imp 16988 89
all 16989
imp 16990 89
+ 16985 1
= 16992 5
imp 16993 89
all 16994
imp 16995 89
= 16987 5
imp 16997 89
all 16998
imp 16999 89
imp 16996 17000
imp 16991 17001
* 249 142
+ 17003 51
s 17004
+ 17005 1
= 17006 17
imp 17007 89
all 17008
imp 17009 89
= 17006 5
imp 17011 89
all 17012
imp 17013 89
imp 123 17014
imp 17010 17015
all 17016
s 1976
spec 140 17018 2969
spec 17017 1976 17019
spec 17002 1976 17020
* 249 183
+ 17022 1
= 17023 16775
imp 17024 89
all 17025
imp 17026 89
= 16974 17022
imp 17028 89
all 17029
imp 17030 89
* 249 394
= 16987 17032
imp 17033 89
all 17034
imp 17035 89
+ 17032 1
= 17037 5
imp 17038 89
all 17039
imp 17040 89
imp 17041 17000
imp 17036 17042
* 249 6
spec 17017 17044 17019
spec 17043 1976 17045
= 17018 17044
= 16973 1
imp 17048 17000
spec 125 17018 2969
spec 17049 17044 17050
+ 5 5
+ 51 17052
+ 51 17053
= 1 17022
= 17022 1
* 3063 11844
* 3063 7509
= 17058 1
+ 11844 11844
+ 7509 7509
= 17061 1
+ 5 11844
+ 51 17063
+ 17 7509
+ 51 17065
= 17066 298
+ 17 298
= 17068 14154
spec 11928 51 11929
spec 17069 5 17070
refl 17064
law 17072
subst 17067 17063 17053 17071 17073
spec 14155 11844 14156
subst 17062 17064 17054 17074 17075
+ 15319 15319
* 51 7509
+ 17078 17078
= 17079 1
+ 11844 15319
+ 7509 17078
= 17082 14153
= 17078 1
+ 350 8237
= 17085 1
+ 51 8237
= 17087 298
refl 15345
law 17089
subst 17088 549 5 13064 17090
+ 1 8237
= 17085 17092
refl 15342
law 17094
subst 17093 350 51 13745 17095
subst 17086 15345 11844 17091 17096
spec 13752 5 13753
subst 17084 15342 11844 17097 17098
refl 17081
law 17100
subst 17083 15319 11844 17099 17101
+ 1 17078
= 17079 17103
refl 17077
law 17105
subst 17104 15319 11844 17099 17106
subst 17080 17081 17060 17102 17107
* 3063 1
+ 55 55
= 17109 17110
spec 11848 51 11849
spec 17111 11844 17112
subst 17059 17077 17060 17108 17113
subst 17059 17060 17054 17076 17114
* 3063 6
* 3063 183
= 17117 17109
refl 17116
law 17119
subst 17118 6 11844 14179 17120
* 1 183
= 17022 17122
refl 17044
law 17124
subst 17123 249 3063 3081 17125
subst 17056 17116 17057 17121 17126
subst 17056 17057 17054 17115 17127
subst 17055 17044 17054 17128 17125
+ 17053 51
+ 17 17
+ 51 17131
+ 17132 51
= 17133 1
+ 17052 51
+ 51 17135
+ 17131 51
+ 51 17137
= 17138 298
= 17137 1
+ 5 14161
+ 17 7534
= 17142 25
refl 17141
law 17144
subst 17143 14161 11844 14162 17145
+ 17131 1
+ 17 25
= 17147 17148
spec 11589 5 11590
spec 17149 51 17150
subst 17140 17141 17063 17146 17151
subst 17140 17063 17053 17071 17152
refl 17136
law 17154
subst 17139 17135 17053 17153 17155
+ 17132 1
+ 51 17147
= 17157 17158
spec 13626 17052 13627
spec 17159 51 17160
subst 17134 17136 17054 17156 17161
s 17053
= 1 17133
+ 17053 0
s 17165
+ 17132 0
s 17167
= 17168 208
add0 17053
law 17170
refl 17166
law 17172
subst 17169 17165 17053 17171 17173
addS 17053 0
law 17175
subst 17134 17166 17163 17174 17176
refl 17130
law 17178
subst 17164 17130 17163 17177 17179
= 16973 208
= 16775 14190
= 16774 1
* 3063 5
* 3063 17
= 17185 1
+ 549 549
+ 8237 8237
= 17188 1
+ 5 549
+ 17 8237
= 17191 25
refl 17190
law 17193
subst 17192 549 5 13064 17194
= 17188 17092
refl 17187
law 17197
subst 17196 549 5 13064 17198
subst 17189 17190 17052 17195 17199
spec 17111 5 17112
subst 17186 17187 17052 17200 17201
= 16774 3801
refl 1975
law 17204
subst 17203 249 3063 3081 17205
subst 17183 17184 17052 17202 17206
subst 17182 1975 17052 17207 16904
subst 16777 17135 17053 17153 17208
refl 17018
law 17210
subst 17181 1976 17053 17209 17211
subst 17048 17163 17130 17180 17212
subst 17048 17130 17054 17162 17213
subst 17048 17054 17044 17129 17214
mp 17047 17051 17215
mp 17031 17046 17216
= 16733 16775
imp 17218 89
all 17219
imp 17220 89
= 17023 1975
imp 17222 89
all 17223
imp 17224 89
= 17037 16774
imp 17226 89
all 17227
imp 17228 89
= 16779 5
imp 17230 89
all 17231
imp 17232 89
imp 17233 17041
imp 17229 17234
* 249 434
+ 17236 1
= 17237 17
imp 17238 89
all 17239
imp 17240 89
= 17237 5
imp 17242 89
all 17243
imp 17244 89
imp 123 17245
imp 17241 17246
all 17247
spec 140 17044 2969
spec 17248 1277 17249
spec 17235 1976 17250
= 17037 1975
imp 17252 89
all 17253
imp 17254 89
imp 5235 17255
imp 530 17256
= 16779 1975
imp 17258 89
all 17259
imp 17260 89
imp 123 17261
imp 530 17262
all 17263
= 250 127
imp 17265 89
all 17266
imp 17267 89
= 16779 163
imp 17269 89
all 17270
imp 17271 89
imp 123 17272
imp 17268 17273
all 17274
all 17275
spec 172 249 2969
spec 17276 249 17277
spec 17264 6 17278
spec 17257 1 17279
spec 107 249 2969
mp 530 17280 17281
spec 359 1 2969
spec 358 5 17283
mp 16972 17284 2969
mp 201 17282 17285
mp 17225 17251 17286
= 1975 1
imp 17288 17233
spec 125 1277 2969
spec 17289 1976 17290
mp 1977 17291 2969
mp 17221 17287 17292
mp 17027 17217 17293
mp 16978 17021 17294
spec 107 1976 2969
mp 16984 17295 17296
mp 16978 16979 17297
mp 89 2969 17298
intro 17299
s 16774
+ 17301 1
= 17302 16774
imp 17303 89
all 17304
imp 17305 89
spec 196 1975 2969
= 16779 16774
imp 17308 89
all 17309
imp 17310 89
s 16792
+ 17312 1
= 17313 16792
imp 17314 89
all 17315
imp 17316 89
= 16793 5
imp 17318 89
all 17319
imp 17320 89
= 17313 5
imp 17322 89
all 17323
imp 17324 89
imp 17321 17325
imp 17317 17326
s 17003
+ 17328 1
= 17329 17
imp 17330 89
all 17331
imp 17332 89
= 17329 5
imp 17334 89
all 17335
imp 17336 89
imp 123 17337
imp 17333 17338
all 17339
spec 140 2659 2969
spec 17340 1975 17341
spec 17327 1975 17342
= 16733 16774
imp 17344 89
all 17345
imp 17346 89
= 17302 1975
imp 17348 89
all 17349
imp 17350 89
= 17313 16774
imp 17352 89
all 17353
imp 17354 89
imp 17233 17325
imp 17355 17356
spec 17340 1277 17341
spec 17357 1975 17358
= 2659 1277
= 17301 1
imp 17361 17325
spec 125 2659 2969
spec 17362 1277 17363
= 1 1975
refl 1277
law 17366
subst 17365 1277 1976 2969 17367
subst 16776 1976 17053 17209 16904
s 17052
= 1 17137
+ 17052 0
s 17372
+ 17131 0
s 17374
= 17375 208
add0 17052
law 17377
refl 17373
law 17379
subst 17376 17372 17052 17378 17380
addS 17052 0
law 17382
subst 17140 17373 17370 17381 17383
refl 17135
law 17385
subst 17371 17135 17370 17384 17386
= 17301 208
refl 2659
law 17389
subst 17388 1975 17052 17207 17390
subst 17361 17370 17135 17387 17391
subst 17361 17135 17053 17153 17392
subst 17361 17053 1976 17369 17393
subst 17361 1976 1277 17368 17394
mp 17360 17364 17395
mp 17351 17359 17396
spec 17264 1 17278
spec 17263 5 17398
mp 530 17399 17281
mp 219 17400 2969
mp 17347 17397 17401
mp 17306 17343 17402
spec 107 1975 2969
mp 17311 17403 17404
mp 17306 17307 17405
mp 89 2969 17406
intro 17407
mp 16972 17300 17408
intro 17409
dne 17410
intro 17411
gen 17412
gen 17413
mp 1980 16971 17414
intro 17415
imp 16760 1566
spec 1568 5 2969
spec 17417 1 17418
mp 1565 17419 2969
mp 16690 2969 2969
intro 17421
intro 17422
mp 16692 16693 17423
intro 17424
dne 17425
imp 206 16676
imp 16676 206
imp 17428 89
imp 17427 17429
imp 206 16680
imp 16680 206
imp 17432 89
imp 17431 17433
imp 17434 89
imp 16760 17435
imp 206 4546
imp 4546 206
imp 17438 89
imp 17437 17439
imp 17440 89
imp 1950 17441
all 17442
spec 1928 5 2969
spec 17443 249 17444
spec 17436 1 17445
mp 1565 17446 2969
mp 17427 2969 2969
intro 17448
intro 17449
mp 17430 17447 17450
intro 17451
dne 17452
mp 206 17453 2969
mp 16676 17426 17454
mp 16660 2969 17455
intro 17456
mp 207 17420 17457
intro 17458
gen 17459
intro 17460
mp 1969 2969 17461
imp 1565 89
all 17463
spec 1541 249 5204
= 0 51
= 298 51
imp 17467 89
all 17468
imp 17469 89
spec 6566 51 6567
spec 1438 0 2969
mp 17470 17471 17472
imp 16760 259
spec 17474 1 2969
mp 1565 17475 2969
imp 16760 206
all 17477
imp 16660 17478
imp 17478 16660
imp 17480 89
imp 17479 17481
spec 1964 5 2969
mp 17479 2969 2969
intro 17484
intro 17485
mp 17482 17483 17486
intro 17487
dne 17488
mp 16660 17489 2969
spec 17477 1 17490
mp 1565 17491 2969
subst 261 1 0 17492 6275
subst 3765 1 51 17476 17493
mp 17466 17473 17494
mp 89 2969 17495
intro 17496
gen 17497
mp 17464 17465 17498
intro 17499
dne 17500
intro 17501
intro 17502
mp 1970 17462 17503
intro 17504
gen 17505
mp 1974 17416 17506
intro 17507
+ 17 1975
+ 0 1277
= 17509 17510
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 1538 206
all 17518
imp 302 17519
imp 5563 17520
spec 1956 1 2969
spec 1955 0 17522
spec 17521 249 17523
imp 1578 17517
spec 1727 249 2969
spec 17525 1 17526
mp 1578 17527 16327
mp 17517 17524 17528
mp 1549 17529 3086
intro 17530
mp 1960 2969 17531
imp 17517 1578
spec 1614 249 2969
spec 17533 1 17534
+ 127 1975
= 17536 17510
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
+ 142 1975
+ 17 1277
= 17544 17545
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
spec 17477 1 2969
mp 1565 17553 2969
+ 127 1277
= 17509 17555
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
= 17536 17545
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 17562
all 17570
spec 1638 249 2969
spec 17571 1 17572
spec 17570 5 17573
+ 142 1277
= 17509 17575
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 16760 17582
imp 1950 5635
all 17584
spec 1694 5 2969
spec 17585 249 17586
spec 17583 1 17587
mp 1565 17588 2969
mp 17562 17574 17589
subst 17552 1 0 17554 17590
mp 17543 2969 17591
intro 17592
gen 17593
mp 17464 17465 17594
intro 17595
dne 17596
mp 17517 17535 17597
mp 1578 16724 17598
intro 17599
mp 1961 17532 17600
intro 17601
gen 17602
mp 1965 17508 17603
intro 17604
imp 1479 119
imp 2773 17606
imp 1784 17607
all 17608
spec 1774 5 2969
spec 17609 1 17610
spec 1772 17 17611
= 5590 1684
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
+ 564 1618
= 1617 17620
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
+ 564 1616
= 17628 1619
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
all 17633
imp 17634 89
imp 17635 1626
imp 17627 17636
+ 127 1861
= 17638 5640
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
all 17643
imp 17644 89
= 5441 5640
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
imp 17645 17652
imp 5876 17653
all 17654
all 17655
spec 1796 5 2969
spec 17656 1 17657
spec 1794 127 17658
spec 17637 17 17659
imp 1470 3464
= 1509 635
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
imp 1455 17666
imp 17667 89
imp 1475 17668
imp 17669 89
imp 17661 17670
imp 17671 89
= 1627 17620
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 17672 17679
imp 292 1017
= 1527 564
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 317 17686
imp 17687 89
imp 443 17688
imp 17689 89
imp 17681 17690
imp 17691 89
+ 584 330
= 1604 17693
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
all 17698
imp 17699 89
imp 17692 17700
all 17701
spec 1694 127 2969
spec 17702 5 17703
spec 17680 1 17704
mp 1950 17705 2969
mp 5635 17660 17706
mp 17619 17707 2969
mp 1691 17612 17708
mp 1947 2969 2969
intro 17710
intro 17711
mp 1949 2969 17712
intro 17713
dne 17714
imp 8354 302
imp 11203 17716
spec 3059 183 3060
spec 17717 5 17718
imp 112 1438
spec 190 0 2969
spec 17720 17 17721
mp 3764 17722 3771
mp 11199 17719 17723
mp 5231 17724 2969
mp 443 17715 17725
mp 317 2969 2969
intro 17727
intro 17728
mp 1945 17726 17729
intro 17730
dne 17731
mp 317 17709 17732
mp 5231 17733 2969
intro 17734
gen 17735
intro 17736
intro 17737
gen 17738
gen 17739
gen 17740
mp 1957 17605 17741
intro 17742
= 5581 1605
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
+ 0 1618
= 1627 17751
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 338
spec 1614 5 2969
spec 17759 17 17760
= 637 1708
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 1784 17768
all 17769
spec 1638 5 2969
spec 17770 1 17771
spec 1636 17 17772
+ 635 1618
= 1627 17774
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 1520 17781
spec 5539 5 5540
spec 17782 1 17783
mp 1538 17784 2969
mp 1691 17773 17785
subst 5621 1 0 2969 17786
mp 17750 17761 17787
intro 17788
mp 1921 2969 17789
imp 1470 206
= 1509 0
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
imp 1455 17796
imp 17797 89
imp 1475 17798
imp 17799 89
imp 17791 17800
imp 17801 89
imp 17802 89
all 17803
imp 1913 89
all 17805
imp 17806 89
spec 1542 0 2969
spec 17807 5 17808
imp 2767 206
+ 1618 5
= 17811 0
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
imp 1479 17816
imp 17817 89
imp 2225 17818
imp 17819 89
imp 17810 17820
imp 17821 89
imp 17822 206
spec 1915 17 2969
spec 17823 1 17824
mp 17802 17825 2969
= 5607 17751
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 119
imp 119 17833
imp 17835 89
imp 17834 17836
= 17 142
imp 2767 17838
+ 1618 127
= 17840 635
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 9801 17845
imp 17846 89
imp 2225 17847
imp 17848 89
imp 17839 17849
imp 17850 89
+ 564 636
+ 0 638
= 17852 17853
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 17860 1659
imp 1659 17860
imp 17862 89
imp 17861 17863
imp 17864 89
imp 17822 17865
imp 17851 17866
imp 1825 10660
= 1836 564
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
imp 1835 17873
imp 17874 89
imp 1831 17875
imp 17876 89
imp 17868 17877
imp 17878 89
imp 1825 206
= 1849 0
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
imp 1652 17885
imp 17886 89
imp 1831 17887
imp 17888 89
imp 17880 17889
imp 17890 89
+ 584 1861
+ 0 1863
= 17892 17893
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17900 119
imp 119 17900
imp 17902 89
imp 17901 17903
imp 17904 89
imp 17891 17905
imp 17879 17906
all 17907
= 5 564
imp 4800 17909
= 5298 584
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
imp 568 17915
imp 17916 89
imp 3566 17917
imp 17918 89
imp 17910 17919
imp 17920 89
imp 4800 515
+ 1863 5
= 17923 127
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
imp 11429 17928
imp 17929 89
imp 3566 17930
imp 17931 89
imp 17922 17932
imp 17933 89
+ 749 684
= 17935 2036
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 119
imp 119 17942
imp 17944 89
imp 17943 17945
imp 17946 89
imp 17934 17947
imp 17921 17948
all 17949
all 17950
imp 5330 1826
= 5332 142
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
imp 859 17957
imp 17958 89
imp 3636 17959
imp 17960 89
imp 17952 17961
imp 17962 89
imp 5330 515
= 7 584
imp 17965 89
all 17966
imp 17967 89
+ 686 5
= 17969 127
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
imp 17968 17974
imp 17975 89
imp 3636 17976
imp 17977 89
imp 17964 17978
imp 17979 89
+ 635 750
= 17981 16402
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
imp 17988 119
imp 119 17988
imp 17990 89
imp 17989 17991
imp 17992 89
imp 17980 17993
imp 17963 17994
all 17995
all 17996
all 17997
spec 1882 17 2969
spec 17998 127 17999
spec 17951 0 18000
spec 17908 5 18001
spec 17867 1 18002
mp 1896 18003 2969
mp 17802 18004 2969
mp 17834 2969 2969
intro 18006
intro 18007
mp 17837 18005 18008
intro 18009
dne 18010
= 637 17853
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 3033 18018
spec 1727 17 2969
spec 18019 127 18020
mp 2830 18021 2969
mp 17833 18011 18022
subst 1659 1 0 17826 18023
mp 292 2969 18024
intro 18025
gen 18026
mp 17804 17809 18027
intro 18028
dne 18029
intro 18030
mp 1922 17790 18031
intro 18032
intro 18033
gen 18034
gen 18035
gen 18036
mp 1929 17743 18037
intro 18038
= 0 0
imp 292 18040
+ 70 0
= 18042 0
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
imp 443 18047
imp 18048 89
imp 443 18049
imp 18050 89
imp 18041 18051
imp 18052 89
= 1885 0
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
imp 1769 18058
imp 18059 89
imp 1475 18060
imp 18061 89
imp 1471 18062
imp 18063 89
imp 17802 119
imp 18064 18065
imp 2767 292
= 2774 0
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 2773 18072
imp 18073 89
imp 2225 18074
imp 18075 89
imp 18067 18076
imp 18077 89
imp 17822 119
imp 18078 18079
all 18080
all 18066
all 18082
spec 1901 0 2969
spec 18083 5 18084
spec 18081 1 18085
spec 18066 0 18086
mp 1913 18087 2969
intro 3774
mp 18041 2969 18089
mp 443 2969 2969
* 5 0
+ 18092 0
= 18093 0
spec 18044 0 2969
* 17 0
+ 18096 0
= 18097 1
+ 0 0
add0 0
law 18100
= 18097 14195
mul0 5
law 18103
refl 18093
law 18105
subst 18102 18092 0 18104 18106
subst 18098 18099 0 18101 18107
mp 18094 18095 18108
intro 18109
mp 18046 18091 18110
intro 18111
intro 18112
mp 18050 18090 18113
intro 18114
mp 18053 18088 18115
intro 18116
gen 18117
gen 18118
mp 1916 18039 18119
intro 18120
imp 9801 1887
imp 18122 89
= 2774 635
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
imp 2773 18128
imp 18129 89
imp 1643 18125
imp 18131 89
imp 8025 89
imp 119 18133
+ 1616 127
= 18135 635
imp 18136 89
imp 9805 18137
imp 18138 89
= 1032 564
imp 18140 89
all 18141
imp 18142 89
+ 4744 142
= 18144 564
imp 18145 89
imp 18143 18146
imp 18147 89
+ 636 1
= 18149 564
imp 18150 89
imp 11429 18151
imp 18152 89
imp 8026 89
imp 37 18154
imp 18155 89
imp 18153 18156
imp 18148 18157
= 2985 584
imp 18159 89
all 18160
imp 18161 89
+ 6690 635
= 18163 584
imp 18164 89
imp 18162 18165
imp 18166 89
+ 1861 1
= 18168 584
imp 18169 89
imp 17968 18170
imp 18171 89
imp 3946 89
imp 1658 18173
imp 18174 89
imp 18172 18175
imp 18167 18176
all 18177
+ 6720 17
= 18179 749
imp 18180 89
imp 8339 18181
imp 18182 89
= 7 749
imp 18184 89
all 18185
imp 18186 89
+ 684 1
= 18188 749
imp 18189 89
imp 18187 18190
imp 18191 89
= 142 5
imp 18193 1660
imp 18194 89
imp 18192 18195
imp 18183 18196
all 18197
all 18198
+ 6954 17
= 18200 653
imp 18201 89
imp 9056 18202
imp 18203 89
= 7 653
imp 18205 89
all 18206
imp 18207 89
+ 750 1
= 18209 653
imp 18210 89
imp 18208 18211
imp 18212 89
imp 18213 1662
imp 18204 18214
all 18215
all 18216
all 18217
= 1644 718
imp 18219 89
imp 1643 18220
imp 18221 89
= 1653 718
imp 18223 89
imp 1652 18224
imp 18225 89
imp 18226 1662
imp 18222 18227
all 18228
all 18229
all 18230
all 18231
spec 1669 635 2969
spec 18232 142 18233
spec 18218 5 18234
spec 18199 127 18235
spec 18178 1 18236
spec 18158 17 18237
mp 18139 18238 2969
mp 18132 18239 2969
mp 8025 2969 2969
intro 18241
intro 18242
mp 18134 18240 18243
intro 18244
dne 18245
intro 18246
mp 1643 2969 2969
mp 18124 18248 2969
intro 18249
mp 18132 18247 18250
mp 8025 2969 18251
intro 18252
gen 18253
mp 18126 2969 18254
intro 18255
dne 18256
intro 18257
mp 18127 2969 2969
intro 18259
intro 18260
mp 18129 2969 18261
intro 18262
dne 18263
mp 18127 18258 18264
intro 18265
mp 2773 2969 2969
intro 18267
intro 18268
mp 18129 2969 18269
intro 18270
dne 18271
mp 2773 18266 18272
intro 18273
imp 2767 5296
imp 2225 18130
imp 18276 89
imp 18275 18277
mp 18276 2969 2969
intro 18279
intro 18280
mp 18278 2969 18281
intro 18282
dne 18283
= 0 127
imp 18285 89
= 2 142
imp 18287 89
all 18288
imp 18289 89
spec 3768 127 3769
spec 112 127 2969
mp 18290 18291 18292
subst 206 0 127 2969 3774
mp 2767 2969 18294
intro 18295
mp 18286 18293 18296
mp 2225 18284 18297
mp 18130 18274 18298
intro 18299
mp 9801 2969 2969
mp 1886 18301 2969
intro 18302
mp 18123 18300 18303
mp 37 2969 18304
intro 18305
gen 18306
mp 1888 2969 18307
intro 18308
dne 18309
intro 18310
mp 1889 2969 2969
intro 18312
intro 18313
mp 1891 2969 18314
intro 18315
dne 18316
mp 1889 18311 18317
intro 18318
mp 1769 2969 2969
intro 18320
intro 18321
mp 1891 2969 18322
intro 18323
dne 18324
mp 1769 18319 18325
intro 18326
mp 1893 2969 2969
intro 18328
intro 18329
mp 1895 2969 18330
intro 18331
dne 18332
mp 1475 18333 3778
mp 1892 18327 18334
mp 119 2969 18335
intro 18336
mp 1508 2969 2969
intro 18338
intro 18339
mp 1519 2969 18340
intro 18341
dne 18342
mp 1470 18343 2969
subst 261 1 127 18344 6275
mp 1884 2969 2969
intro 18346
intro 18347
mp 1895 2969 18348
intro 18349
dne 18350
mp 1470 18351 2969
subst 1659 127 1 18345 18352
mp 119 2969 18353
intro 18354
mp 2817 18337 18355
intro 18356
dne 18357
intro 18358
intro 18359
gen 18360
gen 18361
gen 18362
gen 18363
mp 1902 18121 18364
intro 18365
+ 142 684
= 18367 5655
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
= 480 564
imp 18375 89
all 18376
imp 18377 89
imp 11429 1659
imp 18378 18379
imp 18374 18380
imp 17968 119
imp 859 18382
imp 5808 18383
all 18384
spec 1774 142 2969
spec 18385 5 18386
spec 18381 1 18387
= 17638 5442
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
= 18367 5824
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
imp 5823 18374
imp 18402 18403
= 17981 5473
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
= 17981 5801
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 5808 18418
imp 18411 18419
all 18420
+ 142 16439
+ 127 16441
= 18422 18423
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
+ 127 16439
+ 17 16441
= 18431 18432
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
= 18422 18432
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18439 18446
imp 18430 18447
all 18448
all 18449
spec 1796 142 2969
spec 18450 5 18451
spec 18421 127 18452
spec 18404 1 18453
imp 4800 3464
= 17923 635
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
imp 11429 18460
imp 18461 89
imp 3566 18462
imp 18463 89
imp 18455 18464
imp 18465 89
imp 18466 5831
spec 17702 142 17703
spec 18467 5 18468
mp 1847 18469 2969
mp 18395 18454 18470
+ 635 686
= 5816 18472
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 5793 5823
imp 18479 18480
+ 584 750
= 18482 5473
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
all 18487
imp 18488 89
= 18482 5801
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 5808 18496
imp 18489 18497
all 18498
spec 18450 127 18451
spec 18499 17 18500
spec 18481 1 18501
mp 1871 18502 2969
= 5509 1864
imp 18504 89
all 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
= 685 5453
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 5662 18517
spec 5841 1 5842
spec 18518 17 18519
imp 4800 1507
= 17923 142
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
imp 11429 18526
imp 18527 89
imp 3566 18528
imp 18529 89
imp 18521 18530
imp 18531 89
= 685 18472
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
all 18537
imp 18538 89
imp 18532 18539
spec 5539 142 5540
spec 18540 1 18541
mp 1860 18542 2969
mp 18510 18520 18543
mp 17652 18503 18544
mp 5647 18471 18545
mp 17645 18388 18546
mp 1844 2969 2969
intro 18548
intro 18549
mp 1846 2969 18550
intro 18551
dne 18552
= 0 142
imp 18554 89
= 2 635
imp 18556 89
all 18557
imp 18558 89
spec 3768 142 3769
spec 112 142 2969
mp 18559 18560 18561
subst 206 0 142 2969 3774
mp 1825 2969 18563
intro 18564
mp 18555 18562 18565
mp 1831 18553 18566
mp 1835 2969 2969
intro 18568
intro 18569
mp 1842 18567 18570
intro 18571
dne 18572
mp 1835 18547 18573
mp 1857 2969 2969
intro 18575
intro 18576
mp 1859 2969 18577
intro 18578
dne 18579
mp 1831 18580 18566
mp 1652 2969 2969
intro 18582
intro 18583
mp 1855 18581 18584
intro 18585
dne 18586
mp 1652 18574 18587
mp 119 2969 18588
intro 18589
mp 1848 2969 2969
intro 18591
intro 18592
mp 1859 2969 18593
intro 18594
dne 18595
mp 1825 18596 2969
subst 261 1 17 18597 6275
+ 635 1808
+ 142 48
= 18599 18600
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 8025
imp 8025 18607
imp 18609 89
imp 18608 18610
+ 564 1808
= 18612 1810
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18619 8026
imp 8026 18619
imp 18621 89
imp 18620 18622
imp 18623 89
spec 1823 127 2969
spec 18624 17 18625
mp 18608 2969 2969
intro 18627
intro 18628
mp 18611 18626 18629
intro 18630
dne 18631
+ 564 69
= 18633 5774
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
subst 18640 142 0 2969 2969
mp 18607 18632 18641
subst 8026 17 1 18598 18642
mp 1827 2969 2969
intro 18644
intro 18645
mp 1846 2969 18646
intro 18647
dne 18648
mp 1825 18649 2969
subst 1659 127 1 18643 18650
mp 119 2969 18651
intro 18652
mp 4797 18590 18653
intro 18654
dne 18655
intro 18656
mp 1872 2969 18657
= 17638 1864
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
= 1862 5869
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
= 5816 2036
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
imp 18374 5823
imp 18679 18680
spec 18499 5 18500
spec 18681 17 18682
imp 18374 2043
spec 5841 5 5842
spec 18684 127 18685
mp 18395 18686 18470
mp 18672 18683 18687
subst 515 5 1 2969 4857
subst 18539 1 5 18689 18543
mp 18665 18688 18690
intro 18691
mp 1873 18658 18692
intro 18693
intro 18694
intro 18695
gen 18696
gen 18697
gen 18698
gen 18699
gen 18700
mp 1883 18366 18701
intro 18702
* 0 17
+ 142 18704
= 18705 1
= 1809 1
= 1809 128
spec 49 1 2969
refl 1810
law 18710
subst 18708 48 0 18709 18711
subst 18707 7292 17 7296 18712
subst 18706 1810 17 18713 2969
= 1 18705
= 18705 143
spec 49 5 2969
refl 1809
law 18718
subst 18716 1808 0 18717 18719
subst 18706 7293 127 12644 18720
subst 18715 1809 127 18721 18719
subst 8026 1809 17 18714 18722
mp 8025 2969 18723
intro 18724
gen 18725
mp 1813 2969 18726
intro 18727
dne 18728
mp 37 2969 18729
intro 18730
gen 18731
mp 1816 2969 18732
intro 18733
dne 18734
intro 18735
mp 1818 2969 18736
+ 142 1808
= 18738 1810
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
all 18743
imp 18744 89
+ 17 1808
= 18746 1810
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
spec 1806 0 2969
spec 18753 5 18754
subst 18745 5 1 2969 18755
intro 18756
mp 1819 18737 18757
intro 18758
gen 18759
gen 18760
mp 1824 18703 18761
intro 18762
+ 5 18096
+ 5 70
= 18764 18765
imp 18766 89
all 18767
imp 18768 89
spec 1803 0 2969
+ 1 18092
= 18771 18771
spec 18767 0 2969
refl 18771
law 18774
mp 18772 18773 18775
intro 18776
mp 18769 18770 18777
intro 18778
gen 18779
gen 18780
mp 1807 18763 18781
intro 18782
= 18482 2076
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
+ 749 16439
= 18791 16522
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
* 749 148
+ 584 18799
= 18800 2076
imp 18801 89
all 18802
imp 18803 89
spec 18796 150 2969
* 584 150
+ 564 18806
* 584 25
+ 142 18808
= 18807 18809
spec 18802 25 2969
= 18800 1
+ 564 5908
+ 18813 684
* 749 142
+ 584 18815
* 749 17
+ 18816 18817
= 18818 1
+ 635 6083
+ 18820 684
+ 564 6954
+ 18822 18817
= 18823 1
+ 5452 6083
+ 564 18817
+ 18826 6954
= 18827 1
+ 2036 6083
+ 17981 6954
= 18830 1
+ 6061 142
+ 5939 18832
* 749 150
+ 635 18834
= 1 18835
= 18835 1
+ 5939 6061
+ 142 18838
* 127 749
+ 860 18840
+ 635 18841
= 18842 1
+ 142 6061
+ 5939 18844
+ 635 18840
+ 860 18846
+ 860 1
= 18847 18848
spec 6052 6061 6053
refl 18845
law 18851
subst 18849 18844 18832 18850 18852
+ 635 18848
+ 860 3443
= 18854 18855
spec 7527 5939 7528
spec 18856 6061 18857
subst 18843 18845 18833 18853 18858
= 18835 3443
= 18834 1
* 584 42
* 749 1756
= 18863 1
+ 686 6083
+ 750 6954
= 18866 1
+ 5939 6083
+ 860 6954
= 18869 18848
= 752 9038
spec 66 584 2969
spec 18871 17 18872
refl 18868
law 18874
subst 18870 6083 6061 18873 18875
+ 1 6954
= 18866 18877
spec 18871 1 18872
refl 18865
law 18880
subst 18878 686 5939 18879 18881
subst 18867 18868 18838 18876 18882
* 749 8
+ 750 752
= 18884 18885
* 653 8
+ 16439 16441
= 18887 18888
all 18889
spec 74 584 2969
spec 18890 1 18891
spec 18886 17 18892
subst 18864 18865 18838 18883 18893
= 18834 752
spec 7536 1 7537
refl 18808
law 18897
subst 18895 25 42 18896 18898
subst 18861 18862 18838 18894 18899
refl 18809
law 18901
subst 18860 18808 18838 18900 18902
subst 18837 18839 18833 18859 18903
subst 18836 18809 18833 18904 18902
+ 5939 142
+ 18906 6061
+ 860 635
+ 18908 18840
= 18909 1
+ 18908 1
= 18911 18855
* 17 653
+ 18913 5
+ 18914 1
+ 18913 8
= 18915 18916
all 18917
spec 23 5939 2969
spec 18918 142 18919
spec 18912 6061 18920
subst 18910 18845 18833 18853 18921
+ 18906 6083
+ 18908 6954
= 18924 18911
refl 18923
law 18926
subst 18925 6083 6061 18873 18927
= 18830 18877
= 17981 1
+ 142 5939
spec 6052 5939 6053
= 17981 3443
refl 2036
law 18934
subst 18933 686 5939 18879 18935
subst 18930 18931 18906 18932 18936
refl 18829
law 18938
subst 18929 2036 18906 18937 18939
subst 18831 18923 18907 18928 18940
subst 18831 18907 18833 18922 18941
subst 18831 18833 18809 18905 18942
= 18827 18877
refl 18825
law 18945
subst 18944 5452 2036 2969 18946
subst 18828 18829 18809 18943 18947
+ 6061 635
+ 585 18949
= 1 18827
+ 585 635
+ 18952 6061
* 17 749
+ 18954 564
+ 18955 18840
= 18956 1
+ 635 6061
+ 585 18958
+ 564 18840
+ 18954 18960
+ 18954 1
= 18961 18962
spec 11789 6061 11790
refl 18959
law 18965
subst 18963 18958 18949 18964 18966
+ 18955 1
+ 18954 6405
= 18968 18969
+ 7703 5
+ 18971 1
+ 7703 8
= 18972 18973
all 18974
spec 23 585 2969
spec 18975 635 18976
spec 18970 6061 18977
subst 18957 18959 18950 18967 18978
+ 18952 6083
+ 18955 6954
= 18981 18968
refl 18980
law 18983
subst 18982 6083 6061 18873 18984
= 18826 1
+ 635 585
spec 11789 585 11790
= 18826 6405
spec 18871 5 18872
refl 5452
law 18991
subst 18989 684 585 18990 18992
subst 18986 18987 18952 18988 18993
subst 18944 5452 18952 18994 18946
subst 18828 18980 18953 18985 18995
subst 18828 18953 18950 18979 18996
subst 18951 18825 18950 18997 18946
+ 18949 585
+ 18840 564
+ 19000 18954
= 19001 1
+ 6061 18952
+ 18840 18962
+ 18840 1
+ 18954 19005
= 19004 19006
* 142 653
+ 19008 8
+ 19008 1
+ 5 19010
= 19009 19011
all 19012
spec 34 6061 2969
spec 19013 585 19014
spec 19007 635 19015
+ 6061 18987
+ 564 18954
+ 18840 19018
= 19019 19005
refl 19017
law 19021
subst 19020 18987 18952 18988 19022
+ 19000 1
+ 18840 6405
= 19024 19025
+ 19008 5
+ 19027 1
= 19028 19009
all 19029
spec 23 6061 2969
spec 19030 635 19031
spec 19026 585 19032
subst 19002 19017 19003 19023 19033
subst 19002 19003 18950 19016 19034
+ 18949 684
+ 19000 18817
= 19037 19024
refl 19036
law 19039
subst 19038 684 585 18990 19040
+ 1 18817
= 18823 19042
= 18822 1
= 18822 6405
refl 18820
law 19046
subst 19045 6083 6061 18873 19047
subst 19044 18958 18949 18964 19048
refl 18821
law 19050
subst 19043 18820 18949 19049 19051
subst 18824 19036 18999 19041 19052
subst 18824 18999 18950 19035 19053
subst 18824 18950 18825 18998 19054
subst 18824 18825 18809 18948 19055
= 18818 19042
refl 18814
law 19058
subst 19057 18813 18820 2969 19059
subst 18819 18821 18809 19056 19060
+ 5988 564
+ 585 19062
= 1 18818
+ 19062 585
* 142 749
+ 19066 584
+ 19067 18954
= 19068 1
+ 585 564
+ 5988 19070
+ 19066 18962
+ 19066 1
+ 18954 19073
= 19072 19074
* 635 653
+ 19076 8
+ 19076 1
+ 5 19078
= 19077 19079
all 19080
spec 34 5988 2969
spec 19081 585 19082
spec 19075 564 19083
+ 564 585
+ 5988 19085
+ 584 18954
+ 19066 19087
= 19088 19073
+ 1 584
= 6462 19090
spec 15 564 2969
spec 19091 585 19092
refl 19086
law 19094
subst 19089 19085 19070 19093 19095
+ 19067 1
+ 19066 6462
= 19097 19098
+ 19076 5
+ 19100 1
= 19101 19077
all 19102
spec 23 5988 2969
spec 19103 564 19104
spec 19099 585 19105
subst 19069 19086 19071 19096 19106
subst 19069 19071 19063 19084 19107
+ 19062 684
+ 19067 18817
= 19110 19097
refl 19109
law 19112
subst 19111 684 585 18990 19113
= 18816 1
+ 564 5988
spec 19091 5988 19092
= 18816 6462
spec 18871 127 18872
refl 18813
law 19120
subst 19118 5908 5988 19119 19121
subst 19115 19116 19062 19117 19122
subst 19057 18813 19062 19123 19059
subst 18819 19109 19065 19114 19124
subst 18819 19065 19063 19108 19125
subst 19064 18814 19063 19126 19059
+ 585 5988
+ 564 19128
+ 18954 19066
+ 584 19130
= 19131 1
+ 585 19116
+ 584 19066
+ 18954 19134
= 19135 18962
refl 19133
law 19137
subst 19136 19116 19062 19117 19138
+ 584 18962
+ 18954 6462
= 19140 19141
+ 749 8
+ 5 8340
= 19143 19144
all 19145
spec 34 564 2969
spec 19146 585 19147
spec 19142 5988 19148
subst 19132 19133 19063 19139 19149
= 18800 6462
= 18799 1
* 584 1756
* 749 1696
= 19154 1
+ 684 5908
+ 18817 18815
= 19157 1
+ 585 5908
+ 18954 18815
= 19160 18962
refl 19159
law 19162
subst 19161 5908 5988 19119 19163
+ 1 18815
= 19157 19165
refl 19156
law 19167
subst 19166 684 585 18990 19168
subst 19158 19159 19128 19164 19169
* 749 25
+ 18817 752
= 19171 19172
spec 18890 5 18891
spec 19173 127 19174
subst 19155 19156 19128 19170 19175
= 18799 752
spec 5928 5 5929
refl 18806
law 19179
subst 19177 150 1756 19178 19180
subst 19152 19153 19128 19176 19181
refl 18807
law 19183
subst 19151 18806 19128 19182 19184
subst 18812 19129 19063 19150 19185
subst 18812 19063 18814 19127 19186
subst 18812 18814 18809 19061 19187
mp 18810 18811 19188
intro 19189
mp 18804 18805 19190
intro 19191
mp 18798 2969 19192
intro 19193
gen 19194
mp 5879 2969 19195
intro 19196
dne 19197
mp 18790 2969 19198
intro 19199
gen 19200
mp 5882 2969 19201
intro 19202
dne 19203
mp 18679 2969 19204
intro 19205
gen 19206
mp 1711 2969 19207
intro 19208
dne 19209
mp 18672 2969 19210
intro 19211
gen 19212
mp 1714 2969 19213
intro 19214
dne 19215
intro 19216
intro 19217
gen 19218
gen 19219
gen 19220
gen 19221
mp 1797 18783 19222
intro 19223
+ 5 142
= 480 19225
imp 19226 89
all 19227
imp 19228 89
imp 19229 136
imp 1791 19230
+ 5 635
= 184 19232
imp 19233 89
all 19234
imp 19235 89
imp 19236 123
imp 17645 19237
all 19238
spec 1764 17 2969
spec 19239 5 19240
spec 19231 1 19241
mp 1626 19242 2969
= 128 1756
imp 19244 89
all 19245
imp 19246 89
imp 2385 5235
imp 9801 19248
spec 8357 17 8358
spec 19249 42 19250
mp 1769 19251 2969
spec 19245 1 2969
mp 11014 19253 18896
intro 19254
mp 19247 19252 19255
mp 1760 19243 19256
mp 123 6249 19257
= 7 1698
imp 19259 89
all 19260
imp 19261 89
= 184 19225
imp 19263 89
all 19264
imp 19265 89
imp 19266 123
imp 1784 19267
spec 19239 1 19240
spec 19268 5 19269
= 637 5433
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 1791 19277
= 5509 5869
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 17645 19285
all 19286
spec 1638 17 2969
spec 19287 5 19288
spec 19278 1 19289
mp 1626 19290 2969
mp 1635 19270 19291
= 128 1698
imp 19293 89
all 19294
imp 19295 89
spec 5227 11640 5240
mp 1455 19297 2969
= 18 11640
spec 19294 5 2969
spec 7536 5 7537
mp 19299 19300 19301
intro 19302
mp 19296 19298 19303
mp 19262 19292 19304
mp 219 19258 19305
intro 19306
intro 19307
intro 19308
gen 19309
gen 19310
gen 19311
mp 1775 19224 19312
intro 19313
+ 1756 1
= 19315 17
imp 19316 89
all 19317
imp 19318 89
= 480 1696
imp 19320 89
all 19321
imp 19322 89
+ 1696 1
= 19324 5
imp 19325 89
all 19326
imp 19327 89
imp 19328 5235
imp 19323 19329
spec 8357 42 8358
spec 19330 5 19331
mp 1760 19332 2969
imp 201 19328
imp 1784 19334
+ 10152 1
= 19336 5
imp 19337 89
all 19338
imp 19339 89
imp 201 19340
imp 17645 19341
all 19342
spec 1754 17 2969
spec 19343 1 19344
spec 19335 5 19345
mp 1635 19346 19291
imp 2185 1455
spec 359 5 2969
spec 19348 1 19349
mp 215 19350 2969
mp 317 19347 19351
mp 19319 19333 19352
mp 10387 10388 19353
intro 19354
dne 19355
intro 19356
intro 19357
gen 19358
gen 19359
gen 19360
mp 1765 19314 19361
intro 19362
= 128 394
imp 19364 89
all 19365
imp 19366 89
imp 5235 136
imp 19367 19368
spec 11145 6 11146
spec 19369 1 19370
spec 117 5 2969
mp 10978 19371 19372
mp 201 19373 2969
+ 127 142
+ 19375 1
= 19376 17
imp 19377 89
all 19378
imp 19379 89
= 174 17
imp 19381 89
all 19382
imp 19383 89
= 19376 150
imp 19385 89
all 19386
imp 19387 89
+ 142 635
+ 19389 1
= 19390 148
imp 19391 89
all 19392
imp 19393 89
= 149 5
imp 19395 89
all 19396
imp 19397 89
= 19390 5
imp 19399 89
all 19400
imp 19401 89
imp 19398 19402
imp 19394 19403
+ 635 564
+ 19405 1
= 19406 17
imp 19407 89
all 19408
imp 19409 89
= 19406 5
imp 19411 89
all 19412
imp 19413 89
imp 123 19414
imp 19410 19415
all 19416
spec 140 1698 2969
spec 19417 25 19418
spec 19404 5 19419
= 19390 7588
imp 19421 89
all 19422
imp 19423 89
imp 3447 19424
imp 11195 19425
= 3443 635
imp 19427 89
all 19428
imp 19429 89
= 9839 2309
imp 19431 89
all 19432
imp 19433 89
imp 123 19434
imp 19430 19435
all 19436
= 6405 127
imp 19438 89
all 19439
imp 19440 89
+ 11478 1
= 19442 150
imp 19443 89
all 19444
imp 19445 89
imp 123 19446
imp 19441 19447
all 19448
all 19449
spec 159 17 2969
spec 19450 17 19451
spec 19437 127 19452
spec 19426 1 19453
mp 5116 19454 13336
imp 207 3447
imp 1125 19456
spec 312 127 2969
spec 19457 1 19458
+ 148 638
= 1707 19460
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 3033
imp 3033 19467
imp 19469 89
imp 19468 19470
+ 9838 1863
= 1862 19472
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 1125
imp 1125 19479
imp 19481 89
imp 19480 19482
imp 19483 89
+ 1729 686
= 5654 19485
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
= 1863 5
imp 19493 89
all 19494
imp 19495 89
imp 19492 19496
imp 19496 19492
imp 19498 89
imp 19497 19499
imp 19500 89
all 19501
spec 1744 127 2969
spec 19502 17 19503
spec 19484 1 19504
mp 19468 2969 2969
intro 19506
intro 19507
mp 19471 19505 19508
intro 19509
dne 19510
= 1 150
refl 25
law 19513
subst 19512 25 5 2969 19514
subst 5647 5 25 19515 2969
mp 19467 19511 19516
mp 3033 19459 19517
mp 207 19518 2969
mp 2385 19455 19519
mp 19388 19420 19520
= 150 1
imp 19522 19398
spec 125 25 2969
spec 19523 5 19524
mp 120 19525 2969
mp 19384 19521 19526
intro 19527
imp 993 89
imp 8354 19529
spec 204 17 2969
spec 19530 5 19531
mp 5231 19532 2969
= 7293 1
= 7293 128
subst 19535 0 1 6284 7298
subst 19534 25 5 2969 19536
subst 993 7292 5 19537 7299
mp 37 19533 19538
intro 19539
mp 207 19528 19540
mp 19380 2969 19541
intro 19542
gen 19543
mp 122 19374 19544
intro 19545
dne 19546
intro 19547
intro 19548
gen 19549
gen 19550
gen 19551
mp 1755 19363 19552
intro 19553
imp 18018 3033
spec 1614 17 2969
spec 19555 1 19556
+ 1729 1616
+ 7293 1618
= 19558 19559
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
+ 1698 636
+ 7292 638
= 19567 19568
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
all 19573
imp 19574 89
= 1776 17853
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19575 19582
+ 1696 1861
+ 1698 1863
= 19584 19585
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 5876
all 19593
+ 1696 684
+ 1698 686
= 19595 19596
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
= 18367 5453
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19603 19610
all 19611
all 19612
spec 1719 17 2969
spec 19613 1 19614
spec 19594 0 19615
spec 19583 5 19616
+ 142 127
+ 19618 636
= 19619 1777
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
= 1 7292
refl 14165
law 19628
subst 19627 14165 5 14169 19629
refl 8
law 19631
spec 19278 8 19289
mp 1737 19633 2969
subst 19277 8 8 19632 19634
subst 19626 5 14165 19630 19635
mp 19566 19617 19636
mp 17758 19557 19637
intro 19638
mp 1738 2969 19639
= 19558 1628
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
all 19645
imp 19646 89
+ 19618 638
= 637 19648
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 19626 19655
spec 19287 8 19288
spec 19656 5 19657
+ 11858 638
= 637 19659
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19582 19575
imp 5876 19592
all 19668
imp 19610 19603
all 19670
all 19671
spec 1724 17 2969
spec 19672 1 19673
spec 19669 0 19674
spec 19667 5 19675
spec 18019 1 18020
mp 338 19677 2969
mp 17758 19676 19678
subst 19666 8 8 19632 19679
subst 19626 14165 5 14169 19680
mp 19647 19658 19681
intro 19682
mp 1739 19640 19683
intro 19684
gen 19685
gen 19686
gen 19687
mp 1745 19554 19688
intro 19689
= 1617 17751
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
* 127 0
+ 17 19698
= 19699 1605
imp 19700 89
all 19701
imp 19702 89
spec 19695 0 2969
= 18764 5556
spec 19701 1 2969
= 19699 1
= 163 1
+ 0 163
= 1 19709
= 19709 1
+ 0 3801
spec 3 3801 2969
= 19709 2
refl 5556
law 19715
subst 19714 70 3801 4532 19716
subst 19711 19712 3801 19713 19717
subst 19710 5556 3801 19718 19716
subst 19708 3801 5556 19719 4532
subst 4529 70 5 2969 4534
subst 1659 70 5556 19720 19721
= 19699 25
mul0 17
law 19724
refl 18764
law 19726
subst 19723 18096 0 19725 19727
subst 19707 14165 5 14169 19728
subst 19707 5 5556 19722 19729
mp 19705 19706 19730
intro 19731
mp 19703 19704 19732
intro 19733
mp 19697 2969 19734
intro 19735
gen 19736
mp 290 2969 19737
intro 19738
dne 19739
intro 19740
gen 19741
gen 19742
mp 1728 19690 19743
intro 19744
+ 7561 1861
+ 19375 1863
= 19746 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
+ 142 564
+ 19755 684
+ 19389 686
= 19756 19757
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
+ 7561 4751
= 19765 19747
imp 19766 89
all 19767
imp 19768 89
spec 19762 5 2969
spec 19767 1 2969
= 19765 1
+ 17 1707
+ 127 5912
= 19774 1
+ 17 1708
+ 127 5441
= 19777 1
+ 4289 1698
+ 19375 1861
= 1 19780
= 19780 1
+ 1698 4289
+ 19375 1387
= 19784 1
+ 17 12008
+ 127 11559
+ 1387 128
= 19787 19788
spec 7572 4289 7573
spec 19789 127 19790
+ 17 12069
+ 127 12071
= 19793 128
refl 19792
law 19795
subst 19794 12069 12008 12074 19796
+ 127 143
= 19376 19798
spec 7591 127 7592
spec 19799 4289 19800
subst 19785 19792 19786 19797 19801
subst 19785 19786 19779 19791 19802
= 19780 19376
refl 1699
law 19805
subst 19804 638 4289 12155 19806
subst 19782 19783 19779 19803 19807
subst 19781 1699 19779 19808 19806
= 19777 128
= 5441 143
subst 19811 638 4289 12155 6037
subst 5914 12069 12008 12074 19812
refl 19776
law 19814
subst 19810 1708 12008 19813 19815
subst 19778 19786 19779 19791 19816
subst 19778 19779 1699 19809 19817
= 19774 128
refl 19773
law 19820
subst 19819 1707 1708 2969 19821
subst 19775 19776 1699 19818 19822
+ 2134 1696
= 1 19774
+ 2134 142
+ 17 19826
+ 127 11568
+ 5919 128
= 19828 19829
spec 7572 2134 7573
spec 19830 142 19831
+ 142 2134
spec 6052 2134 6053
= 5912 3443
spec 12153 5 12154
refl 1707
law 19837
subst 19835 636 2134 19836 19838
subst 5913 19833 19826 19834 19839
subst 19819 1707 19826 19840 19821
subst 19775 19827 19824 19832 19841
subst 19825 19773 19824 19842 19821
+ 1696 2134
+ 7561 5919
= 19845 1
+ 17 19833
+ 635 5919
+ 127 19848
= 19849 128
refl 19847
law 19851
subst 19850 19833 19826 19834 19852
spec 7587 2134 7593
subst 19846 19847 19827 19853 19854
subst 19846 19827 19824 19832 19855
= 19765 7585
refl 1697
law 19858
subst 19857 636 2134 19836 19859
subst 19772 19844 19824 19856 19860
subst 19772 19824 19773 19843 19861
subst 19772 19773 1699 19823 19862
mp 1700 19771 19863
intro 19864
mp 19769 19770 19865
intro 19866
mp 19764 2969 19867
intro 19868
gen 19869
mp 1711 2969 19870
intro 19871
dne 19872
mp 19754 2969 19873
intro 19874
gen 19875
mp 1714 2969 19876
intro 19877
dne 19878
intro 19879
gen 19880
gen 19881
gen 19882
gen 19883
mp 1725 19745 19884
intro 19885
= 5912 1864
imp 19887 89
all 19888
imp 19889 89
spec 18477 5 2969
spec 19888 1 2969
= 19773 19776
+ 1 5912
+ 1 5441
= 19894 19895
= 5912 5441
imp 19896 19897
+ 1 18813
= 19899 13
= 18813 5
imp 19900 19901
all 19902
spec 46 1707 2969
spec 19903 1708 19904
spec 19898 17 19905
= 1 19777
subst 19907 19776 19779 19817 19815
subst 19782 19779 19776 19908 19808
subst 19772 1699 19776 19909 2969
= 1 19765
subst 19911 1697 19824 19861 19859
subst 19775 19824 1697 19912 19842
subst 19775 1697 19776 19910 19913
mp 19893 19906 19914
mp 1709 19892 19915
intro 19916
mp 19890 19891 19917
intro 19918
mp 18479 2969 19919
intro 19920
gen 19921
mp 1702 2969 19922
intro 19923
dne 19924
mp 1871 2969 19925
intro 19926
gen 19927
mp 1705 2969 19928
intro 19929
dne 19930
intro 19931
gen 19932
gen 19933
gen 19934
gen 19935
mp 1720 19886 19936
intro 19937
+ 163 1
= 19939 142
imp 19940 89
imp 1479 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 1475 19946
imp 19947 89
imp 17791 19948
imp 19949 89
imp 19950 89
all 19951
imp 16869 89
imp 1455 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 443 19958
imp 19959 89
imp 1497 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
spec 1505 17 2969
spec 19965 5 19966
= 1617 17774
imp 19968 89
all 19969
imp 19970 89
imp 19971 89
all 19972
imp 19973 89
spec 19972 1 2969
+ 127 18096
= 18765 19976
spec 1686 0 2969
= 1604 1
+ 163 17
= 19980 1
+ 142 19698
= 1 19982
= 19982 1
= 19982 143
refl 19976
law 19986
subst 19985 18096 0 19725 19987
subst 19984 7293 127 12644 19988
subst 19983 19976 127 19989 19987
= 162 635
imp 19991 89
imp 1652 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 2225 19997
imp 19998 89
imp 18067 19999
imp 20000 89
imp 2767 3464
= 17811 635
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
imp 1479 20007
imp 20008 89
imp 2225 20009
imp 20010 89
imp 20002 20011
imp 20012 89
imp 20013 19940
imp 20001 20014
imp 1825 292
+ 4744 1
= 20017 564
imp 20018 89
imp 11429 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 1831 20024
imp 20025 89
imp 20016 20026
imp 20027 89
imp 1825 1017
= 1849 564
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 1652 20034
imp 20035 89
imp 1831 20036
imp 20037 89
imp 20029 20038
imp 20039 89
imp 20040 1654
imp 20028 20041
all 20042
= 1480 584
imp 20044 89
imp 1479 20045
imp 20046 89
imp 20047 89
all 20048
imp 20049 89
imp 1475 20050
imp 20051 89
imp 1471 20052
imp 20053 89
imp 1470 10920
= 1509 584
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
imp 1455 20060
imp 20061 89
imp 1475 20062
imp 20063 89
imp 20055 20064
imp 20065 89
= 1456 564
imp 20066 20067
imp 20054 20068
all 20069
all 20070
spec 1682 127 2969
spec 20071 17 20072
spec 20043 1 20073
spec 20015 5 20074
mp 19950 20075 2969
mp 1896 20076 2969
subst 19981 127 19976 19990 20077
+ 3801 5
= 1 19980
= 19980 42
refl 1527
law 20082
subst 20081 70 3801 4532 20083
subst 20080 1527 20079 20084 20083
+ 5 3801
spec 11014 3801 11015
= 1604 25
refl 18765
law 20089
subst 20088 70 3801 4532 20090
subst 19979 20086 20079 20087 20091
subst 19979 20079 1527 20085 20092
subst 19979 1527 19976 20078 20093
mp 19977 19978 20094
intro 20095
mp 1688 19975 20096
intro 20097
mp 19974 2969 20098
intro 20099
gen 20100
mp 19952 19967 20101
intro 20102
dne 20103
intro 20104
gen 20105
gen 20106
gen 20107
mp 1695 19938 20108
intro 20109
imp 2767 1470
+ 1171 1
= 20112 635
imp 20113 89
imp 1652 20114
imp 20115 89
imp 20116 89
all 20117
imp 20118 89
imp 2225 20119
imp 20120 89
imp 20111 20121
imp 20122 89
imp 20013 1484
imp 20123 20124
imp 2225 20125
imp 20040 1657
imp 20028 20127
imp 1831 20128
all 20129
imp 20067 89
imp 1455 20131
imp 20132 89
imp 20066 20133
imp 20054 20134
imp 1475 20135
all 20136
all 20137
spec 1676 127 2969
spec 20138 17 20139
spec 20130 5 20140
spec 20126 1 20141
mp 1475 20142 3778
mp 1491 20143 2969
mp 1520 20144 2969
mp 1457 2969 2969
intro 20146
intro 20147
mp 1459 20145 20148
intro 20149
dne 20150
mp 1457 2969 20151
intro 20152
= 2292 1
spec 3 1 2969
= 2292 13
= 833 1
= 833 3801
refl 69
law 20159
subst 20158 17 0 2969 20160
subst 20157 1808 0 18717 20161
refl 1456
law 20163
subst 20156 69 0 20162 20164
subst 20154 2 1 20155 20165
subst 20154 1 127 18344 20166
mp 1457 2969 20167
intro 20168
mp 2817 20153 20169
intro 20170
dne 20171
intro 20172
intro 20173
gen 20174
gen 20175
gen 20176
gen 20177
mp 1683 20110 20178
intro 20179
mp 1488 2969 2969
intro 20181
intro 20182
mp 1490 2969 20183
intro 20184
dne 20185
mp 1475 20186 2969
= 2292 142
imp 20188 89
imp 2773 20189
imp 20190 89
+ 1180 1
= 20192 564
imp 20193 89
imp 11429 20194
imp 20195 89
imp 2768 89
imp 993 20197
+ 1171 5
= 20199 635
imp 20200 89
imp 1835 20201
imp 20202 89
+ 1180 17
= 20204 564
imp 20205 89
imp 18378 20206
imp 20207 89
imp 18153 18195
imp 20208 20209
= 435 584
imp 20211 89
all 20212
imp 20213 89
+ 1202 127
= 20215 584
imp 20216 89
imp 20214 20217
imp 20218 89
= 635 5
imp 20220 19529
imp 20221 89
imp 18172 20222
imp 20219 20223
all 20224
+ 3284 17
= 20226 749
imp 20227 89
imp 8339 20228
imp 20229 89
= 564 5
imp 20231 1660
imp 20232 89
imp 18192 20233
imp 20230 20234
all 20235
all 20236
spec 18218 127 18234
spec 20237 5 20238
spec 20225 1 20239
spec 20210 17 20240
mp 20203 20241 2969
mp 18132 20242 2969
mp 2768 2969 2969
intro 20244
intro 20245
mp 20198 20243 20246
intro 20247
dne 20248
subst 20196 5 17 20249 2969
intro 20250
mp 18132 20251 18250
mp 1648 2969 20252
intro 20253
gen 20254
mp 18126 2969 20255
intro 20256
dne 20257
intro 20258
mp 18127 20259 18264
intro 20260
mp 2773 20261 18272
intro 20262
mp 2225 18284 2969
mp 18130 20263 20264
intro 20265
mp 1481 2969 2969
intro 20267
intro 20268
mp 1483 2969 20269
intro 20270
dne 20271
mp 1481 20266 20272
intro 20273
mp 1479 2969 2969
intro 20275
intro 20276
mp 1483 2969 20277
intro 20278
dne 20279
mp 1479 20274 20280
intro 20281
mp 1484 20282 2969
mp 20191 2969 20283
intro 20284
gen 20285
mp 1486 20187 20286
intro 20287
dne 20288
intro 20289
intro 20290
intro 20291
gen 20292
gen 20293
gen 20294
gen 20295
mp 1677 20180 20296
intro 20297
= 635 208
imp 20299 89
all 20300
spec 1433 142 2969
spec 17717 142 17718
mp 11199 20303 17723
intro 18248
intro 20305
mp 1647 2969 20306
intro 20307
dne 20308
mp 1643 20304 20309
mp 1831 20302 20310
= 142 17
imp 1658 89
imp 20312 20313
imp 20314 89
= 435 6
imp 20316 89
all 20317
imp 20318 89
* 208 142
+ 20320 127
= 20321 564
imp 20322 89
imp 20319 20323
imp 20324 89
* 208 17
+ 20326 5
= 20327 564
imp 20328 89
imp 188 20329
imp 20330 89
= 3443 127
imp 20332 89
all 20333
imp 20334 89
imp 3172 3946
imp 9894 20336
spec 229 142 2969
spec 20337 17 20338
= 480 183
imp 20340 89
all 20341
imp 20342 89
+ 13231 17
= 20344 584
+ 58 142
= 20346 584
imp 20347 992
imp 20345 20348
imp 20343 20349
= 435 394
imp 20351 89
all 20352
imp 20353 89
+ 14419 127
= 20355 749
+ 14911 635
= 20357 749
imp 20358 219
imp 20356 20359
imp 20354 20360
all 20361
= 1032 434
imp 20363 89
all 20364
imp 20365 89
+ 2917 142
= 20367 653
= 1309 653
imp 20369 219
imp 20368 20370
imp 20366 20371
all 20372
all 20373
= 1290 718
= 1293 718
imp 20376 219
imp 20375 20377
imp 1289 20378
all 20379
all 20380
all 20381
= 1290 3637
= 1293 3637
imp 20384 219
imp 20383 20385
imp 1289 20386
all 20387
all 20388
all 20389
all 20390
spec 1302 564 2969
spec 20391 1 20392
spec 20382 5 20393
spec 20374 127 20394
spec 20362 17 20395
spec 20350 142 20396
mp 188 20397 2969
mp 20328 20398 2969
mp 20322 20399 2969
mp 20335 20339 20400
= 1032 183
imp 20402 89
all 20403
imp 20404 89
+ 11033 142
= 20406 584
+ 58 17
= 20408 584
imp 20409 3172
imp 20407 20410
imp 20405 20411
= 2985 394
imp 20413 89
all 20414
imp 20415 89
+ 14419 635
= 20417 749
+ 14911 127
= 20419 749
imp 20420 219
imp 20418 20421
imp 20416 20422
all 20423
= 3119 434
imp 20425 89
all 20426
imp 20427 89
+ 2917 564
= 20429 653
imp 20430 20370
imp 20428 20431
all 20432
all 20433
spec 20382 127 20393
spec 20434 5 20435
spec 20424 142 20436
spec 20412 17 20437
mp 20319 20438 2969
mp 20322 20439 2969
mp 20328 20440 2969
mp 3908 20401 20441
mp 20312 2969 20442
+ 20320 5
= 20321 20444
= 5927 42
imp 20446 20312
= 6051 13
imp 20448 20220
all 20449
spec 46 127 2969
spec 20450 5 20451
spec 20447 20320 20452
= 20406 1
= 20344 20408
subst 1017 142 17 20442 3798
refl 20327
law 20457
subst 20455 17 142 20456 20458
= 1 20344
subst 20460 20327 564 2969 20458
subst 9390 20327 20444 20459 20461
subst 20454 564 20444 20462 2969
mp 20445 20453 20463
mp 1658 20443 20464
intro 20465
intro 20466
mp 20328 2969 2969
intro 20468
intro 20469
mp 20330 2969 20470
intro 20471
dne 20472
mp 20328 20467 20473
intro 20474
mp 188 2969 2969
intro 20476
intro 20477
mp 20330 2969 20478
intro 20479
dne 20480
mp 188 20475 20481
intro 20482
+ 2554 17
= 20484 584
imp 20485 89
imp 5235 20486
imp 20487 89
subst 20488 635 208 2969 2969
mp 20331 20483 20489
intro 20490
mp 20322 2969 2969
intro 20492
intro 20493
mp 20324 2969 20494
intro 20495
dne 20496
mp 20322 20491 20497
intro 20498
mp 20319 2969 2969
intro 20500
intro 20501
mp 20324 2969 20502
intro 20503
dne 20504
mp 20319 20499 20505
intro 20506
= 1032 5
imp 20508 89
all 20509
imp 20510 89
+ 4289 142
= 20512 584
imp 20513 89
imp 20511 20514
imp 20515 89
subst 20516 635 208 2969 2969
mp 20325 20507 20517
mp 20315 2969 20518
intro 20519
gen 20520
mp 20301 20311 20521
intro 20522
dne 20523
intro 20524
intro 20525
gen 20526
gen 20527
gen 20528
gen 20529
gen 20530
gen 20531
mp 1670 20298 20532
intro 20533
spec 5447 1 2969
= 1619 1617
spec 5435 5 2969
+ 142 4744
= 1 20538
refl 1617
law 20540
subst 20539 1617 1619 2969 20541
mp 20536 20537 20542
intro 20543
mp 5437 20535 20544
intro 20545
mp 5449 2969 20546
intro 20547
gen 20548
mp 1622 2969 20549
intro 20550
dne 20551
mp 5440 2969 20552
intro 20553
gen 20554
mp 1625 2969 20555
intro 20556
dne 20557
intro 20558
gen 20559
gen 20560
gen 20561
mp 1639 20534 20562
intro 20563
+ 127 161
= 1618 20565
imp 20566 89
all 20567
imp 20568 89
= 1618 161
imp 20570 89
all 20571
imp 20572 89
= 638 7588
imp 20574 89
all 20575
imp 20576 89
= 638 142
imp 20578 89
all 20579
imp 20580 89
imp 20577 20581
imp 1125 20582
= 1863 18
imp 20584 89
all 20585
imp 20586 89
= 1863 17
imp 20588 89
all 20589
imp 20590 89
imp 20587 20591
imp 19496 20592
all 20593
spec 1602 127 2969
spec 20594 17 20595
spec 20583 163 20596
= 163 163
spec 20571 5 2969
refl 163
law 20600
mp 20598 20599 20601
intro 20602
mp 20573 20597 20603
= 330 1604
spec 20567 1 2969
= 1 20565
refl 1604
law 20608
subst 20607 1604 1605 2969 20609
+ 0 1616
= 1 20611
= 20611 1
+ 0 2554
spec 3 2554 2969
= 20611 2
refl 1605
law 20617
subst 20616 330 2554 5037 20618
subst 20613 20614 2554 20615 20619
subst 20612 1605 2554 20620 20618
subst 6771 2554 1605 20621 5037
subst 6771 1605 1604 20610 20622
mp 20605 20606 20623
intro 20624
mp 20569 20604 20625
mp 2737 2969 20626
intro 20627
gen 20628
mp 1608 2969 20629
intro 20630
dne 20631
mp 334 2969 20632
intro 20633
gen 20634
mp 1611 2969 20635
intro 20636
dne 20637
intro 20638
gen 20639
gen 20640
mp 1615 20564 20641
intro 20642
= 330 11640
imp 20644 89
all 20645
imp 20646 89
= 1618 17
imp 20648 89
all 20649
imp 20650 89
= 1618 18
imp 20652 89
all 20653
imp 20654 89
imp 20655 3033
imp 20651 20656
= 638 18
imp 20658 89
all 20659
imp 20660 89
imp 20661 1125
imp 3836 20662
all 20663
spec 1597 17 2969
spec 20664 1 20665
spec 20657 5 20666
mp 338 20667 2969
subst 3033 8 13 11886 2969
mp 20647 20668 20669
intro 20670
intro 20671
gen 20672
gen 20673
gen 20674
mp 1603 20643 20675
intro 20676
= 1618 1729
imp 20678 89
all 20679
= 638 127
imp 20681 89
all 20682
imp 20683 89
+ 19618 1
= 20685 142
imp 20686 89
all 20687
imp 20688 89
subst 1507 17 0 2969 8035
spec 102 142 2969
subst 19496 0 17 20690 20691
intro 20692
= 128 0
imp 20694 89
all 20695
imp 20696 89
spec 1588 17 2969
+ 0 142
= 19376 20699
imp 20700 89
all 20701
imp 20702 89
+ 0 5
= 7589 20704
imp 20705 89
all 20706
imp 20707 89
= 143 0
imp 20709 89
all 20710
imp 20711 89
imp 20708 20712
+ 2309 1
= 20714 18
imp 20715 89
all 20716
imp 20717 89
imp 20718 10145
all 20719
spec 181 17 2969
spec 20720 0 20721
spec 20713 127 20722
= 20685 20699
imp 20724 89
all 20725
imp 20726 89
= 19376 19618
imp 20728 89
all 20729
imp 20730 89
+ 635 142
= 19390 20732
imp 20733 89
all 20734
imp 20735 89
+ 20732 1
= 20737 5
imp 20738 89
all 20739
imp 20740 89
imp 20741 19402
imp 20736 20742
+ 0 127
spec 19417 1729 19418
spec 20743 20744 20745
= 1698 1729
= 19375 1
imp 20748 19402
spec 125 1698 2969
spec 20749 1729 20750
= 1 19618
spec 5928 17 5929
refl 1729
law 20754
subst 20752 1729 1698 20753 20755
mp 20747 20751 20756
mp 20731 20746 20757
= 143 20699
imp 20759 89
all 20760
imp 20761 89
= 20737 635
imp 20763 89
all 20764
imp 20765 89
imp 3447 20741
imp 20766 20767
+ 564 635
+ 20769 1
= 20770 17
imp 20771 89
all 20772
imp 20773 89
= 20770 5
imp 20775 89
all 20776
imp 20777 89
imp 123 20778
imp 20774 20779
all 20780
spec 140 1729 2969
spec 20781 127 20782
spec 20768 20744 20783
mp 20689 20784 2969
= 127 20744
spec 11182 20744 11183
= 1 20699
spec 3 127 2969
refl 20744
law 20790
subst 20788 20744 127 20789 20791
mp 20786 20787 20792
mp 20762 20785 20793
mp 20727 20758 20794
mp 20703 20723 20795
mp 20697 20698 20796
mp 1470 20693 20797
intro 20798
= 18149 142
imp 20800 89
all 20801
imp 20802 89
= 20685 636
imp 20804 89
all 20805
imp 20806 89
= 20737 4751
imp 20808 89
all 20809
imp 20810 89
+ 4751 1
= 20812 5
imp 20813 89
all 20814
imp 20815 89
imp 20816 20741
imp 20811 20817
spec 20781 1618 20782
spec 20818 127 20819
= 1729 1618
= 19618 1
imp 20822 20741
spec 125 1729 2969
spec 20823 1618 20824
= 1 636
refl 1618
law 20827
subst 20826 1618 1729 2969 20828
mp 20821 20825 20829
mp 20807 20820 20830
= 20017 142
imp 20832 89
all 20833
imp 20834 89
= 18149 4744
imp 20836 89
all 20837
imp 20838 89
= 20812 6690
imp 20840 89
all 20841
imp 20842 89
+ 6690 1
= 20844 5
imp 20845 89
all 20846
imp 20847 89
imp 20848 20816
imp 20843 20849
+ 5908 1
= 20851 17
imp 20852 89
all 20853
imp 20854 89
= 20851 5
imp 20856 89
all 20857
imp 20858 89
imp 123 20859
imp 20855 20860
all 20861
spec 140 1618 2969
spec 20862 1616 20863
spec 20850 127 20864
= 6405 564
imp 20866 89
all 20867
imp 20868 89
= 20812 1861
imp 20870 89
all 20871
imp 20872 89
imp 123 20873
imp 20869 20874
= 6462 584
imp 20876 89
all 20877
imp 20878 89
+ 6083 1
= 20880 684
imp 20881 89
all 20882
imp 20883 89
imp 123 20884
imp 20879 20885
all 20886
= 8340 127
imp 20888 89
all 20889
imp 20890 89
+ 18817 1
= 20892 163
imp 20893 89
all 20894
imp 20895 89
imp 123 20896
imp 20891 20897
all 20898
all 20899
spec 172 142 2969
spec 20900 142 20901
spec 20887 1 20902
spec 20875 5 20903
spec 107 142 2969
mp 19430 20904 20905
imp 2185 2181
spec 221 5 2969
spec 20907 1 20908
mp 215 20909 2969
mp 219 20906 20910
mp 20839 20865 20911
= 1616 127
= 4744 1
imp 20914 20848
spec 125 1616 2969
spec 20915 127 20916
mp 20913 20917 2969
mp 20835 20912 20918
mp 20803 20831 20919
mp 20689 20799 20920
mp 20684 2969 20921
intro 20922
= 1863 142
imp 20924 89
all 20925
imp 20926 89
spec 20925 1 2969
= 5433 19618
= 12159 5927
= 1861 142
imp 20930 20931
+ 1 6083
= 20933 13
= 6083 5
imp 20934 20935
all 20936
spec 46 638 2969
spec 20937 127 20938
spec 20932 142 20939
= 1862 1
+ 4744 638
+ 6690 1861
= 20943 1
* 635 25
* 564 150
= 20946 1
= 20946 1863
refl 20945
law 20949
subst 20948 25 5 2969 20950
subst 20947 636 19618 2969 20951
= 1 20946
* 564 128
+ 6690 1863
= 20954 20955
* 584 8
+ 684 686
= 20957 20958
all 20959
spec 74 635 2969
spec 20960 17 20961
spec 20956 1 20962
subst 20953 20945 20942 20963 20950
subst 20944 20945 19618 20952 20964
= 1862 12159
= 1 6690
refl 4744
law 20968
subst 20967 4744 142 2969 20969
refl 5433
law 20971
subst 20966 142 4744 20970 20972
subst 20941 20942 19618 20965 20973
mp 20929 20940 20974
mp 20681 20928 20975
intro 20976
mp 20927 2969 20977
intro 20978
gen 20979
mp 122 2969 20980
intro 20981
dne 20982
mp 20684 2969 20983
intro 20984
mp 215 20923 20985
intro 20986
dne 20987
mp 20684 2969 20988
intro 20989
gen 20990
mp 20680 2969 20991
intro 20992
dne 20993
mp 20651 2969 20994
intro 20995
gen 20996
mp 333 2969 20997
intro 20998
dne 20999
intro 21000
intro 21001
gen 21002
gen 21003
gen 21004
mp 1598 20677 21005
intro 21006
spec 229 1 2969
spec 228 0 21008
mp 1587 21009 2969
mp 112 21010 13249
intro 21011
gen 21012
mp 1589 21007 21013
intro 21014
spec 16674 1 2969
subst 515 5 1570 2969 4857
= 17184 1
= 17187 1
+ 1 55
= 17190 8
refl 21020
law 21022
subst 21021 55 1 4004 21023
= 17187 15350
refl 17110
law 21026
subst 21025 55 1 4004 21027
subst 21019 21020 1570 21024 21028
spec 17111 1 17112
subst 21018 17110 1570 21029 21030
= 1975 64
subst 21032 249 3063 3081 17367
subst 17288 17109 1570 21031 21033
subst 17288 1570 5 21017 21034
mp 1575 21016 21035
intro 21036
mp 16676 2969 21037
intro 21038
gen 21039
mp 1573 2969 21040
intro 21041
dne 21042
intro 21043
mp 1579 2969 21044
spec 16658 1 2969
subst 17365 1277 5 2969 17367
subst 1659 1277 1570 21034 21047
mp 1571 21046 21048
intro 21049
mp 16660 2969 21050
intro 21051
gen 21052
mp 1577 2969 21053
intro 21054
dne 21055
intro 21056
mp 1580 21045 21057
intro 21058
gen 21059
mp 1584 21015 21060
intro 21061
= 8 51
imp 21063 89
all 21064
imp 21065 89
spec 228 51 21008
spec 246 51 5220
mp 1562 2969 2969
intro 21069
intro 21070
mp 1564 2969 21071
intro 21072
dne 21073
spec 1438 51 2969
mp 1549 21074 21075
mp 1553 2969 2969
intro 21077
intro 21078
mp 1560 21076 21079
intro 21080
dne 21081
mp 1553 21068 21082
mp 21066 21067 21083
spec 3768 1 3769
mp 112 21085 13249
subst 206 0 1 2969 3774
mp 206 2969 21087
intro 21088
mp 3766 21086 21089
mp 302 21084 21090
intro 21091
intro 21092
gen 21093
gen 21094
mp 1569 21062 21095
intro 21096
= 1456 142
imp 21098 89
imp 1455 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
all 21105
imp 21106 89
imp 302 21107
spec 1468 5 2969
spec 21108 1 21109
mp 302 21110 21090
imp 1520 89
all 21112
imp 21113 89
imp 20013 89
all 21115
imp 21116 89
spec 21115 1 2969
imp 1484 20013
imp 1657 20040
all 21120
imp 20133 20066
all 21122
all 21123
spec 1524 127 2969
spec 21124 17 21125
spec 21121 5 21126
spec 21119 1 21127
mp 1460 21128 2969
mp 1520 21118 21129
intro 21130
mp 21117 2969 21131
intro 21132
gen 21133
mp 1462 2969 21134
intro 21135
dne 21136
mp 21114 2969 21137
intro 21138
gen 21139
mp 1465 21111 21140
intro 21141
dne 21142
mp 1541 2969 21143
intro 21144
= 5 5
imp 206 21146
+ 59 17
= 21148 17
imp 21149 89
all 21150
imp 21151 89
imp 21152 89
imp 201 21153
imp 21154 89
imp 302 21155
imp 21156 89
imp 21147 21157
imp 21158 89
spec 1539 5 2969
intro 4857
mp 21147 2969 21161
mp 302 6568 2969
mp 3765 21163 6284
intro 21164
dne 21165
intro 21166
mp 21156 21162 21167
intro 21168
mp 21159 21160 21169
intro 21170
mp 1541 2969 21171
intro 21172
mp 207 21145 21173
intro 21174
dne 21175
gen 21176
gen 21177
mp 1543 21097 21178
intro 21179
spec 6566 17 6567
imp 201 302
imp 15912 21182
spec 3059 208 3060
spec 21183 17 21184
spec 17720 1 17721
mp 112 21186 13249
mp 1438 21185 21187
mp 1459 2969 5251
intro 21189
dne 21190
mp 1455 21188 21191
mp 1475 21181 21192
mp 3759 21193 20690
intro 21194
dne 21195
intro 21196
mp 1508 2969 21197
mp 1455 2969 21191
spec 1511 5 2969
mp 1459 2969 20148
intro 21201
dne 21202
mp 1457 21200 21203
intro 21204
mp 1513 21199 21205
intro 21206
intro 21207
mp 1517 21198 21208
intro 21209
intro 21210
gen 21211
gen 21212
gen 21213
gen 21214
mp 1525 21180 21215
intro 21216
imp 19952 89
imp 1657 89
all 21219
imp 21220 89
imp 2225 21221
imp 21222 89
imp 17810 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
spec 21226 5 2969
imp 1484 20123
imp 1657 20028
all 21231
imp 20133 20054
all 21233
all 21234
spec 1495 127 2969
spec 21235 17 21236
spec 21232 5 21237
spec 21230 1 21238
mp 1460 21239 2969
mp 1491 21229 21240
intro 21241
mp 21228 2969 21242
intro 21243
gen 21244
mp 1462 2969 21245
intro 21246
dne 21247
mp 21218 2969 21248
intro 21249
gen 21250
mp 1465 21111 21251
intro 21252
dne 21253
mp 1504 2969 21254
intro 21255
imp 206 18040
+ 18092 1
= 21258 17
imp 21259 89
imp 317 21260
imp 21261 89
imp 21262 89
all 21263
imp 21264 89
imp 302 21265
imp 21266 89
imp 21257 21267
imp 21268 89
spec 1502 0 2969
mp 21257 2969 18089
mp 21266 21271 21167
intro 21272
mp 21269 21270 21273
intro 21274
mp 1504 2969 21275
intro 21276
mp 207 21256 21277
intro 21278
dne 21279
gen 21280
gen 21281
mp 1506 21217 21282
intro 21283
mp 1471 2969 21197
spec 1485 1 2969
mp 1460 21286 2969
intro 21287
intro 21288
mp 1488 21285 21289
intro 21290
intro 21291
gen 21292
gen 21293
gen 21294
gen 21295
mp 1496 21284 21296
intro 21297
imp 19946 89
all 21299
imp 21300 89
imp 19958 89
all 21302
imp 21303 89
= 7 183
imp 21305 89
all 21306
imp 21307 89
+ 14911 5
= 21309 142
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 21308 21314
imp 21315 89
imp 21316 89
all 21317
spec 1450 1 2969
spec 1449 17 21319
+ 2917 1
= 21321 635
imp 21322 89
imp 5219 21323
imp 21324 89
imp 21325 89
all 21326
imp 21327 89
imp 21328 89
all 21329
imp 21330 89
+ 608 1
= 21332 564
imp 21333 89
imp 13342 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
spec 21340 1 2969
imp 1307 21311
imp 21344 89
spec 21326 5 2969
mp 1307 2969 2969
mp 21310 21347 2969
intro 21348
mp 21345 21346 21349
intro 21350
mp 21328 21343 21351
intro 21352
mp 21342 2969 21353
intro 21354
gen 21355
mp 21312 2969 21356
intro 21357
dne 21358
intro 21359
mp 21313 2969 2969
intro 21361
intro 21362
mp 21315 2969 21363
intro 21364
dne 21365
mp 21313 21360 21366
intro 21367
mp 21308 2969 2969
intro 21369
intro 21370
mp 21315 2969 21371
intro 21372
dne 21373
mp 21308 21368 21374
intro 21375
mp 21316 21376 2969
mp 21331 2969 21377
intro 21378
gen 21379
mp 21318 21320 21380
intro 21381
dne 21382
subst 21304 208 5 14928 21383
mp 21301 2969 21384
intro 21385
gen 21386
mp 211 14910 21387
intro 21388
dne 21389
intro 21390
gen 21391
gen 21392
mp 1469 21298 21393
intro 21394
= 1321 183
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
imp 1320 21400
imp 21401 89
imp 21402 89
all 21403
imp 21404 89
imp 1449 21405
all 21406
= 21309 0
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
imp 21308 21412
imp 21413 89
imp 21414 89
all 21415
imp 21416 89
ind 1449
+ 58 0
= 21419 0
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
imp 1438 21424
imp 21425 89
spec 21415 0 2969
* 208 0
+ 21428 0
= 21429 0
spec 21421 0 2969
* 6 0
+ 21432 0
= 21433 1
mul0 208
law 21435
add0 21428
law 21437
subst 21434 21428 0 21436 21438
mp 21430 21431 21439
intro 21440
mp 21423 15845 21441
intro 21442
mp 21426 21427 21443
intro 21444
mp 21417 21418 21445
+ 1292 5
= 21447 394
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
imp 5219 21452
imp 21453 89
imp 21454 89
all 21455
imp 21456 89
mp 1443 2969 2969
intro 21458
intro 21459
mp 1445 2969 21460
intro 21461
dne 21462
+ 14337 5
= 21464 434
imp 21465 89
all 21466
imp 21467 89
imp 21468 89
imp 13342 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
= 6 394
imp 21475 89
= 8997 434
imp 21477 89
all 21478
imp 21479 89
+ 1292 183
= 21481 394
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 21480 21486
imp 21487 89
spec 21472 6 2969
imp 14160 89
= 400 5
imp 21491 89
all 21492
imp 21493 89
imp 21490 21494
imp 5235 21495
spec 225 6 2969
spec 21496 394 21497
mp 10350 21498 2969
mp 21476 21499 2969
mp 21480 2969 21500
+ 1308 6
= 21502 183
spec 21483 1 2969
+ 608 183
= 21505 1
s 1321
+ 608 17
s 21508
= 21509 208
refl 21507
law 21511
subst 21510 1321 17 2969 21512
addS 1308 5
law 21514
subst 21506 21507 183 21513 21515
mp 21503 21504 21516
intro 21517
mp 21485 21501 21518
intro 21519
mp 21488 21489 21520
intro 21521
mp 21474 2969 21522
intro 21523
+ 1292 0
= 21525 394
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
imp 11203 21530
imp 21531 89
spec 21472 0 2969
spec 1438 127 2969
mp 11203 2969 21534
* 394 208
+ 21536 0
= 21537 183
spec 21527 208 2969
* 434 6
+ 21540 0
= 21541 1
+ 1308 394
+ 608 434
= 21544 1
+ 64 1
+ 64 183
= 21546 21547
= 1 434
refl 6
law 21550
subst 15918 6 394 2969 21551
refl 394
law 21553
subst 21549 394 6 21552 21554
+ 58 6
refl 21556
law 21557
subst 21548 6 394 21555 21558
subst 21545 21502 183 21516 21559
mulS 394 1
law 21561
add0 21536
law 21563
subst 21542 21536 21543 21562 21564
subst 21542 21543 183 21560 21565
mp 21538 21539 21566
intro 21567
mp 21529 21535 21568
intro 21569
mp 21532 21533 21570
intro 21571
mp 21474 2969 21572
intro 21573
mp 21476 21524 21574
intro 21575
dne 21576
mp 21474 2969 21577
intro 21578
gen 21579
mp 1442 21463 21580
intro 21581
dne 21582
intro 21583
mp 1320 2969 2969
intro 21585
intro 21586
mp 1445 2969 21587
intro 21588
dne 21589
mp 1320 21584 21590
mp 21457 2969 21591
intro 21592
gen 21593
mp 1448 2969 21594
intro 21595
dne 21596
intro 21597
gen 21598
mp 21407 21446 21599
gen 21600
mp 1451 21395 21601
intro 21602
gen 21187
mp 1439 21603 21604
intro 21605
spec 213 1 2969
mp 207 21607 21165
intro 21608
gen 21609
mp 1434 21606 21610
intro 21611
= 435 8238
imp 21613 89
all 21614
imp 21615 89
+ 8243 142
= 127 21617
imp 21618 89
all 21619
imp 21620 89
imp 21621 89
imp 21616 21622
imp 21623 89
imp 8971 993
imp 21624 21625
= 184 8923
imp 21627 89
all 21628
imp 21629 89
+ 8928 17
= 142 21631
imp 21632 89
all 21633
imp 21634 89
imp 21635 89
imp 21630 21636
imp 21637 89
= 7 8923
imp 21639 89
all 21640
imp 21641 89
+ 8928 5
= 142 21643
imp 21644 89
all 21645
imp 21646 89
imp 21647 89
imp 21642 21648
imp 21649 89
imp 21650 119
imp 21638 21651
all 21652
= 564 1356
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
imp 1354 21658
imp 21659 89
= 564 1368
imp 21661 89
all 21662
imp 21663 89
imp 21664 89
imp 1367 21665
imp 21666 89
imp 21667 119
imp 21660 21668
all 21669
all 21670
all 21671
spec 1381 5 2969
spec 21672 1 21673
spec 1379 0 21674
spec 21653 17 21675
spec 21626 51 21676
mp 1417 21677 2969
mp 563 21678 2969
intro 21679
mp 1417 2969 2969
intro 21681
intro 21682
mp 1419 2969 21683
intro 21684
dne 21685
mp 1417 21680 21686
intro 21687
mp 1405 2969 2969
intro 21689
intro 21690
mp 1419 2969 21691
intro 21692
dne 21693
mp 1405 21688 21694
intro 21695
mp 1420 2969 2969
intro 21697
intro 21698
mp 1422 2969 21699
intro 21700
dne 21701
mp 1420 21696 21702
intro 21703
mp 1422 2969 8589
intro 21705
dne 21706
mp 563 21704 21707
intro 21708
mp 1423 21709 2969
mp 3108 2969 21710
intro 21711
gen 21712
mp 1425 2969 21713
intro 21714
dne 21715
mp 418 2969 21716
intro 21717
gen 21718
mp 1428 2969 21719
intro 21720
dne 21721
intro 21722
gen 21723
gen 21724
mp 1432 21612 21725
intro 21726
+ 2304 17
= 21728 635
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
imp 1354 21733
imp 21734 89
+ 11256 127
= 21736 564
imp 21737 89
all 21738
imp 21739 89
imp 21740 89
imp 11072 21741
imp 21742 89
= 7 10450
imp 21744 89
all 21745
imp 21746 89
+ 11256 5
= 21748 564
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
imp 21747 21753
imp 21754 89
imp 21755 1659
imp 21743 21756
+ 11268 17
= 21758 584
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
imp 10481 21763
imp 21764 89
= 7 10477
imp 21766 89
all 21767
imp 21768 89
+ 11268 5
= 21770 584
imp 21771 89
all 21772
imp 21773 89
imp 21774 89
imp 21769 21775
imp 21776 89
imp 21777 119
imp 21765 21778
all 21779
= 1309 749
imp 21781 89
all 21782
imp 21783 89
imp 21784 89
imp 1307 21785
imp 21786 89
= 1321 749
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
imp 1320 21792
imp 21793 89
imp 21794 119
imp 21787 21795
all 21796
all 21797
spec 1333 142 2969
spec 21798 569 21799
spec 21780 5 21800
spec 21757 1 21801
+ 10455 5
= 564 21803
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
imp 21747 21808
imp 21809 89
imp 21810 21755
+ 11290 5
= 21812 584
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
imp 2343 21817
imp 21818 89
imp 2352 21819
all 21820
= 749 576
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
imp 574 21826
imp 21827 89
= 1336 749
imp 21829 89
all 21830
imp 21831 89
imp 21832 89
imp 574 21833
imp 21834 89
imp 21828 21835
all 21836
all 21837
spec 1347 142 2969
spec 21838 127 21839
spec 21821 17 21840
spec 21811 5 21841
mp 1363 21842 2969
mp 21735 21802 21843
spec 21811 1 21841
mp 1375 21845 2969
mp 15712 21844 21846
intro 21847
intro 21848
gen 21849
gen 21850
gen 21851
gen 21852
gen 21853
mp 1382 21727 21854
intro 21855
mp 582 2969 15762
intro 21857
dne 21858
mp 574 2969 21859
spec 21730 1 2969
= 15774 1
subst 21862 576 142 11013 15781
mp 1337 21861 21863
intro 21864
mp 21732 2969 21865
intro 21866
gen 21867
mp 579 11006 21868
intro 21869
dne 21870
mp 1340 21860 21871
intro 21872
intro 21873
gen 21874
gen 21875
gen 21876
gen 21877
mp 1348 21856 21878
intro 21879
imp 1294 89
all 21881
= 1290 21508
= 5927 7535
= 142 127
imp 21884 21885
spec 20450 17 20451
spec 21886 608 21887
+ 8151 142
= 21889 1
= 564 1
+ 14337 127
+ 8151 127
= 21892 21893
= 480 879
imp 21895 89
all 21896
imp 21897 89
= 435 1033
imp 21899 89
all 21900
imp 21901 89
+ 880 127
= 21903 564
+ 14337 142
= 21905 564
imp 21906 219
imp 21904 21907
imp 21902 21908
= 1032 3118
imp 21910 89
all 21911
imp 21912 89
+ 1069 142
= 21914 584
* 1033 1
+ 21916 635
= 21917 584
imp 21918 219
imp 21915 21919
imp 21913 21920
all 21921
= 2985 1024
imp 21923 89
all 21924
imp 21925 89
+ 3601 635
= 21927 749
* 3118 1
+ 21929 17
= 21930 749
imp 21931 219
imp 21928 21932
imp 21926 21933
all 21934
all 21935
= 435 3227
imp 21937 89
all 21938
imp 21939 89
+ 6417 127
= 21941 653
* 1024 1
+ 21943 17
= 21944 653
imp 21945 219
imp 21942 21946
imp 21940 21947
all 21948
all 21949
all 21950
all 20382
spec 1302 635 2969
spec 21952 142 21953
spec 21951 17 21954
spec 21936 127 21955
spec 21922 1 21956
spec 21909 5 21957
mp 21898 21958 2969
mp 1294 21959 2969
mp 1291 21960 2969
mp 123 6249 21961
= 1032 1033
imp 21963 89
all 21964
imp 21965 89
= 21889 564
= 21892 564
imp 21968 2181
imp 21967 21969
imp 21966 21970
= 2985 3118
imp 21972 89
all 21973
imp 21974 89
+ 1069 635
= 21976 584
+ 21916 142
= 21978 584
imp 21979 219
imp 21977 21980
imp 21975 21981
all 21982
= 3119 1024
imp 21984 89
all 21985
imp 21986 89
+ 3601 564
= 21988 749
imp 21989 21932
imp 21987 21990
all 21991
all 21992
spec 21951 127 21954
spec 21993 17 21994
spec 21983 5 21995
spec 21971 1 21996
mp 1289 21997 2969
mp 1291 21998 2969
mp 1294 21999 2969
mp 219 21962 22000
subst 515 5 1 22001 4857
subst 261 1 5 22002 6275
refl 21508
law 22004
subst 21894 5 1 22003 22005
= 1 21903
refl 1293
law 22008
subst 22007 1293 635 2969 22009
subst 21891 1293 21508 22006 22010
subst 21890 635 21508 22011 2969
mp 21883 21888 22012
mp 8025 2969 22013
intro 22014
gen 22015
mp 21882 2969 22016
intro 22017
dne 22018
mp 37 2969 22019
intro 22020
gen 22021
mp 1312 2969 22022
intro 22023
dne 22024
intro 22025
mp 1325 2969 2969
intro 22027
intro 22028
mp 1327 2969 22029
intro 22030
dne 22031
mp 1325 22026 22032
intro 22033
mp 1327 2969 21587
intro 22035
dne 22036
mp 1320 22034 22037
intro 22038
mp 1328 22039 2969
intro 22040
mp 1313 2969 2969
intro 22042
intro 22043
mp 1315 2969 22044
intro 22045
dne 22046
mp 1313 22041 22047
intro 22048
intro 21347
intro 22050
mp 1315 2969 22051
intro 22052
dne 22053
mp 1307 22049 22054
intro 22055
mp 1316 22056 2969
intro 22057
intro 22058
gen 22059
gen 22060
gen 22061
gen 22062
mp 1334 21880 22063
intro 22064
s 21889
+ 22066 1
= 22067 21889
imp 22068 89
all 22069
imp 22070 89
spec 196 1290 2969
+ 21903 1
= 22073 21889
imp 22074 89
all 22075
imp 22076 89
= 22067 21903
imp 22078 89
all 22079
imp 22080 89
+ 8515 635
s 22082
+ 22083 1
* 1033 17
+ 22085 142
= 22084 22086
imp 22087 89
all 22088
imp 22089 89
+ 22086 1
= 22091 5
imp 22092 89
all 22093
imp 22094 89
= 22084 5
imp 22096 89
all 22097
imp 22098 89
imp 22095 22099
imp 22090 22100
* 3118 142
+ 22102 564
s 22103
+ 22104 1
= 22105 17
imp 22106 89
all 22107
imp 22108 89
= 22105 5
imp 22110 89
all 22111
imp 22112 89
imp 123 22113
imp 22109 22114
all 22115
s 1290
spec 140 22117 2969
spec 22116 1293 22118
spec 22101 1290 22119
+ 8151 879
+ 22121 1
= 22122 21903
imp 22123 89
all 22124
imp 22125 89
= 22067 22121
imp 22127 89
all 22128
imp 22129 89
+ 8515 1033
= 22084 22131
imp 22132 89
all 22133
imp 22134 89
+ 22131 1
= 22136 5
imp 22137 89
all 22138
imp 22139 89
imp 22140 22099
imp 22135 22141
spec 22116 21544 22118
spec 22142 1293 22143
+ 8151 434
+ 22145 1
= 22146 22121
imp 22147 89
all 22148
imp 22149 89
= 22067 22145
imp 22151 89
all 22152
imp 22153 89
+ 8515 879
= 22084 22155
imp 22156 89
all 22157
imp 22158 89
+ 22155 1
= 22160 5
imp 22161 89
all 22162
imp 22163 89
imp 22164 22099
imp 22159 22165
+ 608 394
spec 22116 22167 22118
spec 22166 21544 22168
= 22117 22167
= 22066 1
imp 22171 22099
spec 125 22117 2969
spec 22172 22167 22173
= 1 22145
addS 608 127
law 22176
refl 22167
law 22178
subst 22175 22167 22117 22177 22179
mp 22170 22174 22180
mp 22154 22169 22181
+ 8151 1
= 22183 8151
imp 22184 89
all 22185
imp 22186 89
+ 8515 1
= 22188 8515
imp 22189 89
all 22190
imp 22191 89
+ 8515 5
= 22160 22193
imp 22194 89
all 22195
imp 22196 89
imp 20511 22197
imp 22192 22198
+ 22102 1
= 22200 22102
imp 22201 89
all 22202
imp 22203 89
+ 22102 17
+ 22205 1
+ 22102 5
= 22206 22207
imp 22208 89
all 22209
imp 22210 89
imp 123 22211
imp 22204 22212
all 22213
+ 9463 1
= 22215 127
imp 22216 89
all 22217
imp 22218 89
+ 9463 17
+ 22220 1
= 22221 150
imp 22222 89
all 22223
imp 22224 89
imp 123 22225
imp 22219 22226
all 22227
all 22228
spec 159 608 2969
spec 22229 608 22230
spec 22214 394 22231
spec 22199 434 22232
spec 107 608 2969
mp 22187 22233 22234
mp 1289 22235 2969
mp 22150 22182 22236
mp 22130 22144 22237
+ 880 1
= 22239 21903
imp 22240 89
all 22241
imp 22242 89
= 22122 880
imp 22244 89
all 22245
imp 22246 89
= 22136 22085
imp 22248 89
all 22249
imp 22250 89
+ 22085 1
= 22252 5
imp 22253 89
all 22254
imp 22255 89
imp 22256 22140
imp 22251 22257
+ 22102 3118
+ 22259 1
= 22260 17
imp 22261 89
all 22262
imp 22263 89
= 22260 5
imp 22265 89
all 22266
imp 22267 89
imp 123 22268
imp 22264 22269
all 22270
spec 140 21544 2969
spec 22271 1292 22272
spec 22258 1293 22273
* 879 183
+ 22275 1
= 22276 880
imp 22277 89
all 22278
imp 22279 89
= 22122 22275
imp 22281 89
all 22282
imp 22283 89
* 1033 394
= 22136 22285
imp 22286 89
all 22287
imp 22288 89
+ 22285 1
= 22290 5
imp 22291 89
all 22292
imp 22293 89
imp 22294 22140
imp 22289 22295
spec 22271 21540 22272
spec 22296 1292 22297
= 21544 21540
= 22121 1
imp 22300 22140
spec 125 21544 2969
spec 22301 21540 22302
= 1 22275
mulS 434 5
law 22305
refl 21540
law 22307
subst 22304 21540 21544 22306 22308
mp 22299 22303 22309
mp 22284 22298 22310
= 22290 1069
imp 22312 89
all 22313
imp 22314 89
imp 5235 22315
imp 8514 22316
= 3119 3118
imp 22318 89
all 22319
imp 22320 89
* 3118 17
+ 22322 1
= 22323 3601
imp 22324 89
all 22325
imp 22326 89
imp 123 22327
imp 22321 22328
all 22329
= 3173 127
imp 22331 89
all 22332
imp 22333 89
* 1024 17
+ 22335 1
= 22336 163
imp 22337 89
all 22338
imp 22339 89
imp 123 22340
imp 22334 22341
all 22342
all 22343
spec 172 434 2969
spec 22344 434 22345
spec 22330 6 22346
spec 22317 1 22347
mp 8510 22348 8548
mp 201 22349 2969
mp 22280 22311 22350
mp 22247 22274 22351
= 1293 1293
spec 22241 17 2969
mp 22353 22354 22009
intro 22355
mp 22243 22352 22356
mp 22126 22238 22357
mp 22081 22120 22358
= 1293 1290
= 21903 1
imp 22361 22095
spec 125 1293 2969
spec 22362 1290 22363
= 1 21889
refl 1290
law 22366
subst 22365 1290 635 2969 22367
subst 22361 635 1290 22368 2969
mp 22360 22364 22369
mp 22077 22359 22370
mp 22071 22072 22371
intro 22372
mp 201 22373 17285
intro 22374
dne 22375
intro 22376
intro 22377
intro 22378
gen 22379
gen 22380
gen 22381
gen 22382
gen 22383
gen 22384
mp 1303 22065 22385
intro 22386
s 1277
= 2659 1
+ 51 1570
= 1 1976
= 1976 1
+ 1570 51
= 17135 1
+ 1 298
spec 13107 1 13109
+ 1 14190
= 17141 8
refl 22397
law 22399
subst 22398 14190 298 14192 22400
+ 17052 1
+ 5 8
= 22402 22403
spec 22 1 11631
spec 22404 51 22405
subst 22394 22397 22395 22401 22406
subst 22394 22395 22390 22396 22407
= 1976 14190
refl 1278
law 22410
subst 22409 1277 1570 21034 22411
subst 22392 22393 22390 22408 22412
subst 22391 1278 22390 22413 22411
s 1570
= 1 17135
+ 1570 0
s 22417
= 17373 208
add0 1570
law 22420
refl 22418
law 22422
subst 22419 22417 1570 22421 22423
addS 1570 0
law 22425
subst 22394 22418 22415 22424 22426
refl 22393
law 22428
subst 22416 22393 22415 22427 22429
= 2659 208
refl 22388
law 22432
subst 22431 1277 1570 21034 22433
subst 22389 22415 22393 22430 22434
subst 22389 22393 22390 22408 22435
subst 22389 22390 1278 22414 22436
subst 22389 1278 5 16924 22437
= 250 1975
imp 22439 89
all 22440
imp 22441 89
= 1162 6
imp 22443 89
all 22444
imp 22445 89
imp 254 22446
spec 190 249 2969
spec 22447 1277 22448
= 8 16774
imp 22450 89
all 22451
imp 22452 89
* 249 51
= 22454 1
* 3063 51
= 22456 1
+ 350 350
= 22458 1
+ 51 350
= 22460 298
refl 22460
law 22462
subst 22461 350 51 13745 22463
+ 1 350
= 22458 22465
refl 22458
law 22467
subst 22466 350 51 13745 22468
subst 22459 22460 3063 22464 22469
spec 17111 51 17112
subst 22457 22458 3063 22470 22471
= 22454 52
refl 22454
law 22474
subst 22473 249 3063 3081 22475
subst 22455 22456 3063 22472 22476
subst 22455 3063 249 3084 22477
+ 22454 1
= 22479 1975
imp 22480 89
all 22481
imp 22482 89
imp 302 22483
imp 530 22484
spec 17264 51 17278
spec 22485 1 22486
mp 530 22487 17281
mp 302 22488 21090
subst 22453 22454 249 22478 22489
mp 22442 22449 22490
subst 1170 22388 5 22438 22491
intro 22492
* 249 0
+ 22494 51
= 22495 1
= 22495 14190
= 22494 1
* 3063 0
mul0 3063
law 22500
* 1 0
= 22494 22502
refl 22494
law 22504
subst 22503 249 3063 3081 22505
subst 22498 22499 0 22501 22506
refl 22495
law 22508
subst 22497 22494 0 22507 22509
subst 22496 16231 51 16232 22510
= 1976 1278
subst 22512 1 0 2969 22411
subst 22392 22495 51 22511 22513
subst 1659 1278 51 22514 2969
mp 418 2969 22515
intro 22516
mp 207 22493 22517
mp 1166 2969 22518
intro 22519
gen 22520
mp 1281 2969 22521
intro 22522
dne 22523
intro 22524
intro 22525
gen 22526
mp 1285 22387 22527
intro 22528
mp 1157 2969 2969
intro 22530
intro 22531
mp 1159 2969 22532
intro 22533
dne 22534
mp 1154 2969 2969
intro 22536
intro 22537
mp 1156 22535 22538
intro 22539
dne 22540
mp 1151 2969 2969
intro 22542
intro 22543
mp 1153 22541 22544
intro 22545
dne 22546
mp 1148 2969 2969
intro 22548
intro 22549
mp 1150 22547 22550
intro 22551
dne 22552
mp 1145 2969 2969
intro 22554
intro 22555
mp 1147 22553 22556
intro 22557
dne 22558
spec 1144 1 22559
intro 22560
intro 22561
intro 22562
gen 22563
mp 1276 22529 22564
intro 22565
imp 317 547
all 22567
all 22568
= 7 6
imp 22570 89
all 22571
imp 22572 89
imp 21308 547
spec 22568 208 2969
spec 22574 1 22575
spec 107 208 2969
mp 22573 22576 22577
gen 22578
intro 22579
all 22574
imp 22568 22581
all 22582
imp 13223 547
all 22584
ind 22568
mp 22585 22586 13255
spec 328 1 2969
imp 16330 254
imp 302 22589
spec 225 51 2969
spec 22590 1 22591
mp 302 22592 21090
refl 51
law 22594
subst 259 51 1 2969 22595
mp 259 2969 22596
intro 22597
mp 16330 22593 22598
mp 254 22588 22599
mp 268 22600 2969
imp 267 511
imp 22602 89
imp 22603 89
all 22604
imp 22605 89
imp 1455 547
spec 22607 1 2969
mp 317 22608 2969
spec 16331 1 16332
mp 254 22610 2969
subst 261 1 51 2969 6275
mp 16067 22611 22612
intro 22613
mp 260 22609 22614
imp 2327 89
imp 267 22616
imp 22617 89
imp 22618 89
all 22619
imp 22620 89
spec 22619 1 2969
imp 338 291
imp 1920 22623
spec 341 5 4426
spec 22624 17 22625
mp 258 22626 2969
mp 1920 22627 2969
mp 510 4131 22628
intro 22629
mp 22603 22622 22630
intro 22631
intro 22632
mp 258 22633 4128
intro 22634
mp 267 22635 4136
intro 22636
mp 543 22637 2969
mp 22621 2969 22638
intro 22639
gen 22640
mp 545 22615 22641
intro 22642
dne 22643
intro 22644
mp 319 2969 17729
intro 22646
dne 22647
mp 317 22645 22648
intro 22649
mp 319 2969 16272
intro 22651
dne 22652
mp 254 22650 22653
intro 22654
mp 320 2969 2969
intro 22656
intro 22657
mp 322 2969 22658
intro 22659
dne 22660
mp 320 22655 22661
intro 22662
mp 322 2969 4125
intro 22664
dne 22665
mp 258 22663 22666
intro 22667
mp 323 22668 2969
mp 22606 2969 22669
intro 22670
gen 22671
mp 325 22601 22672
intro 22673
dne 22674
mp 546 2969 22675
intro 22676
imp 92 89
imp 267 22678
imp 22679 89
spec 544 1 2969
mp 92 4131 6226
intro 22682
mp 22680 22681 22683
intro 22684
mp 546 2969 22685
intro 22686
mp 268 22677 22687
intro 22688
dne 22689
mp 546 2969 22690
intro 22691
imp 541 1996
imp 22693 89
spec 544 249 2969
mp 541 2969 2969
spec 102 249 2969
subst 1578 0 1 6284 22697
mp 1578 22696 22698
intro 22699
mp 22694 22695 22700
intro 22701
mp 546 2969 22702
intro 22703
mp 207 22692 22704
intro 22705
dne 22706
intro 22707
intro 22708
imp 1479 547
spec 22710 1 2969
imp 136 201
imp 1769 22712
spec 5238 5 5239
spec 22713 17 22714
mp 317 22715 2969
spec 9291 17 9292
mp 1307 22717 2969
mp 2236 22716 22718
mp 1455 22711 22719
intro 22720
gen 22721
mp 22568 22709 22722
intro 22723
gen 22724
intro 22725
gen 22726
mp 22583 22587 22727
mp 22569 22580 22728
mp 548 22566 22729
intro 22730
imp 534 89
imp 21066 22732
imp 254 22733
all 22734
* 249 249
= 1162 22736
imp 22737 89
all 22738
imp 22739 89
= 1162 368
imp 22741 89
all 22742
imp 22743 89
imp 219 22732
imp 254 22745
all 22746
imp 22747 541
imp 22744 22748
imp 530 22749
spec 525 249 2969
spec 22750 51 22751
= 16201 249
spec 528 0 2969
subst 16204 3063 249 3084 16220
mp 22753 22754 22755
intro 22756
mp 530 22752 22757
+ 1161 51
= 22759 22736
spec 22738 51 2969
= 22759 1
+ 51 3063
+ 51 22763
= 1 22736
= 22736 1
* 3063 3063
= 22767 1
+ 3063 3063
+ 3063 1
= 22770 15394
spec 13626 51 13627
spec 22771 3063 22772
* 51 3063
+ 22774 22774
= 22775 1
+ 3063 22774
= 22777 22770
= 22774 1
spec 13752 51 13753
subst 22779 22458 3063 22470 22780
refl 22777
law 22782
subst 22778 22774 3063 22781 22783
+ 1 22774
= 22775 22785
refl 22775
law 22787
subst 22786 22774 3063 22781 22788
subst 22776 22777 22769 22784 22789
spec 17111 3063 17112
subst 22768 22775 22769 22790 22791
subst 22768 22769 22764 22773 22792
* 3063 249
= 22794 17109
refl 22794
law 22796
subst 22795 249 3063 3081 22797
* 1 249
= 22736 22799
refl 22736
law 22801
subst 22800 249 3063 3081 22802
subst 22766 22794 22767 22798 22803
subst 22766 22767 22764 22793 22804
subst 22765 22736 22764 22805 22802
+ 22763 51
= 22807 1
+ 3063 51
+ 51 22809
= 22810 298
spec 22771 51 22772
refl 22810
law 22813
subst 22811 22809 22763 22812 22814
+ 22763 1
+ 51 22770
= 22816 22817
spec 13626 3063 13627
spec 22818 51 22819
subst 22808 22810 22764 22815 22820
= 22759 14190
= 1161 1
s 3063
= 1 22809
= 22809 1
s 16213
= 22827 208
refl 22827
law 22829
subst 22828 16213 3063 16215 22830
addS 3063 0
law 22832
subst 22826 22827 22824 22831 22833
refl 22809
law 22835
subst 22825 22809 22824 22834 22836
= 1161 208
refl 1161
law 22839
subst 22838 249 3063 3081 22840
subst 22823 22824 22809 22837 22841
subst 22823 22809 22763 22812 22842
refl 22759
law 22844
subst 22822 1161 22763 22843 22845
subst 22762 22807 22764 22821 22846
subst 22762 22764 22736 22806 22847
mp 22760 22761 22848
intro 22849
mp 22740 22758 22850
= 250 51
imp 22852 89
all 22853
imp 22854 89
spec 196 51 2969
spec 3096 1 3097
spec 3095 51 22857
mp 254 22858 2969
mp 21066 22859 2969
mp 22855 22856 22860
intro 22861
intro 22862
intro 22863
gen 22864
mp 22735 22851 22865
mp 541 22731 22866
intro 22867
= 374 142
imp 22869 89
all 22870
imp 22871 89
= 435 368
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 22872 22877
imp 22878 89
imp 22879 123
all 22880
imp 22881 511
imp 254 22882
all 22883
imp 22884 89
imp 428 22885
imp 22886 89
imp 521 22887
imp 22887 521
imp 22889 89
imp 22888 22890
spec 505 5 2969
mp 22889 2969 2969
intro 22893
intro 22894
mp 22891 22892 22895
intro 22896
dne 22897
mp 428 2969 2969
imp 2181 22616
imp 254 22900
spec 22901 1 2969
mp 254 22902 2969
imp 5235 89
imp 22904 2181
spec 363 5 2969
spec 22905 1 22906
imp 22879 89
all 22908
spec 416 17 2969
= 435 142
imp 22911 89
all 22912
imp 22913 89
spec 196 127 2969
* 394 394
+ 22916 1
= 22917 142
imp 22918 89
all 22919
imp 22920 89
= 435 22916
imp 22922 89
all 22923
imp 22924 89
* 434 434
= 1032 22926
imp 22927 89
all 22928
imp 22929 89
+ 22926 1
= 22931 5
imp 22932 89
all 22933
imp 22934 89
imp 22935 20511
imp 22930 22936
= 2985 17
imp 22938 89
all 22939
imp 22940 89
= 2985 5
imp 22942 89
all 22943
imp 22944 89
imp 123 22945
imp 22941 22946
all 22947
* 183 183
spec 140 394 2969
spec 22948 22949 22950
spec 22937 127 22951
mp 22925 22952 2969
= 22917 365
imp 22954 89
all 22955
imp 22956 89
= 22931 470
imp 22958 89
all 22959
imp 22960 89
= 471 5
imp 22962 89
all 22963
imp 22964 89
imp 22965 22935
imp 22961 22966
* 879 879
+ 22968 1
= 22969 17
imp 22970 89
all 22971
imp 22972 89
= 22969 5
imp 22974 89
all 22975
imp 22976 89
imp 123 22977
imp 22973 22978
all 22979
spec 140 22949 2969
spec 22980 14924 22981
spec 22967 127 22982
= 22931 69
imp 22984 89
all 22985
imp 22986 89
imp 8354 22987
imp 8350 22988
= 1032 127
imp 22990 89
all 22991
imp 22992 89
= 22183 163
imp 22994 89
all 22995
imp 22996 89
imp 123 22997
imp 22993 22998
all 22999
= 2985 127
imp 23001 89
all 23002
imp 23003 89
= 22252 163
imp 23005 89
all 23006
imp 23007 89
imp 123 23008
imp 23004 23009
all 23010
all 23011
spec 172 183 2969
spec 23012 1 23013
spec 23000 183 23014
spec 22989 1 23015
imp 136 8354
imp 439 23017
= 1032 17
imp 23019 89
all 23020
imp 23021 89
imp 123 20511
imp 23022 23023
all 23024
spec 140 183 2969
spec 23025 5 23026
spec 23018 1 23027
mp 5231 23028 2969
= 374 635
imp 23030 89
all 23031
imp 23032 89
= 1032 368
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
imp 23033 23038
imp 23039 89
imp 23040 136
spec 23041 1 2969
mp 22879 23042 2969
mp 123 23029 23043
mp 5235 23016 23044
mp 5235 23045 23044
mp 22957 22983 23046
mp 22872 2969 2969
intro 23048
intro 23049
mp 22878 2969 23050
intro 23051
dne 23052
mp 22872 23047 23053
mp 22921 22953 23054
mp 22914 22915 23055
mp 89 2969 23056
intro 23057
gen 23058
mp 22909 22910 23059
intro 23060
dne 23061
intro 23062
mp 361 22907 23063
mp 219 22903 23064
mp 510 23065 2969
intro 23066
intro 23067
intro 23068
gen 23069
mp 22884 22899 23070
intro 23071
mp 22887 22898 23072
intro 23073
intro 23074
intro 23075
gen 23076
gen 23077
mp 526 22868 23078
intro 23079
mp 254 2969 16275
imp 487 89
all 23082
spec 416 5 2969
imp 260 1507
imp 2327 23085
all 23086
imp 23087 89
imp 17268 23088
imp 23089 89
imp 5235 268
imp 17268 23091
imp 338 23092
spec 432 5 2969
spec 23093 17 23094
mp 1920 23095 2969
mp 428 23096 2969
imp 201 5235
imp 20343 23098
spec 8357 208 8358
spec 23099 17 23100
spec 11134 1 11135
imp 22879 136
spec 23103 1 2969
mp 487 23104 2969
mp 123 23102 23105
mp 188 23101 23106
imp 22879 1479
spec 468 17 2969
mp 17268 2969 2969
intro 23110
intro 23111
mp 23089 2969 23112
intro 23113
dne 23114
mp 17268 23109 23115
spec 23108 1 23116
mp 487 23117 2969
mp 1455 23107 23118
mp 1769 23097 23119
mp 23090 23120 2969
mp 89 2969 23121
intro 23122
gen 23123
mp 23083 23084 23124
intro 23125
dne 23126
intro 23127
intro 23128
intro 23129
gen 23130
mp 497 23081 23131
intro 23132
intro 23133
mp 501 2969 23134
mp 254 22588 2969
mp 268 23136 2969
imp 23040 123
all 23138
imp 23139 22616
imp 254 23140
spec 23141 1 2969
spec 296 1 2969
spec 295 17 23143
= 64 17
spec 508 5 2969
subst 3796 59 17 2969 3807
mp 23145 23146 23147
intro 23148
mp 510 23144 23149
spec 3056 17 3061
spec 117 51 2969
mp 1549 23151 23152
mp 17268 23153 2969
mp 1475 21181 23154
mp 3759 23155 20690
intro 23156
mp 2817 23150 23157
mp 206 23158 21087
intro 23159
mp 3766 21086 23160
mp 302 22592 23161
imp 5235 1660
spec 204 5 2969
spec 23163 17 23164
mp 1769 23165 2969
subst 5166 51 1 22612 3949
subst 3800 59 5 23167 3806
subst 1659 59 17 2969 23168
mp 2768 23166 23169
intro 23170
mp 259 23171 22596
intro 23172
mp 16330 23162 23173
mp 254 23142 23174
= 471 142
imp 23176 89
all 23177
imp 23178 89
+ 12290 1
= 23180 635
imp 23181 89
all 23182
imp 23183 89
imp 23184 23041
= 471 564
imp 23186 89
all 23187
imp 23188 89
= 374 564
imp 23190 89
all 23191
imp 23192 89
= 2985 368
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
imp 23193 23198
imp 23199 89
imp 23200 123
imp 23189 23201
all 23202
spec 491 127 2969
spec 23203 5 23204
spec 23185 1 23205
all 1482
imp 23207 89
= 471 833
imp 23209 89
all 23210
imp 23211 89
= 23180 1171
imp 23213 89
all 23214
imp 23215 89
= 20112 5
imp 23217 89
all 23218
imp 23219 89
= 23180 5
imp 23221 89
all 23222
imp 23223 89
imp 23220 23224
imp 23216 23225
+ 12311 1
= 23227 17
imp 23228 89
all 23229
imp 23230 89
= 23227 5
imp 23232 89
all 23233
imp 23234 89
imp 123 23235
imp 23231 23236
all 23237
spec 140 365 2969
spec 23238 69 23239
spec 23226 127 23240
= 23180 1616
imp 23242 89
all 23243
imp 23244 89
imp 136 23245
imp 14135 23246
= 162 636
imp 23248 89
all 23249
imp 23250 89
imp 123 23251
imp 3904 23252
all 23253
= 20017 163
imp 23255 89
all 23256
imp 23257 89
imp 123 23258
imp 20335 23259
all 23260
all 23261
spec 172 5 2969
spec 23262 17 23263
spec 23254 5 23264
spec 23247 5 23265
imp 132 89
imp 15876 992
spec 221 17 2969
spec 23268 5 23269
mp 23267 23270 2969
mp 2236 23266 23271
mp 5112 23272 5134
mp 23212 23241 23273
= 69 127
imp 20157 23220
spec 125 69 2969
spec 23276 127 23277
mp 23275 23278 2969
mp 23208 23274 23279
mp 23179 23206 23280
mp 22879 23281 2969
intro 23282
gen 23283
mp 22881 23175 23284
mp 510 23285 23149
mp 89 2969 23286
intro 23287
all 23103
spec 23141 5 2969
mp 428 23290 2969
= 23180 142
imp 23292 89
all 23293
imp 23294 89
= 23227 635
imp 23296 89
all 23297
imp 23298 89
imp 23040 2385
imp 23299 23300
spec 23203 17 23204
spec 23301 1 23302
= 23180 833
imp 23304 89
all 23305
imp 23306 89
= 23227 1171
imp 23308 89
all 23309
imp 23310 89
imp 23220 23235
imp 23311 23312
+ 12382 1
= 23314 17
imp 23315 89
all 23316
imp 23317 89
= 23314 5
imp 23319 89
all 23320
imp 23321 89
imp 123 23322
imp 23318 23323
all 23324
spec 140 470 2969
spec 23325 69 23326
spec 23313 127 23327
= 23227 1616
imp 23329 89
all 23330
imp 23331 89
imp 2385 23332
imp 11195 23333
= 20017 636
imp 23335 89
all 23336
imp 23337 89
imp 123 23338
imp 19430 23339
all 23340
= 20812 163
imp 23342 89
all 23343
imp 23344 89
imp 123 23345
imp 19441 23346
all 23347
all 23348
spec 172 17 2969
spec 23349 17 23350
spec 23341 17 23351
spec 23334 5 23352
mp 5116 23353 13336
mp 132 23354 2969
mp 23307 23328 23355
mp 23208 23356 23279
mp 23295 23303 23357
mp 22879 23358 2969
intro 23359
gen 23360
mp 23289 23291 23361
mp 1920 23362 2969
mp 89 2969 23363
intro 23364
mp 215 23288 23365
intro 23366
dne 23367
mp 89 2969 23368
intro 23369
gen 23370
mp 257 2969 23371
intro 23372
dne 23373
intro 23374
mp 317 23375 22648
intro 23376
mp 254 23377 22653
intro 23378
mp 320 23379 22661
intro 23380
mp 258 23381 22666
intro 23382
mp 323 23383 2969
mp 89 2969 23384
intro 23385
gen 23386
mp 325 23137 23387
intro 23388
dne 23389
intro 23390
dne 23391
intro 23392
mp 497 2969 2969
intro 23394
intro 23395
mp 499 2969 23396
intro 23397
dne 23398
mp 497 23393 23399
intro 23400
mp 499 2969 16272
intro 23402
dne 23403
mp 254 23401 23404
intro 23405
mp 500 23406 2969
intro 23407
mp 502 23135 23408
intro 23409
gen 23410
mp 506 23080 23411
intro 23412
spec 363 1 2969
spec 362 5 23414
= 480 127
imp 23416 89
all 23417
imp 23418 89
spec 196 17 2969
+ 368 1
= 23421 127
imp 23422 89
all 23423
imp 23424 89
= 435 22949
imp 23426 89
all 23427
imp 23428 89
+ 22949 1
= 23430 5
imp 23431 89
all 23432
imp 23433 89
imp 23434 8354
imp 23429 23435
spec 23025 14941 23026
spec 23436 17 23437
mp 484 2969 2969
intro 23439
intro 23440
mp 486 2969 23441
intro 23442
dne 23443
mp 484 23438 23444
= 23421 470
imp 23446 89
all 23447
imp 23448 89
= 23430 12290
imp 23450 89
all 23451
imp 23452 89
imp 23224 23434
imp 23453 23454
= 22917 17
imp 23456 89
all 23457
imp 23458 89
= 22917 5
imp 23460 89
all 23461
imp 23462 89
imp 123 23463
imp 23459 23464
all 23465
spec 140 14941 2969
spec 23466 365 23467
spec 23455 17 23468
= 23430 163
imp 23470 89
all 23471
imp 23472 89
imp 201 23473
imp 1769 23474
+ 14421 1
= 23476 1616
imp 23477 89
all 23478
imp 23479 89
imp 123 23480
imp 9801 23481
all 23482
+ 14264 1
= 23484 163
imp 23485 89
all 23486
imp 23487 89
imp 123 23488
imp 439 23489
all 23490
all 23491
spec 172 208 2969
spec 23492 5 23493
spec 23483 208 23494
spec 23475 5 23495
mp 317 23496 2969
mp 317 23497 2969
mp 23449 23469 23498
mp 475 23499 2969
mp 23425 23445 23500
mp 23419 23420 23501
intro 23502
mp 318 23415 23503
intro 23504
intro 23505
gen 23506
gen 23507
gen 23508
mp 492 23413 23509
intro 23510
imp 487 1455
imp 17268 23512
spec 465 5 2969
spec 23513 1 23514
mp 428 23515 2969
mp 393 23516 2969
intro 23517
gen 23518
intro 23519
gen 23520
mp 469 23511 23521
intro 23522
= 471 17
imp 23524 89
all 23525
imp 23526 89
= 184 470
imp 23528 89
all 23529
imp 23530 89
= 480 12290
imp 23532 89
all 23533
imp 23534 89
imp 23224 5235
imp 23535 23536
spec 8357 365 8358
spec 23537 5 23538
spec 461 5 2969
mp 428 23540 2969
mp 23531 23539 23541
= 471 365
imp 23543 89
all 23544
imp 23545 89
= 23180 470
imp 23547 89
all 23548
imp 23549 89
imp 22965 23224
imp 23550 23551
spec 23238 14924 23239
spec 23552 5 23553
= 23180 69
imp 23555 89
all 23556
imp 23557 89
imp 136 23558
imp 132 23559
spec 23262 1 23263
spec 170 5 23561
spec 23560 1 23562
mp 123 23563 2969
mp 123 23564 2969
mp 23546 23554 23565
mp 386 2969 2969
intro 23567
intro 23568
mp 392 2969 23569
intro 23570
dne 23571
mp 386 23566 23572
mp 23527 23542 23573
mp 10387 10388 23574
intro 23575
mp 215 19350 23576
intro 23577
intro 23578
gen 23579
gen 23580
mp 466 23523 23581
intro 23582
+ 550 1
= 23584 365
imp 23585 89
all 23586
imp 23587 89
= 7 550
imp 23589 89
all 23590
imp 23591 89
= 184 8238
imp 23593 89
all 23594
imp 23595 89
+ 8238 1
= 23597 5
imp 23598 89
all 23599
imp 23600 89
imp 23601 201
imp 23596 23602
s 55
spec 5238 23604 5239
spec 23603 14924 23605
= 208 23604
imp 14189 201
spec 125 208 2969
spec 23608 23604 23609
= 1 550
= 550 1
= 550 208
refl 23604
law 23614
subst 23613 55 1 4004 23615
subst 23612 208 14190 14208 23616
subst 23612 14190 298 14192 23617
subst 23611 23604 298 23618 23615
subst 14189 298 23604 23619 14209
mp 23607 23610 23620
mp 23592 23606 23621
= 23597 470
imp 23623 89
all 23624
imp 23625 89
imp 22965 23601
imp 23626 23627
+ 8923 1
= 23629 17
imp 23630 89
all 23631
imp 23632 89
= 23629 5
imp 23634 89
all 23635
imp 23636 89
imp 123 23637
imp 23633 23638
all 23639
spec 140 23604 2969
spec 23640 14924 23641
spec 23628 14924 23642
= 23597 69
imp 23644 89
all 23645
imp 23646 89
imp 123 23647
imp 443 23648
imp 428 23649
= 23597 163
imp 23651 89
all 23652
imp 23653 89
imp 123 23654
imp 443 23655
imp 17268 23656
all 23657
all 23658
spec 455 51 2969
spec 23659 1 23660
spec 23658 1 23661
spec 23650 1 23662
mp 254 23663 2969
spec 3056 1 3061
mp 1549 23665 23152
mp 254 23666 2969
mp 302 23664 23667
mp 107 23668 13209
mp 23588 23643 23669
= 14924 14924
= 365 1
imp 23672 22965
spec 125 14924 2969
spec 23673 14924 23674
refl 14924
law 23676
mp 23671 23675 23677
mp 378 23670 23678
mp 23588 23622 23679
intro 23680
gen 23681
mp 462 23583 23682
intro 23683
= 445 14264
imp 23685 89
all 23686
imp 23687 89
= 2582 9999
imp 23689 89
all 23690
imp 23691 89
+ 9999 1
= 23693 5
imp 23694 89
all 23695
imp 23696 89
= 2582 5
imp 23698 89
all 23699
imp 23700 89
imp 23697 23701
imp 23692 23702
= 7376 17
imp 23704 89
all 23705
imp 23706 89
= 7376 5
imp 23708 89
all 23709
imp 23710 89
imp 123 23711
imp 23707 23712
all 23713
spec 140 13572 2969
spec 23714 2917 23715
spec 23703 70 23716
+ 161 51
+ 23718 1
= 23719 14264
imp 23720 89
all 23721
imp 23722 89
= 445 23718
imp 23724 89
all 23725
imp 23726 89
+ 2580 51
= 2582 23728
imp 23729 89
all 23730
imp 23731 89
+ 23728 1
= 23733 5
imp 23734 89
all 23735
imp 23736 89
imp 23737 23701
imp 23732 23738
+ 163 51
spec 23714 23740 23715
spec 23739 2917 23741
= 13572 23740
= 444 1
imp 23744 23701
spec 125 13572 2969
spec 23745 23740 23746
= 1 23718
= 23718 1
spec 14455 51 14456
= 23718 14190
refl 23740
law 23752
subst 23751 163 4634 4937 23753
subst 23749 13777 13591 23750 23754
subst 23748 23740 13591 23755 23753
+ 2845 51
= 1 23757
= 23757 1
+ 2845 0
s 23760
= 23761 208
add0 4634
law 23763
refl 13783
law 23765
subst 23762 13782 4634 23764 23766
addS 4634 0
law 23768
subst 23759 13783 16173 23767 23769
refl 13777
law 23771
subst 23758 13777 16173 23770 23772
= 444 208
refl 13572
law 23775
subst 23774 163 4634 4937 23776
subst 23744 16173 13777 23773 23777
subst 23744 13777 13591 23750 23778
subst 23744 13591 23740 23756 23779
mp 23743 23747 23780
mp 23727 23742 23781
+ 161 17
+ 23783 1
= 23784 14264
imp 23785 89
all 23786
imp 23787 89
= 23719 23783
imp 23789 89
all 23790
imp 23791 89
+ 2580 127
= 23733 23793
imp 23794 89
all 23795
imp 23796 89
+ 23793 1
= 23798 5
imp 23799 89
all 23800
imp 23801 89
imp 23802 23737
imp 23797 23803
+ 920 51
+ 23805 1
= 23806 17
imp 23807 89
all 23808
imp 23809 89
= 23806 5
imp 23811 89
all 23812
imp 23813 89
imp 123 23814
imp 23810 23815
all 23816
+ 163 5
spec 140 23740 2969
spec 23817 23818 23819
spec 23804 2917 23820
= 162 161
imp 23822 89
all 23823
imp 23824 89
+ 2580 1
= 23826 2580
imp 23827 89
all 23828
imp 23829 89
+ 2580 5
= 23733 23831
imp 23832 89
all 23833
imp 23834 89
imp 302 23835
imp 23830 23836
+ 920 1
= 23838 920
imp 23839 89
all 23840
imp 23841 89
+ 920 17
+ 23843 1
+ 920 5
= 23844 23845
imp 23846 89
all 23847
imp 23848 89
imp 123 23849
imp 23842 23850
all 23851
+ 3373 1
= 23853 127
imp 23854 89
all 23855
imp 23856 89
+ 3373 17
+ 23858 1
= 23859 150
imp 23860 89
all 23861
imp 23862 89
imp 123 23863
imp 23857 23864
all 23865
all 23866
spec 159 163 2969
spec 23867 163 23868
spec 23852 51 23869
spec 23837 5 23870
spec 107 163 2969
mp 23825 23871 23872
mp 443 23873 2969
mp 23792 23821 23874
= 23818 2917
= 23783 1
imp 23877 23802
spec 125 23818 2969
spec 23878 2917 23879
= 1 14264
subst 23881 2917 14579 14729 14727
+ 4634 5
spec 14455 5 14456
= 23783 42
refl 23818
law 23886
subst 23885 163 4634 4937 23887
subst 23877 23883 14579 23884 23888
subst 23877 14579 2917 23882 23889
mp 23876 23880 23890
mp 23788 23875 23891
mp 23723 23782 23892
mp 23688 23717 23893
= 1032 142
imp 23895 89
all 23896
imp 23897 89
= 23693 1616
imp 23899 89
all 23900
imp 23901 89
imp 136 23902
imp 23898 23903
= 2985 635
imp 23905 89
all 23906
imp 23907 89
= 22252 636
imp 23909 89
all 23910
imp 23911 89
imp 123 23912
imp 23908 23913
all 23914
= 3119 127
imp 23916 89
all 23917
imp 23918 89
= 22323 163
imp 23920 89
all 23921
imp 23922 89
imp 123 23923
imp 23919 23924
all 23925
all 23926
spec 172 394 2969
spec 23927 17 23928
spec 23915 5 23929
spec 23904 1 23930
mp 439 23931 2969
mp 123 23932 2969
mp 23488 23894 23933
intro 23934
intro 23935
intro 23936
gen 23937
gen 23938
gen 23939
gen 23940
mp 456 23684 23941
intro 23942
imp 1660 268
imp 3109 23944
imp 338 23945
spec 423 5 2969
spec 23946 1 23947
mp 291 23948 2969
= 51 5
spec 16331 5 16332
mp 428 23951 2969
subst 515 5 51 2969 4857
mp 23950 23952 23953
intro 23954
mp 419 23949 23955
spec 23163 1 23164
mp 201 23957 2969
mp 202 23956 23958
intro 23959
intro 23960
intro 23961
gen 23962
gen 23963
mp 433 23943 23964
intro 23965
spec 263 5 16318
mp 291 23967 2969
mp 419 23968 2969
mp 119 2969 23969
intro 23970
intro 23971
intro 23972
intro 23973
gen 23974
gen 23975
mp 424 23966 23976
intro 23977
= 374 183
imp 23979 89
all 23980
imp 23981 89
= 8997 368
imp 23983 89
all 23984
imp 23985 89
imp 23986 89
imp 23982 23987
imp 23988 89
imp 23989 89
all 23990
imp 23991 89
imp 416 23992
all 23993
= 374 0
imp 23995 89
all 23996
imp 23997 89
= 298 368
imp 23999 89
all 24000
imp 24001 89
imp 24002 89
imp 23998 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
ind 416
spec 24006 0 2969
mp 357 24010 2969
intro 24011
mp 24008 24009 24012
= 374 434
imp 24014 89
all 24015
imp 24016 89
+ 2493 1
= 24018 368
imp 24019 89
all 24020
imp 24021 89
imp 24022 89
imp 24017 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
imp 487 24028
spec 412 5 2969
spec 24029 1 24030
mp 393 24031 2969
mp 410 2969 24032
intro 24033
gen 24034
mp 415 2969 24035
intro 24036
dne 24037
intro 24038
gen 24039
mp 23994 24013 24040
mp 417 23978 24041
intro 24042
= 23421 183
imp 24044 89
all 24045
imp 24046 89
* 9303 9303
= 8997 24048
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
imp 24047 24053
imp 24054 89
spec 408 208 2969
* 588 588
= 7 24057
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
imp 23434 24062
imp 24063 89
= 8 22949
imp 24065 89
all 24066
imp 24067 89
imp 24068 15311
imp 23434 24069
spec 229 14941 2969
spec 24070 6 24071
imp 21494 89
imp 24073 15805
spec 363 6 2969
spec 24074 14941 24075
mp 23987 24076 2969
mp 24047 24072 24077
mp 390 2969 2969
intro 24079
intro 24080
mp 392 2969 24081
intro 24082
dne 24083
mp 390 24078 24084
spec 381 208 2969
subst 24064 14941 6 24085 24086
mp 24055 24056 24087
intro 24088
mp 410 2969 24089
intro 24090
spec 408 1 2969
imp 136 22965
imp 475 24093
= 23180 17
imp 24095 89
all 24096
imp 24097 89
imp 123 23224
imp 24098 24099
all 24100
spec 140 14924 2969
spec 24101 5 24102
spec 24094 6 24103
mp 386 24104 23572
mp 10978 24105 19372
mp 23982 2969 24106
mp 23986 24107 2969
intro 24108
mp 23989 24092 24109
intro 24110
mp 410 2969 24111
intro 24112
mp 23987 24091 24113
intro 24114
dne 24115
intro 24116
gen 24117
gen 24118
mp 413 24043 24119
intro 24120
spec 107 14924 2969
mp 378 2969 24122
spec 372 1 2969
mp 372 24123 24124
intro 24125
gen 24126
mp 382 24121 24127
intro 24128
s 14924
+ 24130 1570
= 24131 14941
spec 370 1570 2969
+ 366 17052
= 24134 1
= 1 368
subst 24136 14941 15127 15377 15374
+ 15566 1570
+ 51 365
+ 24139 17052
= 24140 1
+ 14924 1570
+ 51 24142
+ 365 17052
+ 51 24144
= 24145 298
= 24144 1
+ 14924 1
+ 1 24148
+ 365 5
+ 5 24150
= 24151 8
spec 15574 1 15575
refl 24149
law 24154
subst 24152 24148 15125 24153 24155
spec 15158 1 15159
subst 24147 24149 15126 24156 24157
refl 24143
law 24159
subst 24146 24142 15126 24158 24160
+ 24139 1
= 24162 14994
spec 13626 14924 13627
spec 24163 1570 24164
subst 24141 24143 15127 24161 24165
+ 1 17052
= 24134 24167
= 366 1
= 1 15571
= 15571 1
+ 14924 0
s 24172
+ 365 0
s 24174
= 24175 208
add0 14924
law 24177
refl 24173
law 24179
subst 24176 24172 14924 24178 24180
addS 14924 0
law 24182
subst 24171 24173 24130 24181 24183
refl 15569
law 24185
subst 24170 15569 24130 24184 24186
subst 24169 15569 15566 15576 24187
refl 24131
law 24189
subst 24168 24130 15566 24188 24190
subst 24135 24138 15127 24166 24191
subst 24135 15127 14941 24137 24192
mp 24132 24133 24193
intro 24194
gen 24195
mp 373 24129 24196
intro 24197
mp 201 2969 17285
intro 24199
dne 24200
intro 24201
gen 24202
gen 24203
mp 364 24198 24204
intro 24205
spec 224 5 13459
mp 219 24207 20910
imp 1659 136
spec 125 5 2969
spec 24209 1 24210
subst 261 1 5 2969 6275
mp 119 24211 24212
mp 123 2969 24213
intro 24214
mp 269 24208 24215
intro 24216
gen 24217
gen 24218
mp 360 24206 24219
intro 24220
+ 344 0
= 24222 0
spec 347 0 2969
= 24222 1
= 24222 14195
mul0 0
law 24227
refl 24222
law 24229
subst 24226 344 0 24228 24230
subst 24225 18099 0 18101 24231
mp 24223 24224 24232
intro 24233
mp 349 2969 24234
= 3068 350
spec 352 0 2969
= 3068 1
subst 24238 51 350 16074 3072
mp 24236 24237 24239
intro 24240
mp 354 24235 24241
intro 24242
mp 357 24221 24243
intro 24244
= 5042 17
spec 20682 59 2969
* 635 69
= 24248 1
* 4744 5
= 24250 1
= 24250 64
refl 4791
law 24253
subst 24252 1616 127 2969 24254
subst 24251 330 17 2969 24255
= 1 24250
* 635 70
= 4745 24258
spec 12182 5 12183
spec 24259 1 24260
subst 24257 4791 5042 24261 24254
subst 24249 4791 17 24256 24262
mp 24246 24247 24263
intro 24264
mp 20684 2969 24265
intro 24266
gen 24267
mp 333 2969 24268
intro 24269
dne 24270
mp 20651 2969 24271
intro 24272
gen 24273
mp 333 2969 24274
intro 24275
dne 24276
intro 24277
intro 24278
gen 24279
gen 24280
gen 24281
mp 343 24245 24282
intro 24283
spec 280 1 2969
mp 254 24285 2969
mp 268 24286 2969
imp 1455 89
imp 254 24288
imp 24289 89
imp 24290 89
imp 510 24291
imp 24292 89
imp 24293 89
all 24294
imp 24295 89
spec 24294 1 2969
spec 295 5 23143
mp 258 24298 2969
= 0 5
spec 6566 5 6567
mp 1549 3062 23152
mp 428 24302 2969
mp 443 24301 24303
mp 24300 24304 4858
intro 24305
mp 293 24299 24306
mp 206 24307 21087
intro 24308
mp 3766 21086 24309
mp 302 22592 24310
mp 16330 24311 22598
mp 254 2969 24312
mp 293 6259 24306
mp 219 24207 24314
mp 269 24315 2969
mp 317 24313 24316
intro 24317
mp 320 4123 24318
intro 24319
mp 323 24297 24320
intro 24321
intro 24322
mp 269 2969 2969
intro 24324
intro 24325
mp 271 2969 24326
intro 24327
dne 24328
mp 269 24323 24329
intro 24330
mp 260 2969 2969
intro 24332
intro 24333
mp 271 2969 24334
intro 24335
dne 24336
mp 260 24331 24337
intro 24338
mp 272 2969 2969
intro 24340
intro 24341
mp 274 2969 24342
intro 24343
dne 24344
mp 272 24339 24345
intro 24346
mp 274 2969 4125
intro 24348
dne 24349
mp 258 24347 24350
intro 24351
mp 275 24352 2969
mp 24296 2969 24353
intro 24354
gen 24355
mp 277 24287 24356
intro 24357
dne 24358
intro 24359
intro 24360
gen 24361
mp 329 24284 24362
intro 24363
= 19939 17
imp 24365 89
all 24366
imp 24367 89
= 128 163
imp 24369 89
all 24370
imp 24371 89
= 143 161
imp 24373 89
all 24374
imp 24375 89
= 162 5
imp 24377 89
all 24378
imp 24379 89
imp 24380 2385
imp 24376 24381
spec 10148 70 10149
spec 24382 5 24383
= 143 1616
imp 24385 89
all 24386
imp 24387 89
imp 302 24388
spec 308 17 2969
spec 24389 1 24390
mp 302 24391 21090
mp 24372 24384 24392
imp 19708 24380
spec 125 70 2969
spec 24394 5 24395
mp 288 24396 2969
mp 24368 24393 24397
intro 24398
= 163 330
subst 24400 1 0 2969 4534
subst 19708 18096 0 19725 24401
subst 1659 70 0 24402 19721
mp 292 2969 24403
intro 24404
mp 207 24399 24405
mp 132 2969 24406
intro 24407
gen 24408
mp 290 2969 24409
intro 24410
dne 24411
intro 24412
intro 24413
gen 24414
gen 24415
mp 313 24364 24416
intro 24417
+ 4443 1
= 24419 69
imp 24420 89
all 24421
imp 24422 89
= 25 4443
imp 24424 89
all 24425
imp 24426 89
= 128 12488
imp 24428 89
all 24429
imp 24430 89
+ 12488 1
= 24432 5
imp 24433 89
all 24434
imp 24435 89
imp 24436 136
imp 24431 24437
spec 11145 3948 11146
spec 24438 59 24439
= 5 3948
spec 24209 3948 24210
= 1 4443
refl 3948
law 24444
subst 24443 3948 5 3949 24445
mp 24441 24442 24446
mp 24427 24440 24447
= 24432 163
imp 24449 89
all 24450
imp 24451 89
imp 302 24452
imp 5116 24453
= 162 1616
imp 24455 89
all 24456
imp 24457 89
imp 123 24458
imp 11195 24459
all 24460
spec 23262 5 23263
spec 24461 51 24462
spec 24454 1 24463
mp 5112 24464 5134
mp 302 24465 2969
mp 24423 24448 24466
intro 24467
gen 24468
gen 24469
mp 309 24418 24470
intro 24471
mp 206 2969 6289
intro 24473
intro 24474
intro 24475
gen 24476
gen 24477
mp 297 24472 24478
intro 24479
= 1 1808
refl 48
law 24482
subst 24481 48 5 2969 24483
subst 1659 48 0 18709 24484
mp 292 2969 24485
intro 24486
gen 24487
mp 284 2969 24488
intro 24489
dne 24490
intro 24491
gen 24492
mp 287 24480 24493
intro 24494
imp 1096 89
imp 260 24496
imp 24497 89
imp 24498 89
imp 510 24499
imp 24500 89
imp 24501 89
all 24502
imp 24503 89
spec 24502 1 2969
mp 269 24332 2969
intro 24506
mp 272 4123 24507
intro 24508
mp 275 24505 24509
intro 24510
mp 24504 2969 24511
intro 24512
dne 24513
intro 24514
intro 24515
gen 24516
mp 264 16270 24517
intro 24518
mp 267 2969 24519
intro 24520
dne 24521
intro 24522
intro 24523
gen 24524
mp 281 24495 24525
intro 24526
+ 7534 1
= 24528 14161
imp 24529 89
all 24530
imp 24531 89
= 7589 18
imp 24533 89
all 24534
imp 24535 89
imp 24536 3434
all 24537
spec 181 5 2969
spec 24538 1 24539
spec 179 51 24540
= 184 14161
imp 24542 89
all 24543
imp 24544 89
= 24528 183
imp 24546 89
all 24547
imp 24548 89
+ 7539 1
= 24550 394
imp 24551 89
all 24552
imp 24553 89
= 24550 5
imp 24555 89
all 24556
imp 24557 89
imp 5235 24558
imp 24554 24559
+ 7576 1
= 24561 17
imp 24562 89
all 24563
imp 24564 89
= 24561 5
imp 24566 89
all 24567
imp 24568 89
imp 123 24569
imp 24565 24570
all 24571
spec 140 14161 2969
spec 24572 6 24573
spec 24560 14190 24574
= 14161 6
imp 14164 24558
spec 125 14161 2969
spec 24577 6 24578
subst 15918 6 11844 14179 21551
subst 14164 11844 6 24580 14162
mp 24576 24579 24581
mp 24549 24575 24582
= 7 14161
imp 24584 89
all 24585
imp 24586 89
spec 23099 14190 23100
mp 188 24588 2969
= 208 14190
spec 23608 14190 23609
subst 14193 14190 298 14192 14207
subst 14189 298 14190 24592 14209
mp 24590 24591 24593
mp 24587 24589 24594
mp 24545 24583 24595
mp 24532 24541 24596
intro 24597
gen 24598
gen 24599
mp 248 24527 24600
intro 24601
= 236 235
= 235 4891
imp 24604 5271
imp 14135 24605
= 4891 236
imp 24607 1658
imp 3434 24608
all 24609
spec 241 5 2969
spec 24610 17 24611
spec 24606 1 24612
mp 2236 24613 23271
* 127 6
= 1 24615
refl 235
law 24617
subst 24616 235 236 2969 24618
mp 24603 24614 24619
subst 515 5 17 24620 4857
mp 37 2969 24621
intro 24622
= 4891 235
imp 24624 8025
imp 147 24625
* 142 208
= 24627 236
imp 24628 18193
imp 10145 24629
all 24630
spec 241 17 2969
spec 24631 5 24632
spec 24626 1 24633
mp 132 24634 2969
mp 237 24635 2969
mp 37 2969 24636
intro 24637
mp 23267 24623 24638
intro 24639
dne 24640
intro 24641
gen 24642
gen 24643
gen 24644
mp 245 24602 24645
intro 24646
= 15371 0
= 142 143
= 1 11858
refl 7293
law 24651
subst 24650 7293 127 12644 24652
subst 24649 0 1 6284 24653
subst 8026 128 17 2969 24654
intro 24655
= 21546 0
= 12325 0
imp 24658 206
spec 233 64 2969
spec 24659 1 24660
+ 3795 5
= 24662 1
= 1 15885
mulS 1 5
law 24665
refl 15371
law 24667
subst 24664 15371 21546 24666 24668
subst 24663 15371 0 2969 24669
mp 24657 24661 24670
mp 206 24656 24671
intro 24672
+ 24615 15371
+ 24615 0
= 24674 24675
+ 1 15885
= 24677 14195
= 15885 0
imp 24678 24679
+ 1 15890
= 24681 13
= 15890 5
imp 24682 24683
all 24684
spec 46 15371 2969
spec 24685 0 24686
spec 24680 24615 24687
* 142 183
+ 24689 15885
= 24690 1
* 128 6
* 7588 183
= 24693 1
* 17 6
* 127 183
= 24696 1
+ 24689 0
= 1 24698
add0 24615
law 24700
refl 24675
law 24702
subst 24699 24675 24615 24701 24703
= 1 24689
refl 24615
law 24706
subst 24705 24615 24695 2969 24707
subst 24697 24615 24675 24704 24708
= 24693 17122
refl 24692
law 24711
subst 24710 128 17 2969 24712
subst 24694 24695 24675 24709 24713
+ 4634 127
+ 64 24715
+ 1 24716
= 1 24693
* 7535 11844
* 19225 7509
= 24720 1
+ 1 64
+ 24722 24715
+ 14432 1
+ 5 12325
= 24724 24725
spec 22 64 11631
spec 24726 24715 24727
* 1 11844
* 127 11844
+ 24729 24730
* 5 7509
* 142 7509
+ 24732 24733
= 24734 1
+ 24722 24730
+ 14432 24733
= 24737 24724
= 24733 1
+ 127 4634
spec 5928 4634 5929
+ 12488 163
+ 4475 161
= 24743 1
+ 127 163
+ 142 161
= 24746 143
refl 24745
law 24748
subst 24747 163 4634 4937 24749
= 24743 14717
spec 53 127 2969
refl 24742
law 24753
subst 24751 12488 127 24752 24754
subst 24744 24745 24740 24750 24755
* 142 298
+ 4475 1618
= 24757 24758
spec 14502 51 14503
spec 24759 5 24760
subst 24739 24742 24740 24756 24761
subst 24739 24740 24715 24741 24762
refl 24736
law 24764
subst 24738 24730 24715 24763 24765
+ 1 24733
= 24734 24767
= 24732 1
+ 52 64
+ 3948 3795
+ 1 3795
= 24771 24772
refl 24770
law 24774
subst 24773 52 1 11741 24775
spec 11748 5 11749
subst 24769 24770 24722 24776 24777
refl 24731
law 24779
subst 24768 24729 24722 24778 24780
subst 24735 24736 24723 24766 24781
* 19225 1
+ 59 1618
= 24783 24784
spec 79 127 11759
spec 24785 11844 24786
subst 24721 24731 24723 24782 24787
subst 24721 24723 24717 24728 24788
* 7535 6
* 19225 183
= 24791 24783
refl 24790
law 24793
subst 24792 6 11844 14179 24794
spec 5928 1 5929
subst 24710 128 7535 24796 24712
subst 24694 24790 24719 24795 24797
subst 24694 24719 24717 24789 24798
subst 24718 24692 24717 24799 24712
+ 24715 24722
+ 2845 142
+ 24802 14432
= 24803 1
+ 64 127
+ 1 24805
+ 4634 24806
+ 3795 142
+ 5 24808
+ 2845 24809
= 24810 1
+ 4634 24805
+ 1 24812
+ 2845 24808
+ 5 24814
= 24815 8
+ 2845 12325
+ 3795 13611
= 24817 24818
spec 14609 64 14610
spec 24819 127 24820
refl 24813
law 24822
subst 24816 24812 24716 24821 24823
spec 14609 1 14610
spec 13613 24805 24825
subst 24811 24813 24717 24824 24826
+ 127 24722
+ 4634 24828
+ 142 14432
+ 2845 24830
= 24831 13611
= 24830 1
+ 127 64
+ 1 24834
+ 142 3795
+ 5 24836
= 24837 8
spec 5928 64 5929
refl 24835
law 24840
subst 24838 24834 24805 24839 24841
spec 7571 64 12092
subst 24833 24835 24806 24842 24843
refl 24829
law 24845
subst 24832 24828 24806 24844 24846
+ 24802 1
+ 2845 143
= 24848 24849
+ 2490 5
+ 24851 1
= 24852 14605
all 24853
spec 23 4634 2969
spec 24854 127 24855
spec 24850 24722 24856
subst 24804 24829 24807 24847 24857
subst 24804 24807 24717 24827 24858
+ 24715 15371
+ 24802 15885
= 24861 24848
= 15885 1
= 15885 59
subst 24864 6 11844 14179 24668
subst 24863 24729 24722 24778 24865
refl 24860
law 24867
subst 24862 15371 24722 24866 24868
= 24690 24677
= 24689 1
= 24689 1618
subst 24872 6 11844 14179 24707
subst 24871 24730 24715 24763 24873
refl 24674
law 24875
subst 24870 24615 24715 24874 24876
subst 24691 24860 24801 24869 24877
subst 24691 24801 24717 24859 24878
subst 24691 24717 24692 24800 24879
subst 24691 24692 24675 24714 24880
mp 24676 24688 24881
mp 24648 24673 24882
mp 8025 2969 24883
intro 24884
gen 24885
mp 131 2969 24886
intro 24887
dne 24888
intro 24889
intro 24890
gen 24891
gen 24892
gen 24893
mp 242 24647 24894
intro 24895
+ 5 208
= 24897 0
= 208 0
imp 24898 24899
imp 232 24900
all 24901
= 14195 0
imp 24903 18040
ind 232
mp 24904 24905 18089
= 9 0
nz 8
law 24908
s 18
= 24910 1
+ 17 6
= 1 24912
addS 5 1
law 24914
refl 24897
law 24916
subst 24913 24897 9 24915 24917
subst 24911 24897 0 2969 24918
mp 24907 24909 24919
intro 24920
dne 24921
intro 24922
intro 24923
gen 24924
mp 24902 24906 24925
gen 24926
mp 234 24896 24927
intro 24928
spec 8357 1 8358
spec 5237 5 24930
spec 9284 1 9285
mp 123 24932 2969
mp 202 24933 2969
mp 201 24931 24934
mp 219 24935 2969
mp 10387 10388 24936
intro 24937
dne 24938
intro 24939
intro 24940
gen 24941
gen 24942
mp 230 24929 24943
intro 24944
mp 207 21607 2969
spec 437 1 2969
+ 434 5
= 24948 1
= 1 148
refl 150
law 24951
subst 24950 150 17 2969 24952
subst 1507 17 150 24953 8035
= 24948 143
+ 51 7535
+ 127 208
+ 142 6
= 1 24958
= 24958 1
+ 142 11844
= 24961 1
+ 51 7588
= 24963 298
refl 7567
law 24965
subst 24964 128 7535 24796 24966
+ 142 298
+ 51 143
= 24968 24969
spec 12084 51 12085
spec 24970 1 24971
subst 24962 7567 24956 24967 24972
= 24958 143
refl 24957
law 24975
subst 24974 208 298 14209 24976
subst 24960 7566 24956 24973 24977
subst 24959 24957 24956 24978 24976
+ 7511 1
+ 7564 5
= 24981 1
+ 7564 1
= 24983 24969
spec 13626 127 13627
spec 24984 1 24985
subst 24982 7567 24956 24967 24986
= 24948 13
refl 480
law 24989
subst 24988 394 7511 12654 24990
subst 24949 24980 24956 24987 24991
subst 24949 24956 24957 24979 24992
subst 24955 208 5 14928 24993
subst 24949 150 17 24954 24994
mp 5228 24947 24995
intro 24996
mp 439 2969 24997
intro 24998
gen 24999
mp 211 24946 25000
intro 25001
dne 25002
mp 5231 2969 25003
intro 25004
= 127 128
subst 25006 0 1 6284 7299
subst 993 25 5 2969 25007
mp 37 2969 25008
intro 25009
dne 25010
mp 5231 2969 25011
intro 25012
mp 207 25005 25013
intro 25014
dne 25015
mp 5231 2969 25016
intro 25017
gen 25018
mp 122 2969 25019
intro 25020
dne 25021
intro 25022
intro 25023
gen 25024
gen 25025
mp 226 24945 25026
intro 25027
= 8 183
imp 25029 89
all 25030
imp 25031 89
imp 361 25032
all 25033
imp 221 25034
all 25035
imp 112 89
imp 25037 1587
all 25038
ind 221
mp 112 2969 13249
intro 25041
dne 25042
intro 25043
gen 25044
mp 25039 25040 25045
spec 190 1 2969
spec 189 17 25047
spec 23268 1 2969
imp 2385 20319
spec 190 17 2969
spec 25050 1 25051
mp 136 25052 2969
subst 8354 208 5 14928 25053
mp 5231 2969 25054
intro 25055
mp 2185 25049 25056
mp 2181 25048 25057
subst 15872 208 5 14928 25058
mp 5143 2969 25059
intro 25060
gen 25061
mp 211 24946 25062
intro 25063
dne 25064
mp 25032 2969 25065
intro 25066
spec 112 6 2969
subst 15805 0 1 6284 25068
mp 25032 2969 25069
intro 25070
mp 207 25067 25071
intro 25072
dne 25073
intro 25074
gen 25075
intro 25076
gen 25077
mp 25036 25046 25078
mp 222 25028 25079
intro 25080
imp 24899 89
= 6 208
imp 25083 89
all 25084
imp 25085 89
imp 25082 25086
imp 213 25087
all 25088
imp 18040 89
= 0 208
imp 25091 89
all 25092
imp 25093 89
imp 25090 25094
ind 213
mp 18040 2969 3774
intro 25097
dne 25098
intro 25099
mp 25095 25096 25100
= 208 208
spec 25084 1 2969
refl 208
law 25104
mp 25102 25103 25105
intro 25106
intro 25107
intro 25108
gen 25109
mp 25089 25101 25110
mp 214 25081 25111
intro 25112
mp 201 24931 2969
spec 125 1 2969
spec 124 5 25115
mp 261 25116 18689
mp 219 25114 25117
mp 10387 10388 25118
intro 25119
intro 25120
gen 25121
gen 25122
mp 205 25113 25123
intro 25124
nz 1
law 25126
= 24897 14165
+ 1 6
= 25129 14195
= 6 0
imp 25130 25131
+ 1 183
= 25133 13
= 183 5
imp 25134 25135
all 25136
spec 46 208 2969
spec 25137 0 25138
spec 25132 5 25139
= 24912 1
subst 14145 5 14165 19630 2969
+ 17 11844
= 25143 1
spec 17069 1 17070
subst 25144 13106 14142 14152 25145
= 24912 25
subst 25147 208 298 14209 24917
subst 25141 13105 14142 25146 25148
subst 25141 14142 7 14184 25149
subst 25141 7 14165 25142 25150
mp 25128 25140 25151
mp 24899 25127 25152
mp 89 2969 25153
intro 25154
gen 25155
mp 194 2969 25156
intro 25157
dne 25158
intro 25159
gen 25160
mp 197 25125 25161
intro 25162
spec 20341 1 2969
+ 394 5
= 25165 208
subst 515 5 25 19515 4857
= 25165 1
+ 51 42
s 25
s 150
= 1 25171
= 25171 1
+ 42 51
+ 1756 51
= 25175 1
+ 1 7509
spec 13107 17 13109
+ 1 7534
+ 5 7539
= 25180 8
refl 25179
law 25182
subst 25181 7534 7509 7538 25183
= 19315 11926
spec 22 17 11631
spec 25185 51 25186
subst 25176 25179 25177 25184 25187
subst 25176 25177 25169 25178 25188
s 42
= 1 25175
+ 42 0
s 25192
+ 1756 0
s 25194
= 25195 208
add0 42
law 25197
refl 25193
law 25199
subst 25196 25192 42 25198 25200
addS 42 0
law 25202
subst 25176 25193 25190 25201 25203
refl 25174
law 25205
subst 25191 25174 25190 25204 25206
= 25171 208
refl 25170
law 25209
subst 25208 25 42 18896 25210
subst 25173 25190 25174 25207 25211
subst 25173 25174 25169 25189 25212
subst 25172 25170 25169 25213 25210
+ 7511 5
= 25215 1
+ 51 150
= 25217 298
refl 14154
law 25219
subst 25218 25 42 18896 25220
= 24980 7567
spec 13626 17 13627
spec 25222 1 25223
subst 25216 14154 25169 25221 25224
= 25165 13
refl 184
law 25227
subst 25226 183 7509 7554 25228
subst 25168 14153 25169 25225 25229
subst 25168 25169 25170 25214 25230
subst 25166 25 5 25167 25231
mp 185 25164 25232
intro 25233
mp 20343 2969 25234
intro 25235
gen 25236
mp 122 2969 25237
intro 25238
dne 25239
intro 25240
gen 25241
gen 25242
mp 191 25163 25243
intro 25244
spec 145 1 2969
+ 128 5
= 25247 18
= 7589 128
= 7588 127
imp 25249 25250
= 9839 8
= 9838 5
imp 25252 25253
all 25254
spec 40 128 2969
spec 25255 17 25256
spec 25251 5 25257
+ 7588 17
= 25259 1
+ 1 1756
+ 148 5
= 1 25262
= 25262 1
+ 1696 5
= 25265 1
+ 5 7535
spec 32 127 11944
+ 17 7588
= 25269 25
refl 11926
law 25271
subst 25270 128 7535 24796 25272
+ 17 143
= 19324 25274
spec 11589 127 11590
spec 25275 1 25276
subst 25266 11926 25267 25273 25277
subst 25266 25267 25261 25268 25278
= 25262 13
refl 174
law 25281
subst 25280 150 1756 19178 25282
subst 25264 19315 25261 25279 25283
subst 25263 174 25261 25284 25282
+ 7535 5
+ 19225 17
= 25287 1
+ 1 150
+ 5 148
= 25290 8
refl 25289
law 25292
subst 25291 150 1756 19178 25293
+ 19225 1
= 25295 7570
spec 22 127 11631
spec 25296 5 25297
subst 25288 25289 25261 25294 25298
= 25259 42
refl 25247
law 25301
subst 25300 128 7535 24796 25302
subst 25260 25286 25261 25299 25303
subst 25260 25261 174 25285 25304
subst 25260 174 18 2969 25305
mp 25248 25258 25306
mp 129 25246 25307
intro 25308
mp 147 2969 25309
intro 25310
gen 25311
mp 177 2969 25312
intro 25313
dne 25314
intro 25315
gen 25316
gen 25317
gen 25318
mp 182 25245 25319
intro 25320
= 23826 161
imp 25322 89
all 25323
imp 25324 89
= 23838 2580
imp 25326 89
all 25327
imp 25328 89
+ 4634 1618
+ 2580 25330
= 25331 161
spec 25327 25330 2969
+ 2845 64
+ 920 25334
= 25335 2554
= 1 11478
refl 2309
law 25338
subst 25337 2309 142 2969 25339
subst 1017 142 2309 25340 3798
* 11478 5
+ 2845 25342
+ 920 25343
* 11478 1
= 25344 25345
= 1 7588
refl 128
law 25348
subst 25347 128 17 2969 25349
subst 1507 17 128 25350 8035
= 25344 1
+ 4634 2490
+ 4289 25353
+ 64 25354
* 2309 128
* 11478 7588
= 1 25357
= 25357 1
* 19232 7535
+ 17 564
* 25361 19225
= 25362 1
+ 64 4634
+ 4289 2490
+ 25364 25365
+ 3795 2845
+ 1387 4602
+ 25367 25368
= 25369 1
+ 4634 25365
+ 64 25371
+ 2845 25368
+ 3795 25373
= 25374 12325
+ 2845 11559
+ 1387 13611
= 25376 25377
spec 14609 4289 14610
spec 25378 2490 25379
refl 25372
law 25381
subst 25375 25371 25354 25380 25382
+ 25367 1
= 25384 24818
spec 12435 4634 12436
spec 25385 25365 25386
subst 25370 25372 25355 25383 25387
* 5 7535
* 635 7535
+ 25389 25390
* 17 19225
* 564 19225
+ 25392 25393
= 25394 1
+ 25364 25390
+ 25367 25393
= 25397 25384
= 25393 1
+ 638 2580
+ 1861 920
= 25401 1
+ 4289 2580
+ 1387 920
= 25404 11559
spec 12153 127 12154
refl 25403
law 25407
subst 25405 2580 2490 25406 25408
+ 1 920
= 25401 25410
refl 25400
law 25412
subst 25411 638 4289 12155 25413
subst 25402 25403 25365 25409 25414
* 564 8
+ 1861 1863
= 25416 25417
spec 20960 1 20961
spec 25418 127 25419
subst 25399 25400 25365 25415 25420
refl 25396
law 25422
subst 25398 25390 25365 25421 25423
+ 1 25393
= 25394 25425
= 25392 1
+ 59 4634
+ 69 2845
= 25429 14454
refl 25428
law 25431
subst 25430 59 64 3804 25432
spec 11697 1 11698
spec 72 127 25434
subst 25427 25428 25364 25433 25435
refl 25391
law 25437
subst 25426 25389 25364 25436 25438
subst 25395 25396 25366 25424 25439
* 25361 1
+ 70 1863
= 25441 25442
* 150 1
+ 330 59
= 25444 25445
all 25446
spec 80 5 2969
spec 25447 635 25448
spec 25443 7535 25449
subst 25363 25391 25366 25440 25450
subst 25363 25366 25355 25388 25451
* 19232 128
* 25361 7588
= 25454 25441
refl 25453
law 25456
subst 25455 128 7535 24796 25457
* 1 7588
= 25357 25459
spec 11789 5 11790
refl 25356
law 25462
subst 25460 2309 19232 25461 25463
subst 25359 25453 25360 25458 25464
subst 25359 25360 25355 25452 25465
subst 25358 25356 25355 25466 25463
+ 4289 4634
+ 64 25468
+ 2490 25469
+ 1387 2845
+ 3795 25471
+ 4602 25472
= 25473 1
+ 2490 25468
+ 64 25475
+ 4602 25471
+ 3795 25477
= 25478 12325
= 25477 1
+ 2490 4634
+ 4289 25481
+ 4602 2845
+ 1387 25483
= 25484 11559
+ 4602 1
+ 1 4602
= 25486 25487
spec 15 2490 2969
spec 25488 4634 25489
refl 25482
law 25491
subst 25485 25481 25353 25490 25492
+ 4602 11559
+ 1387 25486
= 25494 25495
+ 4702 8
+ 4702 1
+ 5 25498
= 25497 25499
all 25500
spec 34 2490 2969
spec 25501 4289 25502
spec 25496 4634 25503
subst 25480 25482 25354 25493 25504
refl 25476
law 25506
subst 25479 25475 25354 25505 25507
+ 4602 12325
+ 3795 25486
= 25509 25510
spec 25501 64 25502
spec 25511 25468 25512
subst 25474 25476 25355 25508 25513
* 2309 1
+ 4634 25515
+ 2490 25516
+ 4602 25343
= 25518 25486
= 25343 1
+ 64 4289
+ 4634 25521
+ 3795 1387
+ 2845 25523
= 25524 1
+ 4634 4289
+ 64 25526
+ 2845 1387
+ 3795 25528
= 25529 12325
spec 14455 4289 14456
refl 25527
law 25532
subst 25530 25526 25468 25531 25533
spec 24819 4289 24820
subst 25525 25527 25469 25534 25535
= 25343 13611
= 25342 1
* 19232 1
* 25361 5
= 25540 1
+ 59 638
+ 69 1861
= 25543 1
+ 64 638
+ 3795 1861
= 25546 12325
refl 25545
law 25548
subst 25547 638 4289 12155 25549
= 25543 12159
refl 25542
law 25552
subst 25551 59 64 3804 25553
subst 25544 25545 25521 25550 25554
spec 25443 1 25449
subst 25541 25542 25521 25555 25556
= 25342 64
refl 25515
law 25559
subst 25558 2309 19232 25461 25560
subst 25538 25539 25521 25557 25561
refl 25516
law 25563
subst 25537 25515 25521 25562 25564
subst 25520 25522 25469 25536 25565
refl 25517
law 25567
subst 25519 25516 25469 25566 25568
+ 1 25343
= 25344 25570
+ 2580 25516
refl 25572
law 25573
subst 25571 2580 2490 25406 25574
subst 25352 25517 25470 25569 25575
subst 25352 25470 25355 25514 25576
subst 25352 25355 25356 25467 25577
subst 25346 128 17 25351 25578
subst 25336 2309 142 25341 25579
mp 25332 25333 25580
intro 25581
mp 25329 2969 25582
intro 25583
gen 25584
mp 131 2969 25585
intro 25586
dne 25587
mp 25325 2969 25588
intro 25589
gen 25590
mp 146 2969 25591
intro 25592
dne 25593
intro 25594
intro 25595
gen 25596
gen 25597
gen 25598
gen 25599
mp 173 25321 25600
intro 25601
+ 7502 1
= 25603 148
imp 25604 89
all 25605
imp 25606 89
+ 2583 1
= 25608 7502
imp 25609 89
all 25610
imp 25611 89
+ 7502 8
= 25613 148
spec 25610 8 2969
+ 2583 18
= 25616 7535
= 25616 19442
= 25616 1
+ 5 7561
+ 1 25620
+ 2309 128
+ 11478 7588
= 1 25623
= 25623 1
+ 19232 7535
+ 25361 19225
= 25627 1
+ 1 7561
+ 5 25629
spec 32 7561 11944
+ 635 7535
+ 5 25632
+ 564 19225
+ 17 25634
= 25635 25
= 25634 1
+ 1 7502
+ 5 2583
= 25639 8
spec 11789 127 11790
refl 25638
law 25642
subst 25640 7502 7561 25641 25643
+ 584 8
+ 5 6462
= 25645 25646
all 25647
spec 34 635 2969
spec 25648 1 25649
spec 7526 127 25650
subst 25637 25638 25629 25644 25651
refl 25633
law 25653
subst 25636 25632 25629 25652 25654
+ 25361 1
+ 17 6405
= 25656 25657
spec 11589 635 11590
spec 25658 7535 25659
subst 25628 25633 25630 25655 25660
subst 25628 25630 25621 25631 25661
+ 19232 128
+ 25361 7588
= 25664 25656
refl 25663
law 25666
subst 25665 128 7535 24796 25667
+ 1 7588
= 25623 25669
refl 25622
law 25671
subst 25670 2309 19232 25461 25672
subst 25625 25663 25626 25668 25673
subst 25625 25626 25621 25662 25674
subst 25624 25622 25621 25675 25672
+ 7561 13
+ 19755 11640
= 25678 1
+ 1 19232
+ 127 25680
+ 5 25361
+ 142 25682
= 25683 1
+ 127 19232
+ 1 25685
+ 142 25361
+ 5 25687
= 25688 8
+ 142 25
= 25690 25274
spec 12084 5 12085
spec 25691 635 25692
refl 25686
law 25694
subst 25689 25685 25620 25693 25695
spec 7571 19232 12092
subst 25684 25686 25621 25696 25697
+ 635 13
+ 127 25699
+ 564 11640
+ 142 25701
= 25702 143
= 25701 1
+ 1 2309
+ 5 11478
= 25706 8
refl 25705
law 25708
subst 25707 2309 19232 25461 25709
spec 7526 5 25650
subst 25704 25705 25680 25710 25711
refl 25700
law 25713
subst 25703 25699 25680 25712 25714
+ 19755 1
+ 142 6405
= 25716 25717
= 20714 12081
all 25719
spec 23 127 2969
spec 25720 635 25721
spec 25718 13 25722
subst 25679 25700 25681 25715 25723
subst 25679 25681 25621 25698 25724
+ 7561 8
+ 19755 18
= 25727 25716
refl 25726
law 25729
subst 25728 8 13 11886 25730
+ 1 18
= 25616 25732
refl 25613
law 25734
subst 25733 7502 7561 25641 25735
subst 25619 25726 25677 25731 25736
subst 25619 25677 25621 25725 25737
subst 25619 25621 25622 25676 25738
subst 25618 128 17 25351 25739
subst 25617 2309 142 25341 25740
mp 25614 25615 25741
intro 25742
mp 25612 2969 25743
intro 25744
gen 25745
mp 131 2969 25746
intro 25747
dne 25748
mp 25607 2969 25749
intro 25750
gen 25751
mp 146 2969 25752
intro 25753
dne 25754
intro 25755
intro 25756
gen 25757
gen 25758
gen 25759
gen 25760
mp 160 25602 25761
intro 25762
= 7569 17
spec 20333 8 2969
+ 635 18
= 25766 1
= 25766 13
= 1 9838
subst 25769 7588 127 2969 9968
refl 127
law 25771
subst 3464 127 7588 25770 25772
+ 1 19225
+ 9838 5
= 1 25775
= 25775 1
+ 10152 5
= 25778 1
+ 5 5927
spec 32 142 11944
+ 17 2309
= 25782 25
spec 6052 1 6053
refl 7570
law 25785
subst 25783 143 5927 25784 25786
+ 17 3443
= 19336 25788
spec 11589 142 11590
spec 25789 1 25790
subst 25779 7570 25780 25787 25791
subst 25779 25780 25774 25781 25792
= 25775 13
spec 6052 5 6053
refl 7589
law 25796
subst 25794 7588 19225 25795 25797
subst 25777 25295 25774 25793 25798
subst 25776 7589 25774 25799 25797
+ 142 13
+ 635 11640
= 25802 1
+ 5 9838
= 25804 8
refl 25669
law 25806
subst 25805 7588 19225 25795 25807
spec 7527 1 7528
spec 12083 5 25809
subst 25803 25669 25774 25808 25810
= 25766 3443
refl 7569
law 25813
subst 25812 8 13 11886 25814
subst 25767 25801 25774 25811 25815
subst 25767 25774 7589 25800 25816
subst 25768 7588 127 25773 25817
subst 25767 128 17 25351 25818
mp 25764 25765 25819
intro 25820
mp 20335 2969 25821
intro 25822
gen 25823
mp 131 2969 25824
intro 25825
dne 25826
mp 3434 2969 25827
intro 25828
gen 25829
mp 131 2969 25830
intro 25831
dne 25832
intro 25833
intro 25834
gen 25835
gen 25836
gen 25837
mp 141 25763 25838
intro 25839
= 14165 1
spec 121 0 2969
= 7292 1
subst 25843 5 1 2969 14169
mp 25841 25842 25844
intro 25845
intro 25846
gen 25847
gen 25848
mp 126 25840 25849
intro 25850
= 14190 208
spec 115 51 2969
= 1 6
subst 25854 208 298 14209 25105
subst 14194 298 208 25855 14192
mp 25852 25853 25856
intro 25857
gen 25858
mp 118 25851 25859
intro 25860
spec 110 1 2969
mp 3 25862 20155
intro 25863
gen 25864
mp 113 25861 25865
intro 25866
= 14195 1
spec 105 0 2969
mp 25868 25869 14199
intro 25870
gen 25871
mp 108 25867 25872
intro 25873
= 22502 0
spec 100 0 2969
mul0 1
law 25877
mp 25875 25876 25878
intro 25879
gen 25880
mp 103 25874 25881
intro 25882
spec 95 1 2969
mp 56 25884 4004
intro 25885
gen 25886
mp 98 25883 25887
intro 25888
spec 90 51 2969
mp 53 25890 11741
intro 25891
gen 25892
mp 93 25889 25893
intro 25894
* 69 208
* 17 236
= 25896 25897
imp 84 25898
all 25899
* 59 0
* 5 22502
= 25901 25902
ind 84
* 69 0
= 25905 1
= 18096 70
= 1 18092
refl 22502
law 25909
subst 25908 22502 0 25878 25910
refl 18092
law 25912
subst 25907 0 22502 25911 25913
= 1 18096
subst 25915 18092 0 18104 25913
subst 3765 18092 25902 25914 25916
mul0 59
law 25918
subst 25906 0 25902 25917 25919
mp 25903 25904 25920
* 833 6
= 25922 1
+ 82 69
* 833 5
+ 25925 833
= 25926 1
+ 83 69
+ 14850 833
= 25929 1
+ 59 5
* 17 25931
+ 69 17
* 127 25933
= 25934 330
= 1 24695
mulS 5 1
law 25937
refl 236
law 25939
subst 25936 236 25931 25938 25940
refl 25932
law 25942
subst 25935 25931 236 25941 25943
= 1 25934
* 127 1456
+ 14850 330
= 25946 25947
spec 12500 59 12501
spec 25948 5 25949
subst 25945 25932 25928 25950 25943
subst 25930 25932 25897 25944 25951
= 25926 13954
refl 25924
law 25954
subst 25953 82 83 2969 25955
subst 25927 25928 25897 25952 25956
mulS 69 1
law 25958
subst 25923 25924 25897 25957 25959
intro 25960
gen 25961
mp 25900 25921 25962
gen 25963
gen 25964
mp 87 25895 25965
intro 25966
* 1729 5
= 25968 1
* 1 18
* 5 1729
= 25971 1
+ 3801 64
+ 4634 3795
= 25974 1
+ 70 64
+ 163 3795
= 25977 19939
spec 66 1 2969
spec 65 5 25979
refl 25976
law 25981
subst 25978 64 59 25980 25982
= 25974 24772
spec 65 17 25979
refl 25973
law 25986
subst 25984 3801 70 25985 25987
subst 25975 25976 77 25983 25988
* 5 128
+ 4634 59
= 25990 25991
spec 73 17 11733
spec 25992 5 25993
subst 25972 25973 77 25989 25994
* 1729 1
* 1 1729
= 25996 25997
spec 66 18 2969
spec 25998 1 25999
subst 25969 25970 77 25995 26000
gen 26001
gen 26002
gen 26003
mp 81 25967 26004
intro 26005
* 17 24897
+ 69 235
= 26007 26008
imp 72 26009
all 26010
* 5 14195
+ 59 18092
= 26012 26013
ind 72
* 17 14165
= 26016 1
+ 59 0
+ 69 0
= 26019 1456
refl 26018
law 26021
subst 26020 0 18092 25916 26022
= 1 26019
add0 59
law 26025
subst 26024 26018 59 26026 26022
subst 3947 26018 26013 26023 26027
= 26016 70
refl 26012
law 26030
subst 26029 14195 1 14199 26031
subst 26017 59 26013 26028 26032
mp 26014 26015 26033
* 127 24912
= 26035 1
* 17 9
* 127 24910
= 26038 1
+ 68 17
* 127 18
+ 26041 127
= 26042 1
+ 71 17
+ 833 163
+ 26045 127
= 26046 1
+ 70 17
+ 69 26048
+ 163 127
+ 833 26050
= 26051 1480
mulS 17 1
law 26053
subst 24616 235 26048 26054 24618
refl 26049
law 26056
subst 26052 26048 235 26055 26057
+ 26045 1
+ 833 19939
= 26059 26060
+ 20199 1
+ 1171 8
= 26062 26063
all 26064
spec 23 69 2969
spec 26065 70 26066
spec 26061 17 26067
subst 26047 26049 26008 26058 26068
= 26042 7535
refl 26040
law 26071
subst 26070 68 71 2969 26072
subst 26043 26044 26008 26069 26073
mulS 17 8
law 26075
subst 26039 26040 26008 26074 26076
= 26035 330
refl 26007
law 26079
subst 26078 24897 9 24915 26080
subst 26036 26037 26008 26077 26081
intro 26082
gen 26083
mp 26011 26034 26084
gen 26085
gen 26086
mp 75 26006 26087
intro 26088
= 236 15699
imp 65 26090
all 26091
= 22502 48
ind 65
= 18092 1
subst 24481 48 0 18709 24483
subst 26095 0 48 26096 25878
mp 26093 26094 26097
= 24695 1
= 25933 1
+ 64 5
* 6 17
= 1 26102
spec 62 1 2969
spec 61 5 26104
refl 15699
law 26106
subst 26103 15699 26101 26105 26107
= 25933 42
refl 25931
law 26110
subst 26109 59 64 2969 26111
subst 26100 26101 15699 26108 26112
subst 26099 25931 15699 26113 25938
intro 26114
gen 26115
mp 26092 26098 26116
gen 26117
mp 67 26089 26118
intro 26119
* 6 208
+ 236 208
= 26121 26122
imp 61 26123
all 26124
+ 22502 0
= 21428 26126
ind 61
= 21432 1
= 1 18093
add0 22502
law 26131
refl 26126
law 26133
subst 26130 26126 22502 26132 26134
subst 3765 22502 26126 26135 25911
subst 26129 0 26126 26136 21436
mp 26127 26128 26137
* 183 6
= 26139 1
+ 14419 183
= 26141 1
+ 60 6
+ 69 5
+ 26144 183
= 26145 1
+ 60 5
s 26147
+ 26144 17
s 26149
= 26150 1
+ 25931 1
s 26152
+ 25933 5
s 26154
= 26155 1
+ 25931 208
+ 25933 6
= 26158 25129
refl 26157
law 26160
subst 26159 25931 236 25941 26161
= 1 26158
addS 25931 1
law 26164
subst 26163 26157 26153 26165 26161
subst 26156 26157 26122 26162 26166
= 26150 208
+ 26144 1
+ 1456 5
= 26169 26170
+ 2292 1
+ 1480 5
= 26172 26173
all 26174
spec 29 59 2969
spec 26175 1 26176
spec 26171 5 26177
refl 26148
law 26179
subst 26168 26147 26152 26178 26180
subst 26151 26153 26122 26167 26181
addS 60 5
law 26183
subst 26146 26148 26122 26182 26184
= 26141 25133
subst 26186 58 60 2969 21558
subst 26142 26143 26122 26185 26187
mulS 6 1
law 26189
subst 26140 21556 26122 26188 26190
intro 26191
gen 26192
mp 26125 26138 26193
gen 26194
mp 63 26120 26195
intro 26196
* 51 208
= 26198 208
imp 56 26199
all 26200
* 51 0
= 26202 0
ind 56
mul0 51
law 26205
mp 26203 26204 26206
* 51 6
= 26208 1
+ 55 51
+ 549 51
= 26211 1
+ 55 0
s 26213
+ 549 0
s 26215
= 26216 1
subst 23613 55 1 2969 23615
= 26216 208
add0 55
law 26220
refl 26214
law 26222
subst 26219 26213 55 26221 26223
subst 26217 23604 208 26218 26224
addS 55 0
law 26226
subst 26212 26214 208 26225 26227
mulS 51 1
law 26229
subst 26209 26210 208 26228 26230
intro 26231
gen 26232
mp 26201 26207 26233
mp 57 26197 26234
intro 26235
= 3948 1
+ 22502 1
+ 18092 5
= 26239 1
= 26239 13
refl 26238
law 26242
subst 26241 22502 0 25878 26243
subst 26240 2 1 20155 26244
mulS 1 0
law 26246
subst 26237 26238 1 26245 26247
gen 26248
mp 54 26236 26249
intro 26250
* 0 208
= 26252 0
imp 49 26253
all 26254
= 344 0
ind 49
mp 26256 26257 24228
* 0 6
= 26259 1
+ 48 0
+ 1808 0
= 26262 1
add0 48
law 26264
subst 26263 48 0 2969 26265
mulS 0 1
law 26267
subst 26260 26261 0 26266 26268
intro 26269
gen 26270
mp 26255 26258 26271
mp 50 26251 26272
intro 26273
= 128 25
imp 26275 8025
= 143 8
imp 26277 18193
all 26278
spec 40 17 2969
spec 26279 5 26280
spec 26276 1 26281
= 1756 1
spec 14 5 14191
subst 26283 13 8 26284 2969
subst 19522 42 8 26285 18896
mp 36 26282 26286
intro 26287
gen 26288
gen 26289
gen 26290
mp 47 26274 26291
intro 26292
+ 17 208
= 26294 24897
imp 26295 37
imp 38 26296
all 26297
= 14165 14195
imp 26299 119
ind 38
subst 25843 14195 1 14199 2969
subst 1659 14165 1 26302 19630
intro 26303
mp 26300 26301 26304
= 25170 9
inj 25 8
law 26307
+ 127 6
= 26309 1
subst 26310 24897 9 24915 2969
= 1 26309
addS 17 1
law 26313
refl 26294
law 26315
subst 26312 26294 25170 26314 26316
subst 25173 26294 9 26311 26317
mp 26306 26308 26318
mp 36 2969 26319
intro 26320
intro 26321
gen 26322
mp 26298 26305 26323
gen 26324
gen 26325
mp 41 26293 26326
intro 26327
+ 127 18
= 26329 1
+ 1729 5
= 26331 1
+ 11640 1
= 1746 12352
spec 11589 17 11590
spec 26334 1 26335
= 26331 13
refl 19
law 26338
subst 26337 18 11640 19301 26339
subst 26332 26333 31 26336 26340
= 1 26331
+ 1729 1
= 26343 12351
spec 7591 5 7592
spec 26344 1 26345
subst 26342 19 20 26346 26339
subst 26330 19 31 26341 26347
gen 26348
gen 26349
gen 26350
mp 35 26328 26351
intro 26352
+ 17 13
+ 150 17
= 1 26355
spec 7591 1 7592
spec 11588 5 26357
refl 26
law 26359
subst 26356 26 26354 26358 26360
= 26329 128
refl 20
law 26363
subst 26362 8 13 11886 26364
subst 26330 26354 26 26361 26365
subst 26332 20 26 26366 26346
gen 26367
gen 26368
gen 26369
mp 30 26353 26370
intro 26371
+ 18 208
+ 17 24897
= 26373 26374
imp 21 26375
all 26376
+ 8 0
+ 5 14195
= 26378 26379
ind 21
+ 18 0
= 26382 1
= 18 25
= 1 14165
refl 14195
law 26386
subst 26385 14195 1 14199 26387
subst 26384 1 14195 26388 19632
add0 8
law 26390
subst 26383 8 26379 26389 26391
mp 26380 26381 26392
+ 1729 6
= 26394 1
s 19
s 26331
= 26397 1
s 20
s 26329
= 26400 1
+ 17 9
+ 127 24910
= 26403 128
refl 26402
law 26405
subst 26404 9 24897 24918 26406
= 1 26403
addS 17 8
law 26409
subst 26408 26402 26399 26410 26406
subst 26401 26402 26374 26407 26411
= 26397 208
refl 26396
law 26414
subst 26413 19 20 2969 26415
subst 26398 26399 26374 26412 26416
addS 18 1
law 26418
subst 26395 26396 26374 26417 26419
intro 26420
gen 26421
mp 26377 26393 26422
gen 26423
gen 26424
mp 24 26372 26425
intro 26426
= 24897 14137
imp 14 26428
all 26429
= 14195 2
ind 14
= 1 20704
refl 2
law 26434
subst 26433 2 1 20155 26435
subst 25841 1 2 26436 14199
mp 26431 26432 26437
s 13
= 1 14140
spec 11 1 2969
spec 10 5 26441
subst 26440 14137 26439 26442 14211
= 24910 208
refl 9
law 26445
subst 26444 8 13 2969 26446
subst 24911 26439 14137 26443 26447
subst 25141 9 14137 26448 24915
intro 26449
gen 26450
mp 26430 26438 26451
gen 26452
mp 16 26427 26453
intro 26454
+ 6 208
s 24897
= 26456 26457
imp 10 26458
all 26459
+ 208 0
= 26461 14196
ind 10
+ 6 0
= 26464 1
subst 25083 1 14195 26388 25105
add0 208
law 26467
subst 26465 208 14196 26466 26468
mp 26462 26463 26469
+ 183 6
= 26471 1
s 7
s 14143
= 26474 1
s 9
s 24910
= 26477 208
refl 26476
law 26479
subst 26478 9 24897 24918 26480
= 26474 208
refl 26473
law 26483
subst 26482 7 9 2969 26484
subst 26475 26476 26457 26481 26485
addS 6 1
law 26487
subst 26472 26473 26457 26486 26488
intro 26489
gen 26490
mp 26460 26470 26491
gen 26492
mp 12 26455 26493
intro 26494
+ 0 208
= 26496 208
imp 3 26497
all 26498
= 18099 0
ind 3
mp 26500 26501 18101
+ 0 6
= 26503 1
s 2
s 20704
= 26506 208
refl 26505
law 26508
subst 26507 2 1 2969 26509
addS 0 1
law 26511
subst 26504 26505 208 26510 26512
intro 26513
gen 26514
mp 26499 26502 26515
mp 4 26495 26516"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n3 * n4)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = n2) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False))))))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n1 = (n3 * n4)) → ((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) → (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n4 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n4 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n3 * n4))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, (((n3 * n4) * n6) = n5))) ∧ ((∃ n6 : Nat, (((n3 * n4) * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n2 * n4) = n3)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (n2 = n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = n2) → False) → (∃ n5 : Nat, ((n4 * n5) = n3)))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) ∧ ((n1 = (n3 * n4)) ∧ ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 * n1))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))))))) → (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))) → False)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))))) → False))))))))))))) → ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) → (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))))))) :=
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
