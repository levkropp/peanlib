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
  peanis_table% "v n2
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 3
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 0 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
s 0
+ 27 1
v n6
= 28 29
imp 30 5
all 31
imp 32 5
s 3
+ 34 1
v n3
* 27 36
s 37
= 35 38
imp 39 5
all 40
imp 41 5
v n4
* 1 38
+ 44 3
= 43 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
* 3 1
v n8
= 53 54
imp 55 5
all 56
imp 57 5
= 53 36
imp 59 5
all 60
imp 61 5
= 1 10
imp 62 63
imp 58 64
all 65
s 34
+ 67 1
s 27
* 69 36
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 34
= 43 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 66 84
imp 66 5
= 35 71
imp 87 5
all 88
imp 89 5
+ 76 3
= 43 91
imp 92 5
all 93
imp 94 5
imp 95 5
imp 90 96
imp 97 5
imp 86 98
imp 99 5
imp 85 100
imp 101 5
imp 52 102
imp 33 103
all 104
all 105
s 36
+ 107 1
s 43
* 109 3
s 110
= 108 111
imp 112 5
all 113
imp 114 5
* 1 111
+ 116 36
= 0 117
imp 118 5
all 119
imp 120 5
imp 121 5
imp 115 122
imp 123 5
imp 124 5
imp 106 125
imp 126 5
imp 127 5
imp 26 128
imp 129 5
imp 130 5
all 131
imp 132 5
imp 133 5
all 134
imp 135 5
v n9
* 137 54
= 53 138
imp 139 5
all 140
imp 141 5
imp 142 64
all 143
imp 144 84
imp 144 5
imp 146 98
imp 147 5
imp 145 148
imp 149 5
imp 52 150
imp 33 151
all 152
all 153
imp 154 125
imp 155 5
imp 156 5
imp 26 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 5
all 163
imp 164 5
imp 136 165
all 166
all 167
imp 8 168
all 169
all 170"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
+ 51 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 0
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 184 0
imp 387 89
all 388
imp 389 89
v n7
= 59 391
imp 392 89
all 393
imp 394 89
= 59 127
imp 396 89
all 397
imp 398 89
= 1 51
imp 399 400
imp 395 401
all 402
s 6
+ 404 1
s 183
* 406 127
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 6
= 142 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 403 421
imp 403 89
= 7 408
imp 424 89
all 425
imp 426 89
+ 413 5
= 142 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 423 435
imp 436 89
imp 422 437
imp 438 89
imp 322 439
imp 390 440
all 441
all 442
+ 276 1
= 444 373
imp 445 89
all 446
imp 447 89
+ 378 127
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 448 454
imp 455 89
imp 456 89
imp 443 457
imp 458 89
imp 459 89
imp 386 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 206
all 469
all 470
= 371 6
imp 472 89
all 473
imp 474 89
all 475
= 294 17
imp 477 89
all 478
imp 479 89
imp 480 89
imp 293 481
imp 482 89
imp 483 89
all 484
imp 485 89
all 486
all 487
imp 331 322
all 489
all 490
all 491
all 492
imp 322 89
all 494
imp 495 89
all 496
all 497
all 498
v n6
s 500
= 184 501
imp 502 89
all 503
imp 504 89
v n8
= 59 506
imp 507 89
all 508
imp 509 89
imp 510 401
all 511
imp 512 421
imp 512 89
imp 514 435
imp 515 89
imp 513 516
imp 517 89
imp 322 518
imp 505 519
all 520
all 521
s 253
* 523 5
s 524
= 444 525
imp 526 89
all 527
imp 528 89
* 1 525
+ 530 127
= 17 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 529 536
imp 537 89
imp 538 89
imp 522 539
imp 540 89
imp 541 89
imp 386 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
= 184 391
imp 551 89
all 552
imp 553 89
v n9
= 59 555
imp 556 89
all 557
imp 558 89
imp 559 401
all 560
imp 561 421
imp 561 89
imp 563 435
imp 564 89
imp 562 565
imp 566 89
imp 322 567
imp 554 568
all 569
all 570
* 256 5
s 572
= 444 573
imp 574 89
all 575
imp 576 89
* 1 573
+ 578 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 577 584
imp 585 89
imp 586 89
imp 571 587
imp 588 89
imp 589 89
imp 386 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
= 59 255
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 606 400
imp 602 607
all 608
imp 609 209
imp 609 89
imp 611 119
imp 612 89
imp 610 613
imp 614 89
imp 615 89
imp 598 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 550 621
all 622
all 623
all 624
= 254 573
imp 626 89
all 627
imp 628 89
+ 578 142
= 17 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
imp 637 89
imp 571 638
imp 639 89
imp 640 89
imp 386 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 598 119
imp 649 650
all 651
all 652
all 653
all 654
= 59 500
imp 656 89
all 657
imp 658 89
imp 659 401
all 660
imp 661 421
imp 661 89
imp 663 435
imp 664 89
imp 662 665
imp 666 89
imp 322 667
imp 390 668
all 669
all 670
imp 386 89
imp 671 672
imp 673 89
imp 674 89
imp 386 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
= 371 17
imp 685 89
all 686
imp 687 89
= 371 5
imp 689 89
all 690
imp 691 89
= 371 69
imp 693 89
all 694
imp 695 89
imp 692 696
imp 688 697
all 698
all 699
* 127 1
= 701 17
imp 702 89
all 703
imp 704 89
= 701 69
imp 706 89
all 707
imp 708 89
imp 705 709
all 710
all 711
all 712
imp 188 123
all 714
all 715
= 25 69
imp 717 89
all 718
imp 719 89
imp 692 720
all 721
all 722
= 8 127
imp 724 89
all 725
imp 726 89
= 59 17
imp 728 89
all 729
imp 730 89
imp 727 731
imp 692 732
all 733
imp 136 89
imp 734 735
imp 736 89
imp 737 89
imp 692 738
imp 739 89
imp 740 89
all 741
imp 742 89
all 743
all 744
imp 692 212
all 746
* 5 5
* 5 748
s 749
= 58 750
imp 751 89
all 752
imp 753 89
imp 692 754
all 755
* 127 17
* 757 59
* 163 70
= 758 759
all 760
all 761
all 762
all 763
= 371 142
imp 765 89
all 766
imp 767 89
= 8 142
imp 769 89
all 770
imp 771 89
imp 772 602
imp 692 773
all 774
= 25 127
imp 776 89
all 777
imp 778 89
* 183 255
s 780
* 781 5
* 276 255
s 783
* 784 1
s 785
= 782 786
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 249 793
imp 779 794
imp 775 795
imp 768 796
all 797
all 798
all 799
all 800
s 70
* 5 802
+ 803 1
* 17 804
s 805
s 69
* 807 802
= 806 808
all 809
all 810
all 811
imp 219 399
imp 692 813
all 814
= 7 127
imp 816 89
all 817
imp 818 89
* 6 142
s 820
* 821 1
* 338 17
s 823
= 822 824
imp 825 89
all 826
imp 827 89
imp 819 828
all 829
imp 830 89
all 831
imp 832 89
imp 815 833
imp 688 834
all 835
all 836
s 281
+ 757 5
* 838 839
+ 17 840
* 1 839
+ 842 17
* 843 276
+ 844 5
= 841 845
all 846
all 847
all 848
all 849
* 338 1
= 851 5
imp 852 89
all 853
imp 854 89
+ 255 5
= 856 344
imp 857 89
all 858
imp 859 89
imp 860 89
imp 342 861
imp 862 89
imp 855 863
imp 351 864
all 865
all 866
all 867
all 868
all 869
= 371 127
imp 871 89
all 872
imp 873 89
imp 727 606
imp 692 875
all 876
= 5 344
imp 878 89
all 879
imp 880 89
imp 881 89
imp 342 882
imp 883 89
= 184 255
imp 885 89
all 886
imp 887 89
* 183 500
s 889
= 7 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 5
= 391 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
= 127 896
imp 904 89
all 905
imp 906 89
imp 907 89
imp 894 908
imp 909 89
imp 903 910
imp 888 911
all 912
all 913
imp 914 89
imp 884 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 727 920
imp 877 921
imp 874 922
all 923
all 924
all 925
all 926
imp 322 772
all 928
all 929
all 930
all 931
= 143 5
imp 933 89
all 934
imp 935 89
* 183 142
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 127 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 903 951
imp 888 952
all 953
all 954
imp 955 89
all 956
imp 957 89
imp 936 958
imp 734 959
imp 692 960
all 961
all 962
all 963
all 964
s 261
= 444 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 184 500
imp 980 89
all 981
imp 982 89
* 183 391
s 984
= 7 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 5
= 506 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
imp 998 322
imp 983 999
all 1000
all 1001
imp 1002 89
imp 979 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
all 1011
all 1012
all 1013
all 1014
* 183 506
s 1016
= 7 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 5
= 555 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 903
imp 888 1031
all 1032
all 1033
= 184 127
imp 1035 89
all 1036
imp 1037 89
= 255 944
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 942 1043
imp 1044 89
imp 1045 903
imp 1038 1046
imp 1034 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
imp 983 519
all 1056
all 1057
imp 979 89
imp 1058 1059
imp 1060 89
imp 1061 89
imp 386 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 606 401
all 1071
imp 1072 89
imp 1073 550
imp 1070 1074
all 1075
all 1076
all 1077
s 276
+ 1079 1
= 1080 525
imp 1081 89
all 1082
imp 1083 89
+ 530 276
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 522 1093
imp 1094 89
imp 1095 89
imp 386 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1072 1104
imp 1070 1105
all 1106
all 1107
all 1108
imp 1070 89
all 1110
imp 1111 89
all 1112
all 1113
s 391
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 568
all 1120
all 1121
s 256
* 1123 5
s 1124
= 444 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 386 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 609 1151
= 1 5
imp 611 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 649 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 701 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 705 1172
all 1173
all 1174
all 1175
imp 731 400
imp 399 1177
all 1178
imp 606 1177
all 1180
imp 1179 1181
imp 705 1182
all 1183
all 1184
all 1185
imp 231 89
all 1187
imp 1188 89
imp 1189 206
all 1190
imp 731 731
imp 102 1192
all 1193
imp 1194 89
imp 92 1195
imp 1196 89
imp 1197 89
imp 102 1198
imp 1199 89
all 1200
+ 69 1
= 1202 127
imp 1203 89
imp 819 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 692 1212
all 1213
all 1214
= 17 0
= 1 127
imp 1216 1217
+ 701 5
= 1219 142
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 819 1224
imp 1225 89
imp 874 1226
imp 1227 89
imp 1218 1228
imp 1229 89
imp 1206 1230
all 1231
all 1232
all 1233
all 1234
= 5 0
= 1 17
imp 1236 1237
+ 70 5
= 1239 127
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 249 1244
imp 1245 89
imp 688 1246
imp 1247 89
imp 1238 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
all 1253
all 1254
imp 399 731
imp 606 1256
all 1257
imp 1258 89
imp 731 1259
imp 1260 89
imp 1261 89
imp 399 1262
imp 1263 89
imp 606 731
imp 399 1265
all 1266
imp 1267 89
imp 399 1268
imp 1269 89
imp 1270 89
imp 731 1271
imp 1272 89
imp 1264 1273
all 1274
all 1275
all 1276
= 701 18
imp 1278 89
all 1279
imp 1280 89
imp 1281 1171
imp 705 1282
all 1283
all 1284
all 1285
imp 1281 705
imp 1171 1287
all 1288
all 1289
all 1290
+ 17 163
+ 0 701
= 1292 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 1167
all 1301
all 1302
* 255 5
+ 142 1304
* 255 1
+ 127 1306
= 1305 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
+ 127 1304
+ 17 1306
= 1315 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 1305 1316
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1323 1330
imp 1314 1331
all 1332
all 1333
all 1334
all 1335
* 142 5
+ 127 1337
* 142 1
+ 17 1339
= 1338 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
+ 17 1337
+ 127 1339
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1347 1356
all 1357
all 1358
all 1359
= 1339 127
imp 1361 89
all 1362
imp 1363 89
imp 1347 1323
imp 1364 1365
all 1366
all 1367
all 1368
all 1369
imp 1167 1300
all 1371
all 1372
imp 602 731
imp 606 1374
all 1375
imp 1376 89
imp 606 1377
imp 1378 89
imp 1379 89
imp 399 1380
imp 1381 89
imp 399 1374
all 1383
imp 1384 89
imp 606 1385
imp 1386 89
imp 1387 89
imp 731 1388
imp 1389 89
imp 1382 1390
imp 1314 1391
all 1392
all 1393
all 1394
all 1395
imp 1216 1236
= 7 142
imp 1398 89
all 1399
imp 1400 89
+ 757 1
= 1402 142
imp 1403 89
imp 1401 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 874 1409
imp 1410 89
imp 1397 1411
imp 1412 89
imp 1206 1413
all 1414
all 1415
all 1416
all 1417
imp 1236 206
imp 688 1209
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
all 1426
all 1427
= 444 255
imp 1429 89
all 1430
imp 1431 89
* 142 127
+ 1433 17
= 1434 255
imp 1435 89
imp 1432 1436
imp 1437 89
= 7 255
imp 1439 89
all 1440
imp 1441 89
+ 1337 1
= 1443 255
imp 1444 89
imp 1442 1445
imp 1446 89
= 127 5
= 17 1
imp 1449 89
imp 1448 1450
imp 1451 89
imp 1447 1452
imp 1438 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1459
imp 1230 1206
imp 1413 1461
imp 874 1462
all 1463
all 1464
all 1465
all 1466
imp 1230 1203
imp 1413 1468
all 1469
all 1470
all 1471
all 1472
+ 142 701
= 1292 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1250 1481
all 1482
all 1483
all 1484
= 127 0
= 5 17
imp 1486 1487
= 184 142
imp 1489 89
all 1490
imp 1491 89
+ 1339 17
= 1493 127
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
imp 768 1500
imp 1501 89
imp 1488 1502
imp 1503 89
imp 602 1265
all 1505
imp 1506 89
imp 399 1507
imp 1508 89
imp 1509 89
imp 606 1510
imp 1511 89
imp 1390 1512
imp 1504 1513
all 1514
all 1515
all 1516
all 1517
imp 1264 89
all 1519
imp 1520 89
imp 779 1521
all 1522
all 1523
all 1524
all 1521
all 1526
* 757 1
= 1528 163
imp 1529 89
all 1530
imp 1531 89
imp 1167 1532
all 1533
all 1534
all 1535
imp 1216 89
imp 1532 1167
imp 1537 1538
all 1539
all 1540
all 1541
= 701 255
imp 1543 89
all 1544
imp 1545 89
= 701 142
imp 1547 89
all 1548
imp 1549 89
imp 602 606
imp 659 1551
all 1552
imp 1553 89
imp 1550 1554
imp 1555 89
imp 1556 89
imp 1546 1557
imp 1558 89
* 17 255
= 59 1560
imp 1561 89
all 1562
imp 1563 89
* 17 142
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 127
= 59 1570
imp 1571 89
all 1572
imp 1573 89
imp 1569 1574
imp 1564 1575
imp 1559 1576
all 1577
all 1578
all 1579
all 1580
all 1581
imp 119 1167
all 1583
all 1584
= 55 17
imp 1586 89
all 1587
imp 1588 89
= 59 51
imp 1590 89
all 1591
imp 1592 89
imp 731 1593
imp 399 1594
all 1595
imp 1596 89
imp 97 1597
imp 1598 89
imp 1599 89
imp 1589 1600
imp 1601 89
imp 1179 1602
all 1603
all 1604
imp 731 401
all 1606
= 59 757
imp 1608 89
all 1609
imp 1610 89
imp 1611 399
imp 399 1611
imp 1613 89
imp 1612 1614
imp 1615 89
imp 1607 1616
all 1617
all 1618
all 1619
imp 731 607
all 1621
imp 1611 731
imp 731 1611
imp 1624 89
imp 1623 1625
imp 1626 89
imp 1622 1627
all 1628
all 1629
all 1630
imp 1179 1607
all 1632
all 1633
= 59 1433
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
imp 1179 89
imp 1181 1641
imp 1642 89
imp 1640 1643
imp 1643 1640
imp 1645 89
imp 1644 1646
imp 1647 89
all 1648
all 1649
all 1650
* 555 506
= 59 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 401
all 1657
imp 1658 421
imp 1658 89
imp 1660 435
imp 1661 89
imp 1659 1662
imp 1663 89
imp 322 1664
imp 983 1665
all 1666
all 1667
imp 1668 1059
imp 1669 89
imp 1670 89
imp 386 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1070 1679
all 1680
all 1681
imp 1167 1682
all 1683
all 1684
hyp
intro 1686
imp 505 1665
all 1688
all 1689
imp 1690 539
imp 1691 89
imp 1692 89
imp 386 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 550 1701
all 1702
imp 1681 1703
all 1704
* 506 391
= 59 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 401
all 1711
imp 1712 421
imp 1712 89
imp 1714 435
imp 1715 89
imp 1713 1716
imp 1717 89
imp 322 1718
imp 390 1719
all 1720
all 1721
imp 1722 457
imp 1723 89
imp 1724 89
imp 386 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 468 1733
all 1734
ind 1681
imp 390 1665
all 1737
all 1738
imp 1739 457
imp 1740 89
imp 1741 89
imp 386 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 443 672
imp 1751 89
imp 1752 89
imp 386 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 390 519
all 1762
all 1763
imp 1764 672
imp 1765 89
imp 1766 89
imp 386 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1764 457
imp 1776 89
imp 1777 89
imp 386 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
= 0 1
imp 1786 1787
imp 1775 1788
imp 390 568
all 1790
all 1791
= 254 373
imp 1793 89
all 1794
imp 1795 89
+ 378 142
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
imp 1804 89
imp 1792 1805
imp 1806 89
imp 1807 89
imp 386 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1792 457
imp 1817 89
imp 1818 89
imp 386 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 119
imp 1816 1828
all 1829
v n10
= 59 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 401
all 1836
imp 1837 421
imp 1837 89
imp 1839 435
imp 1840 89
imp 1838 1841
imp 1842 89
imp 322 1843
imp 554 1844
all 1845
all 1846
imp 1847 638
imp 1848 89
imp 1849 89
imp 386 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1847 587
imp 1859 89
imp 1860 89
imp 386 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 119
imp 1858 1870
all 1871
all 1872
spec 654 5 1686
spec 1873 0 1874
spec 1830 0 1875
spec 1789 1 1876
spec 683 5 1686
mp 1761 1877 1878
mp 468 1879 1686
spec 683 69 1686
subst 1750 0 1 1880 1881
intro 1882
gen 1883
mp 1735 1736 1884
imp 598 89
all 1886
imp 983 1844
all 1888
all 1889
imp 1890 1059
imp 1891 89
imp 1892 89
imp 386 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
spec 1113 17 1686
spec 1904 5 1905
* 1831 555
= 59 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 401
all 1912
imp 1913 421
imp 1913 89
imp 1915 435
imp 1916 89
imp 1914 1917
imp 1918 89
imp 322 1919
imp 1119 1920
all 1921
all 1922
= 254 1125
imp 1924 89
all 1925
imp 1926 89
+ 1130 142
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 1935 89
imp 1923 1936
imp 1937 89
imp 1938 89
imp 386 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 554 1920
all 1948
all 1949
imp 1950 587
imp 1951 89
imp 1952 89
imp 386 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
s 506
= 184 1962
imp 1963 89
all 1964
imp 1965 89
v n11
* 1967 1831
= 59 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 401
all 1973
imp 1974 421
imp 1974 89
imp 1976 435
imp 1977 89
imp 1975 1978
imp 1979 89
imp 322 1980
imp 1966 1981
all 1982
all 1983
s 501
* 1985 5
s 1986
= 444 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 127
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
imp 2000 89
imp 1984 2001
imp 2002 89
imp 2003 89
imp 386 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1122 1936
imp 2013 89
imp 2014 89
imp 386 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 184 506
imp 2024 89
all 2025
imp 2026 89
imp 2027 1844
all 2028
all 2029
* 501 5
s 2031
= 254 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 142
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
imp 2045 89
imp 2030 2046
imp 2047 89
imp 2048 89
imp 386 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1966 1844
all 2058
all 2059
imp 2060 2001
imp 2061 89
imp 2062 89
imp 386 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 602 400
imp 659 2072
all 2073
imp 2074 1151
imp 2074 89
imp 2076 1153
imp 2077 89
imp 2075 2078
imp 2079 89
imp 2071 2080
imp 2057 2081
= 184 555
imp 2083 89
all 2084
imp 2085 89
= 59 1967
imp 2087 89
all 2088
imp 2089 89
imp 2090 401
all 2091
imp 2092 421
imp 2092 89
imp 2094 435
imp 2095 89
imp 2093 2096
imp 2097 89
imp 322 2098
imp 2086 2099
all 2100
all 2101
* 1115 5
s 2103
= 254 2104
imp 2105 89
all 2106
imp 2107 89
* 1 2104
+ 2109 142
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
imp 2117 89
imp 2102 2118
imp 2119 89
imp 2120 89
imp 386 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
s 555
= 184 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 2099
all 2135
all 2136
s 1115
* 2138 5
s 2139
= 444 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 127
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
imp 2153 89
imp 2137 2154
imp 2155 89
imp 2156 89
imp 386 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 659 400
imp 395 2166
all 2167
imp 2168 1151
imp 2168 89
imp 2170 1153
imp 2171 89
imp 2169 2172
imp 2173 89
imp 2165 2174
imp 2129 2175
all 2176
v n12
= 59 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 401
all 2183
imp 2184 421
imp 2184 89
imp 2186 435
imp 2187 89
imp 2185 2188
imp 2189 89
imp 322 2190
imp 554 2191
all 2192
all 2193
imp 2194 638
imp 2195 89
imp 2196 89
imp 386 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 1119 2191
all 2206
all 2207
imp 2208 1139
imp 2209 89
imp 2210 89
imp 386 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 510 607
all 2220
imp 2221 1151
imp 2221 89
imp 2223 1153
imp 2224 89
imp 2222 2225
imp 2226 89
imp 2219 2227
imp 2205 2228
all 2229
all 2230
spec 1162 127 1686
spec 2231 17 2232
spec 2177 1 2233
spec 2082 5 2234
mp 598 2235 1686
mp 2023 2236 1686
mp 612 1686 1686
intro 2238
intro 2239
mp 614 2237 2240
intro 2241
dne 2242
mp 611 2243 1686
refl 5
law 2245
subst 1237 5 1 2244 2246
* 500 255
= 59 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 607
all 2253
imp 2254 89
imp 2027 1981
all 2256
all 2257
= 444 2032
imp 2259 89
all 2260
imp 2261 89
+ 2037 127
= 17 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 2270 89
imp 2258 2271
imp 2272 89
imp 2273 89
imp 386 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
* 391 500
= 59 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 2072
all 2288
imp 2289 89
imp 2290 2012
imp 2282 2291
* 2178 1967
= 59 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 401
all 2298
imp 2299 421
imp 2299 89
imp 2301 435
imp 2302 89
imp 2300 2303
imp 2304 89
imp 322 2305
imp 983 2306
all 2307
all 2308
imp 2309 1059
imp 2310 89
imp 2311 89
imp 386 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 505 2306
all 2321
all 2322
imp 2323 539
imp 2324 89
imp 2325 89
imp 386 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 1714 2334
imp 2320 2335
all 2336
spec 1077 1433 1686
spec 2337 17 2338
spec 2292 1 2339
mp 1961 2340 1686
* 255 142
= 1339 2342
imp 2343 89
all 2344
imp 2345 89
= 1306 2248
imp 2347 89
all 2348
imp 2349 89
imp 2287 1177
all 2351
imp 659 1177
all 2353
imp 2352 2354
imp 2350 2355
* 500 1
= 2357 17
imp 2358 89
all 2359
imp 2360 89
imp 395 1177
all 2362
imp 1179 2363
imp 2361 2364
all 2365
spec 1185 127 1686
spec 2366 1433 2367
spec 2356 17 2368
* 127 142
= 2370 1433
spec 2344 142 1686
= 1 2342
* 1 255
= 1306 2374
spec 66 142 1686
spec 2375 127 2376
refl 1433
law 2378
subst 2373 1433 2370 2377 2379
mp 2371 2372 2380
intro 2381
mp 2346 2369 2382
mp 2254 2383 1686
mp 609 1686 2384
intro 2385
mp 2255 2341 2386
subst 2012 1 5 2247 2387
mp 1947 1686 2388
intro 2389
mp 610 1686 1686
intro 2391
intro 2392
mp 614 2237 2393
intro 2394
dne 2395
mp 609 2396 1686
subst 1237 5 208 2397 2246
= 1080 1987
imp 2399 89
all 2400
imp 2401 89
+ 1992 276
= 17 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2402 2408
imp 2409 89
imp 2410 89
imp 1984 2411
imp 2412 89
imp 2413 89
imp 386 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2289 2422
imp 2282 2423
imp 2323 1093
imp 2425 89
imp 2426 89
imp 386 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 1712 2435
imp 2320 2436
all 2437
spec 1108 1433 1686
spec 2438 17 2439
spec 2424 1 2440
mp 1961 2441 1686
imp 659 607
all 2443
imp 2444 611
imp 2445 89
imp 2254 2446
imp 2446 2254
imp 2448 89
imp 2447 2449
imp 2354 89
imp 2363 2451
imp 2452 89
imp 2352 2453
imp 2453 2352
imp 2455 89
imp 2454 2456
imp 2457 89
* 506 127
= 59 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 1177
all 2464
imp 510 1177
all 2466
imp 2467 1641
imp 2468 89
imp 2465 2469
imp 2469 2465
imp 2471 89
imp 2470 2472
imp 2473 89
all 2474
spec 1650 142 1686
spec 2475 127 2476
spec 2458 17 2477
mp 2448 1686 1686
intro 2479
intro 2480
mp 2450 2478 2481
intro 2482
dne 2483
= 1306 142
imp 2485 89
all 2486
imp 2487 89
= 2357 255
imp 2489 89
all 2490
imp 2491 89
imp 2354 2363
imp 2492 2493
* 391 1
= 2495 17
imp 2496 89
all 2497
imp 2498 89
imp 1179 2467
imp 2499 2500
all 2501
spec 1185 142 1686
spec 2502 127 2503
spec 2494 17 2504
mp 2488 2505 1686
mp 609 2506 1686
mp 2444 1686 2507
mp 609 2508 1686
intro 2509
mp 2446 2484 2510
mp 2254 2442 2511
subst 2012 208 5 2398 2512
mp 1947 1686 2513
intro 2514
mp 611 2390 2515
intro 2516
dne 2517
intro 2518
imp 2030 2271
imp 2520 89
imp 2521 89
imp 386 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 2282
spec 2531 1 1686
mp 598 2532 1686
mp 1961 2519 2533
mp 1947 1686 2534
intro 2535
gen 2536
mp 1887 1906 2537
intro 2538
dne 2539
intro 2540
gen 2541
intro 2542
gen 2543
mp 1705 1885 2544
intro 2545
gen 2546
gen 2547
mp 1685 1687 2548
intro 2549
= 701 757
imp 2551 89
all 2552
imp 2553 89
= 1339 1433
imp 2555 89
all 2556
imp 2557 89
= 59 2342
imp 2559 89
all 2560
imp 2561 89
imp 2562 1177
all 2563
imp 602 1177
all 2565
imp 2564 2566
imp 2558 2567
= 1306 17
imp 2569 89
all 2570
imp 2571 89
imp 1179 2354
imp 2572 2573
all 2574
spec 1185 17 1686
spec 2575 69 2576
spec 2568 1 2577
= 69 69
spec 2552 5 1686
refl 69
law 2581
mp 2579 2580 2582
intro 2583
mp 2554 2578 2584
mp 1640 2585 1686
mp 1181 1686 2586
= 70 757
imp 2588 89
all 2589
imp 2590 89
= 701 1433
imp 2592 89
all 2593
imp 2594 89
imp 2564 1181
imp 2595 2596
= 1339 17
imp 2598 89
all 2599
imp 2600 89
imp 1179 2566
imp 2601 2602
all 2603
spec 1185 5 1686
spec 2604 69 2605
spec 2597 1 2606
* 5 17
= 2608 69
spec 2589 17 1686
= 1 757
* 1 127
= 701 2612
spec 66 17 1686
spec 2613 5 2614
subst 2611 69 2608 2615 2582
mp 2609 2610 2616
intro 2617
mp 2591 2607 2618
mp 1640 2619 1686
mp 1179 2587 2620
intro 2621
intro 2622
mp 1644 1686 2623
spec 1071 1 1686
imp 1638 399
imp 399 1638
imp 2627 89
imp 2626 2628
imp 731 2072
all 2630
imp 731 2166
all 2632
imp 2562 606
imp 606 2562
imp 2635 89
imp 2634 2636
imp 2637 89
imp 2633 2638
imp 395 400
imp 731 2640
all 2641
* 500 17
= 59 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 731
imp 731 2647
imp 2649 89
imp 2648 2650
imp 2651 89
imp 2642 2652
all 2653
spec 1630 127 1686
spec 2654 17 2655
spec 2639 1 2656
imp 399 2072
all 2658
= 70 127
imp 2660 89
all 2661
imp 2662 89
imp 1181 1179
imp 2663 2664
spec 1185 1 1686
spec 1184 5 2666
spec 2665 127 2667
mp 731 2668 1686
imp 602 401
all 2670
imp 2354 2633
spec 1633 127 1686
spec 2672 5 2673
mp 2671 2674 1686
mp 2659 2669 2675
mp 2631 2657 2676
mp 2626 1686 1686
intro 2678
intro 2679
mp 2629 2677 2680
intro 2681
dne 2682
mp 1638 2683 1686
mp 399 2625 2684
mp 731 2685 1686
intro 2686
intro 2687
gen 2688
intro 2689
mp 1179 1686 1686
intro 2691
intro 2692
mp 1642 1686 2693
intro 2694
dne 2695
mp 1179 2690 2696
intro 2697
mp 1181 1686 1686
intro 2699
intro 2700
mp 1642 1686 2701
intro 2702
dne 2703
mp 1181 2698 2704
intro 2705
mp 1643 2706 1686
intro 2707
mp 1645 2624 2708
intro 2709
gen 2710
gen 2711
gen 2712
mp 1651 2550 2713
intro 2714
mp 399 2625 1686
mp 731 2716 1686
intro 2717
intro 2718
gen 2719
intro 2720
gen 2721
gen 2722
mp 1634 2715 2723
intro 2724
imp 1574 731
imp 731 1574
imp 2727 89
imp 2726 2728
= 59 2370
imp 2730 89
all 2731
imp 2732 89
imp 2733 399
imp 399 2733
imp 2735 89
imp 2734 2736
imp 2737 89
imp 2631 2738
= 59 161
imp 2740 89
all 2741
imp 2742 89
imp 2743 606
imp 606 2743
imp 2745 89
imp 2744 2746
imp 2747 89
imp 1607 2748
all 2749
spec 1619 5 1686
spec 2750 17 2751
spec 2739 1 2752
mp 1622 2753 1686
mp 2726 1686 1686
intro 2755
intro 2756
mp 2729 2754 2757
intro 2758
dne 2759
subst 1167 69 2608 2615 1686
mp 1574 2760 2761
intro 2762
mp 1623 1686 2763
= 70 163
imp 2765 89
all 2766
imp 2767 89
imp 2663 2768
spec 712 1 1686
spec 711 5 2770
spec 2769 17 2771
mp 731 2772 1686
subst 1167 2608 69 2616 2773
intro 2774
mp 1624 2764 2775
intro 2776
intro 2777
gen 2778
gen 2779
gen 2780
mp 1631 2725 2781
intro 2782
* 17 51
spec 53 17 1686
= 59 163
imp 2786 89
all 2787
imp 2788 89
imp 399 1593
imp 731 2790
all 2791
imp 2792 89
imp 1589 2793
imp 2794 89
imp 2795 89
imp 97 2796
imp 2797 89
= 55 127
imp 2799 89
all 2800
imp 2801 89
imp 606 1593
imp 399 2803
all 2804
imp 2805 89
imp 2802 2806
imp 2807 89
imp 2808 89
imp 1589 2809
imp 2810 89
* 142 51
= 59 2812
imp 2813 89
all 2814
imp 2815 89
imp 1638 2816
imp 2743 2817
imp 2811 2818
= 55 142
imp 2820 89
all 2821
imp 2822 89
imp 602 1593
imp 606 2824
all 2825
imp 2826 89
imp 2823 2827
imp 2828 89
imp 2829 89
imp 2802 2830
imp 2831 89
= 59 2784
imp 2833 89
all 2834
imp 2835 89
imp 1569 2836
imp 1574 2837
imp 2832 2838
all 2839
imp 659 606
imp 602 2841
all 2842
imp 2843 89
imp 1546 2844
imp 2845 89
imp 2846 89
imp 1550 2847
imp 2848 89
imp 1564 1574
imp 1569 2850
imp 2849 2851
all 2852
all 2853
spec 1581 1 1686
spec 1580 5 2855
spec 2854 51 2856
spec 2840 17 2857
spec 2819 1 2858
spec 1604 1 1686
spec 1603 5 2860
mp 1607 2861 1686
mp 2798 2859 2862
* 1 17
= 2864 70
spec 2787 17 1686
= 1 163
spec 2613 1 2614
refl 70
law 2869
subst 2867 70 2864 2868 2870
mp 2865 2866 2871
intro 2872
mp 2789 2863 2873
mp 1611 2874 1686
subst 1167 2784 17 2785 2875
intro 2876
mp 1612 1686 2877
= 70 142
imp 2879 89
all 2880
imp 2881 89
= 70 1337
imp 2883 89
all 2884
imp 2885 89
imp 2882 2886
spec 711 17 2770
spec 2887 5 2888
mp 399 2889 1686
intro 2890
mp 1613 2878 2891
intro 2892
intro 2893
gen 2894
gen 2895
gen 2896
mp 1620 2783 2897
intro 2898
spec 97 5 1686
mp 1589 1686 2900
spec 97 1 1686
mp 97 1686 2902
spec 1584 1 1686
spec 1583 51 2904
mp 400 2905 2717
intro 2906
intro 2907
gen 2908
mp 1596 2903 2909
intro 2910
mp 1599 2901 2911
intro 2912
intro 2913
gen 2914
gen 2915
mp 1605 2899 2916
intro 2917
spec 92 5 1686
subst 1171 5 1 1686 2919
intro 2920
gen 2921
gen 2922
mp 1585 2918 2923
intro 2924
imp 1236 89
* 127 500
= 59 2927
imp 2928 89
all 2929
imp 2930 89
* 127 255
= 59 2932
imp 2933 89
all 2934
imp 2935 89
* 142 391
= 59 2937
imp 2938 89
all 2939
imp 2940 89
* 142 500
= 59 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 731
imp 2941 2947
all 2948
imp 2949 89
imp 2936 2950
imp 2951 89
imp 2952 89
imp 2931 2953
imp 2954 89
imp 2955 89
all 2956
* 255 506
= 59 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 1256
all 2963
imp 2964 89
imp 731 2965
imp 2966 89
imp 2967 89
imp 2941 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 5 127
* 5 142
spec 1526 2975 1686
spec 2973 2974 2976
= 70 2370
imp 2978 89
all 2979
imp 2980 89
= 701 2932
imp 2982 89
all 2983
imp 2984 89
= 701 2927
imp 2986 89
all 2987
imp 2988 89
mp 2952 1686 1686
intro 2990
intro 2991
mp 2954 1686 2992
intro 2993
dne 2994
mp 2949 1686 1686
intro 2996
intro 2997
mp 2951 2995 2998
intro 2999
dne 3000
spec 2948 17 3001
= 1560 1560
spec 2987 255 1686
refl 1560
law 3005
mp 3003 3004 3006
intro 3007
mp 2989 3002 3008
= 1565 1565
spec 2983 142 1686
refl 1565
law 3012
mp 3010 3011 3013
intro 3014
mp 2985 3009 3015
* 142 255
= 701 3017
imp 3018 89
all 3019
imp 3020 89
= 70 3017
imp 3022 89
all 3023
imp 3024 89
= 1339 5
imp 3026 89
all 3027
imp 3028 89
imp 1171 3029
imp 1364 3030
= 1306 5
imp 3032 89
all 3033
imp 3034 89
imp 1167 3035
imp 2572 3036
all 3037
spec 1175 17 1686
spec 3038 5 3039
spec 3031 2370 3040
= 701 2942
imp 3042 89
all 3043
imp 3044 89
= 701 2937
imp 3046 89
all 3047
imp 3048 89
* 255 391
= 59 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 399
imp 2962 3055
= 70 2942
imp 3057 89
all 3058
imp 3059 89
all 3056
imp 3061 89
imp 3060 3062
= 70 2937
imp 3064 89
all 3065
imp 3066 89
imp 3063 89
imp 3068 89
imp 3067 3069
mp 3068 1686 1686
intro 3071
intro 3072
mp 3070 1686 3073
intro 3074
dne 3075
mp 3061 1686 1686
intro 3077
intro 3078
mp 3063 3076 3079
intro 3080
dne 3081
spec 3056 17 3082
mp 3049 3083 1686
mp 3045 3084 1686
mp 705 3041 3085
* 255 500
= 59 3087
imp 3088 89
all 3089
imp 3090 89
* 255 17
* 3092 1
= 3093 1304
imp 3094 89
all 3095
imp 3096 89
imp 1167 3097
* 2643 1
* 500 5
= 3099 3100
imp 3101 89
all 3102
imp 3103 89
imp 1167 3104
all 3105
spec 1535 127 1686
spec 3106 1 3107
spec 3098 142 3108
imp 395 659
imp 510 3110
= 1306 500
imp 3112 89
all 3113
imp 3114 89
all 3111
imp 3116 89
imp 3115 3117
= 1306 391
imp 3119 89
all 3120
imp 3121 89
imp 3118 89
imp 3123 89
imp 3122 3124
mp 3123 1686 1686
intro 3126
intro 3127
mp 3125 1686 3128
intro 3129
dne 3130
mp 3116 1686 1686
intro 3132
intro 3133
mp 3118 3131 3134
intro 3135
dne 3136
spec 3111 1 3137
* 1337 1
= 3139 2937
imp 3140 89
all 3141
imp 3142 89
imp 1486 89
= 142 0
imp 3145 89
imp 3097 1167
imp 3146 3147
= 255 0
imp 3149 89
imp 3104 1167
imp 3150 3151
all 3152
spec 1541 127 1686
spec 3153 1 3154
spec 3148 500 3155
mp 3144 3156 1686
= 1 1337
refl 701
law 3159
subst 3158 701 5 1686 3160
mp 3067 1686 1686
intro 3162
intro 3163
mp 3070 1686 3164
intro 3165
dne 3166
subst 2962 5 701 3161 3167
mp 3143 3157 3168
mp 395 3138 3169
= 3139 2942
imp 3171 89
all 3172
imp 3173 89
spec 3148 255 3155
mp 3144 3175 1686
mp 3060 1686 1686
intro 3177
intro 3178
mp 3063 3076 3179
intro 3180
dne 3181
subst 3054 5 701 3161 3182
mp 3174 3176 3183
mp 659 3170 3184
mp 602 3109 3185
subst 3091 701 5 1686 3186
mp 3025 3086 3187
mp 3021 1686 3188
intro 3189
gen 3190
mp 1170 3016 3191
intro 3192
dne 3193
mp 2981 1686 3194
intro 3195
gen 3196
mp 2957 2977 3197
intro 3198
dne 3199
mp 1574 1686 3200
intro 3201
= 1 1570
= 2612 0
subst 1237 5 0 1686 2246
spec 49 17 1686
subst 3204 0 5 3205 3206
refl 2608
law 3208
subst 3203 2608 0 3207 3209
spec 102 1 1686
subst 1167 0 2608 3210 3211
mp 1574 1686 3212
intro 3213
mp 2926 3202 3214
intro 3215
dne 3216
intro 3217
intro 3218
intro 3219
gen 3220
gen 3221
gen 3222
gen 3223
gen 3224
mp 1582 2925 3225
intro 3226
spec 703 1 1686
= 142 208
imp 3229 89
all 3230
spec 213 127 1686
mp 3144 3232 1686
= 163 17
* 163 208
= 3235 235
* 161 208
* 127 208
= 3237 3238
= 161 127
imp 3239 3240
* 255 127
* 3242 208
= 3243 236
= 3242 5
imp 3244 3245
all 3246
spec 244 163 1686
spec 3247 17 3248
spec 3241 1 3249
* 161 1
= 3251 701
* 161 255
= 3253 1
* 1433 5
* 2342 17
= 3256 1
spec 2375 17 2376
subst 3257 161 1565 3258 1686
* 5 2370
= 1 3256
* 2370 5
* 3017 17
= 3263 1
* 127 2975
* 142 1560
= 3266 1
* 2974 142
* 1565 1
* 17 1339
= 3269 3270
* 163 1
* 127 59
= 3272 3273
all 3274
spec 86 5 1686
spec 3275 127 3276
spec 3271 142 3277
* 163 142
= 3253 2374
* 1 142
= 1339 3281
spec 66 127 1686
spec 3282 5 3283
refl 3279
law 3285
subst 3280 163 2974 3284 3286
= 1 3253
* 142 70
= 3251 3289
* 1304 1
* 255 59
= 3291 3292
all 3293
spec 86 127 1686
spec 3294 5 3295
spec 3290 142 3296
subst 3288 3279 3265 3297 3286
subst 3267 3279 3268 3287 3298
subst 3267 3268 3260 3278 3299
* 127 1337
* 142 3092
= 3302 1339
spec 2375 5 2376
refl 3301
law 3305
subst 3303 1337 2975 3304 3306
* 3017 1
* 142 1306
= 3308 3309
spec 3294 142 3295
spec 3310 5 3311
subst 3264 3301 3265 3307 3312
subst 3264 3265 3260 3300 3313
= 3256 2864
refl 3255
law 3316
subst 3315 1433 2370 2377 3317
subst 3257 3262 3260 3314 3318
subst 3261 3255 3260 3319 3317
subst 3254 3268 3260 3278 3287
subst 3254 3260 3255 3320 3321
subst 3254 3255 1565 3259 3322
subst 3252 142 208 1686 3323
mp 3236 3250 3324
mp 3234 1686 3325
intro 3326
gen 3327
mp 3231 3233 3328
intro 3329
dne 3330
mp 1164 3228 3331
intro 3332
mp 705 1686 3333
intro 3334
gen 3335
mp 1531 1686 3336
intro 3337
dne 3338
intro 3339
intro 3340
gen 3341
gen 3342
gen 3343
mp 1542 3227 3344
intro 3345
* 1433 1
= 3347 161
imp 3348 89
all 3349
imp 3350 89
spec 3349 1 1686
= 3255 1
* 127 70
* 142 163
= 3355 1339
refl 3354
law 3357
subst 3356 70 5 1686 3358
* 1 1570
= 1 3355
= 3355 1
* 127 2864
* 142 2974
= 3364 1
* 1 757
* 5 1433
= 3367 59
spec 3282 17 3283
refl 3366
law 3370
subst 3368 757 1570 3369 3371
* 2612 17
* 2975 1
* 5 1339
= 3374 3375
spec 86 1 1686
spec 85 127 3377
spec 3376 17 3378
* 701 17
* 1337 127
= 3381 2612
spec 3282 1 3283
refl 3380
law 3384
subst 3382 701 2612 3383 3385
= 1 3381
* 142 59
= 3139 3388
spec 3294 1 3295
spec 3389 17 3390
subst 3387 3380 3363 3391 3385
subst 3365 3380 3373 3386 3392
subst 3365 3373 3366 3379 3393
subst 3365 3366 3360 3372 3394
subst 3356 70 2864 2868 3358
subst 3362 3363 3360 3395 3396
subst 3361 3354 3360 3397 3358
* 1570 1
= 3262 1
* 17 2612
= 3265 1
* 2864 127
* 2974 1
* 5 701
= 3404 3405
spec 85 17 3377
spec 3406 127 3407
* 70 127
= 3279 3281
refl 3409
law 3411
subst 3410 70 2864 2868 3412
= 1 3279
all 3389
spec 86 17 1686
spec 3415 1 3416
spec 3274 127 3417
subst 3414 3409 3401 3418 3412
subst 3402 3409 3403 3413 3419
subst 3402 3403 3360 3408 3420
* 17 701
= 3301 701
refl 3422
law 3424
subst 3423 701 2612 3383 3425
* 2370 1
* 127 1339
= 3427 3428
spec 3415 127 3416
spec 3429 1 3430
subst 3400 3422 3401 3426 3431
subst 3400 3401 3360 3421 3432
= 3255 64
refl 1528
law 3435
subst 3434 757 1570 3369 3436
subst 3353 3399 3360 3433 3437
subst 3353 3360 3354 3398 3438
subst 3353 3354 163 3359 3439
mp 1529 3352 3440
intro 3441
mp 3351 1686 3442
intro 3443
gen 3444
mp 1166 1686 3445
intro 3446
dne 3447
intro 3448
gen 3449
gen 3450
gen 3451
mp 1536 3346 3452
intro 3453
= 25 17
imp 3455 89
all 3456
imp 3457 89
= 128 127
imp 3459 89
all 3460
imp 3461 89
imp 602 1256
all 3463
imp 3464 89
imp 731 3465
imp 3466 89
imp 3467 89
imp 606 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3462 3473
= 25 142
imp 3475 89
all 3476
imp 3477 89
imp 3478 1521
all 3479
spec 1524 5 1686
spec 3480 5 3481
spec 3474 1 3482
spec 107 5 1686
mp 3458 3483 3484
gen 3485
gen 3486
mp 1527 3454 3487
intro 3488
= 25 276
imp 3490 89
all 3491
imp 3492 89
imp 3493 1521
all 3494
all 3495
imp 1524 3496
all 3497
= 25 0
imp 3499 89
all 3500
imp 3501 89
imp 3502 1521
all 3503
all 3504
ind 1524
imp 399 1192
all 3507
imp 3508 89
imp 92 3509
imp 3510 89
imp 3511 89
imp 731 3512
imp 3513 89
spec 1519 1 1686
= 70 17
imp 3516 89
all 3517
imp 3518 89
imp 399 399
imp 731 3520
all 3521
imp 3522 89
imp 3519 3523
imp 3524 89
imp 3525 89
imp 1167 3526
imp 3527 89
spec 1190 5 1686
mp 3502 3529 1686
subst 1237 5 0 3530 2246
spec 1200 1 1686
subst 3528 0 5 3531 3532
mp 3514 3515 3533
intro 3534
intro 3535
gen 3536
gen 3537
mp 3505 3506 3538
imp 1216 1153
= 1219 17
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 819 3545
imp 3546 89
imp 874 3547
imp 3548 89
imp 3540 3549
imp 3550 89
imp 3551 89
all 3552
spec 1254 1 1686
spec 1253 5 3554
imp 1512 89
all 3556
imp 3557 89
imp 1390 89
all 3559
= 25 255
imp 3561 89
all 3562
imp 3563 89
imp 3564 1521
= 25 500
imp 3566 89
all 3567
imp 3568 89
imp 3569 1521
all 3570
spec 3571 1 1686
spec 3565 17 3572
= 7 253
imp 3574 89
all 3575
imp 3576 89
spec 715 1 1686
spec 714 127 3578
= 128 253
imp 3580 89
all 3581
imp 3582 89
imp 936 201
imp 1492 3584
= 444 17
imp 3586 89
all 3587
imp 3588 89
= 444 5
imp 3590 89
all 3591
imp 3592 89
imp 123 3593
imp 3589 3594
all 3595
spec 140 208 1686
spec 3596 17 3597
spec 3585 276 3598
mp 3548 1686 1686
intro 3600
intro 3601
mp 3550 1686 3602
intro 3603
dne 3604
= 0 17
imp 3606 89
= 2 127
imp 3608 89
all 3609
imp 3610 89
imp 1787 89
imp 3612 692
imp 112 3613
spec 225 0 1686
spec 3614 17 3615
spec 112 17 1686
mp 3611 3616 3617
refl 0
law 3619
subst 206 0 17 1686 3620
mp 1216 1686 3621
intro 3622
mp 3607 3618 3623
mp 874 3605 3624
mp 819 1686 1686
intro 3626
intro 3627
mp 3546 3625 3628
intro 3629
dne 3630
mp 819 3599 3631
mp 3583 3632 1686
mp 3577 3579 3633
mp 772 3573 3634
imp 659 1374
all 3636
imp 3637 89
imp 606 3638
imp 3639 89
imp 3640 89
imp 602 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
spec 3644 1 1686
= 17 127
imp 3145 3648
= 371 255
imp 3650 89
all 3651
imp 3652 89
+ 1306 127
= 3654 142
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 1432 3659
imp 3660 89
imp 3653 3661
imp 3662 89
imp 3649 3663
imp 3664 89
imp 659 731
imp 606 3666
all 3667
imp 3668 89
imp 602 3669
imp 3670 89
imp 3671 89
imp 399 3672
imp 3673 89
imp 3674 3643
imp 3665 3675
= 5 142
imp 3149 3677
= 371 500
imp 3679 89
all 3680
imp 3681 89
+ 2357 17
= 3683 255
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 983 3688
imp 3689 89
imp 3682 3690
imp 3691 89
imp 3678 3692
imp 3693 89
imp 395 731
imp 399 3695
all 3696
imp 3697 89
imp 659 3698
imp 3699 89
imp 3700 89
imp 731 3701
imp 3702 89
imp 395 3666
all 3704
imp 3705 89
imp 602 3706
imp 3707 89
imp 3708 89
imp 659 3709
imp 3710 89
imp 3703 3711
imp 3694 3712
all 3713
= 500 0
imp 3715 1487
= 371 391
imp 3717 89
all 3718
imp 3719 89
+ 2495 17
= 3721 127
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 554 3726
imp 3727 89
imp 3720 3728
imp 3729 89
imp 3716 3730
imp 3731 89
imp 510 731
imp 399 3733
all 3734
imp 3735 89
imp 395 3736
imp 3737 89
imp 3738 89
imp 731 3739
imp 3740 89
imp 510 1265
all 3742
imp 3743 89
imp 399 3744
imp 3745 89
imp 3746 89
imp 395 3747
imp 3748 89
imp 3741 3749
imp 3732 3750
all 3751
all 3752
spec 1517 127 1686
spec 3753 17 3754
spec 3714 5 3755
spec 3676 1 3756
mp 1504 3757 1686
mp 1390 3758 1686
mp 1512 3647 3759
intro 3760
mp 3646 1686 3761
intro 3762
gen 3763
mp 3560 3635 3764
intro 3765
dne 3766
mp 3558 1686 3767
intro 3768
gen 3769
mp 3553 3555 3770
intro 3771
dne 3772
mp 1521 1686 3773
intro 3774
subst 3528 0 5 3205 3532
mp 3514 3515 3776
intro 3777
mp 1521 1686 3778
intro 3779
mp 2926 3775 3780
intro 3781
dne 3782
intro 3783
gen 3784
gen 3785
intro 3786
gen 3787
mp 3498 3539 3788
mp 1525 3489 3789
intro 3790
imp 602 3666
all 3792
imp 3793 89
imp 602 3794
imp 3795 89
imp 3796 89
imp 606 3797
imp 3798 89
imp 3799 3643
imp 659 1256
all 3801
imp 3802 89
imp 731 3803
imp 3804 89
imp 3805 89
imp 602 3806
imp 3807 89
imp 399 3666
all 3809
imp 3810 89
imp 602 3811
imp 3812 89
imp 3813 89
imp 731 3814
imp 3815 89
imp 3808 3816
all 3817
spec 1276 17 1686
spec 3818 127 3819
spec 3800 1 3820
+ 142 1306
= 1315 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
+ 142 3100
+ 255 2357
= 3830 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3674 3799
imp 3838 3839
* 391 5
+ 255 3841
+ 127 2495
= 3842 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 602 3695
all 3851
imp 3852 89
imp 659 3853
imp 3854 89
imp 3855 89
imp 606 3856
imp 3857 89
imp 3858 3703
imp 3850 3859
all 3860
* 506 5
+ 142 3862
* 506 1
+ 127 3864
= 3863 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 606 3733
all 3873
imp 3874 89
imp 395 3875
imp 3876 89
imp 3877 89
imp 399 3878
imp 3879 89
imp 3880 3741
imp 3872 3881
all 3882
all 3883
spec 1395 127 1686
spec 3884 5 3885
spec 3861 17 3886
spec 3840 1 3887
imp 3145 1217
+ 1306 5
= 3890 142
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 1442 3895
imp 3896 89
imp 3653 3897
imp 3898 89
imp 3889 3899
imp 3900 89
+ 17 3100
= 3902 3831
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3901 3909
= 1 142
imp 1236 3911
= 1239 255
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 249 3917
imp 3918 89
imp 688 3919
imp 3920 89
imp 3912 3921
imp 3922 89
+ 500 701
= 1292 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3923 3931
all 3932
spec 1484 17 1686
spec 3933 127 3934
spec 3910 5 3935
mp 1504 3936 1686
mp 3829 3888 3937
mp 1390 3938 1686
mp 1382 3821 3939
intro 3940
intro 3941
gen 3942
gen 3943
gen 3944
gen 3945
mp 1518 3791 3946
intro 3947
imp 1216 206
+ 163 1
= 3950 142
imp 3951 89
imp 1401 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 874 3957
imp 3958 89
imp 3949 3959
imp 3960 89
imp 3961 89
all 3962
= 1202 255
imp 3964 89
imp 819 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 688 3970
imp 3971 89
imp 1419 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
spec 1427 17 1686
spec 3977 5 3978
+ 255 1339
= 1338 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
spec 3985 1 1686
+ 5 70
* 17 0
+ 127 3990
= 3989 3991
spec 1476 0 1686
= 1292 1
+ 163 17
= 3995 1
* 127 0
+ 142 3997
= 1 3998
= 3998 1
+ 127 0
add0 127
law 4002
= 3998 143
mul0 17
law 4005
refl 3991
law 4007
subst 4004 3990 0 4006 4008
subst 4000 4001 127 4003 4009
subst 3999 3991 127 4010 4008
= 5 127
imp 1216 4012
+ 701 17
= 4014 142
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 1038 4019
imp 4020 89
imp 874 4021
imp 4022 89
imp 4013 4023
imp 4024 89
imp 1486 1236
= 162 255
imp 4027 89
imp 1442 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 768 4033
imp 4034 89
imp 4026 4035
imp 4036 89
imp 1486 3911
+ 1339 5
= 4039 255
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 1401 4044
imp 4045 89
imp 768 4046
imp 4047 89
imp 4038 4048
imp 4049 89
imp 4050 3951
imp 4037 4051
imp 3145 1236
= 7 500
imp 4054 89
all 4055
imp 4056 89
+ 3092 1
= 4058 500
imp 4059 89
imp 4057 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 3653 4065
imp 4066 89
imp 4053 4067
imp 4068 89
= 1 255
imp 3145 4070
= 3890 500
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 1442 4076
imp 4077 89
imp 3653 4078
imp 4079 89
imp 4071 4080
imp 4081 89
imp 4082 1444
imp 4069 4083
all 4084
= 1402 391
imp 4086 89
imp 1401 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 874 4092
imp 4093 89
imp 1397 4094
imp 4095 89
= 1 500
imp 1216 4097
= 1219 391
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 819 4103
imp 4104 89
imp 874 4105
imp 4106 89
imp 4098 4107
imp 4108 89
= 1202 500
imp 4109 4110
imp 4096 4111
all 4112
all 4113
spec 1472 127 1686
spec 4114 17 4115
spec 4085 1 4116
spec 4052 5 4117
mp 3961 4118 1686
mp 4025 4119 1686
subst 3996 127 3991 4011 4120
+ 2864 5
= 1 3995
= 3995 42
refl 1239
law 4125
subst 4124 70 2864 2868 4126
subst 4123 1239 4122 4127 4126
+ 5 2864
= 25 42
spec 15 5 1686
spec 4130 2864 4131
= 1292 25
refl 3989
law 4134
subst 4133 70 2864 2868 4135
subst 3994 4129 4122 4132 4136
subst 3994 4122 1239 4128 4137
subst 3994 1239 3991 4121 4138
mp 3992 3993 4139
intro 4140
mp 1478 3988 4141
intro 4142
mp 3987 1686 4143
intro 4144
gen 4145
mp 3963 3979 4146
intro 4147
dne 4148
intro 4149
gen 4150
gen 4151
gen 4152
mp 1485 3948 4153
intro 4154
imp 1486 1216
+ 1433 1
= 4157 255
imp 4158 89
imp 1442 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 768 4164
imp 4165 89
imp 4156 4166
imp 4167 89
imp 4050 1406
imp 4168 4169
imp 768 4170
imp 4082 1447
imp 4069 4172
imp 3653 4173
all 4174
imp 4110 89
imp 819 4176
imp 4177 89
imp 4109 4178
imp 4096 4179
imp 874 4180
all 4181
all 4182
spec 1466 127 1686
spec 4183 17 4184
spec 4175 5 4185
spec 4171 1 4186
mp 874 4187 3624
mp 1413 4188 1686
mp 1230 4189 1686
mp 1203 1686 1686
intro 4191
intro 4192
mp 1205 4190 4193
intro 4194
dne 4195
mp 1203 1686 4196
intro 4197
= 839 1
mp 1218 1686 1686
intro 4200
intro 4201
mp 1229 1686 4202
intro 4203
dne 4204
mp 1216 4205 1686
spec 3 1 1686
= 839 13
= 757 1
* 0 5
spec 49 5 1686
= 757 2864
subst 4212 17 0 1686 2582
subst 4209 4210 0 4211 4213
refl 1202
law 4215
subst 4208 69 0 4214 4216
subst 4199 2 1 4207 4217
subst 4199 1 127 4206 4218
mp 1203 1686 4219
intro 4220
mp 1537 4198 4221
intro 4222
dne 4223
intro 4224
intro 4225
gen 4226
gen 4227
gen 4228
gen 4229
mp 1473 4155 4230
intro 4231
mp 1410 1686 1686
intro 4233
intro 4234
mp 1412 1686 4235
intro 4236
dne 4237
mp 874 4238 1686
= 839 142
imp 4240 89
imp 1492 4241
imp 4242 89
= 1493 255
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 1492 4248
imp 4249 89
imp 1432 4245
imp 4251 89
+ 2342 1
= 4253 500
imp 4254 89
imp 4057 4255
imp 4256 89
= 127 1
imp 1487 89
imp 4258 4259
+ 1433 5
= 4261 255
imp 4262 89
imp 888 4263
imp 4264 89
= 444 500
imp 4266 89
all 4267
imp 4268 89
+ 2342 17
= 4270 500
imp 4271 89
imp 4269 4272
imp 4273 89
+ 1304 1
= 4275 500
imp 4276 89
imp 4057 4277
imp 4278 89
= 142 5
imp 4280 1450
imp 4281 89
imp 4279 4282
imp 4274 4283
= 254 391
imp 4285 89
all 4286
imp 4287 89
+ 2248 127
= 4289 391
imp 4290 89
imp 4288 4291
imp 4292 89
= 7 391
imp 4294 89
all 4295
imp 4296 89
+ 3100 1
= 4298 391
imp 4299 89
imp 4297 4300
imp 4301 89
= 255 5
imp 4258 89
imp 4303 4304
imp 4305 89
imp 4302 4306
imp 4293 4307
all 4308
= 444 506
imp 4310 89
all 4311
imp 4312 89
+ 2283 17
= 4314 506
imp 4315 89
imp 4313 4316
imp 4317 89
= 7 506
imp 4319 89
all 4320
imp 4321 89
+ 3841 1
= 4323 506
imp 4324 89
imp 4322 4325
imp 4326 89
= 500 5
imp 4328 1450
imp 4329 89
imp 4327 4330
imp 4318 4331
all 4332
all 4333
= 444 555
imp 4335 89
all 4336
imp 4337 89
+ 2459 17
= 4339 555
imp 4340 89
imp 4338 4341
imp 4342 89
= 7 555
imp 4344 89
all 4345
imp 4346 89
+ 3862 1
= 4348 555
imp 4349 89
imp 4347 4350
imp 4351 89
imp 4352 1452
imp 4343 4353
all 4354
all 4355
all 4356
= 1434 1831
imp 4358 89
imp 1432 4359
imp 4360 89
= 1443 1831
imp 4362 89
imp 1442 4363
imp 4364 89
imp 4365 1452
imp 4361 4366
all 4367
all 4368
all 4369
all 4370
spec 1459 255 1686
spec 4371 142 4372
spec 4357 127 4373
spec 4334 5 4374
spec 4309 1 4375
spec 4284 17 4376
mp 4265 4377 1686
mp 4252 4378 1686
mp 1487 1686 1686
intro 4380
intro 4381
mp 4260 4379 4382
intro 4383
dne 4384
subst 4257 5 17 4385 1686
intro 4386
mp 1432 1686 1686
mp 4244 4388 1686
intro 4389
mp 4252 4387 4390
mp 1438 1686 4391
intro 4392
gen 4393
mp 4246 1686 4394
intro 4395
dne 4396
intro 4397
mp 4247 1686 1686
intro 4399
intro 4400
mp 4249 1686 4401
intro 4402
dne 4403
mp 4247 4398 4404
intro 4405
mp 1492 1686 1686
intro 4407
intro 4408
mp 4249 1686 4409
intro 4410
dne 4411
mp 1492 4406 4412
intro 4413
imp 1486 3677
imp 768 4250
imp 4416 89
imp 4415 4417
mp 4416 1686 1686
intro 4419
intro 4420
mp 4418 1686 4421
intro 4422
dne 4423
mp 768 4424 1686
mp 4250 4414 4425
intro 4426
mp 1403 1686 1686
intro 4428
intro 4429
mp 1405 1686 4430
intro 4431
dne 4432
mp 1403 4427 4433
intro 4434
mp 1401 1686 1686
intro 4436
intro 4437
mp 1405 1686 4438
intro 4439
dne 4440
mp 1401 4435 4441
intro 4442
mp 1406 4443 1686
mp 4243 1686 4444
intro 4445
gen 4446
mp 1408 4239 4447
intro 4448
dne 4449
intro 4450
intro 4451
intro 4452
gen 4453
gen 4454
gen 4455
gen 4456
mp 1467 4232 4457
intro 4458
= 255 208
imp 4460 89
all 4461
spec 746 142 1686
= 371 276
imp 4464 89
all 4465
imp 4466 89
= 371 253
imp 4468 89
all 4469
imp 4470 89
= 254 5
imp 4472 89
all 4473
imp 4474 89
imp 4475 692
imp 4471 4476
imp 123 692
imp 688 4478
all 4479
spec 140 51 1686
spec 4480 183 4481
spec 4477 142 4482
imp 112 475
spec 190 0 1686
spec 4484 17 4485
mp 3611 4486 3617
mp 4467 4483 4487
intro 4388
intro 4489
mp 1437 1686 4490
intro 4491
dne 4492
mp 1432 4488 4493
mp 3653 4463 4494
= 142 17
imp 1448 89
imp 4496 4497
imp 4498 89
= 254 6
imp 4500 89
all 4501
imp 4502 89
* 208 142
+ 4504 127
= 4505 500
imp 4506 89
imp 4503 4507
imp 4508 89
* 208 17
+ 4510 5
= 4511 500
imp 4512 89
imp 188 4513
imp 4514 89
= 128 255
imp 4516 89
all 4517
imp 4518 89
+ 255 1
= 4520 127
imp 4521 89
all 4522
imp 4523 89
+ 500 1
= 4525 5
imp 4526 89
all 4527
imp 4528 89
= 8 500
imp 4530 89
all 4531
imp 4532 89
= 255 1
imp 4533 4534
imp 4529 4535
spec 229 142 1686
spec 4536 17 4537
= 444 183
imp 4539 89
all 4540
imp 4541 89
* 6 127
+ 4543 17
= 4544 391
+ 58 142
= 4546 391
imp 4547 772
imp 4545 4548
imp 4542 4549
= 254 276
imp 4551 89
all 4552
imp 4553 89
* 183 5
+ 4555 127
= 4556 506
* 183 1
+ 4558 255
= 4559 506
imp 4560 219
imp 4557 4561
imp 4554 4562
all 4563
+ 256 1
= 4565 253
imp 4566 89
all 4567
imp 4568 89
* 276 5
+ 4570 142
= 4571 555
= 282 555
imp 4573 219
imp 4572 4574
imp 4569 4575
all 4576
all 4577
= 262 1831
= 265 1831
imp 4580 219
imp 4579 4581
imp 260 4582
all 4583
all 4584
all 4585
= 262 1967
= 265 1967
imp 4588 219
imp 4587 4589
imp 260 4590
all 4591
all 4592
all 4593
all 4594
spec 274 500 1686
spec 4595 1 4596
spec 4586 5 4597
spec 4578 127 4598
spec 4564 17 4599
spec 4550 142 4600
mp 188 4601 1686
mp 4512 4602 1686
mp 4506 4603 1686
mp 4524 4538 4604
= 4565 183
imp 4606 89
all 4607
imp 4608 89
* 6 255
+ 4610 142
= 4611 391
+ 58 17
= 4613 391
imp 4614 4533
imp 4612 4615
imp 4609 4616
+ 501 1
= 4618 276
imp 4619 89
all 4620
imp 4621 89
+ 4555 255
= 4623 506
+ 4558 127
= 4625 506
imp 4626 219
imp 4624 4627
imp 4622 4628
all 4629
+ 1115 1
= 4631 253
imp 4632 89
all 4633
imp 4634 89
+ 4570 500
= 4636 555
imp 4637 4574
imp 4635 4638
all 4639
all 4640
spec 4586 127 4597
spec 4641 5 4642
spec 4630 142 4643
spec 4617 17 4644
mp 4503 4645 1686
mp 4506 4646 1686
mp 4512 4647 1686
mp 4519 4605 4648
mp 4496 1686 4649
+ 4504 5
= 4505 4651
+ 1 142
= 4653 42
imp 4654 4496
+ 1 255
= 4656 13
imp 4657 4303
all 4658
spec 46 127 1686
spec 4659 5 4660
spec 4655 4504 4661
= 4611 1
= 391 1
= 4544 4613
refl 142
law 4666
subst 4070 142 17 4649 4667
refl 4511
law 4669
subst 4665 17 142 4668 4670
= 1 4544
subst 4672 4511 500 1686 4670
subst 4664 4511 4651 4671 4673
subst 4663 500 4651 4674 1686
mp 4652 4662 4675
mp 1448 4650 4676
intro 4677
intro 4678
mp 4512 1686 1686
intro 4680
intro 4681
mp 4514 1686 4682
intro 4683
dne 4684
mp 4512 4679 4685
intro 4686
mp 188 1686 1686
intro 4688
intro 4689
mp 4514 1686 4690
intro 4691
dne 4692
mp 188 4687 4693
intro 4694
+ 2612 17
= 4696 391
imp 4697 89
imp 3593 4698
imp 4699 89
subst 4700 255 208 1686 1686
mp 4515 4695 4701
intro 4702
mp 4506 1686 1686
intro 4704
intro 4705
mp 4508 1686 4706
intro 4707
dne 4708
mp 4506 4703 4709
intro 4710
mp 4503 1686 1686
intro 4712
intro 4713
mp 4508 1686 4714
intro 4715
dne 4716
mp 4503 4711 4717
intro 4718
= 4565 5
imp 4720 89
all 4721
imp 4722 89
+ 2374 142
= 4724 391
imp 4725 89
imp 4723 4726
imp 4727 89
subst 4728 255 208 1686 1686
mp 4509 4719 4729
mp 4499 1686 4730
intro 4731
gen 4732
mp 4462 4495 4733
intro 4734
dne 4735
intro 4736
intro 4737
gen 4738
gen 4739
gen 4740
gen 4741
gen 4742
gen 4743
mp 1460 4459 4744
intro 4745
= 1202 142
imp 4747 89
imp 819 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 692 4756
spec 1214 5 1686
spec 4757 1 4758
spec 3614 1 3615
spec 112 1 1686
mp 112 4760 4761
subst 206 0 1 1686 3620
mp 206 1686 4763
intro 4764
mp 3612 4762 4765
mp 692 4759 4766
imp 3963 89
imp 1486 206
imp 1447 89
all 4770
imp 4771 89
imp 768 4772
imp 4773 89
imp 4769 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
spec 4777 5 1686
imp 1406 4168
imp 1447 4069
all 4782
imp 4178 4096
all 4784
all 4785
spec 1417 127 1686
spec 4786 17 4787
spec 4783 5 4788
spec 4781 1 4789
mp 1206 4790 1686
mp 1413 4780 4791
intro 4792
mp 4779 1686 4793
intro 4794
gen 4795
mp 1208 1686 4796
intro 4797
dne 4798
mp 4768 1686 4799
intro 4800
gen 4801
mp 1211 4767 4802
intro 4803
dne 4804
mp 1426 1686 4805
intro 4806
= 0 0
imp 206 4808
* 5 0
+ 4810 1
= 4811 17
imp 4812 89
imp 249 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 692 4818
imp 4819 89
imp 4809 4820
imp 4821 89
spec 1424 0 1686
intro 3620
mp 4809 1686 4824
imp 692 3612
spec 204 0 1686
spec 4826 1 4827
mp 692 4828 1686
refl 1
law 4830
subst 1153 1 0 1686 4831
mp 1787 4829 4832
intro 4833
dne 4834
intro 4835
mp 4819 4825 4836
intro 4837
mp 4822 4823 4838
intro 4839
mp 1426 1686 4840
intro 4841
mp 207 4807 4842
intro 4843
dne 4844
gen 4845
gen 4846
mp 1428 4746 4847
intro 4848
spec 4826 17 4827
= 371 183
imp 4851 89
all 4852
imp 4853 89
imp 201 692
imp 4854 4855
spec 4480 208 4481
spec 4856 17 4857
spec 4484 1 4485
mp 112 4859 4761
mp 475 4858 4860
mp 1205 1686 3628
intro 4862
dne 4863
mp 819 4861 4864
mp 874 4850 4865
refl 17
law 4867
subst 1217 17 0 1686 4868
mp 3606 4866 4869
intro 4870
dne 4871
intro 4872
mp 1397 1686 4873
spec 1407 1 1686
mp 1206 4875 1686
intro 4876
intro 4877
mp 1410 4874 4878
intro 4879
intro 4880
gen 4881
gen 4882
gen 4883
gen 4884
mp 1418 4849 4885
intro 4886
+ 127 69
+ 0 70
= 4888 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
spec 1302 1 1686
spec 1301 5 4897
+ 142 69
= 4899 4889
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
+ 142 70
= 4888 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
+ 142 163
+ 255 701
= 4915 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
+ 255 163
+ 17 701
= 4924 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
= 4915 4925
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4932 4939
imp 4923 4940
+ 255 1337
= 4942 1349
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
= 4942 1340
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 1347 4956
imp 4949 4957
all 4958
spec 1335 1 1686
spec 1334 5 4960
spec 4959 17 4961
spec 4941 0 4962
+ 127 70
= 4899 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
= 1292 4916
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4932 4978
spec 1359 1 1686
spec 1358 17 4980
spec 4979 5 4981
= 70 255
imp 4983 89
all 4984
imp 4985 89
+ 255 3100
+ 17 2357
= 4987 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 4932
imp 4986 4996
= 701 500
imp 4998 89
all 4999
imp 5000 89
+ 127 3841
+ 17 2495
= 5002 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 1347
imp 5001 5011
all 5012
spec 1369 1 1686
spec 1368 127 5014
spec 5013 17 5015
spec 4997 5 5016
mp 1379 1686 1686
intro 5018
intro 5019
mp 1381 1686 5020
intro 5021
dne 5022
mp 606 1686 1686
intro 5024
intro 5025
mp 1378 5023 5026
intro 5027
dne 5028
mp 606 5017 5029
mp 1314 5030 1686
mp 4971 4982 5031
mp 4914 4963 5032
spec 1372 1 1686
spec 1371 17 5034
mp 399 1686 1686
intro 5036
intro 5037
mp 1381 1686 5038
intro 5039
dne 5040
mp 399 5035 5041
mp 4906 5033 5042
mp 4896 4898 5043
mp 731 1686 5044
mp 606 1686 5029
imp 659 399
imp 602 5047
all 5048
imp 5049 89
imp 4986 5050
imp 5051 89
imp 5052 89
imp 2882 5053
mp 5052 1686 1686
intro 5055
intro 5056
mp 5054 1686 5057
intro 5058
dne 5059
mp 5049 1686 1686
intro 5061
intro 5062
mp 5051 5060 5063
intro 5064
dne 5065
spec 5048 1 5066
+ 255 69
= 5068 4889
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
spec 1301 127 4897
= 5068 4907
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
+ 500 163
= 5084 4916
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
= 5084 4925
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 4932 5098
imp 5091 5099
+ 391 1337
= 5101 1349
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
= 5101 1340
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 1347 5115
imp 5108 5116
all 5117
spec 1334 127 4960
spec 5118 17 5119
spec 5100 0 5120
+ 255 70
= 4899 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
spec 4979 127 4981
= 70 500
imp 5131 89
all 5132
imp 5133 89
= 3842 5003
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 4932
imp 5134 5142
= 701 391
imp 5144 89
all 5145
imp 5146 89
+ 127 3862
+ 17 3864
= 5148 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 1347
imp 5147 5157
all 5158
spec 1368 142 5014
spec 5159 17 5160
spec 5143 127 5161
mp 602 5162 1686
+ 142 2357
= 4987 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
+ 500 3841
= 5172 5003
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
+ 17 3841
+ 500 2495
= 5180 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5179 5188
+ 17 3862
= 5190 3865
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5156 5197
all 5198
spec 1359 142 1686
spec 5199 127 5200
spec 5189 17 5201
mp 5171 5202 1686
mp 3838 5163 5203
mp 5129 5130 5204
mp 5083 5121 5205
mp 399 5035 1686
mp 4906 5206 5207
mp 5075 5076 5208
mp 606 5067 5209
mp 602 5210 1686
intro 5211
intro 5212
gen 5213
mp 1384 5046 5214
intro 5215
mp 1387 5045 5216
intro 5217
intro 5218
intro 5219
gen 5220
gen 5221
gen 5222
gen 5223
mp 1396 4887 5224
intro 5225
+ 0 1339
= 1338 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
+ 17 3997
= 5235 1293
imp 5236 89
all 5237
imp 5238 89
spec 5232 0 1686
+ 5 3990
= 5241 4889
spec 5237 1 1686
= 5235 1
= 163 1
+ 0 163
= 1 5246
= 5246 1
+ 0 2864
spec 3 2864 1686
= 5246 2
refl 4889
law 5252
subst 5251 70 2864 2868 5253
subst 5248 5249 2864 5250 5254
subst 5247 4889 2864 5255 5253
subst 5245 2864 4889 5256 2868
subst 2867 70 5 1686 2870
subst 1449 70 4889 5257 5258
+ 5 0
add0 5
law 5261
= 5235 25
refl 5241
law 5264
subst 5263 3990 0 4006 5265
subst 5244 5260 5 5262 5266
subst 5244 5 4889 5259 5267
mp 5242 5243 5268
intro 5269
mp 5239 5240 5270
intro 5271
mp 5234 1686 5272
intro 5273
gen 5274
mp 1166 1686 5275
intro 5276
dne 5277
intro 5278
gen 5279
gen 5280
mp 1373 5226 5281
intro 5282
+ 127 2357
= 3830 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
+ 142 2495
= 3842 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
+ 500 3862
+ 255 3864
= 5300 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
* 391 757
+ 255 5309
= 5310 5292
imp 5311 89
all 5312
imp 5313 89
spec 5306 69 1686
* 500 69
+ 142 5316
* 500 70
+ 127 5318
= 5317 5319
spec 5312 70 1686
= 5310 1
* 2643 5
+ 142 5323
* 391 127
* 5325 17
+ 255 5326
= 5327 1
+ 255 2643
= 5329 1
= 3830 1
+ 127 3099
* 5325 5
+ 142 5333
= 5334 1
* 17 500
* 1 5336
+ 5337 127
* 391 163
+ 142 5339
= 1 5340
= 5340 1
+ 127 5337
= 143 4653
spec 15 127 1686
spec 5344 5337 5345
= 5340 143
= 5339 1
* 500 2864
* 391 2974
= 5350 1
* 1 2643
* 5 5325
= 5353 59
* 1 391
= 2495 5355
spec 66 500 1686
spec 5356 17 5357
refl 5352
law 5359
subst 5354 2643 5336 5358 5360
* 1 500
* 5362 17
* 5 391
* 5364 1
* 5 2495
= 5365 5366
spec 85 500 3377
spec 5367 17 5368
* 2357 17
* 3841 127
= 5371 2612
spec 5356 1 5357
refl 5370
law 5374
subst 5372 2357 5362 5373 5375
= 1 5371
* 3841 1
* 391 59
= 5378 5379
* 3862 1
* 506 59
= 5381 5382
all 5383
spec 86 500 1686
spec 5384 1 5385
spec 5380 17 5386
subst 5377 5370 5349 5387 5375
subst 5351 5370 5363 5376 5388
subst 5351 5363 5352 5369 5389
subst 5351 5352 5337 5361 5390
= 5339 2495
refl 5318
law 5393
subst 5392 70 2864 2868 5394
subst 5348 5349 5337 5391 5395
refl 5319
law 5397
subst 5347 5318 5337 5396 5398
subst 5342 5343 5338 5346 5399
subst 5341 5319 5338 5400 5398
= 5334 143
= 5333 1
* 5336 1
* 127 391
* 5405 5
= 5406 1
* 17 5362
* 127 5364
= 5409 1
* 2864 500
spec 3406 500 3407
* 70 500
* 163 391
= 5414 5355
refl 5413
law 5416
subst 5415 70 2864 2868 5417
= 1 5414
spec 3274 500 3417
subst 5419 5413 5408 5420 5417
subst 5410 5413 5411 5418 5421
subst 5410 5411 5337 5412 5422
* 17 2357
* 127 3841
= 5425 701
refl 5424
law 5427
subst 5426 2357 5362 5373 5428
* 5405 1
* 127 2495
= 5430 5431
spec 3415 500 3416
spec 5432 1 5433
subst 5407 5424 5408 5429 5434
subst 5407 5408 5337 5423 5435
= 5333 64
refl 3099
law 5438
subst 5437 2643 5336 5358 5439
subst 5403 5404 5337 5436 5440
refl 5332
law 5442
subst 5402 3099 5337 5441 5443
subst 5335 5343 5338 5346 5444
subst 5335 5338 5319 5401 5445
+ 142 64
= 3830 5447
= 1 5325
refl 2643
law 5450
subst 5449 2643 255 1686 5451
refl 1307
law 5453
subst 5448 255 2643 5452 5454
subst 5331 5332 5319 5446 5455
subst 5330 1307 5319 5456 1686
+ 255 2864
= 5327 5458
refl 5324
law 5460
subst 5459 2643 255 1686 5461
subst 5328 1305 5319 5457 5462
* 5 5336
+ 5464 142
= 1 5327
+ 142 5464
= 4520 4656
spec 15 142 1686
spec 5468 5464 5469
= 5327 4520
= 5326 1
* 5336 5
* 5405 17
= 5474 1
* 5 500
* 17 5476
* 17 391
* 127 5478
= 5479 1
* 2608 500
= 3399 3422
spec 3275 17 3276
spec 5482 500 5483
* 69 500
* 757 391
= 5486 5355
refl 5485
law 5488
subst 5487 69 2608 2615 5489
= 1 5486
= 1528 3354
spec 3415 5 3416
spec 5492 500 5493
subst 5491 5485 5477 5494 5489
subst 5480 5485 5481 5490 5495
subst 5480 5481 5464 5484 5496
* 17 3100
* 391 17
* 127 5499
= 5500 701
spec 5356 5 5357
refl 5498
law 5503
subst 5501 3100 5476 5502 5504
spec 5432 5 5433
subst 5475 5498 5477 5505 5506
subst 5475 5477 5464 5497 5507
= 5326 2864
refl 5323
law 5510
subst 5509 2643 5336 5358 5511
subst 5472 5473 5464 5508 5512
subst 5471 5323 5464 5513 5461
subst 5328 5467 5465 5470 5514
subst 5466 5324 5465 5515 5461
= 5310 4520
= 5309 1
* 500 2608
* 391 1570
= 5520 1
* 5 2643
* 17 5325
= 5523 70
refl 5522
law 5525
subst 5524 2643 5336 5358 5526
* 5476 17
* 5478 1
* 17 2495
= 5529 5530
spec 3275 500 3276
spec 5531 17 5532
* 3100 17
* 5499 127
= 5535 2612
refl 5534
law 5537
subst 5536 3100 5476 5502 5538
= 1 5535
* 5499 1
* 391 70
= 5541 5542
spec 5384 5 5385
spec 5543 17 5544
subst 5540 5534 5519 5545 5538
subst 5521 5534 5528 5539 5546
subst 5521 5528 5522 5533 5547
subst 5521 5522 5464 5527 5548
= 5309 2495
refl 5316
law 5551
subst 5550 69 2608 2615 5552
subst 5518 5519 5464 5549 5553
refl 5317
law 5555
subst 5517 5316 5464 5554 5556
subst 5322 5467 5465 5470 5557
subst 5322 5465 5324 5516 5558
subst 5322 5324 5319 5463 5559
mp 5320 5321 5560
intro 5561
mp 5314 5315 5562
intro 5563
mp 5308 1686 5564
intro 5565
gen 5566
mp 1310 1686 5567
intro 5568
dne 5569
mp 5299 1686 5570
intro 5571
gen 5572
mp 1313 1686 5573
intro 5574
dne 5575
mp 5291 1686 5576
intro 5577
gen 5578
mp 1363 1686 5579
intro 5580
dne 5581
intro 5582
intro 5583
gen 5584
gen 5585
gen 5586
gen 5587
mp 1370 5283 5588
intro 5589
spec 3836 1 1686
= 1340 1338
spec 3824 5 1686
+ 142 3092
= 1 5594
refl 1338
law 5596
subst 5595 1338 1340 1686 5597
mp 5592 5593 5598
intro 5599
mp 3826 5591 5600
intro 5601
mp 3838 1686 5602
intro 5603
gen 5604
mp 1343 1686 5605
intro 5606
dne 5607
mp 3829 1686 5608
intro 5609
gen 5610
mp 1346 1686 5611
intro 5612
dne 5613
intro 5614
gen 5615
gen 5616
gen 5617
mp 1360 5590 5618
intro 5619
= 4987 5284
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
= 5172 5292
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
+ 391 3862
= 5635 5301
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
* 555 5
+ 506 5643
* 555 1
+ 500 5645
= 5644 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
* 506 148
+ 391 5654
= 5655 5301
imp 5656 89
all 5657
imp 5658 89
spec 5651 150 1686
* 391 150
+ 500 5661
* 391 25
+ 142 5663
= 5662 5664
spec 5657 25 1686
= 5655 1
+ 500 5325
+ 5668 3841
* 506 142
+ 391 5670
* 506 17
+ 5671 5672
= 5673 1
+ 255 5499
+ 5675 3841
+ 500 2459
+ 5677 5672
= 5678 1
+ 3842 5499
+ 500 5672
+ 5681 2459
= 5682 1
+ 5292 5499
+ 255 3862
+ 5685 2459
= 5686 1
+ 5478 142
+ 5355 5688
* 506 150
+ 255 5690
= 1 5691
= 5691 1
+ 5355 5478
+ 142 5694
* 5 506
* 127 506
+ 5696 5697
+ 255 5698
= 5699 1
+ 142 5478
+ 5355 5701
+ 255 5697
+ 5696 5703
+ 5696 1
= 5704 5705
spec 5468 5478 5469
refl 5702
law 5708
subst 5706 5701 5688 5707 5709
+ 255 5705
+ 5696 4520
= 5711 5712
+ 500 8
+ 5 4525
= 5714 5715
all 5716
spec 34 142 1686
spec 5717 5355 5718
spec 5713 5478 5719
subst 5700 5702 5689 5710 5720
= 5691 4520
= 5690 1
* 391 42
+ 5 127
* 506 5725
= 5726 1
+ 2495 5499
+ 3862 2459
= 5729 1
+ 5355 5499
+ 5696 2459
= 5732 5705
* 1 506
= 3864 5734
spec 66 391 1686
spec 5735 17 5736
refl 5731
law 5738
subst 5733 5499 5478 5737 5739
+ 1 2459
= 5729 5741
spec 5735 1 5736
refl 5728
law 5744
subst 5742 2495 5355 5743 5745
subst 5730 5731 5694 5740 5746
* 506 8
+ 3862 3864
= 5748 5749
* 555 8
+ 5643 5645
= 5751 5752
all 5753
spec 74 391 1686
spec 5754 1 5755
spec 5750 17 5756
subst 5727 5728 5694 5747 5757
= 5690 3864
+ 1 127
= 128 5760
spec 15 17 1686
spec 5761 1 5762
refl 5663
law 5764
subst 5759 25 42 5763 5765
subst 5723 5724 5694 5758 5766
refl 5664
law 5768
subst 5722 5663 5694 5767 5769
subst 5693 5695 5689 5721 5770
subst 5692 5664 5689 5771 5769
+ 5355 142
+ 5773 5478
+ 5696 255
+ 5775 5697
= 5776 1
+ 5775 1
= 5778 5712
* 17 555
+ 5780 5
+ 5781 1
+ 5780 8
= 5782 5783
all 5784
spec 23 5355 1686
spec 5785 142 5786
spec 5779 5478 5787
subst 5777 5702 5689 5710 5788
+ 5773 5499
+ 5775 2459
= 5791 5778
refl 5790
law 5793
subst 5792 5499 5478 5737 5794
= 5686 5741
= 5685 1
+ 142 5355
spec 5468 5355 5469
= 5685 4520
refl 5292
law 5801
subst 5800 2495 5355 5743 5802
subst 5797 5798 5773 5799 5803
refl 5684
law 5805
subst 5796 5292 5773 5804 5806
subst 5687 5790 5774 5795 5807
subst 5687 5774 5689 5789 5808
subst 5687 5689 5664 5772 5809
= 5682 5741
refl 5680
law 5812
subst 5811 3842 5292 1686 5813
subst 5683 5684 5664 5810 5814
+ 5478 255
+ 5364 5816
= 1 5682
+ 5364 255
+ 5819 5478
* 17 506
+ 5821 500
+ 5822 5697
= 5823 1
+ 255 5478
+ 5364 5825
+ 500 5697
+ 5821 5827
+ 5821 1
= 5828 5829
+ 1 500
= 4525 5831
spec 15 255 1686
spec 5832 5478 5833
refl 5826
law 5835
subst 5830 5825 5816 5834 5836
+ 5822 1
+ 5821 4525
= 5838 5839
* 127 555
+ 5841 5
+ 5842 1
+ 5841 8
= 5843 5844
all 5845
spec 23 5364 1686
spec 5846 255 5847
spec 5840 5478 5848
subst 5824 5826 5817 5837 5849
+ 5819 5499
+ 5822 2459
= 5852 5838
refl 5851
law 5854
subst 5853 5499 5478 5737 5855
= 5681 1
+ 255 5364
spec 5832 5364 5833
= 5681 4525
spec 5735 5 5736
refl 3842
law 5862
subst 5860 3841 5364 5861 5863
subst 5857 5858 5819 5859 5864
subst 5811 3842 5819 5865 5813
subst 5683 5851 5820 5856 5866
subst 5683 5820 5817 5850 5867
subst 5818 5680 5817 5868 5813
+ 5816 5364
+ 5697 500
+ 5871 5821
= 5872 1
+ 5478 5819
+ 5697 5829
+ 5697 1
+ 5821 5876
= 5875 5877
* 142 555
+ 5879 8
+ 5879 1
+ 5 5881
= 5880 5882
all 5883
spec 34 5478 1686
spec 5884 5364 5885
spec 5878 255 5886
+ 5478 5858
+ 500 5821
+ 5697 5889
= 5890 5876
refl 5888
law 5892
subst 5891 5858 5819 5859 5893
+ 5871 1
+ 5697 4525
= 5895 5896
+ 5879 5
+ 5898 1
= 5899 5880
all 5900
spec 23 5478 1686
spec 5901 255 5902
spec 5897 5364 5903
subst 5873 5888 5874 5894 5904
subst 5873 5874 5817 5887 5905
+ 5816 3841
+ 5871 5672
= 5908 5895
refl 5907
law 5910
subst 5909 3841 5364 5861 5911
+ 1 5672
= 5678 5913
= 5677 1
= 5677 4525
refl 5675
law 5917
subst 5916 5499 5478 5737 5918
subst 5915 5825 5816 5834 5919
refl 5676
law 5921
subst 5914 5675 5816 5920 5922
subst 5679 5907 5870 5912 5923
subst 5679 5870 5817 5906 5924
subst 5679 5817 5680 5869 5925
subst 5679 5680 5664 5815 5926
= 5673 5913
refl 5669
law 5929
subst 5928 5668 5675 1686 5930
subst 5674 5676 5664 5927 5931
+ 5405 500
+ 5364 5933
= 1 5673
+ 5933 5364
* 142 506
+ 5937 391
+ 5938 5821
= 5939 1
+ 5364 500
+ 5405 5941
+ 5937 5829
+ 5937 1
+ 5821 5944
= 5943 5945
* 255 555
+ 5947 8
+ 5947 1
+ 5 5949
= 5948 5950
all 5951
spec 34 5405 1686
spec 5952 5364 5953
spec 5946 500 5954
+ 500 5364
+ 5405 5956
+ 391 5821
+ 5937 5958
= 5959 5944
+ 391 1
+ 1 391
= 5961 5962
spec 15 500 1686
spec 5963 5364 5964
refl 5957
law 5966
subst 5960 5956 5941 5965 5967
+ 5938 1
+ 5937 5961
= 5969 5970
+ 5947 5
+ 5972 1
= 5973 5948
all 5974
spec 23 5405 1686
spec 5975 500 5976
spec 5971 5364 5977
subst 5940 5957 5942 5968 5978
subst 5940 5942 5934 5955 5979
+ 5933 3841
+ 5938 5672
= 5982 5969
refl 5981
law 5984
subst 5983 3841 5364 5861 5985
= 5671 1
+ 500 5405
spec 5963 5405 5964
= 5671 5961
spec 5735 127 5736
refl 5668
law 5992
subst 5990 5325 5405 5991 5993
subst 5987 5988 5933 5989 5994
subst 5928 5668 5933 5995 5930
subst 5674 5981 5936 5986 5996
subst 5674 5936 5934 5980 5997
subst 5935 5669 5934 5998 5930
+ 5364 5405
+ 500 6000
+ 5821 5937
+ 391 6002
= 6003 1
+ 5364 5988
+ 391 5937
+ 5821 6006
= 6007 5829
refl 6005
law 6009
subst 6008 5988 5933 5989 6010
+ 391 5829
+ 5821 5961
= 6012 6013
+ 506 8
+ 506 1
+ 5 6016
= 6015 6017
all 6018
spec 34 500 1686
spec 6019 5364 6020
spec 6014 5405 6021
subst 6004 6005 5934 6011 6022
= 5655 5961
= 5654 1
* 391 5725
+ 17 142
* 506 6027
= 6028 1
+ 3841 5325
+ 5672 5670
= 6031 1
+ 5364 5325
+ 5821 5670
= 6034 5829
refl 6033
law 6036
subst 6035 5325 5405 5991 6037
+ 1 5670
= 6031 6039
refl 6030
law 6041
subst 6040 3841 5364 5861 6042
subst 6032 6033 6000 6038 6043
* 506 25
+ 5672 3864
= 6045 6046
spec 5754 5 5755
spec 6047 127 6048
subst 6029 6030 6000 6044 6049
= 5654 3864
spec 5344 5 5345
refl 5661
law 6053
subst 6051 150 5725 6052 6054
subst 6025 6026 6000 6050 6055
refl 5662
law 6057
subst 6024 5661 6000 6056 6058
subst 5667 6001 5934 6023 6059
subst 5667 5934 5669 5999 6060
subst 5667 5669 5664 5932 6061
mp 5665 5666 6062
intro 6063
mp 5659 5660 6064
intro 6065
mp 5653 1686 6066
intro 6067
gen 6068
mp 5295 1686 6069
intro 6070
dne 6071
mp 5642 1686 6072
intro 6073
gen 6074
mp 5298 1686 6075
intro 6076
dne 6077
mp 5634 1686 6078
intro 6079
gen 6080
mp 1310 1686 6081
intro 6082
dne 6083
mp 5627 1686 6084
intro 6085
gen 6086
mp 1313 1686 6087
intro 6088
dne 6089
intro 6090
intro 6091
gen 6092
gen 6093
gen 6094
gen 6095
mp 1336 5620 6096
intro 6097
+ 127 161
= 1339 6099
imp 6100 89
all 6101
imp 6102 89
= 1339 161
imp 6104 89
all 6105
imp 6106 89
+ 142 5
= 1306 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 2488
imp 3035 6113
= 2357 5
imp 6115 89
all 6116
imp 6117 89
= 2357 18
imp 6119 89
all 6120
imp 6121 89
imp 6122 2361
imp 6118 6123
all 6124
spec 1290 127 1686
spec 6125 17 6126
spec 6114 163 6127
= 163 163
spec 6105 5 1686
refl 163
law 6131
mp 6129 6130 6132
intro 6133
mp 6107 6128 6134
= 701 1292
spec 6101 1 1686
= 1337 1
= 1 6099
refl 1292
law 6140
subst 6139 1292 1293 1686 6141
+ 0 1337
= 1 6143
= 6143 1
+ 0 2612
spec 3 2612 1686
= 6143 2
refl 1293
law 6149
subst 6148 701 2612 3383 6150
subst 6145 6146 2612 6147 6151
subst 6144 1293 2612 6152 6150
subst 6138 2612 1293 6153 3383
subst 6138 1293 1292 6142 6154
mp 6136 6137 6155
intro 6156
mp 6103 6135 6157
mp 1364 1686 6158
intro 6159
gen 6160
mp 1296 1686 6161
intro 6162
dne 6163
mp 705 1686 6164
intro 6165
gen 6166
mp 1299 1686 6167
intro 6168
dne 6169
intro 6170
gen 6171
gen 6172
mp 1303 6098 6173
intro 6174
+ 5 17
= 701 6176
imp 6177 89
all 6178
imp 6179 89
= 1339 18
imp 6181 89
all 6182
imp 6183 89
imp 6184 3029
imp 2601 6185
= 1306 18
imp 6187 89
all 6188
imp 6189 89
imp 6190 3035
imp 2572 6191
all 6192
spec 1285 17 1686
spec 6193 1 6194
spec 6186 5 6195
mp 1171 6196 1686
spec 4130 1 4131
subst 3029 8 13 6198 1686
mp 6180 6197 6199
intro 6200
intro 6201
gen 6202
gen 6203
gen 6204
mp 1291 6175 6205
intro 6206
+ 127 17
= 1339 6208
imp 6209 89
all 6210
= 1306 127
imp 6212 89
all 6213
imp 6214 89
+ 142 127
+ 6216 1
= 6217 142
imp 6218 89
all 6219
imp 6220 89
spec 102 142 1686
subst 6118 0 17 4869 6222
intro 6223
= 128 0
imp 6225 89
all 6226
imp 6227 89
spec 1190 17 1686
+ 127 142
+ 6230 1
+ 0 142
= 6231 6232
imp 6233 89
all 6234
imp 6235 89
+ 6108 1
+ 0 5
= 6237 6238
imp 6239 89
all 6240
imp 6241 89
= 143 0
imp 6243 89
all 6244
imp 6245 89
imp 6242 6246
+ 856 1
= 6248 18
imp 6249 89
all 6250
imp 6251 89
= 4520 17
imp 6253 89
all 6254
imp 6255 89
imp 6252 6256
all 6257
spec 181 17 1686
spec 6258 0 6259
spec 6247 127 6260
= 6217 6232
imp 6262 89
all 6263
imp 6264 89
= 6231 6216
imp 6266 89
all 6267
imp 6268 89
+ 142 255
+ 6270 1
+ 255 142
= 6271 6272
imp 6273 89
all 6274
imp 6275 89
+ 6272 1
= 6277 5
imp 6278 89
all 6279
imp 6280 89
= 6271 5
imp 6282 89
all 6283
imp 6284 89
imp 6281 6285
imp 6276 6286
+ 0 127
+ 255 500
+ 6289 1
= 6290 17
imp 6291 89
all 6292
imp 6293 89
= 6290 5
imp 6295 89
all 6296
imp 6297 89
imp 123 6298
imp 6294 6299
all 6300
+ 17 127
spec 140 6302 1686
spec 6301 6208 6303
spec 6287 6288 6304
= 6302 6208
= 6230 1
imp 6307 6285
spec 125 6302 1686
spec 6308 6208 6309
= 1 6216
spec 5344 17 5345
refl 6208
law 6313
subst 6311 6208 6302 6312 6314
mp 6306 6310 6315
mp 6269 6305 6316
= 143 6232
imp 6318 89
all 6319
imp 6320 89
= 6277 255
imp 6322 89
all 6323
imp 6324 89
= 4520 5
imp 6326 89
all 6327
imp 6328 89
imp 6329 6281
imp 6325 6330
+ 500 255
+ 6332 1
= 6333 17
imp 6334 89
all 6335
imp 6336 89
= 6333 5
imp 6338 89
all 6339
imp 6340 89
imp 123 6341
imp 6337 6342
all 6343
spec 140 6208 1686
spec 6344 127 6345
spec 6331 6288 6346
mp 6221 6347 1686
= 127 6288
= 142 1
imp 6350 6329
spec 125 127 1686
spec 6351 6288 6352
= 1 6232
spec 3 127 1686
refl 6288
law 6356
subst 6354 6288 127 6355 6357
mp 6349 6353 6358
mp 6321 6348 6359
mp 6265 6317 6360
mp 6236 6261 6361
mp 6228 6229 6362
mp 1216 6224 6363
intro 6364
= 4275 142
imp 6366 89
all 6367
imp 6368 89
= 6217 1304
imp 6370 89
all 6371
imp 6372 89
= 6277 2643
imp 6374 89
all 6375
imp 6376 89
+ 2643 1
= 6378 5
imp 6379 89
all 6380
imp 6381 89
imp 6382 6281
imp 6377 6383
spec 6344 1339 6345
spec 6384 127 6385
= 6208 1339
= 6216 1
imp 6388 6281
spec 125 6208 1686
spec 6389 1339 6390
= 1 1304
refl 1339
law 6393
subst 6392 1339 6208 1686 6394
mp 6387 6391 6395
mp 6373 6386 6396
= 4058 142
imp 6398 89
all 6399
imp 6400 89
= 4275 3092
imp 6402 89
all 6403
imp 6404 89
* 500 127
= 6378 6406
imp 6407 89
all 6408
imp 6409 89
+ 6406 1
= 6411 5
imp 6412 89
all 6413
imp 6414 89
imp 6415 6382
imp 6410 6416
+ 5325 1
= 6418 17
imp 6419 89
all 6420
imp 6421 89
= 6418 5
imp 6423 89
all 6424
imp 6425 89
imp 123 6426
imp 6422 6427
all 6428
spec 140 1339 1686
spec 6429 1337 6430
spec 6417 127 6431
= 4520 255
imp 6433 89
all 6434
imp 6435 89
= 4525 500
imp 6437 89
all 6438
imp 6439 89
= 6378 3100
imp 6441 89
all 6442
imp 6443 89
imp 123 6444
imp 6440 6445
= 5961 391
imp 6447 89
all 6448
imp 6449 89
+ 5499 1
= 6451 3841
imp 6452 89
all 6453
imp 6454 89
imp 123 6455
imp 6450 6456
all 6457
= 6016 127
imp 6459 89
all 6460
imp 6461 89
+ 5672 1
= 6463 163
imp 6464 89
all 6465
imp 6466 89
imp 123 6467
imp 6462 6468
all 6469
all 6470
spec 172 142 1686
spec 6471 142 6472
spec 6458 1 6473
spec 6446 5 6474
spec 107 142 1686
mp 6436 6475 6476
imp 735 727
spec 221 5 1686
spec 6478 1 6479
mp 215 6480 1686
mp 219 6477 6481
mp 6405 6432 6482
= 1337 127
= 3092 1
imp 6485 6415
spec 125 1337 1686
spec 6486 127 6487
mp 6484 6488 1686
mp 6401 6483 6489
mp 6369 6397 6490
mp 6221 6365 6491
mp 6215 1686 6492
intro 6493
= 2357 142
imp 6495 89
all 6496
imp 6497 89
spec 6496 1 1686
= 3822 6216
+ 1 3100
= 6501 4653
= 3100 142
imp 6502 6503
+ 1 5499
= 6505 13
= 5499 5
imp 6506 6507
all 6508
spec 46 1306 1686
spec 6509 127 6510
spec 6504 142 6511
= 4987 1
+ 3092 1306
+ 6406 3100
= 6515 1
* 255 25
* 500 150
= 6518 1
= 6518 2357
refl 6517
law 6521
subst 6520 25 5 1686 6522
subst 6519 1304 6216 1686 6523
= 1 6518
* 500 128
+ 6406 2357
= 6526 6527
* 391 8
+ 3841 2495
= 6529 6530
all 6531
spec 74 255 1686
spec 6532 17 6533
spec 6528 1 6534
subst 6525 6517 6514 6535 6522
subst 6516 6517 6216 6524 6536
= 4987 6501
= 1 6406
refl 3092
law 6540
subst 6539 3092 142 1686 6541
refl 3822
law 6543
subst 6538 142 3092 6542 6544
subst 6513 6514 6216 6537 6545
mp 6500 6512 6546
mp 6212 6499 6547
intro 6548
mp 6498 1686 6549
intro 6550
gen 6551
mp 122 1686 6552
intro 6553
dne 6554
mp 6215 1686 6555
intro 6556
mp 215 6494 6557
intro 6558
dne 6559
mp 6215 1686 6560
intro 6561
gen 6562
mp 6211 1686 6563
intro 6564
dne 6565
mp 2601 1686 6566
intro 6567
gen 6568
mp 704 1686 6569
intro 6570
dne 6571
intro 6572
intro 6573
gen 6574
gen 6575
gen 6576
mp 1286 6207 6577
intro 6578
mp 1261 1686 1686
intro 6580
intro 6581
mp 1263 1686 6582
intro 6583
dne 6584
mp 731 1686 1686
intro 6586
intro 6587
mp 1260 6585 6588
intro 6589
dne 6590
mp 731 1686 6591
mp 1263 1686 5038
intro 6593
dne 6594
mp 399 1686 6595
imp 606 399
imp 602 6597
all 6598
imp 6599 89
imp 2663 6600
imp 6601 89
imp 6602 89
imp 2882 6603
mp 6602 1686 1686
intro 6605
intro 6606
mp 6604 1686 6607
intro 6608
dne 6609
mp 6599 1686 1686
intro 6611
intro 6612
mp 6601 6610 6613
intro 6614
dne 6615
spec 6598 1 6616
mp 606 6617 1686
mp 399 6618 1686
intro 6619
intro 6620
gen 6621
mp 1267 6596 6622
intro 6623
mp 1270 6592 6624
intro 6625
intro 6626
gen 6627
gen 6628
gen 6629
mp 1277 6579 6630
intro 6631
imp 1230 89
all 6633
imp 6634 89
imp 4050 89
all 6636
imp 6637 89
spec 6636 1 1686
imp 1406 4050
imp 1447 4082
all 6641
imp 4178 4109
all 6643
all 6644
spec 1234 127 1686
spec 6645 17 6646
spec 6642 5 6647
spec 6640 1 6648
mp 1206 6649 1686
mp 1230 6639 6650
intro 6651
mp 6638 1686 6652
intro 6653
gen 6654
mp 1208 1686 6655
intro 6656
dne 6657
mp 6635 1686 6658
intro 6659
gen 6660
mp 1211 4767 6661
intro 6662
dne 6663
mp 1253 1686 6664
intro 6665
= 5 5
imp 206 6667
+ 59 17
= 6669 17
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 201 6674
imp 6675 89
imp 692 6676
imp 6677 89
imp 6668 6678
imp 6679 89
spec 1251 5 1686
intro 2246
mp 6668 1686 6682
mp 6677 6683 4836
intro 6684
mp 6680 6681 6685
intro 6686
mp 1253 1686 6687
intro 6688
mp 207 6666 6689
intro 6690
dne 6691
gen 6692
gen 6693
mp 1255 6632 6694
intro 6695
mp 1218 1686 4873
mp 819 1686 4864
spec 1221 5 1686
mp 1205 1686 4193
intro 6700
dne 6701
mp 1203 6699 6702
intro 6703
mp 1223 6698 6704
intro 6705
intro 6706
mp 1227 6697 6707
intro 6708
intro 6709
gen 6710
gen 6711
gen 6712
gen 6713
mp 1235 6696 6714
intro 6715
spec 746 1 1686
mp 692 6717 1686
imp 3957 89
all 6719
imp 6720 89
imp 3970 89
all 6722
imp 6723 89
subst 1237 5 208 1686 2246
= 7 183
imp 6726 89
all 6727
imp 6728 89
+ 4558 5
= 6730 142
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6737 89
all 6738
spec 487 1 1686
spec 486 17 6740
+ 4570 1
= 6742 255
imp 6743 89
imp 3577 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
= 7 256
imp 6753 89
all 6754
imp 6755 89
+ 261 1
= 6757 500
imp 6758 89
imp 6756 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
spec 6765 1 1686
imp 280 6732
imp 6769 89
spec 6747 5 1686
mp 280 1686 1686
mp 6731 6772 1686
intro 6773
mp 6770 6771 6774
intro 6775
mp 6749 6768 6776
intro 6777
mp 6767 1686 6778
intro 6779
gen 6780
mp 6733 1686 6781
intro 6782
dne 6783
intro 6784
mp 6734 1686 1686
intro 6786
intro 6787
mp 6736 1686 6788
intro 6789
dne 6790
mp 6734 6785 6791
intro 6792
mp 6729 1686 1686
intro 6794
intro 6795
mp 6736 1686 6796
intro 6797
dne 6798
mp 6729 6793 6799
intro 6800
mp 6737 6801 1686
mp 6752 1686 6802
intro 6803
gen 6804
mp 6739 6741 6805
intro 6806
dne 6807
subst 6724 208 5 6725 6808
mp 6721 1686 6809
intro 6810
gen 6811
mp 211 6718 6812
intro 6813
dne 6814
intro 6815
gen 6816
gen 6817
mp 1215 6716 6818
intro 6819
mp 102 1686 3211
spec 92 1 1686
mp 92 1686 6822
intro 1687
gen 6824
mp 1194 6823 6825
intro 6826
mp 1197 6821 6827
intro 6828
gen 6829
mp 1201 6820 6830
intro 6831
spec 229 1 1686
spec 228 0 6833
mp 1189 6834 1686
mp 112 6835 4761
intro 6836
gen 6837
mp 1191 6832 6838
intro 6839
imp 3035 1167
imp 4986 6841
spec 1175 1 1686
spec 1174 127 6843
spec 6842 17 6844
mp 606 6845 1686
mp 1364 6846 1686
mp 399 2625 6847
mp 731 6848 1686
intro 6849
intro 6850
gen 6851
intro 6852
intro 6853
gen 6854
gen 6855
gen 6856
mp 1186 6840 6857
intro 6858
= 3388 17
spec 6213 59 1686
* 255 69
= 6862 1
* 3092 5
= 6864 1
= 6864 64
refl 3139
law 6867
subst 6866 1337 127 1686 6868
subst 6865 701 17 1686 6869
= 1 6864
* 255 70
= 3093 6872
* 3100 1
* 500 59
= 6874 6875
all 6876
spec 86 142 1686
spec 6877 5 6878
spec 6873 1 6879
subst 6871 3139 3388 6880 6868
subst 6863 3139 17 6870 6881
mp 6860 6861 6882
intro 6883
mp 6215 1686 6884
intro 6885
gen 6886
mp 704 1686 6887
intro 6888
dne 6889
mp 2601 1686 6890
intro 6891
gen 6892
mp 704 1686 6893
intro 6894
dne 6895
intro 6896
intro 6897
gen 6898
gen 6899
gen 6900
mp 1176 6859 6901
intro 6902
+ 523 1
= 6904 1125
imp 6905 89
all 6906
imp 6907 89
+ 1130 253
= 17 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
imp 6916 89
imp 1122 6917
imp 6918 89
imp 6919 89
imp 386 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
= 254 1987
imp 6929 89
all 6930
imp 6931 89
+ 1992 142
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 2060 6941
imp 6942 89
imp 6943 89
imp 386 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 2071 119
imp 6952 6953
= 254 2140
imp 6955 89
all 6956
imp 6957 89
+ 2145 142
= 17 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 6966 89
imp 2137 6967
imp 6968 89
imp 6969 89
imp 386 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 2165 119
imp 6978 6979
all 6980
imp 2194 587
imp 6982 89
imp 6983 89
imp 386 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 119
imp 2205 6993
all 6994
all 6995
spec 654 127 1686
spec 6996 183 6997
spec 6981 1 6998
spec 6954 6 6999
mp 1150 7000 1686
imp 2060 2411
imp 7002 89
imp 7003 89
imp 386 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 2074 7012
imp 2530 7013
imp 983 2099
all 7015
all 7016
imp 7017 1059
imp 7018 89
imp 7019 89
imp 386 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 505 2099
all 7029
all 7030
imp 7031 1093
imp 7032 89
imp 7033 89
imp 386 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 403 7042
imp 7028 7043
all 7044
spec 1108 127 1686
spec 7045 17 7046
spec 7014 5 7047
mp 649 7048 1686
mp 609 7049 1686
mp 6928 7001 7050
intro 7051
mp 1152 1686 7052
spec 6954 5 6999
mp 1150 7054 1686
imp 2076 2071
imp 2530 7056
imp 7031 539
imp 7058 89
imp 7059 89
imp 386 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 423 7068
imp 7028 7069
all 7070
spec 1077 127 1686
spec 7071 17 7072
spec 7057 5 7073
mp 649 7074 1686
mp 611 7075 1686
mp 2023 7055 7076
intro 7077
mp 1154 7053 7078
intro 7079
intro 7080
intro 7081
gen 7082
gen 7083
gen 7084
gen 7085
mp 1163 6903 7086
intro 7087
imp 550 89
all 7089
imp 7090 89
imp 1112 7091
all 7092
imp 468 89
all 7094
imp 7095 89
ind 1112
spec 7094 0 1686
spec 683 1 1686
mp 683 7098 7099
intro 7100
mp 7096 7097 7101
imp 1150 89
all 7103
imp 7104 89
spec 7103 1 1686
imp 611 1150
imp 598 7107
imp 505 1844
all 7109
all 7110
imp 7111 539
imp 7112 89
imp 7113 89
imp 386 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 663 7122
imp 1901 7123
all 7124
spec 1077 17 1686
spec 7125 5 7126
spec 7108 1 7127
mp 1070 7128 1686
mp 1073 7129 1686
mp 550 7106 7130
intro 7131
mp 7105 1686 7132
intro 7133
spec 7103 208 1686
= 1080 1125
imp 7136 89
all 7137
imp 7138 89
+ 1130 276
= 17 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7139 7145
imp 7146 89
imp 7147 89
imp 1122 7148
imp 7149 89
imp 7150 89
imp 386 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 609 7159
imp 598 7160
imp 7111 1093
imp 7162 89
imp 7163 89
imp 386 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 661 7172
imp 1901 7173
all 7174
spec 1108 17 1686
spec 7175 5 7176
spec 7161 1 7177
mp 1070 7178 1686
mp 1072 7179 1686
mp 1104 7135 7180
intro 7181
mp 7105 1686 7182
intro 7183
mp 1073 7134 7184
intro 7185
dne 7186
mp 7105 1686 7187
intro 7188
gen 7189
mp 1111 1686 7190
intro 7191
dne 7192
intro 7193
gen 7194
mp 7093 7102 7195
gen 7196
mp 1114 7088 7197
intro 7198
+ 1123 1
= 7200 1987
imp 7201 89
all 7202
imp 7203 89
+ 1992 256
= 17 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
imp 7212 89
imp 2060 7213
imp 7214 89
imp 7215 89
imp 386 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
= 7 781
imp 7225 89
all 7226
imp 7227 89
* 1 781
+ 7229 5
= 500 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7228 7235
imp 7236 89
imp 7237 322
imp 1966 7238
all 7239
all 7240
imp 7241 89
imp 7212 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 903 322
imp 2134 7250
all 7251
all 7252
imp 7253 89
imp 2153 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
= 555 991
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 989 7267
imp 7268 89
imp 7269 322
imp 983 7270
all 7271
all 7272
imp 7273 89
imp 979 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
all 7282
all 7283
spec 1014 5 1686
spec 7284 1 7285
spec 1012 276 7286
spec 7262 183 7287
+ 1985 1
= 7289 2140
imp 7290 89
all 7291
imp 7292 89
+ 2145 501
= 17 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7293 7299
imp 7300 89
imp 7301 89
imp 2137 7302
imp 7303 89
imp 7304 89
imp 386 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
s 1831
= 184 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 2191
all 7319
all 7320
+ 2138 1
s 1962
* 7323 5
s 7324
= 7322 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 1115
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
imp 7338 89
imp 7321 7339
imp 7340 89
imp 7341 89
imp 386 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 510 2640
all 7351
imp 7352 7212
imp 7352 89
= 4565 1987
imp 7355 89
all 7356
imp 7357 89
+ 1992 255
= 17 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
imp 7354 7366
imp 7367 89
imp 7353 7368
imp 7369 89
= 127 379
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 377 7375
imp 7376 89
= 255 315
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 313 7382
imp 7383 89
= 255 414
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 412 7389
imp 7390 89
imp 2092 7391
= 255 428
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 427 7397
imp 7398 89
imp 2094 7399
imp 7400 89
imp 7392 7401
imp 7402 89
imp 7384 7403
imp 2134 7404
all 7405
all 7406
= 127 7294
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7293 7412
imp 7413 89
imp 7414 89
imp 7407 7415
imp 7416 89
imp 7417 89
imp 7377 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
spec 7348 5 1686
spec 7421 1 1686
* 51 127
s 7426
= 371 7427
imp 7428 89
all 7429
imp 7430 89
* 1 7427
+ 7432 0
= 142 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7431 7438
imp 7439 89
= 371 501
imp 7441 89
all 7442
imp 7443 89
= 371 1115
imp 7445 89
all 7446
imp 7447 89
* 51 142
s 7449
= 7 7450
imp 7451 89
all 7452
imp 7453 89
* 1 7450
+ 7455 5
= 255 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7454 7461
imp 7462 89
* 51 17
s 7464
= 7 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 5
= 127 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
imp 7463 7478
imp 7448 7479
spec 7240 0 1686
spec 7480 0 7481
spec 475 255 1686
mp 7444 7482 7483
mp 7440 7484 1686
mp 386 1686 7485
= 5 391
imp 7487 89
* 406 255
s 7489
= 405 7490
imp 7491 89
all 7492
imp 7493 89
* 1 7490
+ 7495 6
= 500 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7494 7501
imp 7502 89
+ 406 1
= 7504 1962
imp 7505 89
all 7506
imp 7507 89
= 1080 2130
imp 7509 89
all 7510
imp 7511 89
* 1079 500
s 7513
= 7 7514
imp 7515 89
all 7516
imp 7517 89
* 1 7514
+ 7519 5
= 391 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7518 7525
imp 7526 89
* 1079 142
s 7528
= 7 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 5
= 255 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
imp 7527 7542
imp 7512 7543
imp 998 7237
imp 7318 7545
all 7546
spec 7547 6 1686
spec 7544 208 7548
= 1080 6
imp 7550 89
all 7551
imp 7552 89
imp 3593 7553
spec 190 6 1686
spec 7554 391 7555
mp 2027 7556 1686
mp 7508 7549 7557
imp 1837 7503
= 7 7490
imp 7560 89
all 7561
imp 7562 89
+ 7495 5
= 500 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
imp 1839 7571
imp 7572 89
imp 7559 7573
* 276 500
s 7575
= 7 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 5
= 391 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
imp 2090 607
all 7590
= 405 7514
imp 7592 89
all 7593
imp 7594 89
+ 7519 6
= 391 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7595 7601
imp 7602 89
imp 7591 7603
imp 7591 89
imp 7605 7527
imp 7606 89
imp 7604 7607
imp 7608 89
imp 7589 7609
imp 4338 7610
= 184 1831
imp 7612 89
all 7613
imp 7614 89
* 406 391
s 7616
= 405 7617
imp 7618 89
all 7619
imp 7620 89
* 1 7617
+ 7622 6
= 506 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7621 7628
imp 7629 89
imp 2184 7630
= 7 7617
imp 7632 89
all 7633
imp 7634 89
+ 7622 5
= 506 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 2186 7643
imp 7644 89
imp 7631 7645
imp 7646 89
imp 998 7647
imp 7615 7648
all 7649
spec 7650 5 1686
spec 7611 1 7651
mp 2027 7652 1686
all 7547
s 1967
= 184 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 1031
all 7660
all 7661
= 444 2130
imp 7663 89
all 7664
imp 7665 89
imp 363 7589
imp 7666 7667
imp 7662 7668
s 2178
= 184 7670
imp 7671 89
all 7672
imp 7673 89
* 183 555
s 7675
= 7 7676
imp 7677 89
all 7678
imp 7679 89
* 1 7676
+ 7681 5
= 1831 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7680 7687
imp 7688 89
imp 7689 998
imp 7674 7690
all 7691
all 7692
imp 7237 998
imp 7318 7694
imp 7693 7695
all 7696
* 183 1831
s 7698
= 7 7699
imp 7700 89
all 7701
imp 7702 89
* 1 7699
+ 7704 5
= 1967 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7703 7710
imp 7711 89
imp 7712 1030
imp 888 7713
all 7714
all 7715
imp 903 1030
imp 1038 7717
imp 7716 7718
all 7719
all 7720
* 183 1967
s 7722
= 7 7723
imp 7724 89
all 7725
imp 7726 89
* 1 7723
+ 7728 5
= 2178 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7727 7734
imp 7735 89
= 1831 896
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 894 7741
imp 7742 89
imp 7736 7743
imp 888 7744
all 7745
all 7746
= 506 944
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 942 7752
imp 7753 89
imp 7754 7689
imp 1038 7755
imp 7747 7756
all 7757
all 7758
all 7759
* 183 2178
s 7761
= 7 7762
imp 7763 89
all 7764
imp 7765 89
v n13
* 1 7762
+ 7768 5
= 7767 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7766 7774
imp 7775 89
imp 7776 903
imp 888 7777
all 7778
all 7779
imp 1045 7712
imp 1038 7781
imp 7780 7782
all 7783
all 7784
all 7785
all 7786
v n14
= 7788 1023
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 1021 7793
imp 7794 89
imp 7795 903
imp 888 7796
all 7797
all 7798
= 2178 896
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 894 7804
imp 7805 89
imp 1045 7806
imp 1038 7807
imp 7799 7808
all 7809
all 7810
all 7811
all 7812
all 7813
spec 1054 255 1686
spec 7814 142 7815
spec 7787 127 7816
spec 7760 17 7817
spec 7721 1115 7818
spec 7697 5 7819
spec 7669 1 7820
mp 7654 7821 1686
mp 1966 7822 1686
mp 322 7823 1686
mp 7237 7653 7824
mp 7559 1686 1686
intro 7826
intro 7827
mp 7574 7825 7828
intro 7829
dne 7830
mp 1837 7831 1686
mp 7503 7558 7832
intro 7833
mp 1838 1686 7834
spec 7544 1 7548
mp 7508 7836 7557
mp 7572 1686 1686
intro 7838
intro 7839
mp 7574 7825 7840
intro 7841
dne 7842
mp 1839 7843 1686
mp 7571 7837 7844
intro 7845
mp 1840 7835 7846
intro 7847
intro 7848
= 25 506
imp 7850 89
all 7851
imp 7852 89
imp 1450 3593
imp 136 7854
spec 225 5 1686
spec 7855 391 7856
= 444 6
imp 7858 89
all 7859
imp 7860 89
imp 7861 136
spec 715 5 1686
spec 7862 391 7863
mp 1966 7864 1686
mp 7853 7857 7865
mp 7488 7866 1686
mp 2027 7849 7867
mp 1843 1686 7868
intro 7869
imp 2090 1177
all 7871
* 404 142
s 7873
= 7504 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 183
= 255 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
imp 7872 7887
imp 7872 89
= 184 7874
imp 7890 89
all 7891
imp 7892 89
+ 7879 17
= 255 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 7893 7899
imp 7900 89
imp 7889 7901
imp 7902 89
imp 7888 7903
imp 7904 89
subst 1237 5 391 1686 2246
imp 1835 400
imp 2090 7907
all 7908
s 2130
* 7910 142
s 7911
= 405 7912
imp 7913 89
all 7914
imp 7915 89
* 1 7912
+ 7917 6
= 255 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7916 7923
imp 7924 89
imp 7909 7925
imp 7909 89
= 7 7912
imp 7928 89
all 7929
imp 7930 89
+ 7917 5
= 255 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7931 7937
imp 7938 89
imp 7927 7939
imp 7940 89
imp 7926 7941
imp 7942 89
* 1962 127
s 7944
= 7 7945
imp 7946 89
all 7947
imp 7948 89
* 1 7945
+ 7950 5
= 142 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7949 7956
imp 7957 89
= 4631 7945
imp 7959 89
all 7960
imp 7961 89
+ 7950 391
= 142 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7962 7968
imp 7969 89
+ 1962 1
* 2130 142
s 7972
= 7971 7973
imp 7974 89
all 7975
imp 7976 89
* 1 7973
+ 7978 506
= 255 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7977 7984
imp 7985 89
= 7 7973
imp 7987 89
all 7988
imp 7989 89
+ 7978 5
= 255 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7990 7996
imp 7997 89
imp 7998 4664
imp 7986 7999
* 7314 255
s 8001
= 184 8002
imp 8003 89
all 8004
imp 8005 89
* 1 8002
+ 8007 17
= 500 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8006 8013
imp 8014 89
= 7 8002
imp 8016 89
all 8017
imp 8018 89
+ 8007 5
= 500 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8019 8025
imp 8026 89
imp 8027 119
imp 8015 8028
all 8029
= 184 7576
imp 8031 89
all 8032
imp 8033 89
+ 7581 17
= 391 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8034 8040
imp 8041 89
imp 7589 119
imp 8042 8043
all 8044
all 8045
= 506 344
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 342 8051
imp 8052 89
= 506 356
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 355 8058
imp 8059 89
imp 8060 119
imp 8053 8061
all 8062
all 8063
all 8064
spec 369 127 1686
spec 8065 17 8066
spec 8046 391 8067
spec 8030 500 8068
spec 8000 1 8069
* 1962 255
s 8071
= 4631 8072
imp 8073 89
all 8074
imp 8075 89
* 1 8072
+ 8077 391
= 500 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8076 8083
imp 8084 89
= 7971 1962
imp 8086 89
all 8087
imp 8088 89
+ 2130 1
= 8090 2130
imp 8091 89
all 8092
imp 8093 89
* 2130 500
s 8095
= 7 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 5
= 391 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
imp 8109 7998
imp 8094 8110
spec 7547 391 1686
spec 8111 500 8112
spec 107 1115 1686
mp 8089 8113 8114
mp 8085 8115 1686
mp 7970 8070 8116
= 184 821
imp 8118 89
all 8119
imp 8120 89
* 1 821
+ 8122 17
= 255 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
subst 8130 5 391 1686 1686
mp 7958 8117 8131
subst 7943 500 1 8132 1686
subst 7905 391 5 7906 8133
mp 1843 1686 8134
intro 8135
mp 7488 7870 8136
intro 8137
dne 8138
intro 8139
intro 8140
gen 8141
gen 8142
mp 2060 1686 8143
mp 7212 8144 1686
intro 8145
mp 7215 7486 8146
intro 8147
mp 7218 7425 8148
intro 8149
mp 7423 7424 8150
intro 8151
intro 8152
mp 7353 1686 1687
mp 7352 1686 1686
intro 8155
dne 8156
intro 8157
mp 7367 8154 8158
intro 8159
mp 7370 8153 8160
intro 8161
mp 7241 1686 1686
intro 8163
intro 8164
mp 7243 1686 8165
intro 8166
dne 8167
mp 7241 8162 8168
intro 8169
mp 7212 1686 1686
intro 8171
intro 8172
mp 7243 1686 8173
intro 8174
dne 8175
mp 7212 8170 8176
intro 8177
mp 7244 8178 1686
mp 7350 1686 8179
intro 8180
gen 8181
mp 7246 1686 8182
intro 8183
dne 8184
mp 7313 1686 8185
intro 8186
gen 8187
mp 7249 7288 8188
intro 8189
dne 8190
intro 8191
mp 979 1686 1686
intro 8193
intro 8194
mp 1060 1686 8195
intro 8196
dne 8197
mp 979 8192 8198
intro 8199
mp 1058 1686 1686
intro 8201
intro 8202
mp 1060 1686 8203
intro 8204
dne 8205
mp 1058 8200 8206
intro 8207
mp 1061 1686 1686
intro 8209
intro 8210
mp 1063 1686 8211
intro 8212
dne 8213
mp 1061 8208 8214
intro 8215
mp 386 1686 1686
intro 8217
intro 8218
mp 1063 1686 8219
intro 8220
dne 8221
mp 386 8216 8222
intro 8223
mp 1064 8224 1686
mp 7224 1686 8225
intro 8226
gen 8227
mp 1066 1686 8228
intro 8229
dne 8230
mp 6928 1686 8231
intro 8232
gen 8233
mp 1069 1686 8234
intro 8235
dne 8236
intro 8237
intro 8238
gen 8239
gen 8240
gen 8241
mp 1109 7199 8242
intro 8243
imp 7366 89
imp 2060 8245
imp 8246 89
imp 8247 89
imp 386 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 7366 7242
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
spec 7262 17 7287
= 4618 2140
imp 8265 89
all 8266
imp 8267 89
+ 2145 500
= 17 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
imp 8268 8274
imp 8275 89
imp 8276 89
imp 2137 8277
imp 8278 89
imp 8279 89
imp 386 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
= 4631 7325
imp 8289 89
all 8290
imp 8291 89
+ 7330 391
= 17 8293
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 8292 8298
imp 8299 89
imp 8300 89
imp 7321 8301
imp 8302 89
imp 8303 89
imp 386 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
= 127 8269
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8268 8317
imp 8318 89
imp 8319 89
imp 7407 8320
imp 8321 89
imp 8322 89
imp 7377 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
spec 8310 5 1686
spec 8326 1 1686
mp 7366 8144 1686
intro 8331
mp 8247 7486 8332
intro 8333
mp 8250 8330 8334
intro 8335
mp 8328 8329 8336
intro 8337
intro 8338
mp 7353 1686 8158
mp 7367 8340 1687
intro 8341
mp 7370 8339 8342
intro 8343
mp 8257 1686 8165
intro 8345
dne 8346
mp 7241 8344 8347
intro 8348
mp 7366 1686 1686
intro 8350
intro 8351
mp 8257 1686 8352
intro 8353
dne 8354
mp 7366 8349 8355
intro 8356
mp 8258 8357 1686
mp 8312 1686 8358
intro 8359
gen 8360
mp 8260 1686 8361
intro 8362
dne 8363
mp 8288 1686 8364
intro 8365
gen 8366
mp 8263 8264 8367
intro 8368
dne 8369
intro 8370
mp 979 8371 8198
intro 8372
mp 1058 8373 8206
intro 8374
mp 1061 8375 8214
intro 8376
mp 386 8377 8222
intro 8378
mp 1064 8379 1686
mp 8256 1686 8380
intro 8381
gen 8382
mp 1066 1686 8383
intro 8384
dne 8385
mp 2023 1686 8386
intro 8387
gen 8388
mp 1069 1686 8389
intro 8390
dne 8391
intro 8392
intro 8393
gen 8394
gen 8395
gen 8396
mp 1078 8244 8397
intro 8398
* 276 391
s 8400
= 7 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 5
= 506 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
imp 8414 89
all 8415
imp 1030 89
all 8417
imp 8418 89
= 1831 315
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 313 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
all 8429
spec 498 500 1686
spec 8430 255 8431
spec 8419 5 8432
= 184 8401
imp 8434 89
all 8435
imp 8436 89
+ 8406 17
= 506 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8437 8443
imp 8444 89
* 253 506
s 8446
= 7 8447
imp 8448 89
all 8449
imp 8450 89
* 1 8447
+ 8452 5
= 555 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8451 8458
imp 8459 89
= 184 784
imp 8461 89
all 8462
imp 8463 89
* 1 784
+ 8465 17
= 500 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8464 8471
imp 8472 89
= 7 784
imp 8474 89
all 8475
imp 8476 89
+ 8465 5
= 500 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8477 8483
imp 8484 89
* 253 500
s 8486
= 184 8487
imp 8488 89
all 8489
imp 8490 89
* 1 8487
+ 8492 17
= 391 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8491 8498
imp 8499 89
= 7 8487
imp 8501 89
all 8502
imp 8503 89
+ 8492 5
= 391 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8504 8510
imp 8511 89
imp 8512 119
imp 8500 8513
* 256 391
s 8515
= 184 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 17
= 506 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
= 7 8516
imp 8530 89
all 8531
imp 8532 89
+ 8521 5
= 506 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8533 8539
imp 8540 89
imp 8541 119
imp 8529 8542
all 8543
* 276 506
s 8545
= 184 8546
imp 8547 89
all 8548
imp 8549 89
* 1 8546
+ 8551 17
= 555 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8550 8557
imp 8558 89
= 7 8546
imp 8560 89
all 8561
imp 8562 89
+ 8551 5
= 555 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8563 8569
imp 8570 89
imp 8571 119
imp 8559 8572
all 8573
all 8574
= 1831 344
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 342 8580
imp 8581 89
= 1831 356
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 355 8587
imp 8588 89
imp 8589 119
imp 8582 8590
all 8591
all 8592
all 8593
spec 369 255 1686
spec 8594 142 8595
spec 8575 17 8596
spec 8544 1 8597
spec 8514 5 8598
= 444 142
imp 8600 89
all 8601
imp 8602 89
= 254 255
imp 8604 89
all 8605
imp 8606 89
imp 8460 8512
imp 8607 8608
imp 983 7690
all 8610
spec 8611 17 1686
spec 8609 1 8612
mp 8603 8613 1686
mp 8414 8614 1686
mp 8485 8599 8615
mp 8473 8616 1686
subst 8460 1 5 8617 1686
mp 8445 1686 8618
intro 8619
gen 8620
mp 8416 8433 8621
intro 8622
dne 8623
intro 8624
intro 8625
intro 8626
gen 8627
gen 8628
gen 8629
gen 8630
gen 8631
gen 8632
gen 8633
mp 1055 8399 8634
intro 8635
imp 772 731
imp 692 8637
all 8638
+ 255 17
+ 8640 1
= 8641 5
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 8639 8646
imp 8647 89
imp 8648 89
imp 692 8649
imp 8650 89
imp 8651 89
all 8652
+ 500 127
+ 8654 1
= 8655 5
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 734 8660
imp 8661 89
imp 8662 89
imp 692 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
spec 744 128 1686
spec 8668 5 8669
imp 1030 322
imp 554 8671
all 8672
all 8673
imp 8674 89
imp 637 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 998 951
imp 983 8684
all 8685
all 8686
imp 8687 89
all 8688
= 8 255
imp 8690 89
all 8691
imp 8692 89
imp 8693 731
imp 692 8694
all 8695
imp 1030 951
imp 554 8697
all 8698
all 8699
imp 8700 89
all 8701
imp 8702 89
imp 4529 8703
imp 8696 8704
imp 692 8705
= 5961 5
imp 8707 89
all 8708
imp 8709 89
imp 7689 951
imp 888 8711
all 8712
all 8713
imp 8714 89
all 8715
imp 8716 89
imp 8710 8717
imp 734 8718
imp 692 8719
all 8720
= 6016 5
imp 8722 89
all 8723
imp 8724 89
= 1967 896
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 894 8730
imp 8731 89
imp 8732 951
imp 888 8733
all 8734
all 8735
imp 8736 89
all 8737
imp 8738 89
imp 8725 8739
imp 734 8740
imp 692 8741
all 8742
all 8743
spec 964 142 1686
spec 8744 127 8745
spec 8721 17 8746
spec 8706 1 8747
mp 692 8748 1686
mp 8639 8749 1686
= 4520 8640
imp 8751 89
all 8752
imp 8753 89
= 4525 8654
imp 8755 89
all 8756
imp 8757 89
imp 8659 4529
imp 8758 8759
= 5961 17
imp 8761 89
all 8762
imp 8763 89
imp 123 8710
imp 8764 8765
all 8766
spec 140 142 1686
spec 8767 6108 8768
spec 8760 1 8769
= 6108 6108
spec 8752 5 1686
refl 6108
law 8773
mp 8771 8772 8774
intro 8775
mp 8754 8770 8776
mp 8645 8777 1686
mp 6329 8750 8778
= 4565 2032
imp 8780 89
all 8781
imp 8782 89
+ 2037 255
= 17 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8783 8789
imp 8790 89
imp 7689 322
imp 2027 8792
all 8793
all 8794
imp 8795 89
imp 8791 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
* 256 127
s 8805
= 254 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 142
= 5 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
= 142 7230
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 7228 8824
imp 8825 89
= 127 7230
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 7228 8831
imp 8832 89
imp 8826 8833
imp 554 8834
all 8835
all 8836
imp 8837 89
imp 8819 8838
imp 8839 89
imp 8840 89
all 8841
imp 8693 399
imp 692 8843
all 8844
imp 4533 606
imp 692 8846
all 8847
* 501 142
s 8849
= 184 8850
imp 8851 89
all 8852
imp 8853 89
* 1 8850
+ 8855 17
= 5 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8854 8861
imp 8862 89
= 255 896
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 894 8868
imp 8869 89
imp 8870 910
imp 2027 8871
all 8872
all 8873
imp 8874 89
imp 8863 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 727 8880
imp 8848 8881
imp 874 8882
imp 727 602
imp 692 8884
all 8885
= 5 8466
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 8464 8891
imp 8892 89
= 500 991
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 989 8898
imp 8899 89
= 127 991
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 989 8905
imp 8906 89
imp 8900 8907
imp 888 8908
all 8909
all 8910
imp 8911 89
imp 8893 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 772 8917
imp 8886 8918
imp 768 8919
all 8920
spec 926 1 1686
spec 925 5 8922
spec 8921 127 8923
spec 8883 17 8924
mp 688 8925 1686
mp 8845 8926 1686
= 8655 17
imp 8928 89
all 8929
imp 8930 89
= 128 8654
imp 8932 89
all 8933
imp 8934 89
+ 391 142
= 143 8936
imp 8937 89
all 8938
imp 8939 89
+ 8936 1
= 8941 5
imp 8942 89
all 8943
imp 8944 89
imp 8945 936
imp 8940 8946
imp 123 6329
imp 6256 8948
all 8949
spec 140 17 1686
spec 8950 8640 8951
spec 8947 5 8952
+ 17 255
= 8954 8640
spec 8933 255 1686
spec 5761 255 5762
mp 8955 8956 8957
intro 8958
mp 8935 8953 8959
mp 8931 8960 1686
mp 132 8927 8961
= 4618 2104
imp 8963 89
all 8964
imp 8965 89
+ 2109 500
= 17 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8966 8972
imp 8973 89
imp 7712 322
imp 2086 8975
all 8976
all 8977
imp 8978 89
imp 8974 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
spec 8985 1 1686
imp 1030 8833
imp 554 8989
all 8990
all 8991
imp 8992 89
imp 8819 8993
imp 8994 89
spec 8799 17 1686
mp 8819 1686 1686
= 255 7582
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 7580 9002
imp 9003 89
= 142 7582
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 7580 9009
imp 9010 89
imp 9004 9011
imp 4313 9012
= 255 991
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 989 9018
imp 9019 89
imp 8900 9020
imp 2086 9021
all 9022
spec 9023 5 1686
spec 9013 1 9024
mp 554 9025 1686
* 276 555
s 9027
= 7 9028
imp 9029 89
all 9030
imp 9031 89
* 1 9028
+ 9033 5
= 1831 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9032 9039
imp 9040 89
imp 9041 9004
imp 4313 9042
imp 7712 8900
imp 2086 9044
all 9045
spec 9046 5 1686
spec 9043 1 9047
mp 554 9048 1686
mp 1030 9049 1686
mp 8826 9026 9050
intro 9051
intro 9052
gen 9053
gen 9054
mp 8992 8997 9055
intro 9056
mp 8995 8996 9057
intro 9058
mp 8801 8988 9059
intro 9060
intro 9061
mp 8837 1686 1686
intro 9063
intro 9064
mp 8839 1686 9065
intro 9066
dne 9067
mp 8837 9062 9068
intro 9069
intro 8997
intro 9071
mp 8839 1686 9072
intro 9073
dne 9074
mp 8819 9070 9075
intro 9076
mp 8840 9077 1686
mp 8987 1686 9078
intro 9079
gen 9080
mp 8842 8962 9081
intro 9082
dne 9083
mp 8804 1686 9084
intro 9085
gen 9086
mp 8689 8779 9087
intro 9088
dne 9089
intro 9090
mp 8645 1686 1686
intro 9092
intro 9093
mp 8647 1686 9094
intro 9095
dne 9096
mp 8645 9091 9097
intro 9098
mp 8639 1686 1686
intro 9100
intro 9101
mp 8647 1686 9102
intro 9103
dne 9104
mp 8639 9099 9105
intro 9106
mp 8648 1686 1686
intro 9108
intro 9109
mp 8650 1686 9110
intro 9111
dne 9112
mp 8648 9107 9113
intro 9114
mp 692 1686 1686
intro 9116
intro 9117
mp 8650 1686 9118
intro 9119
dne 9120
mp 692 9115 9121
intro 9122
mp 8651 9123 1686
mp 8683 1686 9124
intro 9125
gen 9126
mp 8653 8670 9127
intro 9128
dne 9129
gen 9130
gen 9131
gen 9132
gen 9133
mp 1015 8636 9134
intro 9135
imp 998 8833
imp 1492 9137
all 9138
all 9139
imp 9140 89
all 9141
imp 9142 89
imp 727 9143
all 9144
spec 9144 5 1686
mp 3458 9146 3484
intro 9147
= 184 253
imp 9149 89
all 9150
imp 9151 89
imp 9152 9137
all 9153
all 9154
imp 9155 89
all 9156
imp 9157 89
imp 819 9158
imp 9144 9159
all 9160
= 2 17
imp 9162 89
all 9163
imp 9164 89
imp 390 952
all 9166
all 9167
imp 9168 89
all 9169
imp 9170 89
imp 9165 9171
ind 9144
= 0 315
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 313 9178
imp 9179 89
imp 7237 9180
imp 390 9181
all 9182
all 9183
spec 9169 0 1686
= 184 17
imp 9186 89
all 9187
imp 9188 89
spec 196 5 1686
= 444 0
imp 9191 89
all 9192
imp 9193 89
imp 112 3593
imp 9194 9195
= 254 17
imp 9197 89
all 9198
imp 9199 89
imp 123 4475
imp 9200 9201
all 9202
spec 140 6 1686
spec 9203 0 9204
spec 9196 5 9205
mp 390 9206 1686
spec 112 5 1686
mp 9165 9207 9208
mp 9189 9190 9209
intro 9210
dne 9211
intro 9212
intro 9213
gen 9214
gen 9215
mp 9184 9185 9216
intro 9217
intro 9218
mp 9172 9173 9219
mp 727 1686 1686
= 184 256
imp 9222 89
all 9223
imp 9224 89
imp 1030 910
imp 9225 9226
all 9227
all 9228
imp 9229 89
all 9230
imp 9231 89
imp 7589 89
all 9233
imp 998 89
all 9235
imp 9236 89
= 555 315
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 313 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
all 9247
spec 498 255 1686
spec 9248 142 9249
spec 9237 5 9250
imp 7689 8907
imp 505 9252
all 9253
all 9254
imp 9255 89
all 9256
imp 9257 89
* 253 255
s 9259
= 184 9260
imp 9261 89
all 9262
imp 9263 89
* 1 9260
+ 9265 17
= 5 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9264 9271
imp 9272 89
imp 9020 8907
imp 983 9274
all 9275
all 9276
imp 9277 89
imp 9273 9278
imp 9279 89
imp 9280 89
all 9281
imp 8693 659
imp 692 9283
all 9284
* 256 500
s 9286
= 184 9287
imp 9288 89
all 9289
imp 9290 89
* 1 9287
+ 9292 17
= 5 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9291 9298
imp 9299 89
= 500 1023
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 1021 9305
imp 9306 89
= 127 1023
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 1021 9312
imp 9313 89
imp 9307 9314
imp 554 9315
all 9316
all 9317
imp 9318 89
imp 9300 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 8693 9324
imp 9285 9325
imp 3653 9326
imp 727 395
imp 692 9328
all 9329
= 5 8438
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 8437 9335
imp 9336 89
= 391 7682
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 7680 9342
imp 9343 89
= 127 7682
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 7680 9349
imp 9350 89
imp 9344 9351
imp 888 9352
all 9353
all 9354
imp 9355 89
imp 9337 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 4533 9361
imp 9330 9362
imp 3682 9363
all 9364
= 506 896
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 894 9370
imp 9371 89
imp 9372 910
imp 888 9373
all 9374
all 9375
imp 9376 89
imp 884 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 727 9382
imp 877 9383
imp 874 9384
all 9385
all 9386
spec 926 5 1686
spec 9387 127 9388
spec 9365 17 9389
spec 9327 1 9390
mp 768 9391 1686
= 8 391
imp 9393 89
all 9394
imp 9395 89
imp 9396 659
imp 692 9397
spec 9398 1 1686
mp 692 9399 1686
= 143 500
imp 9401 89
all 9402
imp 9403 89
imp 6329 123
imp 3564 9405
spec 140 1 1686
spec 139 127 9407
spec 9406 255 9408
mp 772 9409 1686
mp 9404 9410 1686
mp 4533 9400 9411
intro 9412
intro 9413
gen 9414
mp 775 9392 9415
= 5961 142
imp 9417 89
all 9418
imp 9419 89
imp 8725 123
imp 7853 9421
spec 139 500 9407
spec 9422 127 9423
* 253 391
s 9425
= 7 9426
imp 9427 89
all 9428
imp 9429 89
* 1 9426
+ 9431 5
= 506 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9430 9437
imp 9438 89
= 8 506
imp 9440 89
all 9441
imp 9442 89
imp 9439 9443
= 8 555
imp 9445 89
all 9446
imp 9447 89
imp 1030 9448
all 9449
= 8 1831
imp 9451 89
all 9452
imp 9453 89
imp 8426 9454
all 9455
all 9456
spec 931 500 1686
spec 9457 255 9458
spec 9450 17 9459
spec 9444 1 9460
mp 7589 9461 1686
mp 9396 9424 9462
mp 9420 9463 1686
mp 772 9416 9464
imp 7712 9314
imp 1119 9466
all 9467
all 9468
imp 9469 89
all 9470
imp 9471 89
spec 9470 1 1686
= 5 255
imp 9474 89
= 444 391
imp 9476 89
all 9477
imp 9478 89
= 500 8564
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 8563 9484
imp 9485 89
= 142 8564
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 8563 9491
imp 9492 89
imp 9486 9493
imp 9479 9494
= 255 7682
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 7680 9500
imp 9501 89
imp 9344 9502
imp 2027 9503
all 9504
spec 9505 5 1686
spec 9495 1 9506
mp 983 9507 1686
* 276 1831
s 9509
= 7 9510
imp 9511 89
all 9512
imp 9513 89
* 1 9510
+ 9515 5
= 1967 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9514 9521
imp 9522 89
imp 9523 9486
imp 9479 9524
imp 7736 9344
imp 2027 9526
all 9527
spec 9528 5 1686
spec 9525 1 9529
mp 983 9530 1686
mp 7689 9531 1686
mp 9020 9508 9532
intro 9533
spec 7855 255 7856
spec 7862 255 7863
mp 505 9536 1686
mp 3569 9535 9537
mp 9475 9538 1686
mp 983 9534 9539
mp 8907 1686 9540
intro 9541
* 6 506
s 9543
= 184 9544
imp 9545 89
all 9546
imp 9547 89
* 1 9544
+ 9549 17
= 142 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 9548 9555
imp 9556 89
subst 1237 5 255 1686 2246
* 501 555
s 9559
= 7 9560
imp 9561 89
all 9562
imp 9563 89
* 1 9560
+ 9565 5
= 1831 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9564 9571
imp 9572 89
* 1115 506
s 9574
= 7 9575
imp 9576 89
all 9577
imp 9578 89
* 1 9575
+ 9580 5
= 142 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9579 9586
imp 9587 89
= 254 9560
imp 9589 89
all 9590
imp 9591 89
+ 9565 142
= 1831 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
* 1115 1831
s 9601
= 4565 9602
imp 9603 89
all 9604
imp 9605 89
* 1 9602
+ 9607 255
= 1967 9608
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9606 9613
imp 9614 89
= 7 9602
imp 9616 89
all 9617
imp 9618 89
+ 9607 5
= 1967 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 6350
imp 9615 9628
* 1962 1967
s 9630
= 184 9631
imp 9632 89
all 9633
imp 9634 89
* 1 9631
+ 9636 17
= 2178 9637
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 9635 9642
imp 9643 89
= 7 9631
imp 9645 89
all 9646
imp 9647 89
+ 9636 5
= 2178 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 9648 9654
imp 9655 89
imp 9656 119
imp 9644 9657
all 9658
* 276 2178
s 9660
= 184 9661
imp 9662 89
all 9663
imp 9664 89
* 1 9661
+ 9666 17
= 7767 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
imp 9665 9672
imp 9673 89
= 7 9661
imp 9675 89
all 9676
imp 9677 89
+ 9666 5
= 7767 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9678 9684
imp 9685 89
imp 9686 119
imp 9674 9687
all 9688
all 9689
= 7788 344
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 342 9695
imp 9696 89
= 7788 356
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 355 9702
imp 9703 89
imp 9704 119
imp 9697 9705
all 9706
all 9707
all 9708
spec 369 555 1686
spec 9709 506 9710
spec 9690 255 9711
spec 9659 127 9712
spec 9629 1 9713
mp 9600 9714 1686
mp 9573 9715 1686
subst 9588 127 1 9716 1686
intro 9717
* 6 1831
s 9719
= 184 9720
imp 9721 89
all 9722
imp 9723 89
* 1 9720
+ 9725 17
= 1967 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9724 9731
imp 9732 89
refl 255
law 9734
subst 4097 255 5 9558 9735
subst 9733 5 255 9736 1686
mp 9573 9718 9737
subst 9557 255 5 9558 9738
mp 8907 1686 9739
intro 9740
mp 9475 9542 9741
intro 9742
dne 9743
intro 9744
intro 9745
gen 9746
gen 9747
mp 9255 9473 9748
intro 9749
intro 9750
mp 9277 1686 1686
intro 9752
intro 9753
mp 9279 1686 9754
intro 9755
dne 9756
mp 9277 9751 9757
intro 9758
mp 9273 1686 1686
intro 9760
intro 9761
mp 9279 1686 9762
intro 9763
dne 9764
mp 9273 9759 9765
intro 9766
mp 9280 9767 1686
mp 9472 1686 9768
intro 9769
gen 9770
mp 9282 9465 9771
intro 9772
dne 9773
mp 9258 1686 9774
intro 9775
gen 9776
mp 9234 9251 9777
intro 9778
dne 9779
mp 9232 1686 9780
intro 9781
gen 9782
mp 9142 9221 9783
intro 9784
dne 9785
intro 9786
= 25 183
imp 9788 89
all 9789
imp 9790 89
imp 201 123
imp 9791 9792
spec 139 208 9407
spec 9793 17 9794
spec 117 1 1686
mp 117 9795 9796
mp 819 9797 1686
mp 727 9787 9798
intro 9799
intro 9800
gen 9801
mp 9161 9220 9802
mp 9145 9148 9803
intro 9804
intro 9805
intro 9806
gen 9807
gen 9808
gen 9809
gen 9810
mp 965 9136 9811
intro 9812
mp 319 1686 1686
intro 9814
intro 9815
mp 321 1686 9816
intro 9817
dne 9818
+ 5 314
= 9820 142
spec 3562 314 1686
* 5 338
+ 17 9823
= 9824 1
subst 4070 142 315 1686 4667
spec 4130 314 4131
subst 9825 315 142 9826 9827
mp 9821 9822 9828
intro 9829
mp 3564 1686 9830
intro 9831
gen 9832
mp 318 9819 9833
intro 9834
dne 9835
intro 9836
gen 9837
gen 9838
gen 9839
gen 9840
mp 932 9813 9841
intro 9842
s 4610
* 9844 1
* 9260 17
s 9846
= 9845 9847
imp 9848 89
all 9849
imp 9850 89
imp 1401 9851
all 9852
imp 9853 89
all 9854
imp 219 602
imp 692 9856
all 9857
* 6 500
s 9859
* 9860 1
* 7576 17
s 9862
= 9861 9863
imp 9864 89
all 9865
imp 9866 89
imp 819 9867
all 9868
imp 9869 89
all 9870
imp 9871 89
imp 9858 9872
imp 768 9873
spec 836 17 1686
spec 9874 5 9875
mp 874 9876 1686
mp 877 9877 1686
= 444 9260
imp 9879 89
all 9880
imp 9881 89
+ 9265 127
= 5 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9882 9888
imp 9889 89
imp 998 8907
imp 983 9891
all 9892
all 9893
imp 9894 89
imp 9890 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
* 338 5
s 9901
* 337 255
+ 9903 17
* 9902 9904
+ 255 9905
= 9906 344
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 342 9911
imp 9912 89
* 9287 127
s 9914
* 9286 391
+ 9916 142
* 9915 9917
+ 391 9918
= 9919 896
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 894 9924
imp 9925 89
imp 903 9926
imp 888 9927
all 9928
all 9929
imp 9930 89
imp 9913 9931
imp 9932 89
s 323
* 308 142
+ 9935 5
* 9934 9936
+ 142 9937
spec 9898 9938 1686
= 25 337
imp 9940 89
all 9941
imp 9942 89
imp 136 7861
spec 190 5 1686
spec 9944 308 9945
= 143 337
imp 9947 89
all 9948
imp 9949 89
imp 6329 136
imp 4519 9951
= 143 17
imp 9953 89
all 9954
imp 9955 89
imp 123 936
imp 9956 9957
all 9958
spec 140 5 1686
spec 9959 127 9960
spec 9952 308 9961
mp 3478 9962 1686
+ 7449 1
= 9964 337
imp 9965 89
all 9966
imp 9967 89
= 143 7449
imp 9969 89
all 9970
imp 9971 89
* 51 255
= 4520 9973
imp 9974 89
all 9975
imp 9976 89
+ 9973 1
= 9978 5
imp 9979 89
all 9980
imp 9981 89
imp 9982 6329
imp 9977 9983
= 4525 17
imp 9985 89
all 9986
imp 9987 89
imp 123 4529
imp 9988 9989
all 9990
spec 140 127 1686
spec 9991 7426 9992
spec 9984 308 9993
= 127 7426
spec 6351 7426 6352
= 1 7449
spec 56 127 1686
refl 7426
law 9999
subst 9997 7426 127 9998 10000
mp 9995 9996 10001
mp 9972 9994 10002
= 143 142
imp 10004 89
all 10005
imp 10006 89
= 9978 261
imp 10008 89
all 10009
imp 10010 89
imp 6329 10011
imp 4471 10012
= 371 256
imp 10014 89
all 10015
imp 10016 89
+ 7464 1
= 10018 572
imp 10019 89
all 10020
imp 10021 89
imp 123 10022
imp 10017 10023
all 10024
= 10018 163
imp 10026 89
all 10027
imp 10028 89
imp 123 10029
imp 874 10030
all 10031
all 10032
spec 172 51 1686
spec 10033 183 10034
spec 10025 127 10035
spec 10013 127 10036
spec 475 17 1686
mp 4467 10037 10038
spec 107 127 1686
mp 10007 10039 10040
mp 9968 10003 10041
mp 9950 9963 10042
mp 9943 9946 10043
mp 342 1686 10044
* 1 9936
+ 10046 142
* 10047 309
+ 10048 5
= 9938 10049
spec 9908 10047 1686
s 851
* 10052 9904
+ 255 10053
* 1 9904
+ 10055 255
* 10056 338
+ 10057 17
= 10054 10058
* 9260 1
s 10060
* 9259 500
+ 10062 5
* 10061 10063
+ 500 10064
* 1 10063
+ 10066 500
* 10067 9260
+ 10068 5
= 10065 10069
all 10070
* 9287 1
s 10072
* 9286 17
+ 10074 5
* 10073 10075
+ 17 10076
* 1 10075
+ 10078 17
* 10079 9287
+ 10080 5
= 10077 10081
all 10082
all 10083
spec 849 308 1686
spec 10084 142 10085
spec 10071 5 10086
spec 10059 1 10087
mp 10050 10051 10088
intro 10089
mp 9910 10045 10090
intro 10091
mp 9913 1686 10092
* 890 1
= 10094 9918
imp 10095 89
all 10096
imp 10097 89
* 8401 1
= 10099 5
imp 10100 89
all 10101
imp 10102 89
+ 506 5
= 10104 8438
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 8437 10109
imp 10110 89
imp 10103 10111
imp 8445 10112
+ 10062 127
* 9847 10114
= 184 8447
imp 10116 89
all 10117
imp 10118 89
+ 8452 17
= 555 10120
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 10119 10125
imp 10126 89
* 8447 1
= 10128 5
imp 10129 89
all 10130
imp 10131 89
+ 555 5
= 10133 10120
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10119 10138
imp 10139 89
imp 10132 10140
imp 10127 10141
all 10142
= 184 9028
imp 10144 89
all 10145
imp 10146 89
+ 9033 17
= 1831 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10147 10153
imp 10154 89
* 9028 1
= 10156 5
imp 10157 89
all 10158
imp 10159 89
+ 1831 5
= 10161 10148
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10147 10166
imp 10167 89
imp 10160 10168
imp 10155 10169
all 10170
all 10171
= 1967 344
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 342 10177
imp 10178 89
+ 1967 5
= 10180 344
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 342 10185
imp 10186 89
imp 855 10187
imp 10179 10188
all 10189
all 10190
all 10191
spec 869 500 1686
spec 10192 255 10193
spec 10172 5 10194
spec 10143 1 10195
spec 10113 10115 10196
mp 903 10197 1686
= 10094 9915
imp 10199 89
all 10200
imp 10201 89
* 501 391
s 10203
* 10204 142
s 10205
= 10099 10206
imp 10207 89
all 10208
imp 10209 89
* 10206 5
= 10099 10211
imp 10212 89
all 10213
imp 10214 89
imp 10210 10215
= 10128 17
imp 10217 89
all 10218
imp 10219 89
= 10128 69
imp 10221 89
all 10222
imp 10223 89
imp 10220 10224
all 10225
spec 712 9844 1686
spec 10226 9847 10227
spec 10216 10114 10228
* 6 391
s 10230
* 10231 1
= 10232 10206
imp 10233 89
all 10234
imp 10235 89
imp 4057 10236
spec 10237 5 1686
mp 888 10238 1686
mp 10202 10229 10239
mp 10098 10198 10240
intro 10241
intro 10242
gen 10243
gen 10244
mp 9930 10093 10245
intro 10246
mp 9933 9939 10247
intro 10248
mp 9900 1686 10249
intro 10250
gen 10251
mp 9855 9878 10252
intro 10253
dne 10254
intro 10255
intro 10256
intro 10257
gen 10258
gen 10259
gen 10260
gen 10261
mp 927 9843 10262
intro 10263
mp 342 1686 1686
intro 10265
intro 10266
mp 350 1686 10267
intro 10268
dne 10269
mp 342 1686 10270
mp 348 1686 1686
intro 10272
intro 10273
mp 350 1686 10274
intro 10275
dne 10276
+ 500 17
= 10278 9883
imp 10279 89
all 10280
imp 10281 89
= 10060 17
imp 10283 89
all 10284
+ 391 127
+ 9292 142
= 10286 10287
imp 10288 89
all 10289
imp 10290 89
* 8 9260
+ 10292 127
= 10278 10293
spec 10289 8 1686
* 18 9287
+ 10296 142
= 5760 10297
* 5 9260
+ 10299 127
= 1 391
refl 500
law 10302
subst 10301 500 10300 1686 10303
* 17 9287
+ 10305 142
+ 10306 1
= 10307 10297
* 9287 5
= 1 10309
refl 10060
law 10311
subst 10310 10060 17 1686 10312
subst 1217 17 10060 10313 4868
+ 10306 10309
= 10315 1
* 1 3017
* 5 3017
* 5 255
+ 10319 127
+ 10318 10320
+ 5 10321
+ 2374 10322
+ 10317 10323
+ 1 10324
= 1 10297
= 10297 1
+ 10318 10319
+ 5 10328
+ 2374 10329
+ 10317 10330
+ 1 10331
+ 10332 127
* 5 3087
* 17 3087
+ 10335 5336
+ 17 10336
+ 5476 10337
+ 10334 10338
+ 5 10339
+ 10340 142
= 10341 1
+ 10331 127
+ 1 10343
+ 10339 142
+ 5 10345
= 10346 8
= 10345 1
+ 10330 127
+ 10317 10349
+ 10338 142
+ 10334 10351
+ 10334 1
= 10352 10353
= 10351 1
+ 10329 127
+ 2374 10356
+ 10337 142
+ 5476 10358
+ 5476 1
= 10359 10360
= 10358 1
+ 10328 127
+ 5 10363
+ 10336 142
+ 17 10365
= 10366 25
+ 10336 1
+ 5336 1
+ 10335 10369
= 10368 10370
* 500 391
* 127 10372
+ 10373 5
+ 10374 1
+ 10373 8
= 10375 10376
all 10377
spec 23 10318 1686
spec 10378 10319 10379
spec 10371 127 10380
refl 10364
law 10382
subst 10367 10363 10321 10381 10383
+ 10337 1
+ 17 10368
= 10385 10386
+ 127 8
= 174 10388
all 10389
spec 23 5 1686
spec 10390 10328 10391
spec 10387 127 10392
subst 10362 10364 10322 10384 10393
refl 10357
law 10395
subst 10361 10356 10322 10394 10396
+ 10338 1
+ 5476 10385
= 10398 10399
+ 5478 5
+ 10401 1
+ 5478 8
= 10402 10403
all 10404
spec 23 2374 1686
spec 10405 10329 10406
spec 10400 127 10407
subst 10355 10357 10323 10397 10408
refl 10350
law 10410
subst 10354 10349 10323 10409 10411
+ 10339 1
+ 10334 10398
= 10413 10414
* 17 10372
+ 10416 5
+ 10417 1
+ 10416 8
= 10418 10419
all 10420
spec 23 10317 1686
spec 10421 10330 10422
spec 10415 127 10423
subst 10348 10350 10324 10412 10424
refl 10344
law 10426
subst 10347 10343 10324 10425 10427
+ 10340 1
+ 5 10413
= 10429 10430
spec 23 1 1686
spec 22 10331 10432
spec 10431 127 10433
subst 10342 10344 10325 10428 10434
= 10297 4653
= 10296 1
+ 3017 255
+ 51 10438
* 13 10439
+ 3087 500
+ 51 10441
* 6176 10442
= 10443 1
+ 10317 2374
+ 1 10445
+ 10446 10329
+ 10334 5476
+ 5 10448
+ 10449 10337
= 10450 1
+ 10445 10329
+ 1 10452
+ 10448 10337
+ 5 10454
= 10455 8
+ 10448 1
+ 10334 10360
= 10457 10458
spec 10421 2374 10422
spec 10459 10329 10460
refl 10453
law 10462
subst 10456 10452 10331 10461 10463
+ 10449 1
+ 5 10457
= 10465 10466
spec 22 10445 10432
spec 10467 10329 10468
subst 10451 10453 10332 10464 10469
* 1 10439
* 5 10439
+ 10471 10472
* 5 10442
* 17 10442
+ 10474 10475
= 10476 1
+ 10446 10472
+ 10449 10475
= 10479 10465
= 10475 1
* 5 51
* 5 10438
+ 10482 10483
* 17 10441
+ 2784 10485
= 10486 1
+ 5 10483
+ 17 10485
= 10489 25
+ 3087 1
* 17 10491
+ 10335 70
= 10492 10493
* 127 8
+ 163 701
= 10495 10496
all 10497
spec 74 5 1686
spec 10498 3017 10499
spec 10494 255 10500
refl 10488
law 10502
subst 10490 10483 10328 10501 10503
+ 1 10485
= 10486 10505
spec 53 5 1686
refl 10484
law 10508
subst 10506 10482 5 10507 10509
subst 10487 10488 10329 10504 10510
* 17 371
+ 2784 70
= 10512 10513
spec 10498 51 10499
spec 10514 10438 10515
subst 10481 10484 10329 10511 10516
refl 10478
law 10518
subst 10480 10472 10329 10517 10519
+ 1 10475
= 10476 10521
= 10474 1
* 1 10438
+ 52 10524
* 5 10441
+ 10482 10526
= 10527 1
+ 1 10524
+ 5 10526
= 10530 8
* 5 10491
+ 10334 59
= 10532 10533
spec 74 1 1686
spec 73 3017 10535
spec 10534 255 10536
refl 10529
law 10538
subst 10531 10524 10445 10537 10539
+ 1 10526
= 10527 10541
spec 53 1 1686
refl 10525
law 10544
subst 10542 52 1 10543 10545
subst 10528 10529 10446 10540 10546
* 5 371
+ 10482 59
= 10548 10549
spec 73 51 10535
spec 10550 10438 10551
subst 10523 10525 10446 10547 10552
refl 10473
law 10554
subst 10522 10471 10446 10553 10555
subst 10477 10478 10447 10520 10556
* 6176 1
+ 59 70
= 10558 10559
spec 80 1 1686
spec 79 5 10561
spec 10560 10439 10562
subst 10444 10473 10447 10557 10563
subst 10444 10447 10332 10470 10564
* 13 9260
* 6176 9287
= 10567 10558
= 9287 1
+ 10438 51
+ 10441 51
= 10571 1
+ 51 255
+ 3017 10573
+ 3087 371
+ 51 10491
= 10575 10576
+ 10372 8
+ 10372 1
+ 5 10579
= 10578 10580
all 10581
spec 34 3017 1686
spec 10582 51 10583
spec 10577 255 10584
+ 255 51
+ 3017 10586
+ 500 51
+ 3087 10588
= 10589 10491
spec 5832 51 5833
refl 10587
law 10592
subst 10590 10586 10573 10591 10593
+ 10441 1
+ 3087 4525
= 10595 10596
+ 10372 5
+ 10598 1
= 10599 10578
all 10600
spec 23 3017 1686
spec 10601 255 10602
spec 10597 51 10603
subst 10572 10587 10574 10594 10604
subst 10572 10574 10439 10585 10605
s 10438
= 1 10571
+ 10438 0
s 10609
+ 10441 0
s 10611
= 10612 208
add0 10438
law 10614
refl 10610
law 10616
subst 10613 10609 10438 10615 10617
addS 10438 0
law 10619
subst 10572 10610 10607 10618 10620
refl 10570
law 10622
subst 10608 10570 10607 10621 10623
= 9287 208
= 9286 1
+ 51 142
* 10627 255
* 10573 500
= 10629 1
+ 255 3017
spec 5832 3017 5833
+ 9973 3017
* 51 500
+ 10634 3087
+ 1 3087
= 10635 10636
spec 56 255 1686
refl 10633
law 10639
subst 10637 9973 255 10638 10640
* 10573 1
+ 55 1306
= 10642 10643
+ 51 5
* 10645 1
+ 55 59
= 10646 10647
all 10648
spec 80 51 1686
spec 10649 142 10650
spec 10644 255 10651
subst 10630 10633 10631 10641 10652
subst 10630 10631 10438 10632 10653
= 9286 5362
= 256 1
+ 142 51
spec 5468 51 5469
= 1 10586
= 10586 1
+ 142 0
s 10661
+ 255 0
s 10663
= 10664 208
add0 142
law 10666
refl 10662
law 10668
subst 10665 10661 142 10667 10669
addS 142 0
law 10671
subst 10660 10662 253 10670 10672
refl 10657
law 10674
subst 10659 10657 253 10673 10675
subst 10656 10657 10627 10658 10676
refl 9259
law 10678
subst 10655 253 10627 10677 10679
subst 10626 10628 10438 10654 10680
refl 9260
law 10682
subst 10625 9259 10438 10681 10683
subst 10569 10607 10570 10624 10684
subst 10569 10570 10439 10606 10685
refl 10566
law 10687
subst 10568 9260 10439 10686 10688
= 10296 9292
refl 10292
law 10691
subst 10690 8 13 6198 10692
subst 10437 10566 10440 10689 10693
subst 10437 10440 10332 10565 10694
refl 10293
law 10696
subst 10436 10292 10332 10695 10697
subst 10327 10333 10325 10435 10698
subst 10326 10293 10325 10699 10697
+ 10322 10446
+ 5336 142
+ 10335 10702
+ 17 10703
+ 10704 10449
= 10705 1
+ 2374 10321
+ 10317 10707
+ 1 10708
+ 5 10709
+ 5476 10703
+ 10334 10711
+ 5 10712
+ 17 10713
= 10714 1
+ 5 10708
+ 1 10716
+ 17 10712
+ 5 10718
= 10719 8
= 10718 1
+ 5 10707
+ 10317 10722
+ 17 10711
+ 10334 10724
= 10725 10353
+ 17 10360
+ 5476 25
= 10727 10728
+ 5 128
= 10388 10730
all 10731
spec 34 5 1686
spec 10732 2374 10733
spec 10729 10321 10734
refl 10723
law 10736
subst 10726 10722 10323 10735 10737
+ 17 10353
+ 10334 25
= 10739 10740
spec 10732 10317 10733
spec 10741 10707 10742
subst 10721 10723 10324 10738 10743
refl 10717
law 10745
subst 10720 10716 10324 10744 10746
spec 10732 1 10733
spec 32 10708 10748
subst 10715 10717 10325 10747 10749
+ 10321 10446
+ 5 10751
+ 10703 10449
+ 17 10753
= 10754 25
= 10753 1
+ 2374 10320
+ 10317 10757
+ 1 10758
+ 10318 10759
+ 5476 10702
+ 10334 10761
+ 5 10762
+ 10335 10763
= 10764 1
+ 10318 10758
+ 1 10766
+ 10335 10762
+ 5 10768
= 10769 8
= 10768 1
+ 10318 10757
+ 10317 10772
+ 10335 10761
+ 10334 10774
= 10775 10353
+ 10335 10360
+ 10335 1
+ 5476 10778
= 10777 10779
+ 10373 1
+ 5 10781
= 10376 10782
all 10783
spec 34 10318 1686
spec 10784 2374 10785
spec 10780 10320 10786
refl 10773
law 10788
subst 10776 10772 10707 10787 10789
+ 10335 10353
+ 10334 10778
= 10791 10792
spec 10784 10317 10785
spec 10793 10757 10794
subst 10771 10773 10708 10790 10795
refl 10767
law 10797
subst 10770 10766 10708 10796 10798
+ 10335 8
+ 5 10778
= 10800 10801
spec 10784 1 10785
spec 10802 10758 10803
subst 10765 10767 10709 10799 10804
+ 10320 10446
+ 10318 10806
+ 10702 10449
+ 10335 10808
= 10809 10778
= 10808 1
+ 2374 127
+ 10317 10812
+ 1 10813
+ 10319 10814
+ 5476 142
+ 10334 10816
+ 5 10817
+ 5336 10818
= 10819 1
+ 10319 10813
+ 1 10821
+ 5336 10817
+ 5 10823
= 10824 8
= 10823 1
+ 10319 10812
+ 10317 10827
+ 5336 10816
+ 10334 10829
= 10830 10353
+ 5336 10360
+ 5476 10369
= 10832 10833
+ 5405 8
+ 5405 1
+ 5 10836
= 10835 10837
all 10838
spec 34 10319 1686
spec 10839 2374 10840
spec 10834 127 10841
refl 10828
law 10843
subst 10831 10827 10757 10842 10844
+ 5336 10353
+ 10334 10369
= 10846 10847
spec 10839 10317 10840
spec 10848 10812 10849
subst 10826 10828 10758 10845 10850
refl 10822
law 10852
subst 10825 10821 10758 10851 10853
+ 5336 8
+ 5 10369
= 10855 10856
spec 10839 1 10840
spec 10857 10813 10858
subst 10820 10822 10759 10854 10859
+ 127 10446
+ 10319 10861
+ 142 10449
+ 5336 10863
= 10864 10369
= 10863 1
+ 127 10445
+ 1 10867
+ 142 10448
+ 5 10869
= 10870 8
= 10869 1
+ 127 2374
+ 10317 10873
+ 142 5476
+ 10334 10875
= 10876 10353
spec 5344 2374 5345
refl 10874
law 10879
subst 10877 10873 10812 10878 10880
+ 142 10353
+ 10334 143
= 10882 10883
+ 255 8
+ 5 4520
= 10885 10886
all 10887
spec 34 127 1686
spec 10888 10317 10889
spec 10884 2374 10890
subst 10872 10874 10813 10881 10891
refl 10868
law 10893
subst 10871 10867 10813 10892 10894
+ 142 8
+ 5 143
= 10896 10897
spec 10888 1 10889
spec 10898 10445 10899
subst 10866 10868 10814 10895 10900
refl 10862
law 10902
subst 10865 10861 10814 10901 10903
+ 10702 1
+ 5336 143
= 10905 10906
+ 5405 5
+ 10908 1
= 10909 10835
all 10910
spec 23 10319 1686
spec 10911 127 10912
spec 10907 10446 10913
subst 10811 10862 10815 10904 10914
subst 10811 10815 10759 10860 10915
refl 10807
law 10917
subst 10810 10806 10759 10916 10918
+ 10703 1
+ 10335 10905
= 10920 10921
spec 10378 10320 10379
spec 10922 10446 10923
subst 10756 10807 10760 10919 10924
subst 10756 10760 10709 10805 10925
refl 10752
law 10927
subst 10755 10751 10709 10926 10928
+ 10704 1
+ 17 10920
= 10930 10931
spec 10390 10321 10391
spec 10932 10446 10933
subst 10706 10752 10710 10929 10934
subst 10706 10710 10325 10750 10935
+ 10322 10060
+ 10704 10309
= 10938 10930
= 10309 1
* 10439 1
* 10442 5
= 10942 1
* 10438 1
+ 55 10944
* 10441 5
+ 372 10946
= 10947 1
+ 1 10944
+ 5 10946
= 10950 8
= 10946 1
+ 3308 1306
* 3087 5
+ 10954 3100
= 10955 1
+ 10317 1306
+ 10334 3100
= 10958 10353
= 2357 5362
spec 66 255 1686
spec 10960 1 10961
refl 10957
law 10963
subst 10959 1306 2374 10962 10964
= 10955 6501
= 10954 1
* 142 2374
* 255 5476
= 10969 1
* 3281 255
* 10319 1
* 5 1306
= 10972 10973
spec 85 142 3377
spec 10974 255 10975
* 1339 255
* 1304 500
= 10978 5362
spec 2375 1 2376
refl 10977
law 10981
subst 10979 1339 3281 10980 10982
= 1 10978
spec 6877 1 6878
spec 3293 255 10985
subst 10984 10977 10968 10986 10982
subst 10970 10977 10971 10983 10987
subst 10970 10971 10317 10976 10988
* 255 3100
= 10990 1306
refl 3309
law 10992
subst 10991 1306 2374 10962 10993
* 3087 1
* 255 2357
= 10995 10996
spec 6877 255 6878
spec 10997 1 10998
subst 10967 3309 10968 10994 10999
subst 10967 10968 10317 10989 11000
refl 10953
law 11002
subst 10966 3308 10317 11001 11003
subst 10956 10957 10445 10965 11004
* 10441 1
+ 10995 2357
= 11006 11007
* 10598 1
* 10372 1
+ 11010 59
= 11009 11011
all 11012
spec 80 3017 1686
spec 11013 255 11014
spec 11008 1 11015
subst 10952 10953 10445 11005 11016
refl 10949
law 11018
subst 10951 10944 10445 11017 11019
+ 1 10946
= 10947 11021
spec 56 1 1686
refl 10945
law 11024
subst 11022 55 1 11023 11025
subst 10948 10949 10446 11020 11026
* 10442 1
+ 55 11006
= 11028 11029
spec 10649 10438 10650
spec 11030 1 11031
subst 10943 10945 10446 11027 11032
= 10309 64
subst 11034 9260 10439 10686 10312
subst 10940 10941 10446 11033 11035
refl 10937
law 11037
subst 10939 10060 10446 11036 11038
+ 1 10309
= 10315 11040
= 10306 1
= 10306 4653
= 10305 1
= 10305 70
refl 10299
law 11046
subst 11045 9260 10439 10686 11047
subst 11044 10472 10329 10517 11048
refl 10300
law 11050
subst 11043 10299 10329 11049 11051
subst 11042 10356 10322 10394 11052
+ 10300 10060
refl 11054
law 11055
subst 11041 10300 10322 11053 11056
subst 10316 10937 10701 11039 11057
subst 10316 10701 10325 10936 11058
subst 10316 10325 10293 10700 11059
subst 10308 10060 17 10314 11060
subst 10298 10300 500 10304 11061
mp 10294 10295 11062
intro 11063
mp 10291 1686 11064
intro 11065
gen 11066
mp 10285 1686 11067
intro 11068
dne 11069
mp 10282 1686 11070
intro 11071
gen 11072
mp 347 10277 11073
intro 11074
dne 11075
mp 860 10271 11076
intro 11077
intro 11078
intro 11079
gen 11080
gen 11081
gen 11082
gen 11083
gen 11084
mp 870 10264 11085
intro 11086
* 966 1434
+ 127 11088
= 11089 1
* 1 2974
* 127 127
* 17 11092
* 1 11093
+ 17 1570
+ 5 11095
+ 11094 11096
+ 3360 11097
+ 11091 11098
+ 64 11099
* 5 1434
+ 11101 127
* 11102 253
+ 11103 17
= 1 11104
= 11104 1
+ 11094 11095
+ 3360 11107
+ 11091 11108
+ 64 11109
+ 11110 5
* 5 1565
* 142 142
* 127 11113
* 5 11114
+ 127 2370
+ 11115 11116
+ 3260 11117
+ 11112 11118
+ 2608 11119
+ 11120 17
= 11121 1
+ 11109 5
+ 64 11123
+ 11119 17
+ 2608 11125
+ 2608 1
= 11126 11127
= 11125 1
+ 11108 5
+ 11091 11130
+ 11118 17
+ 11112 11132
+ 11112 1
= 11133 11134
= 11132 1
+ 11107 5
+ 3360 11137
+ 11117 17
+ 3260 11139
+ 3260 1
= 11140 11141
= 11139 1
+ 11095 5
+ 11094 11144
+ 11116 17
+ 11115 11146
+ 11115 1
= 11147 11148
= 11146 1
+ 5 1570
+ 17 11151
+ 127 25
+ 17 128
= 11153 11154
all 10898
spec 34 17 1686
spec 11156 5 11157
spec 11155 1570 11158
+ 1570 5
+ 17 11160
+ 2370 17
+ 127 11162
= 11163 128
+ 2370 1
+ 1 2370
= 11165 11166
spec 15 1570 1686
spec 11167 5 11168
refl 11161
law 11170
subst 11164 11160 11151 11169 11171
+ 11116 1
+ 127 11165
= 11173 11174
= 6237 10896
all 11176
spec 23 17 1686
spec 11177 1570 11178
spec 11175 5 11179
subst 11150 11161 11152 11172 11180
subst 11150 11152 11096 11159 11181
refl 11145
law 11183
subst 11149 11144 11096 11182 11184
+ 11117 1
+ 11115 11173
= 11186 11187
* 255 255
* 142 11189
* 17 11190
+ 11191 5
+ 11192 1
+ 11191 8
= 11193 11194
all 11195
spec 23 11094 1686
spec 11196 11095 11197
spec 11188 5 11198
subst 11143 11145 11097 11185 11199
refl 11138
law 11201
subst 11142 11137 11097 11200 11202
+ 11118 1
+ 3260 11186
= 11204 11205
* 17 3017
+ 11207 5
+ 11208 1
+ 11207 8
= 11209 11210
all 11211
spec 23 3360 1686
spec 11212 11107 11213
spec 11206 5 11214
subst 11136 11138 11098 11203 11215
refl 11131
law 11217
subst 11135 11130 11098 11216 11218
+ 11119 1
+ 11112 11204
= 11220 11221
* 17 2932
+ 11223 5
+ 11224 1
+ 11223 8
= 11225 11226
all 11227
spec 23 11091 1686
spec 11228 11108 11229
spec 11222 5 11230
subst 11129 11131 11099 11219 11231
refl 11124
law 11233
subst 11128 11123 11099 11232 11234
+ 11120 1
+ 2608 11220
= 11236 11237
+ 11160 1
+ 1570 8
= 11239 11240
all 11241
spec 23 64 1686
spec 11242 11109 11243
spec 11238 5 11244
subst 11122 11124 11100 11235 11245
= 11104 42
= 11103 1
+ 3360 17
+ 64 11249
+ 51 127
* 11250 11251
+ 3260 127
+ 2608 11253
* 11254 10627
= 11255 1
+ 64 11091
+ 11257 11108
+ 2608 11112
+ 11259 1
+ 2608 11134
= 11260 11261
spec 11242 11091 11243
spec 11262 11108 11263
* 64 11251
* 11249 11251
+ 11265 11266
* 2608 10627
* 11253 10627
+ 11268 11269
= 11270 1
+ 11257 11266
+ 11259 11269
= 11273 11260
= 11269 1
+ 3360 11094
+ 11276 11095
+ 3260 11115
+ 11278 1
+ 3260 11148
= 11279 11280
spec 11212 11094 11213
spec 11281 11095 11282
* 3360 11251
* 17 11251
+ 11284 11285
* 3260 10627
* 127 10627
+ 11287 11288
= 11289 1
+ 11276 11285
+ 11278 11288
= 11292 11279
= 11288 1
+ 2784 1570
* 127 51
+ 11296 2370
= 11297 11166
refl 11295
law 11299
subst 11298 2784 17 2785 11300
* 127 371
+ 11296 701
= 11302 11303
* 142 8
+ 1337 1339
= 11305 11306
all 11307
spec 74 17 1686
spec 11308 51 11309
spec 11304 127 11310
subst 11294 11295 11095 11301 11311
refl 11291
law 11313
subst 11293 11285 11095 11312 11314
+ 1 11288
= 11289 11316
= 11287 1
* 3360 51
* 3360 127
+ 11319 11320
* 3260 51
* 3260 142
+ 11322 11323
= 11324 1
+ 3360 11320
+ 3260 11323
= 11327 11141
= 11323 1
* 1570 127
* 1 11330
* 2370 142
* 5 11332
= 11333 59
spec 3429 127 3430
refl 11331
law 11336
subst 11334 11330 11093 11335 11337
* 3260 1
* 5 3427
= 11339 11340
spec 85 1570 3377
spec 11341 127 11342
subst 11329 11331 11094 11338 11343
refl 11326
law 11345
subst 11328 11320 11094 11344 11346
+ 1 11323
= 11324 11348
spec 53 3360 1686
refl 11321
law 11351
subst 11349 11319 3360 11350 11352
subst 11325 11326 11276 11347 11353
* 3260 371
+ 11322 11339
= 11355 11356
* 11207 8
* 11207 5
* 11207 1
+ 11359 11360
= 11358 11361
all 11362
spec 74 3360 1686
spec 11363 51 11364
spec 11357 127 11365
subst 11318 11321 11276 11354 11366
refl 11286
law 11368
subst 11317 11284 11276 11367 11369
subst 11290 11291 11277 11315 11370
* 11253 1
+ 11339 701
= 11372 11373
* 11208 1
+ 11360 59
= 11375 11376
all 11377
spec 80 3360 1686
spec 11378 17 11379
spec 11374 11251 11380
subst 11275 11286 11277 11371 11381
subst 11275 11277 11108 11283 11382
refl 11272
law 11384
subst 11274 11266 11108 11383 11385
+ 1 11269
= 11270 11387
= 11268 1
* 64 51
* 64 127
+ 11390 11391
* 2608 51
* 2608 142
+ 11393 11394
= 11395 1
+ 64 11391
+ 2608 11394
= 11398 11127
* 2608 1
* 5 70
= 11400 11401
spec 85 5 3377
spec 11402 127 11403
refl 11397
law 11405
subst 11399 11391 11091 11404 11406
+ 1 11394
= 11395 11408
spec 53 64 1686
refl 11392
law 11411
subst 11409 11390 64 11410 11412
subst 11396 11397 11257 11407 11413
* 2608 371
+ 11393 11400
= 11415 11416
* 1570 8
* 1570 5
+ 11419 3399
= 11418 11420
all 11421
spec 74 64 1686
spec 11422 51 11423
spec 11417 127 11424
subst 11389 11392 11257 11414 11425
refl 11267
law 11427
subst 11388 11265 11257 11426 11428
subst 11271 11272 11258 11386 11429
* 11254 1
+ 11400 11372
= 11431 11432
* 11160 1
+ 3399 59
= 11434 11435
all 11436
spec 80 64 1686
spec 11437 11249 11438
spec 11433 11251 11439
subst 11256 11267 11258 11430 11440
subst 11256 11258 11110 11264 11441
* 11250 276
* 11254 253
= 11444 11431
= 253 1
+ 127 51
spec 5344 51 5345
= 1 10657
= 10657 1
s 4001
= 10662 208
refl 11451
law 11453
subst 11452 4001 127 4003 11454
addS 127 0
law 11456
subst 11450 11451 276 11455 11457
refl 11447
law 11459
subst 11449 11447 276 11458 11460
subst 11446 11447 11251 11448 11461
refl 11443
law 11463
subst 11445 276 11251 11462 11464
* 1 253
= 11103 11466
= 11102 1
+ 64 3360
+ 11469 17
+ 2608 3260
+ 11471 1
+ 2608 11141
= 11472 11473
spec 11242 3360 11243
spec 11474 17 11475
= 11102 5760
= 11101 1
* 1 11151
* 5 25
+ 2608 59
= 11480 11481
spec 73 5 10535
spec 11482 1570 11483
= 11101 59
= 1434 1
= 1434 42
refl 839
law 11488
subst 11487 757 1570 3369 11489
subst 11486 11160 11151 11169 11490
refl 842
law 11492
subst 11485 839 11151 11491 11493
subst 11478 11479 11469 11484 11494
refl 843
law 11496
subst 11477 842 11469 11495 11497
subst 11468 11470 11250 11476 11498
refl 844
law 11500
subst 11467 843 11250 11499 11501
subst 11248 11443 11252 11465 11502
subst 11248 11252 11110 11442 11503
refl 845
law 11505
subst 11247 844 11110 11504 11506
subst 11106 11111 11100 11246 11507
subst 11105 845 11100 11508 11506
+ 11094 11151
+ 3360 11510
+ 11091 11511
+ 64 11512
+ 17 11513
+ 17 2370
+ 11115 11515
+ 3260 11516
+ 11112 11517
+ 2608 11518
+ 127 11519
= 11520 1
+ 17 11512
+ 64 11522
+ 127 11518
+ 2608 11524
= 11525 11127
= 11524 1
+ 17 11511
+ 11091 11528
+ 127 11517
+ 11112 11530
= 11531 11134
= 11530 1
+ 17 11510
+ 3360 11534
+ 127 11516
+ 3260 11536
= 11537 11141
= 11536 1
+ 11094 11152
+ 127 11515
+ 11115 11541
= 11542 11148
refl 11540
law 11544
subst 11543 11152 11096 11159 11545
+ 127 11148
+ 11115 128
= 11547 11548
spec 11156 11094 11157
spec 11549 11151 11550
subst 11539 11540 11097 11546 11551
refl 11535
law 11553
subst 11538 11534 11097 11552 11554
+ 127 11141
+ 3260 128
= 11556 11557
spec 11156 3360 11157
spec 11558 11510 11559
subst 11533 11535 11098 11555 11560
refl 11529
law 11562
subst 11532 11528 11098 11561 11563
+ 127 11134
+ 11112 128
= 11565 11566
spec 11156 11091 11157
spec 11567 11511 11568
subst 11527 11529 11099 11564 11569
refl 11523
law 11571
subst 11526 11522 11099 11570 11572
+ 127 11127
+ 2608 128
= 11574 11575
spec 11156 64 11157
spec 11576 11512 11577
subst 11521 11523 11100 11573 11578
= 11089 128
= 11088 1
+ 1 2612
+ 51 11582
* 11583 11151
+ 5 2975
+ 51 11585
* 11586 11515
= 11587 1
+ 11091 11276
+ 64 11589
+ 11151 11590
+ 11112 11278
+ 2608 11592
+ 11515 11593
= 11594 1
+ 11094 1570
+ 3360 11596
+ 11091 11597
+ 64 11598
+ 5 11599
+ 11115 2370
+ 3260 11601
+ 11112 11602
+ 2608 11603
+ 17 11604
= 11605 1
+ 5 11598
+ 64 11607
+ 17 11603
+ 2608 11609
= 11610 11127
= 11609 1
+ 5 11597
+ 11091 11613
+ 17 11602
+ 11112 11615
= 11616 11134
= 11615 1
+ 5 11596
+ 3360 11619
+ 17 11601
+ 3260 11621
= 11622 11141
+ 17 11148
+ 11115 25
= 11624 11625
spec 10732 11094 10733
spec 11626 1570 11627
refl 11620
law 11629
subst 11623 11619 11510 11628 11630
+ 17 11141
+ 3260 25
= 11632 11633
spec 10732 3360 10733
spec 11634 11596 11635
subst 11618 11620 11511 11631 11636
refl 11614
law 11638
subst 11617 11613 11511 11637 11639
+ 17 11134
+ 11112 25
= 11641 11642
spec 10732 11091 10733
spec 11643 11597 11644
subst 11612 11614 11512 11640 11645
refl 11608
law 11647
subst 11611 11607 11512 11646 11648
+ 17 11127
+ 2608 25
= 11650 11651
spec 10732 64 10733
spec 11652 11598 11653
subst 11606 11608 11513 11649 11654
+ 1570 11590
+ 5 11656
+ 2370 11593
+ 17 11658
= 11659 25
= 11658 1
+ 1570 11589
+ 64 11662
+ 2370 11592
+ 2608 11664
= 11665 11127
= 11664 1
+ 1570 11276
+ 11091 11668
+ 2370 11278
+ 11112 11670
= 11671 11134
= 11670 1
+ 1570 11094
+ 3360 11674
+ 2370 11115
+ 3260 11676
= 11677 11141
spec 11167 11094 11168
refl 11675
law 11680
subst 11678 11674 11596 11679 11681
+ 2370 11141
+ 3260 11165
= 11683 11684
+ 3017 8
+ 3017 1
+ 5 11687
= 11686 11688
all 11689
spec 34 1570 1686
spec 11690 3360 11691
spec 11685 11094 11692
subst 11673 11675 11597 11682 11693
refl 11669
law 11695
subst 11672 11668 11597 11694 11696
+ 2370 11134
+ 11112 11165
= 11698 11699
spec 11690 11091 11691
spec 11700 11276 11701
subst 11667 11669 11598 11697 11702
refl 11663
law 11704
subst 11666 11662 11598 11703 11705
+ 2370 11127
+ 2608 11165
= 11707 11708
spec 11690 64 11691
spec 11709 11589 11710
subst 11661 11663 11599 11706 11711
refl 11657
law 11713
subst 11660 11656 11599 11712 11714
+ 11515 1
+ 17 11165
= 11716 11717
spec 10390 1570 10391
spec 11718 11590 11719
subst 11595 11657 11600 11715 11720
subst 11595 11600 11513 11655 11721
* 51 11151
* 11582 11151
+ 11723 11724
* 51 11515
* 11585 11515
+ 11726 11727
= 11728 1
+ 11151 11724
+ 11515 11727
= 11731 11716
= 11727 1
+ 11091 11094
+ 11469 11734
+ 11112 11115
+ 11471 11736
= 11737 1
+ 3360 11734
+ 64 11739
+ 3260 11736
+ 2608 11741
= 11742 11127
+ 3260 11134
+ 11112 11141
= 11744 11745
+ 11207 1
+ 5 11747
= 11210 11748
all 11749
spec 34 3360 1686
spec 11750 11091 11751
spec 11746 11094 11752
refl 11740
law 11754
subst 11743 11739 11589 11753 11755
spec 11474 11734 11475
subst 11738 11740 11590 11756 11757
* 2612 11151
+ 11479 11759
* 5 11515
* 2975 11515
+ 11761 11762
= 11763 1
+ 11469 11759
+ 11471 11762
= 11766 11472
= 11762 1
* 2612 5
* 2612 1570
+ 11769 11770
* 2975 17
* 2975 2370
+ 11772 11773
= 11774 1
+ 11091 11770
+ 11112 11773
= 11777 11134
= 11773 1
* 127 1570
* 1 11780
* 142 2370
* 5 11782
= 11783 59
= 11782 1
* 757 127
* 1433 142
= 11787 3281
refl 11786
law 11789
subst 11788 757 1570 3369 11790
= 1 11787
* 142 701
= 3347 11793
spec 3294 17 3295
spec 11794 127 11795
subst 11792 11786 11780 11796 11790
subst 11785 11786 11330 11791 11797
subst 11785 11330 11093 11335 11798
refl 11781
law 11800
subst 11784 11780 11093 11799 11801
spec 3376 1570 3378
subst 11779 11781 11094 11802 11803
refl 11776
law 11805
subst 11778 11770 11094 11804 11806
+ 1 11773
= 11774 11808
= 11772 1
* 1 163
* 5 161
= 11812 59
refl 11811
law 11814
subst 11813 163 2974 3284 11815
spec 3376 5 3378
subst 11810 11811 11091 11816 11817
refl 11771
law 11819
subst 11809 11769 11091 11818 11820
subst 11775 11776 11734 11807 11821
* 2975 25
+ 11772 3374
= 11823 11824
* 1560 8
* 1560 5
* 1560 1
+ 11827 11828
= 11826 11829
all 11830
spec 74 2612 1686
spec 11831 5 11832
spec 11825 1570 11833
subst 11768 11771 11734 11822 11834
refl 11765
law 11836
subst 11767 11759 11734 11835 11837
+ 1 11762
= 11763 11839
refl 11760
law 11841
subst 11840 11479 11469 11484 11842
subst 11764 11765 11735 11838 11843
* 11585 1
+ 59 3374
= 11845 11846
spec 79 2612 10561
spec 11847 11151 11848
subst 11733 11760 11735 11844 11849
subst 11733 11735 11590 11758 11850
refl 11730
law 11852
subst 11732 11724 11590 11851 11853
+ 1 11727
= 11728 11855
= 11726 1
* 51 1570
+ 372 11858
* 51 2370
+ 7464 11860
= 11861 1
+ 5 11858
+ 17 11860
= 11864 25
spec 56 1570 1686
refl 11863
law 11867
subst 11865 11858 1570 11866 11868
+ 1 11860
= 11861 11870
spec 56 5 1686
refl 11859
law 11873
subst 11871 372 5 11872 11874
subst 11862 11863 11151 11869 11875
* 51 25
+ 7464 55
= 11877 11878
* 51 8
+ 372 55
= 11880 11881
all 11882
spec 74 51 1686
spec 11883 5 11884
spec 11879 1570 11885
subst 11857 11859 11151 11876 11886
refl 11725
law 11888
subst 11856 11723 11151 11887 11889
subst 11729 11730 11591 11854 11890
* 11586 1
+ 55 11845
= 11892 11893
spec 10649 11582 10650
spec 11894 11151 11895
subst 11588 11725 11591 11891 11896
subst 11588 11591 11513 11722 11897
* 11583 839
* 11586 1434
= 11900 11892
refl 11899
law 11902
subst 11901 839 11151 11491 11903
* 1 1434
= 11088 11905
= 966 1
+ 11582 51
+ 11585 51
= 11909 1
+ 51 2612
+ 1 11911
+ 5 371
+ 51 8
= 11913 11914
spec 34 1 1686
spec 33 51 11916
spec 11915 2612 11917
+ 2612 51
+ 1 11919
+ 2975 51
+ 5 11921
= 11922 8
+ 2975 1
+ 1 2975
= 11924 11925
spec 15 2612 1686
spec 11926 51 11927
refl 11920
law 11929
subst 11923 11919 11911 11928 11930
+ 11585 1
+ 5 11924
= 11932 11933
spec 22 2612 10432
spec 11934 51 11935
subst 11910 11920 11912 11931 11936
subst 11910 11912 11583 11918 11937
s 11582
= 1 11909
+ 11582 0
s 11941
+ 11585 0
s 11943
= 11944 208
add0 11582
law 11946
refl 11942
law 11948
subst 11945 11941 11582 11947 11949
addS 11582 0
law 11951
subst 11910 11942 11939 11950 11952
refl 11908
law 11954
subst 11940 11908 11939 11953 11955
= 966 208
= 261 1
* 11251 1
* 10627 5
= 11960 1
+ 55 701
+ 372 1337
= 11963 1
+ 1 701
+ 5 1337
= 11966 8
refl 11965
law 11968
subst 11967 701 2612 3383 11969
+ 1 1337
= 11963 11971
refl 11962
law 11973
subst 11972 55 1 11023 11974
subst 11964 11965 11582 11970 11975
* 10627 1
+ 55 1339
= 11977 11978
spec 10649 127 10650
spec 11979 1 11980
subst 11961 11962 11582 11976 11981
= 261 64
refl 281
law 11984
subst 11983 276 11251 11462 11985
subst 11958 11959 11582 11982 11986
refl 838
law 11988
subst 11957 281 11582 11987 11989
subst 11907 11939 11908 11956 11990
subst 11907 11908 11583 11938 11991
refl 840
law 11993
subst 11906 838 11583 11992 11994
subst 11581 11899 11584 11904 11995
subst 11581 11584 11513 11898 11996
refl 841
law 11998
subst 11580 840 11513 11997 11999
subst 11090 11514 11100 11579 12000
subst 11090 11100 845 11509 12001
gen 12002
gen 12003
gen 12004
gen 12005
mp 850 11087 12006
intro 12007
imp 819 9851
all 12009
imp 12010 89
all 12011
imp 12012 89
imp 219 12013
all 12014
spec 12014 1 1686
spec 107 1 1686
mp 107 12016 12017
intro 12018
imp 293 9851
all 12020
imp 12021 89
all 12022
imp 12023 89
imp 249 12024
imp 12014 12025
all 12026
= 7 0
imp 12028 89
all 12029
imp 12030 89
imp 12031 828
all 12032
imp 12033 89
all 12034
imp 12035 89
imp 112 12036
ind 12014
s 4543
* 12039 1
* 309 0
s 12041
= 12040 12042
imp 12043 89
all 12044
imp 12045 89
imp 12031 12046
all 12047
spec 12034 0 1686
spec 196 1 1686
imp 112 201
imp 390 12051
spec 3596 0 3597
spec 12052 1 12053
mp 12031 12054 1686
mp 112 12055 4761
mp 195 12050 12056
intro 12057
dne 12058
intro 12059
gen 12060
mp 12048 12049 12061
intro 12062
intro 12063
mp 12037 12038 12064
spec 9793 5 9794
mp 117 12066 9796
mp 249 12067 1686
mp 219 1686 12068
* 9287 17
s 12070
= 9861 12071
imp 12072 89
all 12073
imp 12074 89
imp 3577 12075
all 12076
imp 12077 89
all 12078
imp 12079 89
* 784 5
= 12081 10061
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
* 890 5
= 12088 10073
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 1401 12095
imp 10007 12096
imp 9285 12097
imp 3653 12098
imp 4533 395
imp 692 12100
all 12101
* 985 5
s 10099
= 12103 12104
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 249 12111
imp 3564 12112
imp 12102 12113
imp 3682 12114
all 12115
imp 772 510
imp 692 12117
all 12118
* 1017 5
* 8546 1
s 12121
= 12120 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 249 12129
imp 779 12130
imp 12119 12131
imp 3720 12132
all 12133
all 12134
spec 800 127 1686
spec 12135 17 12136
spec 12116 17 12137
spec 12099 5 12138
mp 768 12139 1686
mp 775 12140 1686
spec 107 17 1686
mp 3462 12141 12142
mp 1038 12143 1686
* 10204 17
s 12145
= 10232 12146
imp 12147 89
all 12148
imp 12149 89
imp 6756 12150
all 12151
imp 12152 89
all 12153
imp 12154 89
= 7 501
imp 12156 89
all 12157
imp 12158 89
* 9544 1
* 9575 17
s 12161
= 12160 12162
imp 12163 89
all 12164
imp 12165 89
imp 12159 12166
all 12167
imp 12168 89
all 12169
imp 12170 89
* 142 12146
+ 12172 17
* 10204 12173
s 12174
= 10232 12175
imp 12176 89
all 12177
imp 12178 89
imp 6756 12179
all 12180
* 17 10061
+ 12182 1
spec 12169 12183 1686
* 1017 1
= 12185 5
imp 12186 89
all 12187
imp 12188 89
s 10309
* 9915 12190
* 127 12190
+ 12192 5
* 9287 12193
s 12194
= 1 12175
* 10204 1
s 12197
* 142 12198
+ 12199 1
* 10204 12200
s 12201
* 10206 12198
= 12202 12203
* 9575 1
s 12205
* 5 12206
+ 12207 1
* 9575 12208
s 12209
* 9575 5
s 12211
* 12212 12206
= 12210 12213
all 12214
spec 811 9287 1686
spec 12215 127 12216
spec 12204 5 12217
refl 12195
law 12219
subst 12196 12195 12191 12218 12220
imp 3911 89
* 10206 12146
= 10232 12223
imp 12224 89
all 12225
imp 12226 89
* 9575 255
s 12228
= 12185 12229
imp 12230 89
all 12231
imp 12232 89
* 12229 5
= 12185 12234
imp 12235 89
all 12236
imp 12237 89
imp 12233 12238
= 10156 17
imp 12240 89
all 12241
imp 12242 89
= 10156 69
imp 12244 89
all 12245
imp 12246 89
imp 12243 12247
all 12248
* 208 500
s 12250
spec 712 12251 1686
spec 12249 9915 12252
spec 12239 12190 12253
= 12160 12229
imp 12255 89
all 12256
imp 12257 89
imp 4057 12258
spec 12259 1 1686
spec 225 1 1686
spec 224 142 12261
spec 714 142 3578
mp 6756 12263 1686
mp 8693 12262 12264
mp 12222 12265 1686
mp 1442 12260 12266
mp 10236 12254 12267
mp 12227 1686 12268
intro 12269
* 9575 127
s 12271
* 12229 12272
= 12160 12273
imp 12274 89
all 12275
imp 12276 89
subst 1153 1 142 1686 4831
* 501 506
s 12279
* 12280 1
= 12281 5
imp 12282 89
all 12283
imp 12284 89
* 12190 9915
= 1 12223
* 10206 1
* 1 10206
= 12288 12289
spec 66 9915 1686
spec 12290 12190 12291
refl 12191
law 12293
subst 12287 12191 12286 12292 12294
* 8516 1
= 12296 12146
imp 12297 89
all 12298
imp 12299 89
= 12281 12272
imp 12301 89
all 12302
imp 12303 89
* 12272 5
= 12281 12305
imp 12306 89
all 12307
imp 12308 89
imp 12304 12309
* 1115 555
s 12311
* 12312 1
= 12313 17
imp 12314 89
all 12315
imp 12316 89
= 12313 69
imp 12318 89
all 12319
imp 12320 89
imp 12317 12321
all 12322
spec 712 8487 1686
spec 12323 12190 12324
spec 12310 9915 12325
* 8487 17
= 12327 12190
spec 12298 17 1686
mp 12328 12329 1686
intro 12330
mp 12300 12326 12331
subst 12285 12286 12191 12295 12332
subst 12277 142 1 12278 12333
mp 12227 1686 12334
intro 12335
mp 12222 12270 12336
intro 12337
dne 12338
subst 12189 12191 12195 12221 12339
intro 12340
gen 12341
mp 12181 12184 12342
intro 12343
mp 12171 1686 12344
intro 12345
gen 12346
mp 12084 1686 12347
intro 12348
dne 12349
mp 12155 1686 12350
intro 12351
gen 12352
mp 12087 12144 12353
intro 12354
dne 12355
mp 12080 1686 12356
intro 12357
gen 12358
mp 12012 12069 12359
intro 12360
dne 12361
intro 12362
intro 12363
gen 12364
mp 12027 12065 12365
mp 12015 12019 12366
intro 12367
intro 12368
gen 12369
gen 12370
mp 837 12008 12371
intro 12372
s 163
* 17 12374
+ 12375 5
* 127 12376
s 12377
= 12378 1
* 17 17
* 5 12380
* 1 12381
+ 2864 2608
+ 12382 12383
+ 51 12384
s 757
* 12386 12374
= 1 12387
= 12387 1
+ 51 2608
+ 51 2864
* 12390 12391
+ 51 1570
+ 51 2974
* 12393 12394
= 12395 1
+ 12382 2608
+ 12391 12397
* 5 11093
+ 12399 1570
+ 12394 12400
= 12401 1
+ 2864 12397
+ 51 12403
+ 2974 12400
+ 51 12405
= 12406 371
+ 12399 1
+ 2974 12408
+ 2974 1
+ 12399 12410
= 12409 12411
+ 1565 8
+ 1565 1
+ 5 12414
= 12413 12415
all 12416
spec 34 2864 1686
spec 12417 12382 12418
spec 12412 2608 12419
refl 12404
law 12421
subst 12407 12403 12384 12420 12422
+ 12394 1
+ 51 12410
= 12424 12425
+ 10645 1
= 12427 11914
all 12428
spec 23 51 1686
spec 12429 2864 12430
spec 12426 12397 12431
subst 12402 12404 12385 12423 12432
* 51 12391
* 2608 12391
+ 12434 12435
* 51 12394
* 1570 12394
+ 12437 12438
= 12439 1
+ 12391 12435
+ 12394 12438
= 12442 12424
= 12438 1
+ 2608 12382
+ 1570 1
+ 1 1570
= 12446 12447
spec 15 2608 1686
spec 12448 12382 12449
* 2608 2864
+ 11393 12451
* 1570 51
* 1570 2974
+ 12453 12454
= 12455 1
+ 2608 12451
+ 1570 12454
= 12458 12446
= 12454 1
* 1 12380
* 5 12461
* 5 11092
* 17 12463
= 12464 1
* 64 12380
spec 11402 12380 11403
* 59 12380
* 69 11092
* 1 11092
= 12469 12470
= 70 2864
spec 66 5 1686
spec 12472 1 12473
refl 12468
law 12475
subst 12471 59 64 12474 12476
= 1 12469
spec 3275 1 3276
spec 84 12380 12479
subst 12478 12468 12462 12480 12476
subst 12465 12468 12466 12477 12481
subst 12465 12466 12382 12467 12482
* 17 2864
* 5 12484
* 127 2974
* 17 12486
= 12487 70
= 12486 1
* 2864 17
spec 3406 17 3407
* 70 17
* 163 127
= 12493 2612
refl 12492
law 12495
subst 12494 70 2864 2868 12496
= 1 12493
spec 3274 17 3417
subst 12498 12492 12484 12499 12496
subst 12489 12492 12490 12497 12500
subst 12489 12490 12461 12491 12501
refl 12485
law 12503
subst 12488 12484 12461 12502 12504
spec 5482 2864 5483
subst 12460 12485 12462 12505 12506
subst 12460 12462 12382 12483 12507
refl 12457
law 12509
subst 12459 12451 12382 12508 12510
+ 1 12454
= 12455 12512
spec 53 2608 1686
refl 12452
law 12515
subst 12513 11393 2608 12514 12516
subst 12456 12457 12445 12511 12517
* 1570 371
+ 12453 3399
= 12519 12520
* 2370 8
+ 3262 3427
= 12522 12523
all 12524
spec 74 2608 1686
spec 12525 51 12526
spec 12521 2864 12527
subst 12444 12452 12445 12518 12528
subst 12444 12445 12397 12450 12529
refl 12441
law 12531
subst 12443 12435 12397 12530 12532
+ 1 12438
= 12439 12534
= 12437 1
* 51 51
* 51 2864
+ 12537 12538
* 51 2974
+ 12537 12540
= 12541 1
+ 51 12538
+ 51 12540
= 12544 371
spec 56 2864 1686
refl 12543
law 12547
subst 12545 12538 2864 12546 12548
+ 1 12540
= 12541 12550
spec 56 51 1686
refl 12539
law 12553
subst 12551 12537 51 12552 12554
subst 12542 12543 12391 12549 12555
* 51 371
+ 12537 55
= 12557 12558
spec 11883 51 11884
spec 12559 2864 12560
subst 12536 12539 12391 12556 12561
refl 12436
law 12563
subst 12535 12434 12391 12562 12564
subst 12440 12441 12398 12533 12565
* 12393 1
+ 55 3399
= 12567 12568
spec 10649 2608 10650
spec 12569 12391 12570
subst 12396 12436 12398 12566 12571
subst 12396 12398 12385 12433 12572
* 12390 802
* 12393 12374
= 12575 12567
= 12374 1
+ 2864 51
+ 1 2974
= 12410 12579
spec 15 2864 1686
spec 12580 51 12581
s 2864
+ 2974 51
= 1 12584
= 12584 1
+ 2864 0
s 12587
+ 2974 0
s 12589
= 12590 208
add0 2864
law 12592
refl 12588
law 12594
subst 12591 12587 2864 12593 12595
addS 2864 0
law 12597
subst 12586 12588 12583 12596 12598
refl 12578
law 12600
subst 12585 12578 12583 12599 12601
= 12374 208
refl 802
law 12604
subst 12603 70 2864 2868 12605
subst 12577 12583 12578 12602 12606
subst 12577 12578 12391 12582 12607
refl 12574
law 12609
subst 12576 802 12391 12608 12610
* 1 12374
= 12387 12612
= 12386 1
+ 2608 51
spec 12448 51 12449
s 2608
+ 1570 51
= 1 12618
= 12618 1
+ 2608 0
s 12621
+ 1570 0
s 12623
= 12624 208
add0 2608
law 12626
refl 12622
law 12628
subst 12625 12621 2608 12627 12629
addS 2608 0
law 12631
subst 12620 12622 12617 12630 12632
refl 12615
law 12634
subst 12619 12615 12617 12633 12635
= 12386 208
refl 807
law 12638
subst 12637 69 2608 2615 12639
subst 12614 12617 12615 12636 12640
subst 12614 12615 12390 12616 12641
refl 808
law 12643
subst 12613 807 12390 12642 12644
subst 12389 12574 12392 12611 12645
subst 12389 12392 12385 12573 12646
subst 12388 808 12385 12647 12644
+ 12384 51
+ 2974 1570
+ 12399 12650
+ 12651 51
= 12652 1
+ 51 12383
+ 12382 12654
+ 12399 371
+ 51 12408
= 12656 12657
* 17 11114
+ 12659 8
+ 12659 1
+ 5 12661
= 12660 12662
all 12663
spec 34 12382 1686
spec 12664 51 12665
spec 12658 12383 12666
+ 12383 51
+ 12382 12668
+ 12650 51
+ 12399 12670
= 12671 12408
= 12670 1
+ 2864 12390
+ 2974 371
= 12675 12425
spec 12417 51 12418
spec 12676 2608 12677
+ 2864 12615
+ 2974 12618
= 12680 12410
refl 12679
law 12682
subst 12681 12615 12390 12616 12683
+ 12650 1
+ 2974 12446
= 12685 12686
+ 1565 5
+ 12688 1
= 12689 12413
all 12690
spec 23 2864 1686
spec 12691 2608 12692
spec 12687 51 12693
subst 12673 12679 12674 12684 12694
subst 12673 12674 12654 12678 12695
refl 12669
law 12697
subst 12672 12668 12654 12696 12698
+ 12651 1
+ 12399 12685
= 12700 12701
+ 12659 5
+ 12703 1
= 12704 12660
all 12705
spec 23 12382 1686
spec 12706 12383 12707
spec 12702 51 12708
subst 12653 12669 12655 12699 12709
subst 12653 12655 12385 12667 12710
s 12384
= 1 12652
+ 12384 0
s 12714
+ 12651 0
s 12716
= 12717 208
add0 12384
law 12719
refl 12715
law 12721
subst 12718 12714 12384 12720 12722
addS 12384 0
law 12724
subst 12653 12715 12712 12723 12725
refl 12649
law 12727
subst 12713 12649 12712 12726 12728
= 12378 208
= 12377 1
* 1 2608
+ 12732 5
+ 1 12733
* 17 12734
* 5 1570
+ 12736 17
+ 5 12737
* 127 12738
= 12739 1
* 17 12733
+ 70 12741
* 127 12737
+ 163 12743
= 12744 1
+ 2864 12741
+ 2974 12743
= 12747 12410
= 12743 1
* 17 12732
+ 12750 69
* 127 12736
+ 12752 757
= 12753 1
+ 12382 69
+ 12399 757
= 12756 12408
refl 12755
law 12758
subst 12757 69 2608 2615 12759
+ 1 757
= 12753 12761
= 12752 1
* 17 2608
* 1 12764
* 5 11780
= 12766 59
= 11780 1
* 2608 17
spec 5482 17 5483
* 69 17
= 11786 2612
refl 12771
law 12773
subst 12772 69 2608 2615 12774
= 1 11786
spec 5492 17 5493
subst 12776 12771 12764 12777 12774
subst 12768 12771 12769 12775 12778
subst 12768 12769 12381 12770 12779
refl 12765
law 12781
subst 12767 12764 12381 12780 12782
* 2864 2608
spec 3406 2608 3407
* 70 2608
* 163 1570
= 12787 3360
refl 12786
law 12789
subst 12788 70 2864 2868 12790
= 1 12787
spec 3274 2608 3417
subst 12792 12786 12750 12793 12790
subst 12763 12786 12784 12791 12794
subst 12763 12784 12765 12785 12795
subst 12763 12765 12382 12783 12796
refl 12751
law 12798
subst 12762 12750 12382 12797 12799
subst 12754 12755 12397 12760 12800
+ 12736 1
* 127 12802
+ 12752 701
= 12803 12804
spec 11308 12732 11309
spec 12805 5 12806
subst 12749 12751 12397 12801 12807
refl 12746
law 12809
subst 12748 12741 12397 12808 12810
+ 1 12743
= 12744 12812
refl 12742
law 12814
subst 12813 70 2864 2868 12815
subst 12745 12746 12403 12811 12816
spec 11308 1 11309
spec 10497 12733 12818
subst 12740 12742 12403 12817 12819
subst 12740 12403 12384 12420 12820
= 12377 701
= 12376 1
+ 12733 1
+ 12737 5
= 12825 1
+ 12732 13
+ 12736 8
+ 5 12802
= 12828 12829
* 17 2370
+ 12831 8
+ 12831 1
+ 5 12833
= 12832 12834
all 12835
spec 34 12732 1686
spec 12836 1 12837
spec 12830 5 12838
+ 12732 8
+ 12736 18
= 12841 12802
refl 12840
law 12843
subst 12842 8 13 6198 12844
+ 12737 1
+ 12736 25
= 12846 12847
+ 12831 5
+ 12849 1
= 12850 12832
all 12851
spec 23 12732 1686
spec 12852 5 12853
spec 12848 1 12854
subst 12826 12840 12827 12845 12855
subst 12826 12827 12734 12839 12856
= 12376 13
= 12375 1
* 5 12391
* 17 12394
= 12861 1
+ 5 12732
spec 4130 12732 4131
* 5 2864
+ 10482 12865
* 17 2974
+ 2784 12867
= 12868 1
+ 5 12865
+ 17 12867
= 12871 25
= 12867 1
* 64 17
spec 11402 17 11403
* 59 17
* 69 127
= 12877 2612
refl 12876
law 12879
subst 12878 59 64 12474 12880
= 1 12877
spec 84 17 12479
subst 12882 12876 12865 12883 12880
subst 12873 12876 12874 12881 12884
subst 12873 12874 12732 12875 12885
refl 12870
law 12887
subst 12872 12865 12732 12886 12888
+ 1 12867
= 12868 12890
refl 12866
law 12892
subst 12891 10482 5 10507 12893
subst 12869 12870 12863 12889 12894
spec 10514 2864 10515
subst 12862 12866 12863 12895 12896
subst 12862 12863 12733 12864 12897
= 12375 70
refl 803
law 12900
subst 12899 802 12391 12608 12901
subst 12859 12860 12733 12898 12902
refl 804
law 12904
subst 12858 803 12733 12903 12905
subst 12823 12824 12734 12857 12906
refl 805
law 12908
subst 12822 804 12734 12907 12909
subst 12731 12735 12384 12821 12910
refl 806
law 12912
subst 12730 805 12384 12911 12913
subst 12379 12712 12649 12729 12914
subst 12379 12649 12385 12711 12915
subst 12379 12385 808 12648 12916
gen 12917
gen 12918
gen 12919
mp 812 12373 12920
intro 12921
* 7576 5
* 8487 1
s 12924
= 12923 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
= 58 255
imp 12933 89
all 12934
spec 9284 208 1686
spec 475 1 1686
mp 475 12936 12937
= 128 142
imp 12939 89
all 12940
imp 12941 89
spec 3585 127 3598
+ 208 5
= 12944 17
spec 817 5 1686
+ 6 17
= 12947 1
+ 51 13
+ 183 5
= 1 12950
= 12950 1
+ 51 17
+ 12953 5
= 12954 1
+ 51 18
= 12956 371
refl 11914
law 12958
subst 12957 8 13 6198 12959
+ 12953 1
+ 51 25
= 12961 12962
spec 12429 5 12430
spec 12963 1 12964
subst 12955 11914 12949 12960 12965
= 12950 13
= 183 1
+ 5 51
spec 4130 51 4131
+ 17 51
= 1 12971
= 12971 1
s 5260
+ 17 0
s 12975
= 12976 208
refl 12974
law 12978
subst 12977 5260 5 5262 12979
addS 5 0
law 12981
subst 12973 12974 6 12980 12982
refl 12969
law 12984
subst 12972 12969 6 12983 12985
subst 12968 12969 10645 12970 12986
refl 7
law 12988
subst 12967 6 10645 12987 12989
subst 12952 12427 12949 12966 12990
subst 12951 7 12949 12991 12989
+ 371 5
spec 12429 1 12430
spec 12428 5 12994
= 12947 42
= 6 1
+ 1 51
spec 15 1 1686
spec 14 51 12999
= 1 12969
= 12969 1
+ 1 0
s 13003
= 12974 208
add0 1
law 13006
refl 13004
law 13008
subst 13005 13003 1 13007 13009
addS 1 0
law 13011
subst 13002 13004 208 13010 13012
refl 12998
law 13014
subst 13001 12998 208 13013 13015
subst 12997 12998 371 13000 13016
refl 12944
law 13018
subst 12996 208 371 13017 13019
subst 12948 12993 12949 12995 13020
subst 12948 12949 7 12992 13021
subst 12948 7 17 1686 13022
mp 12945 12946 13023
intro 13024
mp 819 12943 13025
mp 12942 13026 1686
mp 1401 12938 13027
* 9426 5
s 12296
= 13029 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
* 7576 1
* 7575 7575
* 7575 13039
s 13040
= 13038 13041
imp 13042 89
all 13043
= 371 7575
imp 13045 89
all 13046
imp 13047 89
spec 755 780 1686
= 371 261
imp 13050 89
all 13051
imp 13052 89
imp 692 13053
imp 4471 13054
spec 699 183 1686
spec 13055 255 13056
mp 4467 13057 10038
mp 3682 13058 1686
mp 13048 13049 13059
* 256 506
s 13061
* 13062 5
s 12281
= 13063 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
* 253 17
* 253 9425
* 13072 13073
+ 13074 5
* 9426 13075
= 13076 13030
imp 13077 89
all 13078
imp 13079 89
* 276 7575
* 4570 13081
+ 13082 1
spec 13069 13083 1686
* 7576 13083
* 8487 13082
s 13086
= 13085 13087
spec 13078 13082 1686
= 13076 1
* 7576 13082
+ 13091 13038
* 9426 13074
+ 13093 13029
= 13094 1
+ 13091 13041
* 9425 9425
* 9425 13097
s 13098
+ 13093 13099
= 13100 1
* 889 13082
s 13102
+ 13091 13103
* 8400 13074
s 13105
+ 13093 13106
= 13107 1
+ 7576 889
* 13109 13082
s 13110
+ 9426 8400
* 13112 13074
s 13113
* 1 13074
s 13115
= 13114 13116
= 1 8516
= 8516 1
+ 276 183
* 13120 500
s 13121
+ 253 276
* 13123 391
s 13124
= 13125 1
+ 7575 889
s 13127
= 1 13112
+ 9426 1
+ 9425 1
s 13131
= 13130 13132
spec 11 7575 1686
spec 13133 889 13134
refl 13109
law 13136
subst 13129 13109 13128 13135 13137
= 13125 208
* 13123 1
+ 264 281
= 13140 13141
+ 256 5
* 13143 1
* 256 1
+ 13145 59
= 13144 13146
all 13147
spec 80 276 1686
spec 13148 183 13149
spec 13142 500 13150
refl 13122
law 13152
subst 13139 13121 13127 13151 13153
subst 13126 13128 13109 13138 13154
s 5355
= 8516 13156
+ 276 17
s 13158
= 1 13123
addS 276 17
law 13161
refl 13120
law 13163
subst 13160 13120 13159 13162 13164
= 256 208
+ 253 127
= 1 13167
refl 13158
law 13169
subst 13168 13158 142 1686 13170
refl 253
law 13172
subst 13166 142 13158 13171 13173
subst 10656 13159 13120 13165 13174
refl 8487
law 13176
subst 13157 253 13120 13175 13177
subst 13119 13122 13109 13155 13178
subst 13118 8487 13109 13179 13177
refl 13111
law 13181
subst 13117 13109 8487 13180 13182
+ 13091 13102
s 13184
+ 13093 13105
s 13186
= 13187 208
= 1 13113
* 13112 1
* 9426 1
* 8400 1
+ 13191 13192
= 13190 13193
+ 13062 5
* 13195 1
* 13062 1
+ 13197 59
= 13196 13198
all 13199
spec 80 7576 1686
spec 13200 889 13201
spec 13194 13082 13202
refl 13110
law 13204
subst 13189 13110 13184 13203 13205
refl 13185
law 13207
subst 13188 13184 13110 13206 13208
addS 13091 13102
law 13210
subst 13108 13185 13111 13209 13211
subst 13108 13111 13087 13183 13212
+ 13093 208
= 13100 13214
= 1 13105
= 13105 1
* 183 4570
* 500 13081
* 13218 13219
* 391 13073
* 1 13221
= 13222 13098
* 276 13072
= 1 13224
= 13224 1
* 276 4555
* 276 17
* 253 13228
= 13229 264
refl 13227
law 13231
subst 13230 4555 500 1686 13232
+ 12736 2974
+ 2608 13234
+ 5 13235
= 1 13229
= 13229 1
+ 5 2608
* 11251 13239
* 10627 11095
= 13241 1
+ 13239 13234
+ 11095 1
+ 17 12446
= 13244 13245
spec 10390 2608 10391
spec 13246 13234 13247
* 51 13239
* 127 13239
+ 13249 13250
* 51 11095
* 142 11095
+ 13252 13253
= 13254 1
+ 13239 13250
+ 11095 13253
= 13257 13244
= 13253 1
+ 2974 12736
+ 1 1565
= 12414 13261
spec 15 2974 1686
spec 13262 12736 13263
* 127 2608
+ 163 13265
* 142 1570
+ 161 13267
= 13268 1
+ 2974 13265
+ 1565 13267
= 13271 12414
= 13267 1
* 5 757
* 17 1433
= 13275 70
refl 13274
law 13277
subst 13276 757 1570 3369 13278
* 2974 17
spec 3271 17 3277
* 163 17
* 161 127
= 13283 2612
refl 13282
law 13285
subst 13284 163 2974 3284 13286
= 1 13283
spec 3290 17 3296
subst 13288 13282 13265 13289 13286
subst 13273 13282 13280 13287 13290
subst 13273 13280 13274 13281 13291
subst 13273 13274 12736 13279 13292
refl 13270
law 13294
subst 13272 13265 12736 13293 13295
+ 1 13267
= 13268 13297
refl 13266
law 13299
subst 13298 163 2974 3284 13300
subst 13269 13270 13260 13296 13301
* 142 25
+ 161 1339
= 13303 13304
* 255 8
+ 1304 1306
= 13306 13307
all 13308
spec 74 127 1686
spec 13309 5 13310
spec 13305 2608 13311
subst 13259 13266 13260 13302 13312
subst 13259 13260 13234 13264 13313
refl 13256
law 13315
subst 13258 13250 13234 13314 13316
+ 1 13253
= 13254 13318
= 13252 1
* 51 2608
+ 372 13321
+ 7464 11858
= 13323 1
+ 5 13321
+ 17 11858
= 13326 25
spec 56 2608 1686
refl 13325
law 13329
subst 13327 13321 2608 13328 13330
+ 1 11858
= 13323 13332
refl 13322
law 13334
subst 13333 372 5 11872 13335
subst 13324 13325 13239 13331 13336
spec 11879 2608 11885
subst 13320 13322 13239 13337 13338
refl 13251
law 13340
subst 13319 13249 13239 13339 13341
subst 13255 13256 13243 13317 13342
spec 11979 13239 11980
subst 13242 13251 13243 13343 13344
subst 13242 13243 13236 13248 13345
* 11251 4555
* 10627 13228
= 13348 11977
= 13228 1
* 12953 5
* 11251 17
= 13352 1
+ 372 69
+ 7464 757
= 13355 1
+ 5 69
+ 17 757
= 13358 25
refl 13357
law 13360
subst 13359 69 2608 2615 13361
= 13355 12761
refl 13354
law 13364
subst 13363 372 5 11872 13365
subst 13356 13357 13239 13362 13366
= 11959 11962
spec 10649 17 10650
spec 13368 5 13369
subst 13353 13354 13239 13367 13370
= 13228 2864
= 276 1
spec 5761 51 5762
= 1 11447
= 11447 1
= 11451 208
add0 17
law 13378
refl 12976
law 13380
subst 13377 12975 17 13379 13381
addS 17 0
law 13383
subst 13376 12976 183 13382 13384
refl 12971
law 13386
subst 13375 12971 183 13385 13387
subst 13373 12971 12953 13374 13388
refl 4555
law 13390
subst 13372 183 12953 13389 13391
subst 13350 13351 13239 13371 13392
refl 13347
law 13394
subst 13349 4555 13239 13393 13395
* 1 13228
= 13229 13397
subst 13398 276 11251 11462 13232
subst 13238 13347 13240 13396 13399
subst 13238 13240 13236 13346 13400
subst 13237 13227 13236 13401 13232
+ 5 2974
* 12953 13403
+ 17 1565
* 11251 13405
= 13406 1
+ 2608 12736
+ 13403 13408
+ 1570 12831
+ 13405 13410
= 13411 1
+ 2974 13408
+ 5 13413
+ 1565 13410
+ 17 13415
= 13416 25
= 13415 1
+ 2608 13260
+ 1565 12831
+ 1570 13420
= 13421 12446
refl 13419
law 13423
subst 13422 13260 13234 13264 13424
+ 1565 12446
+ 1570 12414
= 13426 13427
+ 2932 8
+ 2932 1
+ 5 13430
= 13429 13431
all 13432
spec 34 2974 1686
spec 13433 2608 13434
spec 13428 12736 13435
subst 13418 13419 13235 13425 13436
refl 13414
law 13438
subst 13417 13413 13235 13437 13439
+ 13405 1
+ 17 12414
= 13441 13442
spec 10390 2974 10391
spec 13443 13408 13444
subst 13412 13414 13236 13440 13445
* 51 13403
* 17 13403
+ 13447 13448
* 51 13405
* 127 13405
+ 13450 13451
= 13452 1
+ 13403 13448
+ 13405 13451
= 13455 13441
= 13451 1
+ 69 12867
* 127 1565
+ 757 13459
= 13460 1
+ 2608 12867
+ 1570 13459
= 13463 12446
= 13459 1
* 2608 127
spec 5482 127 5483
* 757 142
= 13468 3281
refl 12877
law 13470
subst 13469 69 2608 2615 13471
= 1 13468
spec 5492 127 5493
subst 13473 12877 12867 13474 13471
subst 13465 12877 13466 13472 13475
subst 13465 13466 12736 13467 13476
refl 13462
law 13478
subst 13464 12867 12736 13477 13479
+ 1 13459
= 13460 13481
refl 13458
law 13483
subst 13482 69 2608 2615 13484
subst 13461 13462 13408 13480 13485
* 127 25
+ 757 701
= 13487 13488
spec 11308 5 11309
spec 13489 2974 13490
subst 13457 13458 13408 13486 13491
refl 13454
law 13493
subst 13456 13448 13408 13492 13494
+ 1 13451
= 13452 13496
= 13450 1
+ 372 12540
* 51 1565
+ 7464 13500
= 13501 1
+ 5 12540
+ 17 13500
= 13504 25
spec 56 2974 1686
refl 13503
law 13507
subst 13505 12540 2974 13506 13508
+ 1 13500
= 13501 13510
refl 13499
law 13512
subst 13511 372 5 11872 13513
subst 13502 13503 13403 13509 13514
spec 11879 2974 11885
subst 13498 13499 13403 13515 13516
refl 13449
law 13518
subst 13497 13447 13403 13517 13519
subst 13453 13454 13409 13495 13520
spec 13368 13403 13369
subst 13407 13449 13409 13521 13522
subst 13407 13409 13236 13446 13523
* 12953 4570
* 11251 13072
= 13526 11959
= 13072 1
* 11251 5
* 10627 17
= 13530 1
+ 372 163
+ 7464 161
= 13533 1
+ 5 163
+ 17 161
= 13536 25
refl 13535
law 13538
subst 13537 163 2974 3284 13539
+ 1 161
= 13533 13541
refl 13532
law 13543
subst 13542 372 5 11872 13544
subst 13534 13535 13403 13540 13545
spec 11979 5 11980
subst 13531 13532 13403 13546 13547
= 13072 2864
refl 4570
law 13550
subst 13549 276 11251 11462 13551
subst 13528 13529 13403 13548 13552
refl 13525
law 13554
subst 13527 4570 13403 13553 13555
* 1 13072
= 13224 13557
refl 13218
law 13559
subst 13558 183 12953 13389 13560
subst 13226 13525 13404 13556 13561
subst 13226 13404 13236 13524 13562
subst 13226 13236 13227 13402 13563
subst 13226 13227 7575 13233 13564
subst 13225 13218 7575 13565 13560
* 9425 1
= 13567 13098
= 1 13221
= 13221 1
* 500 276
* 13571 7575
* 391 253
* 13573 9425
* 1 9425
= 13574 13575
spec 5356 276 5357
refl 13572
law 13578
subst 13576 13571 7575 13577 13579
= 1 13574
* 13573 1
* 391 264
= 13582 13583
spec 5384 276 5385
spec 13584 7575 13585
subst 13581 13572 13219 13586 13579
subst 13570 13572 13039 13580 13587
refl 13219
law 13589
subst 13569 13219 13039 13588 13590
refl 13040
law 13592
subst 13568 13039 13219 13591 13593
subst 13223 7575 13218 13566 13594
* 13072 1
* 8400 13596
* 13224 2495
= 13597 13598
* 8446 59
* 261 3864
= 13600 13601
all 13602
* 256 17
* 13604 59
* 572 70
= 13605 13606
all 13607
all 13608
spec 763 183 1686
spec 13609 500 13610
spec 13603 4570 13611
spec 13599 13081 13612
subst 13217 13220 13040 13595 13613
refl 13102
law 13615
subst 13216 13102 13040 13614 13616
refl 13096
law 13618
subst 13215 13040 13102 13617 13619
subst 13101 13104 13087 13213 13620
+ 13093 1
= 13094 13622
refl 13092
law 13624
subst 13623 13038 13041 1686 13625
subst 13095 13096 13087 13621 13626
+ 13074 1
* 9426 13628
+ 13093 13191
= 13629 13630
* 13062 8
+ 13063 13197
= 13632 13633
all 13634
spec 74 7576 1686
spec 13635 13082 13636
spec 13631 1 13637
subst 13090 13092 13087 13627 13638
mp 13088 13089 13639
intro 13640
mp 13080 13084 13641
intro 13642
mp 13071 1686 13643
intro 13644
gen 13645
mp 13044 13060 13646
intro 13647
dne 13648
mp 13037 1686 13649
intro 13650
gen 13651
mp 12935 13028 13652
intro 13653
dne 13654
mp 12932 1686 13655
intro 13656
gen 13657
mp 248 1686 13658
intro 13659
dne 13660
intro 13661
intro 13662
intro 13663
intro 13664
gen 13665
gen 13666
gen 13667
gen 13668
mp 801 12922 13669
intro 13670
* 1433 69
= 13672 1
* 127 83
* 127 69
* 142 13675
= 13676 1
* 127 11401
* 161 163
= 1 13679
spec 3290 70 3296
refl 759
law 13682
subst 13680 759 13678 13681 13683
= 13676 1339
= 13675 1
* 17 163
= 1 13687
= 13687 1
= 13687 70
refl 11401
law 13691
subst 13690 70 2864 2868 13692
subst 13689 12865 12732 12886 13693
subst 13688 11401 12732 13694 13692
* 17 64
= 13265 1
* 1 69
= 13274 59
refl 13698
law 13700
subst 13699 69 2608 2615 13701
* 2864 5
spec 3406 5 3407
* 70 5
= 13282 2864
refl 13705
law 13707
subst 13706 70 2864 2868 13708
= 1 13282
spec 3274 5 3417
subst 13710 13705 13696 13711 13708
subst 13697 13705 13703 13709 13712
subst 13697 13703 13698 13704 13713
subst 13697 13698 12732 13702 13714
= 13675 701
refl 83
law 13717
subst 13716 59 64 12474 13718
subst 13686 13696 12732 13715 13719
subst 13686 12732 11401 13695 13720
refl 13674
law 13722
subst 13685 83 11401 13721 13723
subst 13677 13678 759 13684 13724
spec 11794 59 11795
subst 13673 13674 759 13725 13726
gen 13727
gen 13728
gen 13729
gen 13730
mp 764 13671 13731
intro 13732
* 17 12380
s 13734
= 4558 13735
imp 13736 89
all 13737
imp 13738 89
s 59
* 6 13740
= 13741 750
spec 13737 13740 1686
s 64
* 208 13744
* 1 1
* 1 13746
s 13747
= 13745 13748
* 6 5
s 13750
* 404 13751
= 13752 1
+ 13746 13747
+ 13746 13754
+ 13746 13755
+ 1 13756
+ 1 13757
+ 1 13758
+ 51 13759
+ 51 13760
* 208 208
* 208 13762
s 13763
* 6 6
* 6 13765
s 13766
= 1 13767
= 13767 1
+ 13760 51
+ 748 749
+ 748 13771
+ 748 13772
+ 5 13773
+ 5 13774
+ 5 13775
+ 51 13776
+ 13777 51
= 13778 1
+ 13759 51
+ 51 13780
+ 13776 51
+ 51 13782
= 13783 371
= 13782 1
+ 51 13758
+ 1 13786
spec 11915 13758 11917
+ 13758 51
+ 1 13789
+ 13775 51
+ 5 13791
= 13792 8
= 13791 1
+ 51 13757
+ 1 13795
spec 11915 13757 11917
+ 13757 51
+ 1 13798
+ 13774 51
+ 5 13800
= 13801 8
= 13800 1
+ 51 13756
+ 1 13804
spec 11915 13756 11917
+ 13756 51
+ 1 13807
+ 13773 51
+ 5 13809
= 13810 8
= 13809 1
+ 51 13755
+ 13746 13813
+ 748 371
+ 748 1
+ 51 13816
= 13815 13817
+ 12380 8
+ 12380 1
+ 5 13820
= 13819 13821
all 13822
spec 34 13746 1686
spec 13823 51 13824
spec 13818 13755 13825
+ 13755 51
+ 13746 13827
+ 13772 51
+ 748 13829
= 13830 13816
= 13829 1
+ 51 13754
+ 13746 13833
spec 13818 13754 13825
+ 13754 51
+ 13746 13836
+ 13771 51
+ 748 13838
= 13839 13816
= 13838 1
+ 51 13747
+ 13746 13842
spec 13818 13747 13825
+ 13747 51
+ 13746 13845
+ 749 51
+ 748 13847
= 13848 13816
+ 749 1
+ 1 749
= 13850 13851
spec 15 13747 1686
spec 13852 51 13853
refl 13846
law 13855
subst 13849 13845 13842 13854 13856
+ 13771 1
+ 748 13850
= 13858 13859
+ 12380 5
+ 13861 1
= 13862 13819
all 13863
spec 23 13746 1686
spec 13864 13747 13865
spec 13860 51 13866
subst 13841 13846 13843 13857 13867
subst 13841 13843 13833 13844 13868
refl 13837
law 13870
subst 13840 13836 13833 13869 13871
+ 13772 1
+ 748 13858
= 13873 13874
spec 13864 13754 13865
spec 13875 51 13876
subst 13832 13837 13834 13872 13877
subst 13832 13834 13813 13835 13878
refl 13828
law 13880
subst 13831 13827 13813 13879 13881
+ 13773 1
+ 748 13873
= 13883 13884
spec 13864 13755 13865
spec 13885 51 13886
subst 13812 13828 13814 13882 13887
subst 13812 13814 13804 13826 13888
refl 13808
law 13890
subst 13811 13807 13804 13889 13891
+ 13774 1
+ 5 13883
= 13893 13894
spec 22 13756 10432
spec 13895 51 13896
subst 13803 13808 13805 13892 13897
subst 13803 13805 13795 13806 13898
refl 13799
law 13900
subst 13802 13798 13795 13899 13901
+ 13775 1
+ 5 13893
= 13903 13904
spec 22 13757 10432
spec 13905 51 13906
subst 13794 13799 13796 13902 13907
subst 13794 13796 13786 13797 13908
refl 13790
law 13910
subst 13793 13789 13786 13909 13911
+ 13776 1
+ 5 13903
= 13913 13914
spec 22 13758 10432
spec 13915 51 13916
subst 13785 13790 13787 13912 13917
subst 13785 13787 13760 13788 13918
refl 13781
law 13920
subst 13784 13780 13760 13919 13921
+ 13777 1
+ 51 13913
= 13923 13924
spec 12429 13759 12430
spec 13925 51 13926
subst 13779 13781 13761 13922 13927
s 13760
= 1 13778
+ 13760 0
s 13931
+ 13777 0
s 13933
= 13934 208
add0 13760
law 13936
refl 13932
law 13938
subst 13935 13931 13760 13937 13939
addS 13760 0
law 13941
subst 13779 13932 13929 13940 13942
refl 13770
law 13944
subst 13930 13770 13929 13943 13945
= 13767 208
= 13766 1
+ 1 13746
+ 1 13949
+ 51 13950
* 371 13951
+ 5 748
+ 5 13953
+ 51 13954
* 10645 13955
= 13956 1
+ 1 13755
+ 13951 13958
+ 5 13772
+ 13955 13960
= 13961 1
+ 13950 13958
+ 51 13963
+ 13954 13960
+ 51 13965
= 13966 371
= 13965 1
+ 13949 13958
+ 1 13969
+ 13953 13960
+ 5 13971
= 13972 8
= 13971 1
+ 13746 13958
+ 1 13975
+ 748 13960
+ 5 13977
= 13978 8
+ 748 8
+ 5 13816
= 13980 13981
spec 13823 1 13824
spec 13982 13755 13983
refl 13976
law 13985
subst 13979 13975 13757 13984 13986
+ 13953 1
= 13988 13981
spec 22 13746 10432
spec 13989 13958 13990
subst 13974 13976 13758 13987 13991
refl 13970
law 13993
subst 13973 13969 13758 13992 13994
+ 13954 1
+ 5 13988
= 13996 13997
spec 22 13949 10432
spec 13998 13958 13999
subst 13968 13970 13759 13995 14000
refl 13964
law 14002
subst 13967 13963 13759 14001 14003
+ 13955 1
+ 51 13996
= 14005 14006
spec 12429 13950 12430
spec 14007 13958 14008
subst 13962 13964 13760 14004 14009
* 51 13951
* 1 13951
+ 14011 14012
* 51 13955
* 5 13955
+ 14014 14015
= 14016 1
+ 13951 14012
+ 13955 14015
= 14019 14005
= 14015 1
* 1 13950
+ 52 14022
* 5 13954
+ 10482 14024
= 14025 1
+ 1 14022
+ 5 14024
= 14028 8
= 14024 1
* 1 13949
+ 13746 14031
* 5 13953
+ 748 14033
= 14034 13816
* 5 8
+ 748 59
= 14036 14037
spec 73 1 10535
spec 14038 13746 14039
refl 14032
law 14041
subst 14035 14031 13754 14040 14042
spec 14038 13949 14039
subst 14030 14032 13755 14043 14044
refl 14027
law 14046
subst 14029 14022 13755 14045 14047
+ 1 14024
= 14025 14049
refl 14023
law 14051
subst 14050 52 1 10543 14052
subst 14026 14027 13958 14048 14053
spec 10550 13950 10551
subst 14021 14023 13958 14054 14055
refl 14018
law 14057
subst 14020 14012 13958 14056 14058
+ 1 14015
= 14016 14060
= 14014 1
* 51 13950
+ 12537 14063
* 51 13954
+ 12537 14065
= 14066 1
+ 51 14063
+ 51 14065
= 14069 371
= 14065 1
* 51 13949
+ 55 14072
* 51 13953
+ 372 14074
= 14075 1
+ 1 14072
+ 5 14074
= 14078 8
= 14074 1
* 51 13746
+ 55 14081
* 51 748
+ 372 14083
= 14084 1
+ 1 14081
+ 5 14083
= 14087 8
spec 56 13746 1686
refl 14086
law 14090
subst 14088 14081 13746 14089 14091
+ 1 14083
= 14084 14093
refl 14082
law 14095
subst 14094 55 1 11023 14096
subst 14085 14086 13949 14092 14097
spec 11883 1 11884
spec 11882 13746 14099
subst 14080 14082 13949 14098 14100
refl 14077
law 14102
subst 14079 14072 13949 14101 14103
+ 1 14074
= 14075 14105
refl 14073
law 14107
subst 14106 55 1 11023 14108
subst 14076 14077 13950 14104 14109
spec 11882 13949 14099
subst 14071 14073 13950 14110 14111
refl 14068
law 14113
subst 14070 14063 13950 14112 14114
+ 1 14065
= 14066 14116
refl 14064
law 14118
subst 14117 12537 51 12552 14119
subst 14067 14068 13951 14115 14120
spec 12559 13950 12560
subst 14062 14064 13951 14121 14122
refl 14013
law 14124
subst 14061 14011 13951 14123 14125
subst 14017 14018 13959 14059 14126
spec 10649 1 10650
spec 10648 13951 14128
subst 13957 14013 13959 14127 14129
subst 13957 13959 13760 14010 14130
* 371 13762
* 10645 13765
= 14133 10646
= 13765 1
* 371 371
* 10645 10645
= 14137 1
+ 371 13949
spec 12428 13949 12994
* 1 371
+ 12557 14141
* 51 10645
* 5 10645
+ 14143 14144
= 14145 1
+ 371 14141
+ 10645 14144
= 14148 12427
= 14144 1
+ 52 13746
+ 10482 748
+ 1 748
= 14152 14153
refl 14151
law 14155
subst 14154 52 1 10543 14156
spec 10550 1 10551
subst 14150 14151 13949 14157 14158
refl 14147
law 14160
subst 14149 14141 13949 14159 14161
+ 1 14144
= 14145 14163
= 14143 1
+ 12537 372
= 14166 1
+ 51 55
+ 51 372
= 14169 371
refl 14168
law 14171
subst 14170 55 1 11023 14172
+ 1 372
= 14166 14174
refl 12558
law 14176
subst 14175 12537 51 12552 14177
subst 14167 14168 371 14173 14178
spec 12559 1 12560
subst 14165 12558 371 14179 14180
refl 14142
law 14182
subst 14164 12557 371 14181 14183
subst 14146 14147 14139 14162 14184
spec 10648 371 14128
subst 14138 14142 14139 14185 14186
subst 14138 14139 13951 14140 14187
* 371 208
* 10645 6
= 14190 10646
refl 14189
law 14192
subst 14191 208 371 13017 14193
* 1 6
= 13765 14195
refl 13762
law 14197
subst 14196 208 371 13017 14198
subst 14135 14189 14136 14194 14199
subst 14135 14136 13951 14188 14200
refl 14132
law 14202
subst 14134 13762 13951 14201 14203
* 1 13765
= 13766 14205
refl 13763
law 14207
subst 14206 208 371 13017 14208
subst 13948 14132 13952 14204 14209
subst 13948 13952 13760 14131 14210
refl 13764
law 14212
subst 13947 13763 13760 14211 14213
subst 13769 13929 13770 13946 14214
subst 13769 13770 13761 13928 14215
subst 13768 13764 13761 14216 14213
+ 51 371
+ 51 13949
* 14218 14219
+ 51 10645
+ 51 13953
* 14221 14222
= 14223 1
+ 1 13958
+ 51 14225
+ 14219 14226
+ 5 13960
+ 51 14228
+ 14222 14229
= 14230 1
+ 13949 14226
+ 51 14232
+ 13953 14229
+ 51 14234
= 14235 371
= 14234 1
+ 13746 14226
+ 1 14238
+ 748 14229
+ 5 14240
= 14241 8
= 14240 1
+ 13746 14225
+ 51 14244
+ 748 14228
+ 51 14246
= 14247 371
= 14246 1
spec 13982 13958 13983
subst 14249 13976 13758 13987 14250
refl 14245
law 14252
subst 14248 14244 13758 14251 14253
spec 13818 14225 13825
subst 14243 14245 13786 14254 14255
refl 14239
law 14257
subst 14242 14238 13786 14256 14258
spec 13989 14226 13990
subst 14237 14239 13787 14259 14260
subst 14237 13787 13760 13788 14261
refl 14233
law 14263
subst 14236 14232 13760 14262 14264
+ 14222 1
+ 51 13988
= 14266 14267
spec 12429 13949 12430
spec 14268 14226 14269
subst 14231 14233 13761 14265 14270
* 51 14219
* 371 14219
+ 14272 14273
* 51 14222
* 10645 14222
+ 14275 14276
= 14277 1
+ 14219 14273
+ 14222 14276
= 14280 14266
= 14276 1
+ 1 13754
+ 14219 14283
+ 5 13771
+ 14222 14285
= 14286 1
+ 13949 14283
+ 51 14288
+ 13953 14285
+ 51 14290
= 14291 371
= 14290 1
+ 13746 14283
+ 1 14294
+ 748 14285
+ 5 14296
= 14297 8
spec 13982 13754 13983
refl 14295
law 14300
subst 14298 14294 13958 14299 14301
spec 13989 14283 13990
subst 14293 14295 14225 14302 14303
refl 14289
law 14305
subst 14292 14288 14225 14304 14306
spec 14268 14283 14269
subst 14287 14289 14226 14307 14308
* 1 14219
+ 14272 14310
* 5 14222
+ 14275 14312
= 14313 1
+ 14219 14310
+ 14222 14312
= 14316 14266
= 14312 1
+ 52 14031
+ 10482 14033
= 14320 1
+ 1 14031
+ 5 14033
= 14323 8
refl 14322
law 14325
subst 14324 14031 13754 14040 14326
+ 1 14033
= 14320 14328
refl 14319
law 14330
subst 14329 52 1 10543 14331
subst 14321 14322 14283 14327 14332
spec 10550 13949 10551
subst 14318 14319 14283 14333 14334
refl 14315
law 14336
subst 14317 14310 14283 14335 14337
+ 1 14312
= 14313 14339
= 14275 1
+ 12537 14072
+ 12537 14074
= 14343 1
+ 51 14072
+ 51 14074
= 14346 371
refl 14345
law 14348
subst 14347 14072 13949 14101 14349
= 14343 14105
refl 14342
law 14352
subst 14351 12537 51 12552 14353
subst 14344 14345 14219 14350 14354
spec 12559 13949 12560
subst 14341 14342 14219 14355 14356
refl 14311
law 14358
subst 14340 14272 14219 14357 14359
subst 14314 14315 14284 14338 14360
spec 10648 14219 14128
subst 14282 14311 14284 14361 14362
subst 14282 14284 14226 14309 14363
refl 14279
law 14365
subst 14281 14273 14226 14364 14366
+ 1 14276
= 14277 14368
refl 14274
law 14370
subst 14369 14272 14219 14357 14371
subst 14278 14279 14227 14367 14372
* 14221 1
+ 55 10646
= 14374 14375
spec 10649 371 10650
spec 14376 14219 14377
subst 14224 14274 14227 14373 14378
subst 14224 14227 13761 14271 14379
* 208 1
s 14381
* 14218 14382
* 14221 13751
= 14384 14374
= 13751 1
+ 13949 51
+ 13953 51
= 14388 1
+ 51 13746
+ 1 14390
spec 11915 13746 11917
+ 13746 51
+ 1 14393
+ 748 51
+ 5 14395
= 14396 8
= 13816 14153
spec 15 13746 1686
spec 14398 51 14399
refl 14394
law 14401
subst 14397 14393 14390 14400 14402
spec 13989 51 13990
subst 14389 14394 14391 14403 14404
subst 14389 14391 14219 14392 14405
s 13949
= 1 14388
+ 13949 0
s 14409
+ 13953 0
s 14411
= 14412 208
add0 13949
law 14414
refl 14410
law 14416
subst 14413 14409 13949 14415 14417
addS 13949 0
law 14419
subst 14389 14410 14407 14418 14420
refl 14387
law 14422
subst 14408 14387 14407 14421 14423
= 13751 208
= 13750 1
* 371 1
* 10645 5
= 14428 1
+ 55 13746
+ 372 748
= 14431 14153
refl 14430
law 14433
subst 14432 55 1 11023 14434
spec 10648 1 14128
subst 14429 14430 13949 14435 14436
= 13750 64
refl 14381
law 14439
subst 14438 208 371 13017 14440
subst 14426 14427 13949 14437 14441
refl 14382
law 14443
subst 14425 14381 13949 14442 14444
subst 14386 14407 14387 14424 14445
subst 14386 14387 14219 14406 14446
refl 14383
law 14448
subst 14385 14382 14219 14447 14449
* 1 13751
= 13752 14451
s 208
= 404 1
+ 371 51
+ 10645 51
= 14456 1
+ 51 12998
+ 51 12969
= 14459 371
refl 14458
law 14461
subst 14460 12998 371 13000 14462
spec 12428 51 12994
subst 14457 14458 14218 14463 14464
s 371
= 1 14456
+ 371 0
s 14468
+ 10645 0
s 14470
= 14471 208
add0 371
law 14473
refl 14469
law 14475
subst 14472 14468 371 14474 14476
addS 371 0
law 14478
subst 14457 14469 14466 14477 14479
refl 14455
law 14481
subst 14467 14455 14466 14480 14482
= 404 208
refl 14453
law 14485
subst 14484 208 371 13017 14486
subst 14454 14466 14455 14483 14487
subst 14454 14455 14218 14465 14488
* 14453 14382
refl 14490
law 14491
subst 14452 14453 14218 14489 14492
subst 13753 14383 14220 14450 14493
subst 13753 14220 13761 14380 14494
subst 13753 13761 13764 14217 14495
subst 13749 208 5 6725 14496
mp 13742 13743 14497
intro 14498
mp 13739 1686 14499
intro 14500
gen 14501
mp 211 6718 14502
intro 14503
dne 14504
intro 14505
gen 14506
mp 756 13733 14507
intro 14508
spec 213 1 1686
mp 207 14510 4834
intro 14511
gen 14512
mp 747 14509 14513
intro 14514
= 8 276
imp 14516 89
all 14517
imp 14518 89
imp 14519 731
imp 692 14520
all 14521
imp 14522 735
imp 14523 89
imp 14524 89
imp 692 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 743 14530
all 14531
imp 1189 731
imp 692 14533
all 14534
imp 14535 215
imp 14536 89
imp 14537 89
imp 692 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
ind 743
= 59 183
imp 14545 89
all 14546
imp 14547 89
imp 1189 14548
imp 692 14549
all 14550
imp 117 89
imp 14551 14552
imp 14553 89
imp 14554 89
imp 475 14555
imp 14556 89
spec 14541 208 1686
mp 475 1686 12937
= 371 0
imp 14560 89
all 14561
imp 14562 89
spec 196 0 1686
spec 4480 1 4481
spec 4479 0 14565
mp 692 14566 1686
mp 1189 14567 1686
mp 14563 14564 14568
intro 14569
dne 14570
intro 14571
intro 14572
gen 14573
mp 14551 1686 14574
mp 117 14575 9796
intro 14576
mp 14554 14559 14577
intro 14578
mp 14557 14558 14579
intro 14580
mp 14543 14544 14581
= 8 253
imp 14583 89
all 14584
imp 14585 89
imp 14586 731
imp 692 14587
all 14588
imp 936 89
imp 14589 14590
imp 14591 89
imp 14592 89
imp 692 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
* 5 183
= 371 14599
imp 14600 89
all 14601
imp 14602 89
* 17 276
= 59 14604
imp 14605 89
all 14606
imp 14607 89
imp 14519 14608
imp 692 14609
all 14610
= 128 14599
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14611 14616
imp 14617 89
imp 14618 89
imp 14603 14619
imp 14620 89
spec 14596 14195 1686
spec 699 1 1686
spec 698 6 14623
mp 692 14624 1686
spec 475 5 1686
mp 4854 14625 14626
mp 14603 1686 14627
= 1 183
imp 14629 89
spec 2769 183 2771
imp 772 399
imp 692 14632
spec 14633 1 1686
mp 692 14634 1686
spec 714 17 3578
spec 224 183 12261
mp 14519 14637 1686
mp 14630 14638 1686
mp 293 14636 14639
mp 727 14635 14640
mp 731 14631 14641
mp 14608 1686 14642
intro 14643
= 64 14599
spec 14606 5 1686
= 2864 14604
subst 1153 1 183 1686 4831
* 1 276
= 281 14649
spec 66 183 1686
spec 14650 5 14651
subst 14647 183 1 14648 14652
mp 14645 14646 14653
intro 14654
mp 14608 1686 14655
intro 14656
mp 14630 14644 14657
intro 14658
dne 14659
intro 14660
intro 14661
gen 14662
mp 14611 1686 14663
= 8 14599
imp 14665 89
all 14666
imp 14667 89
spec 8950 1 8951
spec 9958 14195 14669
mp 136 14670 1686
spec 722 1 1686
spec 721 6 14672
mp 4854 14673 14626
mp 14668 14671 14674
mp 14615 14664 14675
intro 14676
mp 14618 14628 14677
intro 14678
mp 14621 14622 14679
intro 14680
intro 14681
mp 136 1686 1686
intro 14683
intro 14684
mp 736 1686 14685
intro 14686
dne 14687
mp 136 14682 14688
intro 14689
mp 734 1686 1686
intro 14691
intro 14692
mp 736 1686 14693
intro 14694
dne 14695
mp 734 14690 14696
intro 14697
mp 737 1686 1686
intro 14699
intro 14700
mp 739 1686 14701
intro 14702
dne 14703
mp 737 14698 14704
intro 14705
mp 739 1686 9118
intro 14707
dne 14708
mp 692 14706 14709
intro 14710
mp 740 14711 1686
mp 14598 1686 14712
intro 14713
gen 14714
mp 742 1686 14715
intro 14716
dne 14717
intro 14718
gen 14719
mp 14532 14582 14720
gen 14721
mp 745 14515 14722
intro 14723
+ 2784 1
= 14725 69
imp 14726 89
all 14727
imp 14728 89
= 25 2784
imp 14730 89
all 14731
imp 14732 89
= 128 11296
imp 14734 89
all 14735
imp 14736 89
+ 11296 1
= 14738 5
imp 14739 89
all 14740
imp 14741 89
imp 14742 136
imp 14737 14743
spec 9959 10482 9960
spec 14744 59 14745
= 5 10482
imp 1449 136
spec 125 5 1686
spec 14748 10482 14749
= 1 2784
refl 10482
law 14752
subst 14751 10482 5 10507 14753
mp 14747 14750 14754
mp 14733 14746 14755
= 14738 163
imp 14757 89
all 14758
imp 14759 89
imp 692 14760
imp 3462 14761
= 162 1337
imp 14763 89
all 14764
imp 14765 89
imp 123 14766
imp 10007 14767
all 14768
= 4058 163
imp 14770 89
all 14771
imp 14772 89
imp 123 14773
imp 4524 14774
all 14775
all 14776
spec 172 5 1686
spec 14777 5 14778
spec 14769 51 14779
spec 14762 1 14780
mp 3458 14781 3484
mp 692 14782 1686
mp 14729 14756 14783
intro 14784
gen 14785
gen 14786
mp 723 14724 14787
intro 14788
+ 12971 1
= 14790 12969
imp 14791 89
all 14792
imp 14793 89
= 6237 18
imp 14795 89
all 14796
imp 14797 89
imp 14798 9956
all 14799
spec 181 5 1686
spec 14800 1 14801
spec 179 51 14802
= 184 12969
imp 14804 89
all 14805
imp 14806 89
= 14790 183
imp 14808 89
all 14809
imp 14810 89
+ 11447 1
= 14812 276
imp 14813 89
all 14814
imp 14815 89
= 14812 5
imp 14817 89
all 14818
imp 14819 89
imp 3593 14820
imp 14816 14821
+ 10657 1
= 14823 17
imp 14824 89
all 14825
imp 14826 89
= 14823 5
imp 14828 89
all 14829
imp 14830 89
imp 123 14831
imp 14827 14832
all 14833
spec 140 12969 1686
spec 14834 6 14835
spec 14822 12998 14836
= 12969 6
imp 12973 14820
spec 125 12969 1686
spec 14839 6 14840
refl 6
law 14842
subst 14629 6 10645 12987 14843
subst 12973 10645 6 14844 12970
mp 14838 14841 14845
mp 14811 14837 14846
= 7 12969
imp 14848 89
all 14849
imp 14850 89
imp 201 3593
imp 4542 14852
spec 9203 208 9204
spec 14853 12998 14854
mp 188 14855 1686
= 208 12998
imp 12997 201
spec 125 208 1686
spec 14858 12998 14859
subst 13001 12998 371 13000 13015
subst 12997 371 12998 14861 13017
mp 14857 14860 14862
mp 14851 14856 14863
mp 14807 14847 14864
mp 14794 14803 14865
intro 14866
gen 14867
gen 14868
mp 716 14789 14869
intro 14870
= 1339 757
imp 14872 89
all 14873
imp 14874 89
* 127 64
= 14876 69
spec 14873 64 1686
* 142 2608
= 14879 1
* 701 5
* 1337 17
= 14882 2864
refl 14881
law 14884
subst 14883 701 17 1686 14885
= 1 14882
spec 3389 5 3390
subst 14887 14881 14876 14888 14885
subst 14880 14881 69 14886 14889
mp 14877 14878 14890
intro 14891
mp 14875 1686 14892
intro 14893
gen 14894
mp 704 1686 14895
intro 14896
dne 14897
intro 14898
gen 14899
gen 14900
gen 14901
mp 713 14871 14902
intro 14903
+ 12537 1
= 14905 69
imp 14906 89
all 14907
imp 14908 89
= 371 12537
imp 14910 89
all 14911
imp 14912 89
= 14905 5
imp 14914 89
all 14915
imp 14916 89
imp 14917 692
imp 14913 14918
spec 4480 12537 4481
spec 14919 59 14920
= 51 12537
= 51 1
imp 14923 692
spec 125 51 1686
spec 14924 12537 14925
= 1 12537
refl 12537
law 14928
subst 14927 12537 51 12552 14929
mp 14922 14926 14930
mp 14913 14921 14931
= 14905 163
imp 14933 89
all 14934
imp 14935 89
imp 692 14936
imp 874 14937
= 10018 1337
imp 14939 89
all 14940
imp 14941 89
imp 123 14942
imp 768 14943
all 14944
spec 10033 5 10034
spec 14945 51 14946
spec 14938 1 14947
mp 688 14948 1686
mp 692 14949 1686
mp 14909 14932 14950
intro 14951
intro 14952
gen 14953
gen 14954
mp 700 14904 14955
intro 14956
= 0 379
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 377 14962
imp 14963 89
= 0 414
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 412 14969
imp 14970 89
imp 2671 14971
imp 2671 89
= 0 428
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 427 14978
imp 14979 89
imp 14973 14980
imp 14981 89
imp 14972 14982
imp 14983 89
imp 9180 14984
imp 390 14985
all 14986
all 14987
imp 14964 89
imp 14988 14989
imp 14990 89
imp 14991 89
imp 14964 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
spec 681 0 1686
* 51 0
s 14999
= 371 15000
imp 15001 89
all 15002
imp 15003 89
* 1 15000
+ 15005 0
= 0 15006
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
imp 15004 15011
imp 15012 89
* 183 0
s 15014
= 7 15015
imp 15016 89
all 15017
imp 15018 89
* 1 15015
+ 15020 5
= 0 15021
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 15019 15026
imp 15027 89
* 406 0
s 15029
= 405 15030
imp 15031 89
all 15032
imp 15033 89
* 1 15030
+ 15035 6
= 0 15036
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 15034 15041
imp 15042 89
imp 1072 15043
= 7 15030
imp 15045 89
all 15046
imp 15047 89
+ 15035 5
= 0 15049
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
imp 15048 15054
imp 15055 89
imp 1073 15056
imp 15057 89
imp 15044 15058
imp 15059 89
imp 15028 15060
imp 390 15061
all 15062
all 15063
imp 15013 89
imp 15064 15065
imp 15066 89
imp 15067 89
imp 15013 15068
imp 15069 89
spec 14995 0 1686
+ 51 0
= 15072 15000
spec 15002 0 1686
= 15072 1
= 1 15000
= 15000 208
mul0 51
law 15078
refl 15000
law 15080
subst 15077 14999 0 15079 15081
subst 15076 15000 51 15082 15081
add0 51
law 15084
subst 15075 51 15000 15083 15085
mp 15073 15074 15086
intro 15087
mp 15004 1686 15088
* 0 15000
+ 15090 0
= 0 15091
spec 15008 0 1686
= 1 15091
= 15091 1
+ 0 0
add0 0
law 15097
= 15091 13003
= 15090 1
* 0 51
spec 49 51 1686
= 15090 48
refl 15090
law 15104
subst 15103 15000 51 15082 15105
subst 15100 15101 0 15102 15106
refl 15091
law 15108
subst 15099 15090 0 15107 15109
subst 15095 15096 0 15098 15110
subst 15094 15091 0 15111 15109
mp 15092 15093 15112
intro 15113
mp 15010 15089 15114
intro 15115
mp 15013 1686 15116
mp 15064 1686 9216
mp 15013 15118 15116
intro 15119
mp 15067 15117 15120
intro 15121
mp 15070 15071 15122
intro 15123
mp 14997 14998 15124
intro 15125
gen 15126
mp 684 14957 15127
intro 15128
imp 1150 119
imp 2023 15130
all 15131
all 15132
imp 653 15133
all 15134
imp 1764 1805
imp 15136 89
imp 15137 89
imp 386 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 1786 119
imp 15146 15147
all 15148
all 15149
ind 653
imp 1827 206
spec 470 17 1686
spec 15152 1 15153
mp 1786 15154 1686
subst 1153 1 0 15155 4831
spec 15152 5 15153
mp 15146 15157 1686
subst 1449 0 1 15156 15158
intro 15159
intro 15160
gen 15161
gen 15162
mp 15150 15151 15163
= 17 208
imp 2074 15165
imp 2076 1449
imp 15167 89
imp 15166 15168
imp 15169 89
imp 15170 89
imp 2530 15171
imp 15172 89
imp 15173 89
all 15174
= 444 2104
imp 15176 89
all 15177
imp 15178 89
+ 2109 127
= 17 15180
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 15179 15185
imp 15186 89
imp 15187 89
imp 2102 15188
imp 15189 89
imp 15190 89
imp 386 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
imp 2168 209
imp 2170 119
imp 15201 89
imp 15200 15202
imp 15203 89
imp 15204 89
imp 15199 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 2071 15210
imp 2221 209
imp 2223 119
imp 15213 89
imp 15212 15214
imp 15215 89
imp 15216 89
imp 6992 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 7068 15222
all 15223
spec 624 127 1686
spec 15224 17 15225
spec 15211 5 15226
mp 2023 15227 1686
imp 2168 15165
imp 2170 1449
imp 15230 89
imp 15229 15231
imp 15232 89
imp 15233 89
imp 15199 15234
imp 15235 89
imp 15236 89
all 15237
imp 7615 2191
all 15239
all 15240
* 1962 5
s 15242
= 444 15243
imp 15244 89
all 15245
imp 15246 89
* 1 15243
+ 15248 127
= 17 15249
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 15247 15254
imp 15255 89
imp 15256 89
imp 15241 15257
imp 15258 89
imp 15259 89
imp 386 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 7352 209
imp 7354 119
imp 15270 89
imp 15269 15271
imp 15272 89
imp 15273 89
imp 15268 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 2165 15279
imp 505 2191
all 15281
all 15282
imp 15283 539
imp 15284 89
imp 15285 89
imp 386 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
= 59 7767
imp 15295 89
all 15296
imp 15297 89
imp 15298 401
all 15299
imp 15300 421
imp 15300 89
imp 15302 435
imp 15303 89
imp 15301 15304
imp 15305 89
imp 322 15306
imp 554 15307
all 15308
all 15309
imp 15310 587
imp 15311 89
imp 15312 89
imp 386 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 559 607
all 15322
imp 15323 209
imp 15323 89
imp 15325 119
imp 15326 89
imp 15324 15327
imp 15328 89
imp 15329 89
imp 15321 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 15294 15335
all 15336
spec 624 142 1686
spec 15337 127 15338
spec 15280 5 15339
mp 6952 15340 1686
= 127 17
mp 15230 1686 1686
intro 15343
intro 15344
mp 15232 1686 15345
intro 15346
dne 15347
mp 2170 15348 1686
subst 1217 17 1 15349 4868
= 4565 15243
imp 15351 89
all 15352
imp 15353 89
+ 15248 255
= 17 15355
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 15354 15360
imp 15361 89
imp 15362 89
imp 15241 15363
imp 15364 89
imp 15365 89
imp 386 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15268 1449
imp 15374 15375
= 184 1967
imp 15377 89
all 15378
imp 15379 89
imp 15380 15307
all 15381
all 15382
* 2130 5
s 15384
= 254 15385
imp 15386 89
all 15387
imp 15388 89
* 1 15385
+ 15390 142
= 17 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 15389 15396
imp 15397 89
imp 15398 89
imp 15383 15399
imp 15400 89
imp 15401 89
imp 386 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
= 444 15385
imp 15411 89
all 15412
imp 15413 89
+ 15390 127
= 17 15415
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 15414 15420
imp 15421 89
imp 15422 89
imp 15383 15423
imp 15424 89
imp 15425 89
imp 386 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 119
imp 15410 15435
all 15436
spec 15437 5 1686
spec 15376 1 15438
mp 2129 15439 1686
mp 15199 15440 1686
subst 1449 1 17 15350 15441
= 127 6
imp 2168 15443
imp 2170 1448
imp 15445 89
imp 15444 15446
mp 15445 1686 1686
intro 15448
intro 15449
mp 15447 1686 15450
intro 15451
dne 15452
mp 2170 15453 1686
subst 6350 5 17 15442 15454
mp 15342 1686 15455
intro 15456
mp 15229 1686 1686
intro 15458
intro 15459
mp 15232 1686 15460
intro 15461
dne 15462
mp 2168 15463 1686
subst 1217 17 208 15464 4868
= 183 208
subst 15466 5 1 15441 14843
subst 12968 208 17 15465 15467
mp 15444 1686 1686
intro 15469
intro 15470
mp 15447 1686 15471
intro 15472
dne 15473
mp 2168 15474 1686
subst 6350 6 17 15468 15475
mp 15342 1686 15476
intro 15477
mp 2170 15457 15478
intro 15479
dne 15480
intro 15481
mp 15233 1686 1686
intro 15483
intro 15484
mp 15235 1686 15485
intro 15486
dne 15487
mp 15233 15482 15488
intro 15489
mp 15199 1686 1686
intro 15491
intro 15492
mp 15235 1686 15493
intro 15494
dne 15495
mp 15199 15490 15496
intro 15497
mp 15236 15498 1686
mp 15342 1686 15499
intro 15500
gen 15501
mp 15238 15341 15502
intro 15503
dne 15504
intro 15505
mp 15170 1686 1686
intro 15507
intro 15508
mp 15172 1686 15509
intro 15510
dne 15511
mp 15170 15506 15512
intro 15513
mp 2530 1686 1686
intro 15515
intro 15516
mp 15172 1686 15517
intro 15518
dne 15519
mp 2530 15514 15520
intro 15521
mp 15173 15522 1686
mp 37 1686 15523
intro 15524
gen 15525
mp 15175 15228 15526
intro 15527
dne 15528
intro 15529
intro 15530
gen 15531
gen 15532
intro 15533
gen 15534
mp 15135 15164 15535
gen 15536
mp 655 15129 15537
intro 15538
imp 15175 89
= 127 208
imp 2168 15541
imp 2170 4258
imp 15543 89
imp 15542 15544
imp 15545 89
imp 15546 89
imp 15199 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
s 13604
= 7 15553
imp 15554 89
all 15555
imp 15556 89
* 1 15553
+ 15558 5
= 127 15559
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 15557 15564
imp 15565 89
imp 15566 89
all 15567
imp 7384 89
all 15569
imp 15570 89
all 15571
spec 498 5 1686
spec 15572 1 15573
spec 496 127 15574
imp 7352 3229
imp 7354 6350
imp 15577 89
imp 15576 15578
imp 15579 89
imp 15580 89
imp 15268 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
spec 15584 1 1686
= 142 379
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
imp 377 15592
imp 15593 89
= 500 315
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 313 15599
imp 15600 89
= 500 414
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
imp 412 15606
imp 15607 89
imp 1837 15608
= 500 428
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 427 15614
imp 15615 89
imp 1839 15616
imp 15617 89
imp 15609 15618
imp 15619 89
imp 15601 15620
imp 2027 15621
all 15622
all 15623
= 184 2032
imp 15625 89
all 15626
imp 15627 89
+ 2037 17
= 142 15629
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 15628 15634
imp 15635 89
imp 15636 89
imp 15624 15637
imp 15638 89
imp 15639 89
imp 15594 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
spec 15197 17 1686
= 371 7465
imp 15647 89
all 15648
imp 15649 89
+ 7470 0
= 127 15651
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
imp 15650 15656
imp 15657 89
* 406 142
s 15659
= 405 15660
imp 15661 89
all 15662
imp 15663 89
* 1 15660
+ 15665 6
= 255 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 15664 15671
imp 15672 89
imp 561 15673
= 7 15660
imp 15675 89
all 15676
imp 15677 89
+ 15665 5
= 255 15679
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
imp 15678 15684
imp 15685 89
imp 563 15686
imp 15687 89
imp 15674 15688
imp 15689 89
imp 1045 15690
imp 554 15691
all 15692
all 15693
imp 15694 15567
imp 15695 89
imp 15696 89
imp 15658 15697
imp 15698 89
spec 15643 5 1686
mp 15658 1686 1686
= 444 1962
imp 15702 89
all 15703
imp 15704 89
imp 1835 607
all 15706
* 1079 255
s 15708
= 405 15709
imp 15710 89
all 15711
imp 15712 89
* 1 15709
+ 15714 6
= 500 15715
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 15713 15720
imp 15721 89
imp 15707 15722
imp 15707 89
= 7 15709
imp 15725 89
all 15726
imp 15727 89
+ 15714 5
= 500 15729
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 15728 15734
imp 15735 89
imp 15724 15736
imp 15737 89
imp 15723 15738
imp 15739 89
imp 8485 15740
imp 15705 15741
* 406 500
s 15743
= 405 15744
imp 15745 89
all 15746
imp 15747 89
* 1 15744
+ 15749 6
= 391 15750
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
imp 15748 15755
imp 15756 89
imp 2092 15757
= 7 15744
imp 15759 89
all 15760
imp 15761 89
+ 15749 5
= 391 15763
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 15762 15768
imp 15769 89
imp 2094 15770
imp 15771 89
imp 15758 15772
imp 15773 89
imp 903 15774
imp 2134 15775
all 15776
spec 15777 5 1686
spec 15742 1 15778
= 5961 1115
imp 15780 89
all 15781
imp 15782 89
imp 8725 3593
imp 4313 15784
spec 9203 500 9204
spec 15785 501 15786
mp 554 15787 1686
spec 117 500 1686
mp 15783 15788 15789
mp 1119 15779 15790
mp 1045 15791 1686
intro 15792
intro 15793
gen 15794
gen 15795
mp 15694 1686 15796
mp 15566 15797 1686
intro 15798
mp 15696 15701 15799
intro 15800
mp 15699 15700 15801
intro 15802
mp 15645 15646 15803
intro 15804
mp 15199 1686 15805
* 1123 17
s 15807
= 405 15808
imp 15809 89
all 15810
imp 15811 89
* 1 15808
+ 15813 6
= 127 15814
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 15812 15819
imp 15820 89
= 254 15808
imp 15822 89
all 15823
imp 15824 89
+ 15813 142
= 127 15826
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 15825 15831
imp 15832 89
* 1985 127
s 15834
= 4565 15835
imp 15836 89
all 15837
imp 15838 89
* 1 15835
+ 15840 255
= 142 15841
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 15839 15846
imp 15847 89
= 7 15835
imp 15849 89
all 15850
imp 15851 89
+ 15840 5
= 142 15853
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
imp 15852 15858
imp 15859 89
imp 15860 6350
imp 15848 15861
* 2138 142
s 15863
= 184 15864
imp 15865 89
all 15866
imp 15867 89
* 1 15864
+ 15869 17
= 255 15870
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 15868 15875
imp 15876 89
= 7 15864
imp 15878 89
all 15879
imp 15880 89
+ 15869 5
= 255 15882
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 15881 15887
imp 15888 89
imp 15889 119
imp 15877 15890
all 15891
imp 8485 119
imp 8473 15893
all 15894
all 15895
= 391 344
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 342 15901
imp 15902 89
= 391 356
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 355 15908
imp 15909 89
imp 15910 119
imp 15903 15911
all 15912
all 15913
all 15914
spec 369 17 1686
spec 15915 5 15916
spec 15896 253 15917
spec 15892 127 15918
spec 15862 208 15919
mp 15833 15920 1686
imp 2168 15821
= 7 15808
imp 15923 89
all 15924
imp 15925 89
+ 15813 5
= 127 15927
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 15926 15932
imp 15933 89
imp 2170 15934
imp 15935 89
imp 15922 15936
= 4565 256
imp 15938 89
all 15939
imp 15940 89
= 4618 501
imp 15942 89
all 15943
imp 15944 89
* 501 127
s 15946
= 7 15947
imp 15948 89
all 15949
imp 15950 89
* 1 15947
+ 15952 5
= 142 15953
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
imp 15951 15958
imp 15959 89
= 405 15835
imp 15961 89
all 15962
imp 15963 89
+ 15840 6
= 142 15965
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15964 15970
imp 15971 89
imp 7352 15972
imp 7354 15860
imp 15974 89
imp 15973 15975
imp 15976 89
imp 15960 15977
imp 15945 15978
imp 1119 15691
all 15980
spec 15981 142 1686
spec 15979 1 15982
spec 107 253 1686
mp 15941 15983 15984
mp 15566 15985 1686
mp 15922 1686 1686
intro 15987
intro 15988
mp 15937 15986 15989
intro 15990
dne 15991
mp 2168 15992 1686
mp 15821 15921 15993
intro 15994
mp 15542 1686 15995
spec 15862 1 15919
mp 15833 15997 1686
mp 15935 1686 1686
intro 15999
intro 16000
mp 15937 15986 16001
intro 16002
dne 16003
mp 2170 16004 1686
mp 15934 15998 16005
intro 16006
mp 15543 15996 16007
intro 16008
mp 15546 15806 16009
intro 16010
mp 15549 15587 16011
intro 16012
mp 15586 1686 16013
intro 16014
gen 16015
mp 15568 15575 16016
intro 16017
dne 16018
intro 16019
mp 538 1686 1686
intro 16021
intro 16022
mp 540 1686 16023
intro 16024
dne 16025
mp 538 16020 16026
intro 16027
mp 522 1686 1686
intro 16029
intro 16030
mp 540 1686 16031
intro 16032
dne 16033
mp 522 16028 16034
intro 16035
mp 541 1686 1686
intro 16037
intro 16038
mp 543 1686 16039
intro 16040
dne 16041
mp 541 16036 16042
intro 16043
mp 543 1686 8219
intro 16045
dne 16046
mp 386 16044 16047
intro 16048
mp 544 16049 1686
mp 15552 1686 16050
intro 16051
gen 16052
mp 546 1686 16053
intro 16054
dne 16055
mp 15540 1686 16056
intro 16057
gen 16058
mp 549 1686 16059
intro 16060
dne 16061
intro 16062
gen 16063
gen 16064
gen 16065
mp 625 15539 16066
intro 16067
imp 331 89
all 16069
+ 851 5
= 16071 17
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 355 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
* 208 5
spec 487 16082 1686
spec 16081 17 16083
imp 363 89
all 16085
imp 16086 89
spec 16085 1 1686
= 16071 255
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 355 16093
imp 16094 89
imp 16095 363
* 781 1
+ 16097 5
= 16098 500
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 7228 16103
imp 16104 89
imp 16105 7237
all 16106
= 324 391
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 313 16112
imp 16113 89
= 391 315
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 313 16119
imp 16120 89
imp 16114 16121
all 16122
all 16123
spec 492 127 1686
spec 16124 17 16125
spec 16107 5 16126
spec 16096 1 16127
mp 331 16128 1686
mp 322 16088 16129
intro 16130
mp 16087 1686 16131
intro 16132
gen 16133
mp 16070 16084 16134
intro 16135
dne 16136
gen 16137
gen 16138
gen 16139
mp 499 16068 16140
intro 16141
mp 313 1686 1686
intro 16143
intro 16144
mp 330 1686 16145
intro 16146
dne 16147
mp 313 1686 16148
mp 328 1686 1686
intro 16150
intro 16151
mp 330 1686 16152
intro 16153
dne 16154
spec 346 1 1686
+ 9901 17
= 16157 42
= 851 343
spec 66 309 1686
spec 16159 1 16160
refl 324
law 16162
subst 16158 323 314 16161 16163
= 1 16157
subst 16165 324 142 1686 16163
subst 4534 324 315 16164 16166
mp 316 16156 16167
intro 16168
mp 348 1686 16169
intro 16170
gen 16171
mp 327 16155 16172
intro 16173
dne 16174
mp 319 16149 16175
intro 16176
intro 16177
gen 16178
gen 16179
gen 16180
gen 16181
mp 493 16142 16182
intro 16183
= 294 183
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 293 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 486 16194
all 16195
= 6730 0
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
imp 6729 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
ind 486
+ 58 0
= 16208 0
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 475 16213
imp 16214 89
spec 16204 0 1686
* 208 0
+ 16217 0
= 16218 0
spec 16210 0 1686
* 6 0
+ 16221 0
= 16222 1
mul0 208
law 16224
add0 16217
law 16226
subst 16223 16217 0 16225 16227
mp 16219 16220 16228
intro 16229
mp 16212 14559 16230
intro 16231
mp 16215 16216 16232
intro 16233
mp 16206 16207 16234
+ 264 5
= 16236 276
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 3577 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
mp 480 1686 1686
intro 16247
intro 16248
mp 482 1686 16249
intro 16250
dne 16251
+ 13145 5
= 16253 253
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 6756 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
= 6 276
imp 16264 89
= 7504 253
imp 16266 89
all 16267
imp 16268 89
+ 264 183
= 16270 276
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
imp 16269 16275
imp 16276 89
spec 16261 6 1686
imp 12968 89
= 1080 5
imp 16280 89
all 16281
imp 16282 89
imp 16279 16283
imp 3593 16284
spec 225 6 1686
spec 16285 276 16286
mp 9152 16287 1686
mp 16265 16288 1686
mp 16269 1686 16289
+ 281 6
= 16291 183
spec 16272 1 1686
+ 261 183
= 16294 1
s 294
+ 261 17
s 16297
= 16298 208
refl 16296
law 16300
subst 16299 294 17 1686 16301
addS 281 5
law 16303
subst 16295 16296 183 16302 16304
mp 16292 16293 16305
intro 16306
mp 16274 16290 16307
intro 16308
mp 16277 16278 16309
intro 16310
mp 16263 1686 16311
intro 16312
+ 264 0
= 16314 276
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
imp 4471 16319
imp 16320 89
spec 16261 0 1686
spec 475 127 1686
mp 4471 1686 16323
* 276 208
+ 16325 0
= 16326 183
spec 16316 208 1686
* 253 6
+ 16329 0
= 16330 1
+ 281 276
+ 261 253
= 16333 1
+ 64 1
+ 64 183
= 16335 16336
= 1 253
subst 14629 6 276 1686 14843
refl 276
law 16340
subst 16338 276 6 16339 16341
+ 58 6
refl 16343
law 16344
subst 16337 6 276 16342 16345
subst 16334 16291 183 16305 16346
mulS 276 1
law 16348
add0 16325
law 16350
subst 16331 16325 16332 16349 16351
subst 16331 16332 183 16347 16352
mp 16327 16328 16353
intro 16354
mp 16318 16324 16355
intro 16356
mp 16321 16322 16357
intro 16358
mp 16263 1686 16359
intro 16360
mp 16265 16313 16361
intro 16362
dne 16363
mp 16263 1686 16364
intro 16365
gen 16366
mp 479 16252 16367
intro 16368
dne 16369
intro 16370
mp 293 1686 1686
intro 16372
intro 16373
mp 482 1686 16374
intro 16375
dne 16376
mp 293 16371 16377
mp 16246 1686 16378
intro 16379
gen 16380
mp 485 1686 16381
intro 16382
dne 16383
intro 16384
gen 16385
mp 16196 16235 16386
gen 16387
mp 488 16184 16388
intro 16389
gen 4860
mp 476 16390 16391
intro 16392
= 254 7465
imp 16394 89
all 16395
imp 16396 89
+ 7470 142
= 127 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 16397 16403
imp 16404 89
imp 7478 4258
imp 16405 16406
= 184 7427
imp 16408 89
all 16409
imp 16410 89
+ 7432 17
= 142 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
imp 16411 16417
imp 16418 89
= 7 7427
imp 16420 89
all 16421
imp 16422 89
+ 7432 5
= 142 16424
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
imp 16423 16429
imp 16430 89
imp 16431 119
imp 16419 16432
all 16433
= 500 344
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
imp 342 16439
imp 16440 89
= 500 356
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
imp 355 16446
imp 16447 89
imp 16448 119
imp 16441 16449
all 16450
all 16451
all 16452
spec 369 5 1686
spec 16453 1 16454
spec 367 0 16455
spec 16434 17 16456
spec 16407 0 16457
mp 456 16458 1686
mp 386 16459 1686
intro 16460
mp 456 1686 1686
intro 16462
intro 16463
mp 458 1686 16464
intro 16465
dne 16466
mp 456 16461 16467
intro 16468
mp 443 1686 1686
intro 16470
intro 16471
mp 458 1686 16472
intro 16473
dne 16474
mp 443 16469 16475
intro 16476
mp 459 1686 1686
intro 16478
intro 16479
mp 461 1686 16480
intro 16481
dne 16482
mp 459 16477 16483
intro 16484
mp 461 1686 8219
intro 16486
dne 16487
mp 386 16485 16488
intro 16489
mp 462 16490 1686
mp 1216 1686 16491
intro 16492
gen 16493
mp 464 1686 16494
intro 16495
dne 16496
mp 1236 1686 16497
intro 16498
gen 16499
mp 467 1686 16500
intro 16501
dne 16502
intro 16503
gen 16504
gen 16505
mp 471 16393 16506
intro 16507
+ 851 17
= 16509 255
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 342 16514
imp 16515 89
+ 10060 127
= 16517 500
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 9882 16522
imp 16523 89
= 7 9260
imp 16525 89
all 16526
imp 16527 89
+ 10060 5
= 16529 500
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 16528 16534
imp 16535 89
imp 16536 1449
imp 16524 16537
+ 10072 17
= 16539 391
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 9291 16544
imp 16545 89
= 7 9287
imp 16547 89
all 16548
imp 16549 89
+ 10072 5
= 16551 391
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
imp 16550 16556
imp 16557 89
imp 16558 119
imp 16546 16559
all 16560
= 282 506
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 280 16566
imp 16567 89
= 294 506
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 293 16573
imp 16574 89
imp 16575 119
imp 16568 16576
all 16577
all 16578
spec 306 142 1686
spec 16579 308 16580
spec 16561 5 16581
spec 16538 1 16582
+ 9265 5
= 500 16584
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 16528 16589
imp 16590 89
imp 16591 16536
+ 10094 5
= 16593 391
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
imp 894 16598
imp 16599 89
imp 903 16600
all 16601
= 506 315
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
imp 313 16607
imp 16608 89
= 324 506
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 313 16614
imp 16615 89
imp 16609 16616
all 16617
all 16618
spec 335 142 1686
spec 16619 127 16620
spec 16602 17 16621
spec 16592 5 16622
mp 351 16623 1686
mp 16516 16583 16624
spec 16592 1 16622
mp 363 16626 1686
mp 16095 16625 16627
intro 16628
intro 16629
gen 16630
gen 16631
gen 16632
gen 16633
gen 16634
mp 370 16508 16635
intro 16636
mp 321 1686 16145
intro 16638
dne 16639
mp 313 1686 16640
spec 16511 1 1686
= 16157 1
subst 16643 315 142 9826 16164
mp 325 16642 16644
intro 16645
mp 16513 1686 16646
intro 16647
gen 16648
mp 318 9819 16649
intro 16650
dne 16651
mp 328 16641 16652
intro 16653
intro 16654
gen 16655
gen 16656
gen 16657
gen 16658
mp 336 16637 16659
intro 16660
imp 266 89
all 16662
= 262 16297
= 4653 5760
= 142 127
imp 16665 16666
spec 4659 17 4660
spec 16667 261 16668
+ 13604 142
= 16670 1
= 500 1
+ 13145 127
+ 13604 127
= 16673 16674
imp 727 1449
imp 136 16676
spec 229 5 1686
spec 16677 1 16678
= 444 256
imp 16680 89
all 16681
imp 16682 89
= 254 501
imp 16684 89
all 16685
imp 16686 89
+ 572 127
= 16688 500
+ 13145 142
= 16690 500
imp 16691 219
imp 16689 16692
imp 16687 16693
= 4565 1115
imp 16695 89
all 16696
imp 16697 89
+ 2031 142
= 16699 391
* 501 1
+ 16701 255
= 16702 391
imp 16703 219
imp 16700 16704
imp 16698 16705
all 16706
= 4618 1962
imp 16708 89
all 16709
imp 16710 89
+ 2103 255
= 16712 506
* 1115 1
+ 16714 17
= 16715 506
imp 16716 219
imp 16713 16717
imp 16711 16718
all 16719
all 16720
= 254 2130
imp 16722 89
all 16723
imp 16724 89
+ 15242 127
= 16726 555
* 1962 1
+ 16728 17
= 16729 555
imp 16730 219
imp 16727 16731
imp 16725 16732
all 16733
all 16734
all 16735
all 4586
spec 274 255 1686
spec 16737 142 16738
spec 16736 17 16739
spec 16721 127 16740
spec 16707 1 16741
spec 16694 5 16742
mp 16683 16743 1686
mp 266 16744 1686
mp 263 16745 1686
mp 123 16679 16746
= 4565 501
imp 16748 89
all 16749
imp 16750 89
= 16670 500
= 16673 500
imp 16753 727
imp 16752 16754
imp 16751 16755
= 4618 1115
imp 16757 89
all 16758
imp 16759 89
+ 2031 255
= 16761 391
+ 16701 142
= 16763 391
imp 16764 219
imp 16762 16765
imp 16760 16766
all 16767
= 4631 1962
imp 16769 89
all 16770
imp 16771 89
+ 2103 500
= 16773 506
imp 16774 16717
imp 16772 16775
all 16776
all 16777
spec 16736 127 16739
spec 16778 17 16779
spec 16768 5 16780
spec 16756 1 16781
mp 260 16782 1686
mp 263 16783 1686
mp 266 16784 1686
mp 219 16747 16785
subst 1237 5 1 16786 2246
subst 1153 1 5 16787 4831
refl 16297
law 16789
subst 16675 5 1 16788 16790
= 1 16688
refl 265
law 16793
subst 16792 265 255 1686 16794
subst 16672 265 16297 16791 16795
subst 16671 255 16297 16796 1686
mp 16664 16669 16797
mp 15342 1686 16798
intro 16799
gen 16800
mp 16663 1686 16801
intro 16802
dne 16803
mp 37 1686 16804
intro 16805
gen 16806
mp 285 1686 16807
intro 16808
dne 16809
intro 16810
mp 298 1686 1686
intro 16812
intro 16813
mp 300 1686 16814
intro 16815
dne 16816
mp 298 16811 16817
intro 16818
mp 300 1686 16374
intro 16820
dne 16821
mp 293 16819 16822
intro 16823
mp 301 16824 1686
intro 16825
mp 286 1686 1686
intro 16827
intro 16828
mp 288 1686 16829
intro 16830
dne 16831
mp 286 16826 16832
intro 16833
intro 6772
intro 16835
mp 288 1686 16836
intro 16837
dne 16838
mp 280 16834 16839
intro 16840
mp 289 16841 1686
intro 16842
intro 16843
gen 16844
gen 16845
gen 16846
gen 16847
mp 307 16661 16848
intro 16849
s 16670
+ 16851 1
= 16852 16670
imp 16853 89
all 16854
imp 16855 89
spec 196 262 1686
+ 16688 1
= 16858 16670
imp 16859 89
all 16860
imp 16861 89
= 16852 16688
imp 16863 89
all 16864
imp 16865 89
+ 15946 255
s 16867
+ 16868 1
* 501 17
+ 16870 142
= 16869 16871
imp 16872 89
all 16873
imp 16874 89
+ 16871 1
= 16876 5
imp 16877 89
all 16878
imp 16879 89
= 16869 5
imp 16881 89
all 16882
imp 16883 89
imp 16880 16884
imp 16875 16885
* 1115 142
+ 16887 500
s 16888
+ 16889 1
= 16890 17
imp 16891 89
all 16892
imp 16893 89
= 16890 5
imp 16895 89
all 16896
imp 16897 89
imp 123 16898
imp 16894 16899
all 16900
s 262
spec 140 16902 1686
spec 16901 265 16903
spec 16886 262 16904
+ 13604 256
+ 16906 1
= 16907 16688
imp 16908 89
all 16909
imp 16910 89
= 16852 16906
imp 16912 89
all 16913
imp 16914 89
+ 15946 501
= 16869 16916
imp 16917 89
all 16918
imp 16919 89
+ 16916 1
= 16921 5
imp 16922 89
all 16923
imp 16924 89
imp 16925 16884
imp 16920 16926
spec 16901 16333 16903
spec 16927 265 16928
+ 13604 253
+ 16930 1
= 16931 16906
imp 16932 89
all 16933
imp 16934 89
= 16852 16930
imp 16936 89
all 16937
imp 16938 89
+ 15946 256
= 16869 16940
imp 16941 89
all 16942
imp 16943 89
+ 16940 1
= 16945 5
imp 16946 89
all 16947
imp 16948 89
imp 16949 16884
imp 16944 16950
+ 261 276
spec 16901 16952 16903
spec 16951 16333 16953
= 16902 16952
= 16851 1
imp 16956 16884
spec 125 16902 1686
spec 16957 16952 16958
= 1 16930
addS 261 127
law 16961
refl 16952
law 16963
subst 16960 16952 16902 16962 16964
mp 16955 16959 16965
mp 16939 16954 16966
+ 13604 1
= 16968 13604
imp 16969 89
all 16970
imp 16971 89
+ 15946 1
= 16973 15946
imp 16974 89
all 16975
imp 16976 89
+ 15946 5
= 16945 16978
imp 16979 89
all 16980
imp 16981 89
imp 4723 16982
imp 16977 16983
+ 16887 1
= 16985 16887
imp 16986 89
all 16987
imp 16988 89
+ 16887 17
+ 16990 1
+ 16887 5
= 16991 16992
imp 16993 89
all 16994
imp 16995 89
imp 123 16996
imp 16989 16997
all 16998
+ 8071 1
= 17000 127
imp 17001 89
all 17002
imp 17003 89
+ 8071 17
+ 17005 1
= 17006 150
imp 17007 89
all 17008
imp 17009 89
imp 123 17010
imp 17004 17011
all 17012
all 17013
spec 159 261 1686
spec 17014 261 17015
spec 16999 276 17016
spec 16984 253 17017
spec 107 261 1686
mp 16972 17018 17019
mp 260 17020 1686
mp 16935 16967 17021
mp 16915 16929 17022
+ 572 1
= 17024 16688
imp 17025 89
all 17026
imp 17027 89
= 16907 572
imp 17029 89
all 17030
imp 17031 89
= 16921 16870
imp 17033 89
all 17034
imp 17035 89
+ 16870 1
= 17037 5
imp 17038 89
all 17039
imp 17040 89
imp 17041 16925
imp 17036 17042
+ 16887 1115
+ 17044 1
= 17045 17
imp 17046 89
all 17047
imp 17048 89
= 17045 5
imp 17050 89
all 17051
imp 17052 89
imp 123 17053
imp 17049 17054
all 17055
spec 140 16333 1686
spec 17056 264 17057
spec 17043 265 17058
* 256 183
+ 17060 1
= 17061 572
imp 17062 89
all 17063
imp 17064 89
= 16907 17060
imp 17066 89
all 17067
imp 17068 89
* 501 276
= 16921 17070
imp 17071 89
all 17072
imp 17073 89
+ 17070 1
= 17075 5
imp 17076 89
all 17077
imp 17078 89
imp 17079 16925
imp 17074 17080
spec 17056 16329 17057
spec 17081 264 17082
= 16333 16329
= 16906 1
imp 17085 16925
spec 125 16333 1686
spec 17086 16329 17087
= 1 17060
mulS 253 5
law 17090
refl 16329
law 17092
subst 17089 16329 16333 17091 17093
mp 17084 17088 17094
mp 17069 17083 17095
= 17075 2031
imp 17097 89
all 17098
imp 17099 89
imp 3593 17100
imp 15945 17101
= 4631 1115
imp 17103 89
all 17104
imp 17105 89
* 1115 17
+ 17107 1
= 17108 2103
imp 17109 89
all 17110
imp 17111 89
imp 123 17112
imp 17106 17113
all 17114
= 7971 127
imp 17116 89
all 17117
imp 17118 89
* 1962 17
+ 17120 1
= 17121 163
imp 17122 89
all 17123
imp 17124 89
imp 123 17125
imp 17119 17126
all 17127
all 17128
spec 172 253 1686
spec 17129 253 17130
spec 17115 6 17131
spec 17102 1 17132
mp 15941 17133 15984
mp 201 17134 1686
mp 17065 17096 17135
mp 17032 17059 17136
= 265 265
spec 17026 17 1686
mp 17138 17139 16794
intro 17140
mp 17028 17137 17141
mp 16911 17023 17142
mp 16866 16905 17143
= 265 262
= 16688 1
imp 17146 16880
spec 125 265 1686
spec 17147 262 17148
= 1 16670
refl 262
law 17151
subst 17150 262 255 1686 17152
subst 17146 255 262 17153 1686
mp 17145 17149 17154
mp 16862 17144 17155
mp 16856 16857 17156
intro 17157
imp 219 89
spec 251 1 1686
spec 250 5 17160
mp 17159 17161 1686
mp 201 17158 17162
intro 17163
dne 17164
intro 17165
intro 17166
intro 17167
gen 17168
gen 17169
gen 17170
gen 17171
gen 17172
gen 17173
mp 275 16850 17174
intro 17175
imp 1153 89
spec 224 5 12261
mp 219 17178 6481
spec 14748 1 14749
subst 1153 1 5 1686 4831
mp 119 17180 17181
mp 123 1686 17182
intro 17183
mp 17177 17179 17184
intro 17185
gen 17186
gen 17187
mp 252 17176 17188
intro 17189
imp 132 89
= 236 235
= 235 3238
imp 17193 3648
imp 12942 17194
= 3238 236
imp 17196 1448
imp 9956 17197
all 17198
spec 241 5 1686
spec 17199 17 17200
spec 17195 1 17201
imp 14590 772
spec 221 17 1686
spec 17203 5 17204
mp 17191 17205 1686
mp 779 17202 17206
* 127 6
= 1 17208
refl 235
law 17210
subst 17209 235 236 1686 17211
mp 17192 17207 17212
subst 1237 5 17 17213 2246
mp 37 1686 17214
intro 17215
= 3238 235
imp 17217 15342
imp 147 17218
* 142 208
= 17220 236
imp 17221 4280
imp 6256 17222
all 17223
spec 241 17 1686
spec 17224 5 17225
spec 17219 1 17226
mp 132 17227 1686
mp 237 17228 1686
mp 37 1686 17229
intro 17230
mp 17191 17216 17231
intro 17232
dne 17233
intro 17234
gen 17235
gen 17236
gen 17237
mp 245 17190 17238
intro 17239
= 14195 0
= 142 143
= 1 10661
refl 4001
law 17244
subst 17243 4001 127 4003 17245
subst 17242 0 1 4832 17246
subst 6350 128 17 1686 17247
intro 17248
= 16335 0
= 11127 0
imp 17251 206
spec 233 64 1686
spec 17252 1 17253
+ 2608 5
= 17255 1
= 1 14599
mulS 1 5
law 17258
refl 14195
law 17260
subst 17257 14195 16335 17259 17261
subst 17256 14195 0 1686 17262
mp 17250 17254 17263
mp 206 17249 17264
intro 17265
+ 17208 14195
+ 17208 0
= 17267 17268
+ 1 14599
= 17270 13003
= 14599 0
imp 17271 17272
+ 1 14604
= 17274 13
= 14604 5
imp 17275 17276
all 17277
spec 46 14195 1686
spec 17278 0 17279
spec 17273 17208 17280
* 142 183
+ 17282 14599
= 17283 1
* 128 6
* 6108 183
= 17286 1
* 17 6
* 127 183
= 17289 1
+ 17282 0
= 1 17291
add0 17208
law 17293
refl 17268
law 17295
subst 17292 17268 17208 17294 17296
= 1 17282
refl 17208
law 17299
subst 17298 17208 17288 1686 17300
subst 17290 17208 17268 17297 17301
* 1 183
= 17286 17303
refl 17285
law 17305
subst 17304 128 17 1686 17306
subst 17287 17288 17268 17302 17307
+ 2974 127
+ 64 17309
+ 1 17310
= 1 17286
* 5760 10645
+ 5 142
* 17314 12953
= 17315 1
+ 1 64
+ 17317 17309
+ 13239 1
+ 5 11127
= 17319 17320
spec 22 64 10432
spec 17321 17309 17322
* 1 10645
* 127 10645
+ 17324 17325
* 5 12953
* 142 12953
+ 17327 17328
= 17329 1
+ 17317 17325
+ 13239 17328
= 17332 17319
= 17328 1
+ 127 2974
spec 5344 2974 5345
+ 11296 163
+ 2812 161
= 17338 1
+ 127 163
+ 142 161
= 17341 143
refl 17340
law 17343
subst 17342 163 2974 3284 17344
= 17338 13541
spec 53 127 1686
refl 17337
law 17348
subst 17346 11296 127 17347 17349
subst 17339 17340 17335 17345 17350
* 142 371
+ 2812 1339
= 17352 17353
spec 13309 51 13310
spec 17354 5 17355
subst 17334 17337 17335 17351 17356
subst 17334 17335 17309 17336 17357
refl 17331
law 17359
subst 17333 17325 17309 17358 17360
+ 1 17328
= 17329 17362
= 17327 1
+ 52 64
+ 10482 2608
+ 1 2608
= 17366 17367
refl 17365
law 17369
subst 17368 52 1 10543 17370
spec 10550 5 10551
subst 17364 17365 17317 17371 17372
refl 17326
law 17374
subst 17363 17324 17317 17373 17375
subst 17330 17331 17318 17361 17376
* 17314 1
+ 59 1339
= 17378 17379
spec 79 127 10561
spec 17380 10645 17381
subst 17316 17326 17318 17377 17382
subst 17316 17318 17311 17323 17383
* 5760 6
* 17314 183
= 17386 17378
refl 17385
law 17388
subst 17387 6 10645 12987 17389
spec 5344 1 5345
subst 17304 128 5760 17391 17306
subst 17287 17385 17313 17390 17392
subst 17287 17313 17311 17384 17393
subst 17312 17285 17311 17394 17306
+ 17309 17317
+ 1565 142
+ 17397 13239
= 17398 1
+ 64 127
+ 1 17400
+ 2974 17401
+ 2608 142
+ 5 17403
+ 1565 17404
= 17405 1
+ 2974 17400
+ 1 17407
+ 1565 17403
+ 5 17409
= 17410 8
+ 1565 11127
+ 2608 12414
= 17412 17413
spec 13433 64 13434
spec 17414 127 17415
refl 17408
law 17417
subst 17411 17407 17310 17416 17418
spec 13433 1 13434
spec 12416 17400 17420
subst 17406 17408 17311 17419 17421
+ 127 17317
+ 2974 17423
+ 142 13239
+ 1565 17425
= 17426 12414
= 17425 1
+ 127 64
+ 1 17429
+ 142 2608
+ 5 17431
= 17432 8
spec 5344 64 5345
refl 17430
law 17435
subst 17433 17429 17400 17434 17436
spec 10898 64 10899
subst 17428 17430 17401 17437 17438
refl 17424
law 17440
subst 17427 17423 17401 17439 17441
+ 17397 1
+ 1565 143
= 17443 17444
+ 2932 5
+ 17446 1
= 17447 13429
all 17448
spec 23 2974 1686
spec 17449 127 17450
spec 17445 17317 17451
subst 17399 17424 17402 17442 17452
subst 17399 17402 17311 17422 17453
+ 17309 14195
+ 17397 14599
= 17456 17443
= 14599 1
= 14599 59
subst 17459 6 10645 12987 17261
subst 17458 17324 17317 17373 17460
refl 17455
law 17462
subst 17457 14195 17317 17461 17463
= 17283 17270
= 17282 1
= 17282 1339
subst 17467 6 10645 12987 17300
subst 17466 17325 17309 17358 17468
refl 17267
law 17470
subst 17465 17208 17309 17469 17471
subst 17284 17455 17396 17464 17472
subst 17284 17396 17311 17454 17473
subst 17284 17311 17285 17395 17474
subst 17284 17285 17268 17308 17475
mp 17269 17281 17476
mp 17241 17266 17477
mp 15342 1686 17478
intro 17479
gen 17480
mp 131 1686 17481
intro 17482
dne 17483
intro 17484
intro 17485
gen 17486
gen 17487
gen 17488
mp 242 17240 17489
intro 17490
+ 5 208
= 17492 0
= 208 0
imp 17493 17494
imp 232 17495
all 17496
= 13003 0
imp 17498 4808
ind 232
mp 17499 17500 4824
= 9 0
nz 8
law 17503
s 18
= 17505 1
+ 17 6
= 1 17507
addS 5 1
law 17509
refl 17492
law 17511
subst 17508 17492 9 17510 17512
subst 17506 17492 0 1686 17513
mp 17502 17504 17514
intro 17515
dne 17516
intro 17517
intro 17518
gen 17519
mp 17497 17501 17520
gen 17521
mp 234 17491 17522
intro 17523
spec 9203 1 9204
spec 3595 5 17525
spec 7855 1 7856
mp 123 17527 1686
mp 202 17528 1686
mp 201 17526 17529
mp 219 17530 1686
mp 9189 9190 17531
intro 17532
dne 17533
intro 17534
intro 17535
gen 17536
gen 17537
mp 230 17524 17538
intro 17539
mp 207 14510 1686
= 254 127
imp 17542 89
all 17543
imp 17544 89
spec 17543 1 1686
+ 253 5
= 17547 1
= 1 148
refl 150
law 17550
subst 17549 150 17 1686 17551
subst 1217 17 150 17552 4868
= 17547 143
+ 51 5760
+ 127 208
+ 142 6
= 1 17557
= 17557 1
+ 127 371
+ 142 10645
= 17561 1
+ 51 128
+ 51 6108
= 17564 371
refl 17563
law 17566
subst 17565 128 5760 17391 17567
+ 142 371
+ 51 143
= 17569 17570
spec 10888 51 10889
spec 17571 1 17572
subst 17562 17563 17555 17568 17573
= 17557 143
refl 17556
law 17576
subst 17575 208 371 13017 17577
subst 17559 17560 17555 17574 17578
subst 17558 17556 17555 17579 17577
+ 11251 1
+ 10627 5
= 17582 1
+ 10627 1
= 17584 17570
spec 12429 127 12430
spec 17585 1 17586
subst 17583 17563 17555 17568 17587
= 17547 13
refl 444
law 17590
subst 17589 276 11251 11462 17591
subst 17548 17581 17555 17588 17592
subst 17548 17555 17556 17580 17593
subst 17554 208 5 6725 17594
subst 17548 150 17 17553 17595
mp 3586 17546 17596
intro 17597
mp 17545 1686 17598
intro 17599
gen 17600
mp 211 17541 17601
intro 17602
dne 17603
mp 3589 1686 17604
intro 17605
= 127 128
= 1 4001
refl 12975
law 17609
subst 17608 12975 17 13379 17610
subst 17607 0 1 4832 17611
subst 4258 25 5 1686 17612
mp 37 1686 17613
intro 17614
dne 17615
mp 3589 1686 17616
intro 17617
mp 207 17606 17618
intro 17619
dne 17620
mp 3589 1686 17621
intro 17622
gen 17623
mp 122 1686 17624
intro 17625
dne 17626
intro 17627
intro 17628
gen 17629
gen 17630
mp 226 17540 17631
intro 17632
imp 201 89
= 8 183
imp 17635 89
all 17636
imp 17637 89
imp 17634 17638
all 17639
imp 221 17640
all 17641
imp 112 89
imp 17643 1189
all 17644
ind 221
mp 112 1686 4761
intro 17647
dne 17648
intro 17649
gen 17650
mp 17645 17646 17651
spec 190 1 1686
spec 189 17 17653
spec 17203 1 1686
imp 936 4503
spec 190 17 1686
spec 17656 1 17657
mp 136 17658 1686
subst 4475 208 5 6725 17659
mp 3589 1686 17660
intro 17661
mp 735 17655 17662
mp 727 17654 17663
subst 14586 208 5 6725 17664
mp 3493 1686 17665
intro 17666
gen 17667
mp 211 17541 17668
intro 17669
dne 17670
mp 17638 1686 17671
intro 17672
spec 112 6 1686
subst 14519 0 1 4832 17674
mp 17638 1686 17675
intro 17676
mp 207 17673 17677
intro 17678
dne 17679
intro 17680
gen 17681
intro 17682
gen 17683
mp 17642 17652 17684
mp 222 17633 17685
intro 17686
imp 17494 89
= 6 208
imp 17689 89
all 17690
imp 17691 89
imp 17688 17692
imp 213 17693
all 17694
imp 4808 89
= 0 208
imp 17697 89
all 17698
imp 17699 89
imp 17696 17700
ind 213
mp 4808 1686 3620
intro 17703
dne 17704
intro 17705
mp 17701 17702 17706
= 208 208
spec 17690 1 1686
refl 208
law 17710
mp 17708 17709 17711
intro 17712
intro 17713
intro 17714
gen 17715
mp 17695 17707 17716
mp 214 17687 17717
intro 17718
mp 201 17526 1686
spec 125 1 1686
spec 124 5 17721
subst 1237 5 1 1686 2246
mp 1153 17722 17723
mp 219 17720 17724
mp 9189 9190 17725
intro 17726
intro 17727
gen 17728
gen 17729
mp 205 17719 17730
intro 17731
nz 1
law 17733
= 17492 5260
+ 1 6
= 17736 13003
= 6 0
imp 17737 17738
+ 1 183
= 17740 13
= 183 5
imp 17741 17742
all 17743
spec 46 208 1686
spec 17744 0 17745
spec 17739 5 17746
= 17507 1
= 1 12975
refl 5260
law 17750
subst 17749 5260 5 5262 17751
subst 12952 5 5260 17752 1686
+ 17 10645
= 17754 1
+ 17 371
= 17756 12962
spec 10732 51 10733
spec 17757 1 17758
subst 17755 11914 12949 12960 17759
= 17507 25
subst 17761 208 371 13017 17512
subst 17748 11913 12949 17760 17762
subst 17748 12949 7 12992 17763
subst 17748 7 5260 17753 17764
mp 17735 17747 17765
mp 17494 17734 17766
mp 89 1686 17767
intro 17768
gen 17769
mp 194 1686 17770
intro 17771
dne 17772
intro 17773
gen 17774
mp 197 17732 17775
intro 17776
spec 4540 1 1686
+ 276 5
= 17779 208
= 1 150
refl 25
law 17782
subst 17781 25 5 1686 17783
subst 1237 5 25 17784 2246
= 17779 1
+ 51 42
s 25
s 150
= 1 17789
= 17789 1
+ 42 51
+ 5725 51
= 17793 1
+ 1 12953
spec 11915 17 11917
+ 1 12971
+ 5 11447
= 17798 8
refl 17797
law 17800
subst 17799 12971 12953 13374 17801
+ 5725 1
= 17803 10730
spec 22 17 10432
spec 17804 51 17805
subst 17794 17797 17795 17802 17806
subst 17794 17795 17787 17796 17807
s 42
= 1 17793
+ 42 0
s 17811
+ 5725 0
s 17813
= 17814 208
add0 42
law 17816
refl 17812
law 17818
subst 17815 17811 42 17817 17819
addS 42 0
law 17821
subst 17794 17812 17809 17820 17822
refl 17792
law 17824
subst 17810 17792 17809 17823 17825
= 17789 208
refl 17788
law 17828
subst 17827 25 42 5763 17829
subst 17791 17809 17792 17826 17830
subst 17791 17792 17787 17808 17831
subst 17790 17788 17787 17832 17829
+ 11251 5
= 17834 1
+ 51 150
= 17836 371
refl 12962
law 17838
subst 17837 25 42 5763 17839
= 17581 17563
spec 12429 17 12430
spec 17841 1 17842
subst 17835 12962 17787 17840 17843
= 17779 13
refl 184
law 17846
subst 17845 183 12953 13389 17847
subst 17786 12961 17787 17844 17848
subst 17786 17787 17788 17833 17849
subst 17780 25 5 17785 17850
mp 185 17778 17851
intro 17852
mp 4542 1686 17853
intro 17854
gen 17855
mp 122 1686 17856
intro 17857
dne 17858
intro 17859
gen 17860
gen 17861
mp 191 17777 17862
intro 17863
spec 145 1 1686
+ 128 5
= 17866 18
= 6237 128
= 6108 127
imp 17868 17869
= 8641 8
= 8640 5
imp 17871 17872
all 17873
spec 40 128 1686
spec 17874 17 17875
spec 17870 5 17876
+ 6108 17
= 17878 1
+ 1 5725
+ 148 5
= 1 17881
= 17881 1
+ 6027 5
= 17884 1
+ 5 5760
spec 32 127 10748
+ 17 6108
= 17888 25
refl 10730
law 17890
subst 17889 128 5760 17391 17891
+ 6027 1
+ 17 143
= 17893 17894
spec 10390 127 10391
spec 17895 1 17896
subst 17885 10730 17886 17892 17897
subst 17885 17886 17880 17887 17898
= 17881 13
refl 174
law 17901
subst 17900 150 5725 6052 17902
subst 17883 17803 17880 17899 17903
subst 17882 174 17880 17904 17902
+ 5760 5
+ 17314 17
= 17907 1
+ 1 150
+ 5 148
= 17910 8
refl 17909
law 17912
subst 17911 150 5725 6052 17913
+ 17314 1
= 17915 10897
spec 22 127 10432
spec 17916 5 17917
subst 17908 17909 17880 17914 17918
= 17878 42
refl 17866
law 17921
subst 17920 128 5760 17391 17922
subst 17879 17906 17880 17919 17923
subst 17879 17880 174 17905 17924
subst 17879 174 18 1686 17925
mp 17867 17877 17926
mp 129 17865 17927
intro 17928
mp 147 1686 17929
intro 17930
gen 17931
mp 177 1686 17932
intro 17933
dne 17934
intro 17935
gen 17936
gen 17937
gen 17938
mp 182 17864 17939
intro 17940
+ 3242 1
= 17942 161
imp 17943 89
all 17944
imp 17945 89
* 500 142
+ 17947 1
= 17948 3242
imp 17949 89
all 17950
imp 17951 89
+ 2974 1339
+ 3242 17953
= 17954 161
spec 17950 17953 1686
+ 1565 64
+ 17947 17957
= 17958 2612
= 1 10278
refl 856
law 17961
subst 17960 856 142 1686 17962
subst 4070 142 856 17963 4667
* 10278 5
+ 1565 17965
+ 17947 17966
* 10278 1
= 17967 17968
= 1 6108
refl 128
law 17971
subst 17970 128 17 1686 17972
subst 1217 17 128 17973 4868
= 17967 1
+ 2974 2932
+ 2374 17976
+ 64 17977
* 856 128
* 10278 6108
= 1 17980
= 17980 1
+ 5 255
* 17983 5760
+ 17 500
* 17985 17314
= 17986 1
+ 64 2974
+ 2374 2932
+ 17988 17989
+ 2608 1565
+ 5476 2942
+ 17991 17992
= 17993 1
+ 2974 17989
+ 64 17995
+ 1565 17992
+ 2608 17997
= 17998 11127
+ 1565 10360
+ 5476 12414
= 18000 18001
spec 13433 2374 13434
spec 18002 2932 18003
refl 17996
law 18005
subst 17999 17995 17977 18004 18006
+ 17991 1
= 18008 17413
spec 11242 2974 11243
spec 18009 17989 18010
subst 17994 17996 17978 18007 18011
* 5 5760
* 255 5760
+ 18013 18014
* 17 17314
* 500 17314
+ 18016 18017
= 18018 1
+ 17988 18014
+ 17991 18017
= 18021 18008
= 18017 1
+ 1306 3242
+ 3100 17947
= 18025 1
+ 2374 3242
+ 5476 17947
= 18028 10360
spec 10960 127 10961
refl 18027
law 18031
subst 18029 3242 2932 18030 18032
+ 1 17947
= 18025 18034
refl 18024
law 18036
subst 18035 1306 2374 10962 18037
subst 18026 18027 17989 18033 18038
* 500 8
+ 3100 2357
= 18040 18041
spec 6532 1 6533
spec 18042 127 18043
subst 18023 18024 17989 18039 18044
refl 18020
law 18046
subst 18022 18014 17989 18045 18047
+ 1 18017
= 18018 18049
= 18016 1
+ 59 2974
+ 69 1565
= 18053 13261
refl 18052
law 18055
subst 18054 59 64 12474 18056
spec 10498 1 10499
spec 72 127 18058
subst 18051 18052 17988 18057 18059
refl 18015
law 18061
subst 18050 18013 17988 18060 18062
subst 18019 18020 17990 18048 18063
* 17985 1
+ 70 2357
= 18065 18066
* 150 1
+ 701 59
= 18068 18069
all 18070
spec 80 5 1686
spec 18071 255 18072
spec 18067 5760 18073
subst 17987 18015 17990 18064 18074
subst 17987 17990 17978 18012 18075
* 17983 128
* 17985 6108
= 18078 18065
refl 18077
law 18080
subst 18079 128 5760 17391 18081
* 1 6108
= 17980 18083
spec 5832 5 5833
refl 17979
law 18086
subst 18084 856 17983 18085 18087
subst 17982 18077 17984 18082 18088
subst 17982 17984 17978 18076 18089
subst 17981 17979 17978 18090 18087
+ 2374 2974
+ 64 18092
+ 2932 18093
+ 5476 1565
+ 2608 18095
+ 2942 18096
= 18097 1
+ 2932 18092
+ 64 18099
+ 2942 18095
+ 2608 18101
= 18102 11127
= 18101 1
+ 2932 2974
+ 2374 18105
+ 2942 1565
+ 5476 18107
= 18108 10360
+ 2942 1
+ 1 2942
= 18110 18111
spec 15 2932 1686
spec 18112 2974 18113
refl 18106
law 18115
subst 18109 18105 17976 18114 18116
+ 2942 10360
+ 5476 18110
= 18118 18119
+ 3050 8
+ 3050 1
+ 5 18122
= 18121 18123
all 18124
spec 34 2932 1686
spec 18125 2374 18126
spec 18120 2974 18127
subst 18104 18106 17977 18117 18128
refl 18100
law 18130
subst 18103 18099 17977 18129 18131
+ 2942 11127
+ 2608 18110
= 18133 18134
spec 18125 64 18126
spec 18135 18092 18136
subst 18098 18100 17978 18132 18137
* 856 1
+ 2974 18139
+ 2932 18140
+ 2942 17966
= 18142 18110
= 17966 1
+ 64 2374
+ 2974 18145
+ 2608 5476
+ 1565 18147
= 18148 1
+ 2974 2374
+ 64 18150
+ 1565 5476
+ 2608 18152
= 18153 11127
spec 13262 2374 13263
refl 18151
law 18156
subst 18154 18150 18092 18155 18157
spec 17414 2374 17415
subst 18149 18151 18093 18158 18159
= 17966 12414
= 17965 1
* 17983 1
* 17985 5
= 18164 1
+ 59 1306
+ 69 3100
= 18167 1
+ 64 1306
+ 2608 3100
= 18170 11127
refl 18169
law 18172
subst 18171 1306 2374 10962 18173
= 18167 6501
refl 18166
law 18176
subst 18175 59 64 12474 18177
subst 18168 18169 18145 18174 18178
spec 18067 1 18073
subst 18165 18166 18145 18179 18180
= 17965 64
refl 18139
law 18183
subst 18182 856 17983 18085 18184
subst 18162 18163 18145 18181 18185
refl 18140
law 18187
subst 18161 18139 18145 18186 18188
subst 18144 18146 18093 18160 18189
refl 18141
law 18191
subst 18143 18140 18093 18190 18192
+ 1 17966
= 17967 18194
+ 3242 18140
refl 18196
law 18197
subst 18195 3242 2932 18030 18198
subst 17975 18141 18094 18193 18199
subst 17975 18094 17978 18138 18200
subst 17975 17978 17979 18091 18201
subst 17969 128 17 17974 18202
subst 17959 856 142 17964 18203
mp 17955 17956 18204
intro 18205
mp 17952 1686 18206
intro 18207
gen 18208
mp 131 1686 18209
intro 18210
dne 18211
mp 17946 1686 18212
intro 18213
gen 18214
mp 146 1686 18215
intro 18216
dne 18217
intro 18218
intro 18219
gen 18220
gen 18221
gen 18222
gen 18223
mp 173 17941 18224
intro 18225
+ 255 127
+ 18227 1
= 18228 148
imp 18229 89
all 18230
imp 18231 89
+ 500 142
+ 18233 1
= 18234 18227
imp 18235 89
all 18236
imp 18237 89
+ 18227 8
= 18239 148
spec 18236 8 1686
+ 18233 18
= 18242 5760
+ 10278 1
= 18242 18244
= 18242 1
+ 127 255
+ 5 18247
+ 1 18248
+ 856 128
+ 10278 6108
= 1 18251
= 18251 1
+ 17983 5760
+ 17985 17314
= 18255 1
+ 1 18247
+ 5 18257
spec 32 18247 10748
+ 255 5760
+ 5 18260
+ 500 17314
+ 17 18262
= 18263 25
= 18262 1
+ 1 18227
+ 5 18233
= 18267 8
spec 5832 127 5833
refl 18266
law 18270
subst 18268 18227 18247 18269 18271
+ 391 8
+ 5 5961
= 18273 18274
all 18275
spec 34 255 1686
spec 18276 1 18277
spec 5716 127 18278
subst 18265 18266 18257 18272 18279
refl 18261
law 18281
subst 18264 18260 18257 18280 18282
+ 17985 1
+ 17 4525
= 18284 18285
spec 10390 255 10391
spec 18286 5760 18287
subst 18256 18261 18258 18283 18288
subst 18256 18258 18249 18259 18289
+ 17983 128
+ 17985 6108
= 18292 18284
refl 18291
law 18294
subst 18293 128 5760 17391 18295
+ 1 6108
= 18251 18297
refl 18250
law 18299
subst 18298 856 17983 18085 18300
subst 18253 18291 18254 18296 18301
subst 18253 18254 18249 18290 18302
subst 18252 18250 18249 18303 18300
+ 18247 13
+ 142 500
+ 18306 6176
= 18307 1
+ 1 17983
+ 127 18309
+ 5 17985
+ 142 18311
= 18312 1
+ 127 17983
+ 1 18314
+ 142 17985
+ 5 18316
= 18317 8
+ 142 25
= 18319 17894
spec 10888 5 10889
spec 18320 255 18321
refl 18315
law 18323
subst 18318 18314 18248 18322 18324
spec 10898 17983 10899
subst 18313 18315 18249 18325 18326
+ 255 13
+ 127 18328
+ 500 6176
+ 142 18330
= 18331 143
= 18330 1
+ 1 856
+ 5 10278
= 18335 8
refl 18334
law 18337
subst 18336 856 17983 18085 18338
spec 5716 5 18278
subst 18333 18334 18309 18339 18340
refl 18329
law 18342
subst 18332 18328 18309 18341 18343
+ 18306 1
+ 142 4525
= 18345 18346
= 6248 10885
all 18348
spec 23 127 1686
spec 18349 255 18350
spec 18347 13 18351
subst 18308 18329 18310 18344 18352
subst 18308 18310 18249 18327 18353
+ 18247 8
+ 18306 18
= 18356 18345
refl 18355
law 18358
subst 18357 8 13 6198 18359
+ 1 18
= 18242 18361
refl 18239
law 18363
subst 18362 18227 18247 18269 18364
subst 18246 18355 18305 18360 18365
subst 18246 18305 18249 18354 18366
subst 18246 18249 18250 18304 18367
subst 18245 128 17 17974 18368
subst 18243 856 142 17964 18369
mp 18240 18241 18370
intro 18371
mp 18238 1686 18372
intro 18373
gen 18374
mp 131 1686 18375
intro 18376
dne 18377
mp 18232 1686 18378
intro 18379
gen 18380
mp 146 1686 18381
intro 18382
dne 18383
intro 18384
intro 18385
gen 18386
gen 18387
gen 18388
gen 18389
mp 160 18226 18390
intro 18391
= 10896 17
spec 4522 8 1686
+ 255 18
= 18395 1
= 18395 13
= 1 8640
subst 18398 6108 127 1686 8774
refl 127
law 18400
subst 3911 127 6108 18399 18401
+ 1 17314
+ 8640 5
= 1 18404
= 18404 1
+ 8954 5
= 18407 1
+ 5 4653
spec 32 142 10748
+ 17 856
= 18411 25
spec 5468 1 5469
refl 10897
law 18414
subst 18412 143 4653 18413 18415
+ 8954 1
+ 17 4520
= 18417 18418
spec 10390 142 10391
spec 18419 1 18420
subst 18408 10897 18409 18416 18421
subst 18408 18409 18403 18410 18422
= 18404 13
spec 5468 5 5469
refl 6237
law 18426
subst 18424 6108 17314 18425 18427
subst 18406 17915 18403 18423 18428
subst 18405 6237 18403 18429 18427
+ 142 13
+ 255 6176
= 18432 1
+ 5 8640
= 18434 8
refl 18297
law 18436
subst 18435 6108 17314 18425 18437
spec 5717 1 5718
spec 10887 5 18439
subst 18433 18297 18403 18438 18440
= 18395 4520
refl 10896
law 18443
subst 18442 8 13 6198 18444
subst 18396 18431 18403 18441 18445
subst 18396 18403 6237 18430 18446
subst 18397 6108 127 18402 18447
subst 18396 128 17 17974 18448
mp 18393 18394 18449
intro 18450
mp 4524 1686 18451
intro 18452
gen 18453
mp 131 1686 18454
intro 18455
dne 18456
mp 9956 1686 18457
intro 18458
gen 18459
mp 131 1686 18460
intro 18461
dne 18462
intro 18463
intro 18464
gen 18465
gen 18466
gen 18467
mp 141 18392 18468
intro 18469
= 5260 1
spec 121 0 1686
= 12975 1
subst 18473 5 1 1686 5262
mp 18471 18472 18474
intro 18475
intro 18476
gen 18477
gen 18478
mp 126 18470 18479
intro 18480
= 12998 208
spec 115 51 1686
subst 1151 208 371 13017 17711
subst 13002 371 208 18484 13000
mp 18482 18483 18485
intro 18486
gen 18487
mp 118 18481 18488
intro 18489
spec 110 1 1686
mp 3 18491 4207
intro 18492
gen 18493
mp 113 18490 18494
intro 18495
= 13003 1
spec 105 0 1686
mp 18497 18498 13007
intro 18499
gen 18500
mp 108 18496 18501
intro 18502
* 1 0
= 18504 0
spec 100 0 1686
mul0 1
law 18507
mp 18505 18506 18508
intro 18509
gen 18510
mp 103 18503 18511
intro 18512
spec 95 1 1686
mp 56 18514 11023
intro 18515
gen 18516
mp 98 18513 18517
intro 18518
spec 90 51 1686
mp 53 18520 10543
intro 18521
gen 18522
mp 93 18519 18523
intro 18524
* 69 208
* 17 236
= 18526 18527
imp 84 18528
all 18529
* 59 0
* 5 18504
= 18531 18532
ind 84
* 69 0
= 18535 1
= 3990 70
= 1 4810
refl 18504
law 18539
subst 18538 18504 0 18508 18540
refl 4810
law 18542
subst 18537 0 18504 18541 18543
= 1 3990
mul0 5
law 18546
subst 18545 4810 0 18547 18543
subst 1787 4810 18532 18544 18548
mul0 59
law 18550
subst 18536 0 18532 18549 18551
mp 18533 18534 18552
* 757 6
= 18554 1
+ 82 69
* 757 5
+ 18557 757
= 18558 1
+ 83 69
+ 13675 757
= 18561 1
+ 59 5
* 17 18563
+ 69 17
* 127 18565
= 18566 701
= 1 17288
mulS 5 1
law 18569
refl 236
law 18571
subst 18568 236 18563 18570 18572
refl 18564
law 18574
subst 18567 18563 236 18573 18575
= 1 18566
* 127 1202
+ 13675 701
= 18578 18579
spec 11308 59 11309
spec 18580 5 18581
subst 18577 18564 18560 18582 18575
subst 18562 18564 18527 18576 18583
= 18558 12761
refl 18556
law 18586
subst 18585 82 83 1686 18587
subst 18559 18560 18527 18584 18588
mulS 69 1
law 18590
subst 18555 18556 18527 18589 18591
intro 18592
gen 18593
mp 18530 18553 18594
gen 18595
gen 18596
mp 87 18525 18597
intro 18598
* 6208 5
= 18600 1
* 1 18
* 5 6208
= 18603 1
+ 2864 64
+ 2974 2608
= 18606 1
+ 70 64
+ 163 2608
= 18609 3950
spec 66 1 1686
spec 65 5 18611
refl 18608
law 18613
subst 18610 64 59 18612 18614
= 18606 17367
spec 65 17 18611
refl 18605
law 18618
subst 18616 2864 70 18617 18619
subst 18607 18608 77 18615 18620
* 5 128
+ 2974 59
= 18622 18623
spec 73 17 10535
spec 18624 5 18625
subst 18604 18605 77 18621 18626
* 6208 1
* 1 6208
= 18628 18629
spec 66 18 1686
spec 18630 1 18631
subst 18601 18602 77 18627 18632
gen 18633
gen 18634
gen 18635
mp 81 18599 18636
intro 18637
* 17 17492
+ 69 235
= 18639 18640
imp 72 18641
all 18642
* 5 13003
+ 59 4810
= 18644 18645
ind 72
* 17 5260
= 18648 1
= 69 1
+ 59 0
+ 69 0
= 18652 1202
refl 18651
law 18654
subst 18653 0 4810 18548 18655
= 1 18652
add0 59
law 18658
subst 18657 18651 59 18659 18655
subst 18650 18651 18645 18656 18660
= 18648 70
refl 18644
law 18663
subst 18662 13003 1 13007 18664
subst 18649 59 18645 18661 18665
mp 18646 18647 18666
* 127 17507
= 18668 1
* 17 9
* 127 17505
= 18671 1
+ 68 17
* 127 18
+ 18674 127
= 18675 1
+ 71 17
+ 757 163
+ 18678 127
= 18679 1
+ 70 17
+ 69 18681
+ 163 127
+ 757 18683
= 18684 1402
mulS 17 1
law 18686
subst 17209 235 18681 18687 17211
refl 18682
law 18689
subst 18685 18681 235 18688 18690
+ 18678 1
+ 757 3950
= 18692 18693
+ 4261 1
+ 1433 8
= 18695 18696
all 18697
spec 23 69 1686
spec 18698 70 18699
spec 18694 17 18700
subst 18680 18682 18640 18691 18701
= 18675 5760
refl 18673
law 18704
subst 18703 68 71 1686 18705
subst 18676 18677 18640 18702 18706
mulS 17 8
law 18708
subst 18672 18673 18640 18707 18709
= 18668 701
refl 18639
law 18712
subst 18711 17492 9 17510 18713
subst 18669 18670 18640 18710 18714
intro 18715
gen 18716
mp 18643 18667 18717
gen 18718
gen 18719
mp 75 18638 18720
intro 18721
= 236 16082
imp 65 18723
all 18724
= 18504 48
ind 65
= 4810 1
= 1 4210
spec 49 1 1686
refl 48
law 18731
subst 18729 48 0 18730 18732
subst 18728 0 48 18733 18508
mp 18726 18727 18734
= 17288 1
= 18565 1
+ 64 5
* 6 17
= 1 18739
spec 62 1 1686
spec 61 5 18741
refl 16082
law 18743
subst 18740 16082 18738 18742 18744
= 18565 42
refl 18563
law 18747
subst 18746 59 64 1686 18748
subst 18737 18738 16082 18745 18749
subst 18736 18563 16082 18750 18570
intro 18751
gen 18752
mp 18725 18735 18753
gen 18754
mp 67 18722 18755
intro 18756
* 6 208
+ 236 208
= 18758 18759
imp 61 18760
all 18761
+ 18504 0
= 16217 18763
ind 61
= 16221 1
+ 4810 0
= 1 18767
add0 18504
law 18769
refl 18763
law 18771
subst 18768 18763 18504 18770 18772
subst 1787 18504 18763 18773 18541
subst 18766 0 18763 18774 16225
mp 18764 18765 18775
* 183 6
= 18777 1
+ 4555 183
= 18779 1
+ 60 6
+ 69 5
+ 18782 183
= 18783 1
+ 60 5
s 18785
+ 18782 17
s 18787
= 18788 1
+ 18563 1
s 18790
+ 18565 5
s 18792
= 18793 1
+ 18563 208
+ 18565 6
= 18796 17736
refl 18795
law 18798
subst 18797 18563 236 18573 18799
= 1 18796
addS 18563 1
law 18802
subst 18801 18795 18791 18803 18799
subst 18794 18795 18759 18800 18804
= 18788 208
+ 18782 1
+ 1202 5
= 18807 18808
+ 839 1
+ 1402 5
= 18810 18811
all 18812
spec 29 59 1686
spec 18813 1 18814
spec 18809 5 18815
refl 18786
law 18817
subst 18806 18785 18790 18816 18818
subst 18789 18791 18759 18805 18819
addS 60 5
law 18821
subst 18784 18786 18759 18820 18822
= 18779 17740
subst 18824 58 60 1686 16345
subst 18780 18781 18759 18823 18825
mulS 6 1
law 18827
subst 18778 16343 18759 18826 18828
intro 18829
gen 18830
mp 18762 18776 18831
gen 18832
mp 63 18757 18833
intro 18834
* 51 208
= 18836 208
imp 56 18837
all 18838
= 14999 0
ind 56
mp 18840 18841 15079
* 51 6
= 18843 1
+ 55 51
+ 372 51
= 18846 1
+ 55 0
s 18848
+ 372 0
s 18850
= 18851 1
s 55
= 373 208
refl 18853
law 18855
subst 18854 55 1 1686 18856
= 18851 208
add0 55
law 18859
refl 18849
law 18861
subst 18858 18848 55 18860 18862
subst 18852 18853 208 18857 18863
addS 55 0
law 18865
subst 18847 18849 208 18864 18866
mulS 51 1
law 18868
subst 18844 18845 208 18867 18869
intro 18870
gen 18871
mp 18839 18842 18872
mp 57 18835 18873
intro 18874
= 10482 1
+ 18504 1
+ 4810 5
= 18878 1
= 18878 13
refl 18877
law 18881
subst 18880 18504 0 18508 18882
subst 18879 2 1 4207 18883
mulS 1 0
law 18885
subst 18876 18877 1 18884 18886
gen 18887
mp 54 18875 18888
intro 18889
* 0 208
= 18891 0
imp 49 18892
all 18893
* 0 0
= 18895 0
ind 49
mul0 0
law 18898
mp 18896 18897 18899
* 0 6
= 18901 1
+ 48 0
+ 4210 0
= 18904 1
add0 48
law 18906
subst 18905 48 0 1686 18907
mulS 0 1
law 18909
subst 18902 18903 0 18908 18910
intro 18911
gen 18912
mp 18894 18900 18913
mp 50 18890 18914
intro 18915
= 128 25
imp 18917 15342
= 143 8
imp 18919 4280
all 18920
spec 40 17 1686
spec 18921 5 18922
spec 18918 1 18923
= 150 1
= 5725 1
spec 14 5 12999
subst 18926 13 8 18927 1686
subst 18925 42 8 18928 5763
mp 36 18924 18929
intro 18930
gen 18931
gen 18932
gen 18933
mp 47 18916 18934
intro 18935
+ 17 208
= 18937 17492
imp 18938 37
imp 38 18939
all 18940
= 5260 13003
imp 18942 119
ind 38
subst 18473 13003 1 13007 1686
subst 1449 5260 1 18945 17752
intro 18946
mp 18943 18944 18947
= 17788 9
inj 25 8
law 18950
+ 127 6
= 18952 1
subst 18953 17492 9 17510 1686
= 1 18952
addS 17 1
law 18956
refl 18937
law 18958
subst 18955 18937 17788 18957 18959
subst 17791 18937 9 18954 18960
mp 18949 18951 18961
mp 36 1686 18962
intro 18963
intro 18964
gen 18965
mp 18941 18948 18966
gen 18967
gen 18968
mp 41 18936 18969
intro 18970
+ 127 18
= 18972 1
+ 6208 5
= 18974 1
+ 6176 1
+ 6302 1
= 18977 11154
spec 10390 17 10391
spec 18978 1 18979
= 18974 13
spec 5761 5 5762
refl 19
law 18983
subst 18981 18 6176 18982 18984
subst 18975 18976 31 18980 18985
= 1 18974
+ 6208 1
= 18988 11153
spec 11177 5 11178
spec 18989 1 18990
subst 18987 19 20 18991 18984
subst 18973 19 31 18986 18992
gen 18993
gen 18994
gen 18995
mp 35 18971 18996
intro 18997
+ 17 13
+ 150 17
= 1 19000
spec 11177 1 11178
spec 10389 5 19002
refl 26
law 19004
subst 19001 26 18999 19003 19005
= 18972 128
refl 20
law 19008
subst 19007 8 13 6198 19009
subst 18973 18999 26 19006 19010
subst 18975 20 26 19011 18991
gen 19012
gen 19013
gen 19014
mp 30 18998 19015
intro 19016
+ 18 208
+ 17 17492
= 19018 19019
imp 21 19020
all 19021
+ 8 0
+ 5 13003
= 19023 19024
ind 21
+ 18 0
= 19027 1
= 18 25
= 1 5260
refl 13003
law 19031
subst 19030 13003 1 13007 19032
refl 8
law 19034
subst 19029 1 13003 19033 19035
add0 8
law 19037
subst 19028 8 19024 19036 19038
mp 19025 19026 19039
+ 6208 6
= 19041 1
s 19
s 18974
= 19044 1
s 20
s 18972
= 19047 1
+ 17 9
+ 127 17505
= 19050 128
refl 19049
law 19052
subst 19051 9 17492 17513 19053
= 1 19050
addS 17 8
law 19056
subst 19055 19049 19046 19057 19053
subst 19048 19049 19019 19054 19058
= 19044 208
refl 19043
law 19061
subst 19060 19 20 1686 19062
subst 19045 19046 19019 19059 19063
addS 18 1
law 19065
subst 19042 19043 19019 19064 19066
intro 19067
gen 19068
mp 19022 19040 19069
gen 19070
gen 19071
mp 24 19017 19072
intro 19073
= 17492 12944
imp 14 19075
all 19076
= 13003 2
ind 14
= 1 6238
refl 2
law 19081
subst 19080 2 1 4207 19082
subst 18471 1 2 19083 13007
mp 19078 19079 19084
s 13
= 1 12947
spec 11 1 1686
spec 10 5 19088
subst 19087 12944 19086 19089 13019
= 17505 208
refl 9
law 19092
subst 19091 8 13 1686 19093
subst 17506 19086 12944 19090 19094
subst 17748 9 12944 19095 17510
intro 19096
gen 19097
mp 19077 19085 19098
gen 19099
mp 16 19074 19100
intro 19101
+ 6 208
s 17492
= 19103 19104
imp 10 19105
all 19106
+ 208 0
= 19108 13004
ind 10
+ 6 0
= 19111 1
subst 17689 1 13003 19033 17711
add0 208
law 19114
subst 19112 208 13004 19113 19115
mp 19109 19110 19116
+ 183 6
= 19118 1
s 7
s 12950
= 19121 1
s 9
s 17505
= 19124 208
refl 19123
law 19126
subst 19125 9 17492 17513 19127
= 19121 208
refl 19120
law 19130
subst 19129 7 9 1686 19131
subst 19122 19123 19104 19128 19132
addS 6 1
law 19134
subst 19119 19120 19104 19133 19135
intro 19136
gen 19137
mp 19107 19117 19138
gen 19139
mp 12 19102 19140
intro 19141
+ 0 208
= 19143 208
imp 3 19144
all 19145
= 15096 0
ind 3
mp 19147 19148 15098
+ 0 6
= 19150 1
s 2
s 6238
= 19153 208
refl 19152
law 19155
subst 19154 2 1 1686 19156
addS 0 1
law 19158
subst 19151 19152 208 19157 19159
intro 19160
gen 19161
mp 19146 19149 19162
mp 4 19142 19163"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))))))))) :=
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
