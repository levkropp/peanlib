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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n8
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n9
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
v n6
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 32
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n7
* 104 5
+ 13 105
* 104 3
+ 1 107
= 106 108
imp 109 9
all 110
imp 111 9
imp 112 9
all 113
imp 114 9
imp 115 9
imp 103 116
imp 117 9
imp 118 9
all 119
imp 120 9
+ 13 3
= 122 32
imp 123 9
all 124
imp 125 9
= 24 75
imp 127 9
all 128
imp 129 9
* 5 25
s 131
+ 132 3
= 133 55
imp 134 9
all 135
imp 136 9
+ 60 131
= 39 138
imp 139 9
all 140
imp 141 9
imp 142 9
imp 137 143
imp 144 9
imp 48 145
imp 130 146
all 147
all 148
s 39
* 150 5
s 151
= 74 152
imp 153 9
all 154
imp 155 9
* 3 152
+ 157 32
= 13 158
imp 159 9
all 160
imp 161 9
imp 162 9
imp 156 163
imp 164 9
imp 165 9
imp 149 166
imp 167 9
imp 168 9
imp 22 169
imp 170 9
imp 171 9
all 172
imp 173 9
imp 174 9
all 175
imp 176 9
* 5 3
= 178 75
imp 179 9
all 180
imp 181 9
= 178 13
imp 183 9
all 184
imp 185 9
= 3 1
imp 186 187
imp 182 188
all 189
imp 177 190
imp 126 191
imp 121 192
all 193
all 194
all 195
all 196
all 197"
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
= 55 5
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
s 51
+ 226 1
* 51 5
s 228
= 227 229
imp 230 89
all 231
imp 232 89
* 1 229
+ 234 51
= 17 235
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 179 0
imp 243 89
all 244
imp 245 89
* 178 122
s 247
= 7 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 5
= 137 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
v n5
* 5 262
s 263
+ 264 1
s 178
* 266 122
s 267
= 265 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 263
= 137 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
imp 261 281
imp 246 282
all 283
all 284
imp 242 89
imp 285 286
imp 287 89
imp 288 89
imp 242 289
imp 290 89
imp 291 89
all 292
imp 293 89
imp 294 89
all 295
imp 296 89
all 297
+ 51 1
= 299 6
imp 300 89
all 301
imp 302 89
all 303
= 299 17
imp 305 89
all 306
imp 307 89
= 299 5
imp 309 89
all 310
imp 311 89
= 299 69
imp 313 89
all 314
imp 315 89
imp 312 316
imp 308 317
all 318
all 319
* 122 1
= 321 17
imp 322 89
all 323
imp 324 89
= 321 69
imp 326 89
all 327
imp 328 89
imp 325 329
all 330
all 331
all 332
imp 183 118
all 334
all 335
= 25 69
imp 337 89
all 338
imp 339 89
imp 312 340
all 341
all 342
= 8 122
imp 344 89
all 345
imp 346 89
= 59 17
imp 348 89
all 349
imp 350 89
imp 347 351
imp 312 352
all 353
imp 131 89
imp 354 355
imp 356 89
imp 357 89
imp 312 358
imp 359 89
imp 360 89
all 361
imp 362 89
all 363
all 364
s 122
= 7 366
imp 367 89
all 368
imp 369 89
* 366 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 379 89
all 380
imp 381 89
all 382
all 383
* 248 1
+ 385 5
= 386 137
imp 387 89
all 388
imp 389 89
imp 390 89
imp 252 391
imp 392 89
imp 393 261
all 394
all 395
all 396
all 397
imp 261 89
all 399
imp 400 89
all 401
all 402
all 403
imp 312 207
all 405
* 5 5
* 5 407
s 408
= 58 409
imp 410 89
all 411
imp 412 89
imp 312 413
all 414
* 122 17
* 416 59
* 158 70
= 417 418
all 419
all 420
all 421
all 422
= 299 137
imp 424 89
all 425
imp 426 89
= 8 137
imp 428 89
all 429
imp 430 89
= 59 262
imp 432 89
all 433
imp 434 89
imp 431 435
imp 312 436
all 437
= 25 122
imp 439 89
all 440
imp 441 89
= 7 17
imp 443 89
all 444
imp 445 89
* 178 262
s 447
* 448 5
* 366 262
s 450
* 451 1
s 452
= 449 453
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 446 460
imp 442 461
imp 438 462
imp 427 463
all 464
all 465
all 466
all 467
s 70
* 5 469
+ 470 1
* 17 471
s 472
s 69
* 474 469
= 473 475
all 476
all 477
all 478
= 59 122
imp 480 89
all 481
imp 482 89
imp 214 483
imp 312 484
all 485
= 7 122
imp 487 89
all 488
imp 489 89
* 6 137
s 491
* 492 1
* 366 137
s 494
* 495 17
s 496
= 493 497
imp 498 89
all 499
imp 500 89
imp 490 501
all 502
imp 503 89
all 504
imp 505 89
imp 486 506
imp 308 507
all 508
all 509
s 371
+ 416 5
* 511 512
+ 17 513
* 1 512
+ 515 17
* 516 366
+ 517 5
= 514 518
all 519
all 520
all 521
all 522
= 179 495
imp 524 89
all 525
imp 526 89
* 1 495
+ 528 17
= 262 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 527 534
imp 535 89
* 495 1
= 537 5
imp 538 89
all 539
imp 540 89
+ 262 5
= 542 529
imp 543 89
all 544
imp 545 89
imp 546 89
imp 527 547
imp 548 89
imp 541 549
imp 536 550
all 551
all 552
all 553
all 554
all 555
= 299 122
imp 557 89
all 558
imp 559 89
= 59 137
imp 561 89
all 562
imp 563 89
imp 347 564
imp 312 565
all 566
= 5 529
imp 568 89
all 569
imp 570 89
imp 571 89
imp 527 572
imp 573 89
= 179 262
imp 575 89
all 576
imp 577 89
v n6
* 178 579
s 580
= 7 581
imp 582 89
all 583
imp 584 89
v n7
* 1 581
+ 587 5
= 586 588
imp 589 89
all 590
imp 591 89
imp 592 89
imp 585 593
imp 594 89
= 122 588
imp 596 89
all 597
imp 598 89
imp 599 89
imp 585 600
imp 601 89
imp 595 602
imp 578 603
all 604
all 605
imp 606 89
imp 574 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 347 612
imp 567 613
imp 560 614
all 615
all 616
all 617
all 618
imp 261 431
all 620
all 621
all 622
all 623
imp 210 446
all 625
all 626
s 137
+ 628 1
s 262
= 629 630
imp 631 89
all 632
imp 633 89
* 628 5
+ 635 122
= 636 262
* 628 1
+ 638 17
= 639 262
imp 640 214
imp 637 641
imp 634 642
all 643
all 644
all 645
all 646
all 647
all 648
= 179 366
imp 650 89
all 651
imp 652 89
+ 371 17
= 654 137
imp 655 89
all 656
imp 657 89
imp 658 89
imp 653 659
imp 660 89
= 372 137
imp 662 89
all 663
imp 664 89
imp 665 89
imp 370 666
imp 667 89
imp 668 114
imp 661 669
all 670
all 671
all 672
all 673
imp 261 393
all 675
all 676
all 677
all 678
= 7 495
imp 680 89
all 681
imp 682 89
+ 528 5
= 262 684
imp 685 89
all 686
imp 687 89
imp 688 89
imp 683 689
imp 690 89
imp 691 114
imp 536 692
all 693
all 694
all 695
all 696
all 697
= 138 5
imp 699 89
all 700
imp 701 89
* 178 137
s 703
= 7 704
imp 705 89
all 706
imp 707 89
* 1 704
+ 709 5
= 122 710
imp 711 89
all 712
imp 713 89
imp 714 89
imp 708 715
imp 716 89
imp 595 717
imp 578 718
all 719
all 720
imp 721 89
all 722
imp 723 89
imp 702 724
imp 354 725
imp 312 726
all 727
all 728
all 729
all 730
+ 366 1
s 635
= 732 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 122
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 179 579
imp 747 89
all 748
imp 749 89
* 178 586
s 751
= 7 752
imp 753 89
all 754
imp 755 89
v n8
* 1 752
+ 758 5
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 756 764
imp 765 89
imp 766 261
imp 750 767
all 768
all 769
imp 770 89
imp 746 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
all 779
all 780
all 781
all 782
* 178 757
s 784
= 7 785
imp 786 89
all 787
imp 788 89
v n9
* 1 785
+ 791 5
= 790 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 789 797
imp 798 89
imp 799 595
imp 578 800
all 801
all 802
= 179 122
imp 804 89
all 805
imp 806 89
= 262 710
imp 808 89
all 809
imp 810 89
imp 811 89
imp 708 812
imp 813 89
imp 814 595
imp 807 815
imp 803 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
* 5 586
s 825
+ 826 1
= 827 268
imp 828 89
all 829
imp 830 89
+ 273 825
= 137 832
imp 833 89
all 834
imp 835 89
imp 836 89
imp 831 837
imp 838 89
imp 261 839
imp 750 840
all 841
all 842
imp 746 89
imp 843 844
imp 845 89
imp 846 89
imp 242 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
s 579
= 179 856
imp 857 89
all 858
imp 859 89
imp 860 840
all 861
all 862
* 122 262
s 864
+ 865 1
s 628
* 867 5
s 868
= 866 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 864
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 882 89
imp 863 883
imp 884 89
imp 885 89
imp 242 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 855 894
all 895
all 896
all 897
imp 855 89
all 899
imp 900 89
all 901
all 902
* 5 579
s 904
+ 905 1
= 906 268
imp 907 89
all 908
imp 909 89
+ 273 904
= 137 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 910 916
imp 917 89
imp 261 918
imp 246 919
all 920
all 921
= 732 229
imp 923 89
all 924
imp 925 89
+ 234 122
= 17 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 926 932
imp 933 89
imp 934 89
imp 922 935
imp 936 89
imp 937 89
imp 242 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
= 1 51
imp 946 947
all 948
all 949
= 732 869
imp 951 89
all 952
imp 953 89
+ 874 122
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 962 89
imp 863 963
imp 964 89
imp 965 89
imp 242 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
= 179 586
imp 975 89
all 976
imp 977 89
* 5 757
s 979
+ 980 1
= 981 268
imp 982 89
all 983
imp 984 89
+ 273 979
= 137 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 261 993
imp 978 994
all 995
all 996
* 630 5
s 998
= 732 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 122
= 17 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
imp 1012 89
imp 997 1013
imp 1014 89
imp 1015 89
imp 242 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
* 1 122
= 5 1025
imp 1026 89
imp 1024 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 974 1032
all 1033
all 1034
all 1035
= 629 999
imp 1037 89
all 1038
imp 1039 89
+ 1004 137
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 1048 89
imp 997 1049
imp 1050 89
imp 1051 89
imp 242 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1024 114
imp 1060 1061
all 1062
all 1063
all 1064
all 1065
* 5 790
s 1067
+ 1068 1
= 1069 268
imp 1070 89
all 1071
imp 1072 89
+ 273 1067
= 137 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 261 1081
imp 750 1082
all 1083
all 1084
imp 1085 844
imp 1086 89
imp 1087 89
imp 242 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
+ 757 579
= 179 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 1082
all 1102
all 1103
* 262 122
s 1105
+ 1106 1
+ 579 137
s 1108
* 1109 5
s 1110
= 1107 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 1105
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1124 89
imp 1104 1125
imp 1126 89
imp 1127 89
imp 242 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1096 1136
all 1137
all 1138
imp 855 1139
all 1140
all 1141
all 1142
imp 351 947
imp 483 1144
all 1145
imp 483 947
imp 351 1147
all 1148
imp 1146 1149
all 1150
all 1151
= 70 5
imp 1153 89
all 1154
imp 1155 89
imp 202 118
imp 1156 1157
all 1158
all 1159
= 48 5
imp 1161 89
all 1162
imp 1163 89
imp 1164 201
all 1165
imp 351 114
imp 1156 1167
all 1168
all 1169
= 59 51
imp 1171 89
all 1172
imp 1173 89
imp 1174 947
all 1175
= 8 0
imp 1177 89
all 1178
imp 1179 89
imp 1180 201
all 1181
= 321 18
imp 1183 89
all 1184
imp 1185 89
= 321 5
imp 1187 89
all 1188
imp 1189 89
imp 1186 1190
imp 325 1191
all 1192
all 1193
all 1194
imp 1186 325
imp 1190 1196
all 1197
all 1198
all 1199
+ 17 158
+ 0 321
= 1201 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 1156
all 1210
all 1211
* 262 5
+ 137 1213
* 262 1
+ 122 1215
= 1214 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
+ 122 1213
+ 17 1215
= 1224 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
= 1214 1225
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1232 1239
imp 1223 1240
all 1241
all 1242
all 1243
all 1244
* 137 5
+ 122 1246
* 137 1
+ 17 1248
= 1247 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
+ 17 1246
+ 122 1248
= 1257 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1256 1265
all 1266
all 1267
all 1268
= 1248 122
imp 1270 89
all 1271
imp 1272 89
imp 1256 1232
imp 1273 1274
all 1275
all 1276
all 1277
all 1278
imp 1156 1209
all 1280
all 1281
* 122 137
+ 1283 69
+ 51 70
= 1284 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 1146
all 1293
all 1294
all 1295
= 179 757
imp 1297 89
all 1298
imp 1299 89
imp 1300 1082
all 1301
all 1302
* 856 5
s 1304
= 732 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 122
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
imp 1318 89
imp 1303 1319
imp 1320 89
imp 1321 89
imp 242 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
* 586 5
+ 17 1331
* 586 1
+ 51 1333
= 1332 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1330 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 750 994
all 1348
all 1349
imp 1350 844
imp 1351 89
imp 1352 89
imp 242 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
= 59 579
imp 1362 89
all 1363
imp 1364 89
imp 1365 1144
all 1366
imp 1361 1367
imp 442 1368
imp 1347 1369
all 1370
all 1371
all 1372
all 1373
all 1374
hyp
intro 1376
= 59 586
imp 1378 89
all 1379
imp 1380 89
imp 1381 1147
all 1382
= 179 790
imp 1384 89
all 1385
imp 1386 89
v n10
* 5 1388
s 1389
+ 1390 1
= 1391 268
imp 1392 89
all 1393
imp 1394 89
+ 273 1389
= 137 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 261 1403
imp 1387 1404
all 1405
all 1406
s 586
* 1408 5
s 1409
= 732 1410
imp 1411 89
all 1412
imp 1413 89
* 1 1410
+ 1415 122
= 17 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1414 1421
imp 1422 89
imp 1423 89
imp 1407 1424
imp 1425 89
imp 1426 89
imp 242 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
* 757 5
+ 17 1436
* 757 1
+ 51 1438
= 1437 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1435 1447
imp 1448 89
imp 1449 89
all 1450
= 59 757
imp 1452 89
all 1453
imp 1454 89
imp 564 947
imp 1455 1456
all 1457
v n11
* 5 1459
s 1460
+ 1461 1
= 1462 268
imp 1463 89
all 1464
imp 1465 89
+ 273 1460
= 137 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1466 1472
imp 1473 89
imp 261 1474
imp 978 1475
all 1476
all 1477
imp 1478 1013
imp 1479 89
imp 1480 89
imp 242 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
v n12
* 5 1492
s 1493
+ 1494 1
= 1495 268
imp 1496 89
all 1497
imp 1498 89
+ 273 1493
= 137 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 261 1507
imp 750 1508
all 1509
all 1510
imp 1511 844
imp 1512 89
imp 1513 89
imp 242 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
spec 902 262 1376
spec 1525 5 1526
= 59 790
imp 1528 89
all 1529
imp 1530 89
imp 435 947
imp 1531 1532
all 1533
imp 1531 947
imp 435 1535
all 1536
imp 1365 947
imp 351 1538
all 1539
imp 1367 1540
spec 1151 122 1376
spec 1541 586 1542
* 262 17
* 790 5
+ 1544 1545
* 790 1
+ 51 1547
= 1546 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
* 579 122
+ 1556 69
= 1557 1285
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 1367
spec 1295 1 1376
spec 1294 122 1566
spec 1565 586 1567
* 1388 5
+ 17 1569
* 1388 1
+ 51 1571
= 1570 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
= 1 1246
refl 321
law 1581
subst 1580 321 5 1376 1582
subst 1579 5 321 1583 1376
mp 1555 1568 1584
mp 1537 1543 1585
intro 1586
= 179 1388
imp 1588 89
all 1589
imp 1590 89
imp 1591 1475
all 1592
all 1593
s 757
* 1595 5
s 1596
= 629 1597
imp 1598 89
all 1599
imp 1600 89
* 1 1597
+ 1602 137
= 17 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1601 1608
imp 1609 89
imp 1610 89
imp 1594 1611
imp 1612 89
imp 1613 89
imp 242 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
s 1556
+ 1623 1
= 1624 1597
imp 1625 89
all 1626
imp 1627 89
+ 1602 1556
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1628 1634
imp 1635 89
imp 1636 89
imp 1594 1637
imp 1638 89
imp 1639 89
imp 242 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 179 1459
imp 1649 89
all 1650
imp 1651 89
imp 1652 1508
all 1653
all 1654
* 586 137
s 1656
+ 1657 1
s 790
* 1659 5
s 1660
= 1658 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 1656
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 89
imp 1655 1675
imp 1676 89
imp 1677 89
imp 242 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
= 732 1661
imp 1687 89
all 1688
imp 1689 89
+ 1666 122
= 17 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 1698 89
imp 1655 1699
imp 1700 89
imp 1701 89
imp 242 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
= 1246 1
imp 1710 1711
imp 1686 1712
= 179 1492
imp 1714 89
all 1715
imp 1716 89
v n13
* 5 1718
s 1719
+ 1720 1
= 1721 268
imp 1722 89
all 1723
imp 1724 89
+ 273 1719
= 137 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1725 1731
imp 1732 89
imp 261 1733
imp 1717 1734
all 1735
all 1736
s 1388
* 1738 5
s 1739
= 629 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 137
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
imp 1753 89
imp 1737 1754
imp 1755 89
imp 1756 89
imp 242 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
= 732 1740
imp 1766 89
all 1767
imp 1768 89
+ 1745 122
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 1777 89
imp 1737 1778
imp 1779 89
imp 1780 89
imp 242 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 114
imp 1765 1790
all 1791
v n14
* 5 1793
s 1794
+ 1795 1
= 1796 268
imp 1797 89
all 1798
imp 1799 89
+ 273 1794
= 137 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 261 1808
imp 978 1809
all 1810
all 1811
imp 1812 1049
imp 1813 89
imp 1814 89
imp 242 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1812 1013
imp 1824 89
imp 1825 89
imp 242 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 114
imp 1823 1835
all 1836
all 1837
spec 1065 579 1376
spec 1838 262 1839
spec 1792 321 1840
spec 1713 5 1841
imp 578 1508
all 1843
all 1844
* 366 5
s 1846
= 1658 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 1656
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1860 89
imp 1845 1861
imp 1862 89
imp 1863 89
imp 242 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1300 1508
all 1873
all 1874
imp 1875 1319
imp 1876 89
imp 1877 89
imp 242 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
+ 1388 757
= 179 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 1508
all 1892
all 1893
* 586 122
s 1895
+ 1896 1
s 1097
* 1898 5
s 1899
= 1897 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 1895
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 89
imp 1894 1914
imp 1915 89
imp 1916 89
imp 242 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1886 1925
imp 750 1734
all 1927
all 1928
imp 1929 844
imp 1930 89
imp 1931 89
imp 242 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
+ 1459 579
= 179 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 1734
all 1946
all 1947
* 757 122
s 1949
+ 1950 1
+ 790 137
s 1952
* 1953 5
s 1954
= 1951 1955
imp 1956 89
all 1957
imp 1958 89
* 1 1955
+ 1960 1949
= 17 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1959 1966
imp 1967 89
imp 1968 89
imp 1948 1969
imp 1970 89
imp 1971 89
imp 242 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1940 1980
all 1981
imp 1387 1475
all 1983
all 1984
+ 856 1
= 1986 1410
imp 1987 89
all 1988
imp 1989 89
+ 1415 579
= 17 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1990 1996
imp 1997 89
imp 1998 89
imp 1985 1999
imp 2000 89
imp 2001 89
imp 242 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 1591 1508
all 2011
all 2012
= 732 1597
imp 2014 89
all 2015
imp 2016 89
+ 1602 122
= 17 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
imp 2025 89
imp 2013 2026
imp 2027 89
imp 2028 89
imp 242 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 750 1809
all 2038
all 2039
imp 2040 844
imp 2041 89
imp 2042 89
imp 242 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
+ 1492 579
= 179 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 1809
all 2057
all 2058
+ 1388 137
s 2060
* 2061 5
s 2062
= 1107 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 1105
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 2059 2077
imp 2078 89
imp 2079 89
imp 242 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2051 2088
all 2089
all 2090
imp 2037 2091
v n15
* 5 2093
s 2094
+ 2095 1
= 2096 268
imp 2097 89
all 2098
imp 2099 89
+ 273 2094
= 137 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2100 2106
imp 2107 89
imp 261 2108
imp 750 2109
all 2110
all 2111
imp 2112 844
imp 2113 89
imp 2114 89
imp 242 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 1101 2109
all 2124
all 2125
imp 2126 1125
imp 2127 89
imp 2128 89
imp 242 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2123 2137
all 2138
all 2139
imp 1940 2140
all 2141
spec 1142 579 1376
spec 2142 137 2143
spec 2092 122 2144
mp 2010 2145 1376
spec 1982 17 2146
spec 1926 1 2147
mp 1489 2148 1376
subst 1872 143 262 1376 2149
mp 1648 1842 2150
mp 1622 2151 1376
mp 1187 1587 2152
mp 1534 1376 2153
intro 2154
gen 2155
mp 1491 1527 2156
intro 2157
dne 2158
intro 2159
mp 1446 1376 1376
intro 2161
intro 2162
mp 1448 1376 2163
intro 2164
dne 2165
mp 1446 2160 2166
intro 2167
mp 1435 1376 1376
intro 2169
intro 2170
mp 1448 1376 2171
intro 2172
dne 2173
mp 1435 2168 2174
intro 2175
mp 1449 2176 1376
mp 1458 1376 2177
intro 2178
gen 2179
mp 1451 1376 2180
intro 2181
dne 2182
mp 1383 1376 2183
intro 2184
gen 2185
mp 441 1376 2186
intro 2187
dne 2188
intro 2189
intro 2190
intro 2191
gen 2192
gen 2193
gen 2194
gen 2195
gen 2196
mp 1375 1377 2197
intro 2198
spec 1175 1 1376
+ 51 69
+ 0 70
= 2201 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
spec 1211 1 1376
spec 1210 51 2210
* 137 262
+ 2212 69
= 2213 2202
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
+ 2212 70
= 2201 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
+ 51 158
* 262 579
+ 2230 321
= 2229 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
+ 2230 158
+ 17 321
= 2239 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
= 2229 2240
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2247 2254
imp 2238 2255
+ 51 1246
= 2257 1258
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
= 2257 1249
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 1256 2271
imp 2264 2272
all 2273
* 17 122
spec 1244 1 1376
spec 1243 51 2276
spec 2274 2275 2277
spec 2256 0 2278
= 2213 1285
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
= 1201 2231
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2247 2293
spec 1268 1 1376
spec 1267 2275 2295
spec 2294 51 2296
+ 2212 158
+ 51 321
= 2298 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
= 70 122
imp 2307 89
all 2308
imp 2309 89
+ 2230 1246
= 2311 1249
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 2247
imp 2310 2319
= 321 137
imp 2321 89
all 2322
imp 2323 89
imp 1232 1256
imp 2324 2325
all 2326
spec 1278 1 1376
spec 1277 5 2328
spec 2327 2275 2329
spec 2320 51 2330
mp 351 2331 1376
mp 2306 2332 1376
mp 2286 2297 2333
mp 2228 2279 2334
= 59 1283
imp 2336 89
all 2337
imp 2338 89
spec 1281 1 1376
spec 1280 2275 2340
= 70 137
imp 2342 89
all 2343
imp 2344 89
= 70 1246
imp 2346 89
all 2347
imp 2348 89
imp 2345 2349
spec 332 1 1376
spec 331 17 2351
spec 2350 122 2352
mp 483 2353 1376
mp 2339 2341 2354
mp 2220 2335 2355
mp 2209 2211 2356
mp 1174 2200 2357
intro 2358
intro 2359
gen 2360
intro 2361
gen 2362
gen 2363
gen 2364
mp 1296 2199 2365
intro 2366
+ 0 1248
= 1247 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
* 122 0
+ 17 2376
= 2377 1202
imp 2378 89
all 2379
imp 2380 89
spec 2373 0 1376
* 17 0
+ 5 2383
= 2384 2202
spec 2379 1 1376
= 2377 1
= 17 1
= 158 1
* 1 17
+ 0 158
= 1 2391
= 2391 1
+ 0 2390
spec 3 2390 1376
= 2391 2
= 321 1025
spec 66 17 1376
spec 2397 1 2398
refl 2202
law 2400
subst 2396 70 2390 2399 2401
subst 2393 2394 2390 2395 2402
subst 2392 2202 2390 2403 2401
subst 2389 2390 2202 2404 2399
= 1 158
refl 70
law 2407
subst 2406 70 5 1376 2408
subst 2388 70 2202 2405 2409
+ 5 0
add0 5
law 2412
= 2377 25
mul0 17
law 2415
refl 2384
law 2417
subst 2414 2383 0 2416 2418
subst 2387 2411 5 2413 2419
subst 2387 5 2202 2410 2420
mp 2385 2386 2421
intro 2422
mp 2381 2382 2423
intro 2424
mp 2375 1376 2425
intro 2426
gen 2427
mp 1155 1376 2428
intro 2429
dne 2430
intro 2431
gen 2432
gen 2433
mp 1282 2367 2434
intro 2435
* 579 5
+ 137 2437
* 579 1
+ 122 2439
= 2438 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
+ 262 1331
+ 137 1333
= 2448 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
+ 579 1436
+ 262 1438
= 2457 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
* 586 416
+ 262 2466
= 2467 2449
imp 2468 89
all 2469
imp 2470 89
spec 2463 69 1376
* 579 69
+ 137 2473
* 579 70
+ 122 2475
= 2474 2476
spec 2469 70 1376
= 2467 1
* 579 17
* 2480 5
+ 137 2481
* 1895 17
+ 262 2483
= 2484 1
+ 262 2480
= 2486 1
= 2438 1
* 2480 1
+ 122 2489
* 1895 5
+ 137 2491
= 2492 1
* 17 579
* 1 2494
+ 2495 122
* 586 158
+ 137 2497
= 1 2498
= 2498 1
+ 122 2495
+ 1 137
= 138 2502
spec 15 122 1376
spec 2503 2495 2504
= 2498 138
= 2497 1
* 579 2390
* 5 122
* 586 2509
= 2510 1
* 1 2480
* 5 1895
= 2513 59
* 1 586
= 1333 2515
spec 66 579 1376
spec 2516 17 2517
refl 2512
law 2519
subst 2514 2480 2494 2518 2520
* 1 579
* 2522 17
* 825 1
* 5 1333
= 2524 2525
spec 86 1 1376
spec 85 579 2527
spec 2526 17 2528
* 2439 17
* 1331 122
= 2531 1025
spec 2516 1 2517
refl 2530
law 2534
subst 2532 2439 2522 2533 2535
= 1 2531
* 1331 1
* 586 59
= 2538 2539
* 1436 1
* 757 59
= 2541 2542
all 2543
spec 86 579 1376
spec 2544 1 2545
spec 2540 17 2546
subst 2537 2530 2508 2547 2535
subst 2511 2530 2523 2536 2548
subst 2511 2523 2512 2529 2549
subst 2511 2512 2495 2521 2550
= 2497 1333
refl 2475
law 2553
subst 2552 70 2390 2399 2554
subst 2507 2508 2495 2551 2555
refl 2476
law 2557
subst 2506 2475 2495 2556 2558
subst 2500 2501 2496 2505 2559
subst 2499 2476 2496 2560 2558
= 2492 138
= 2491 1
* 2494 1
* 122 586
* 2565 5
= 2566 1
* 17 2522
* 122 825
= 2569 1
* 2390 579
* 2509 1
* 5 321
= 2572 2573
spec 85 17 2527
spec 2574 579 2575
* 70 579
* 158 586
= 2578 2515
refl 2577
law 2580
subst 2579 70 2390 2399 2581
= 1 2578
* 158 1
* 122 59
= 2584 2585
* 1246 1
* 137 59
= 2587 2588
all 2589
spec 86 17 1376
spec 2590 1 2591
spec 2586 579 2592
subst 2583 2577 2568 2593 2581
subst 2570 2577 2571 2582 2594
subst 2570 2571 2495 2576 2595
* 17 2439
* 122 1331
= 2598 321
refl 2597
law 2600
subst 2599 2439 2522 2533 2601
* 2565 1
* 122 1333
= 2603 2604
spec 2590 579 2591
spec 2605 1 2606
subst 2567 2597 2568 2602 2607
subst 2567 2568 2495 2596 2608
= 2491 64
refl 2489
law 2611
subst 2610 2480 2494 2518 2612
subst 2563 2564 2495 2609 2613
refl 2490
law 2615
subst 2562 2489 2495 2614 2616
subst 2493 2501 2496 2505 2617
subst 2493 2496 2476 2561 2618
+ 137 64
= 2438 2620
= 1 1895
refl 2480
law 2623
subst 2622 2480 262 1376 2624
refl 1216
law 2626
subst 2621 262 2480 2625 2627
subst 2488 2490 2476 2619 2628
subst 2487 1216 2476 2629 1376
+ 262 2390
= 2484 2631
refl 2482
law 2633
subst 2632 2480 262 1376 2634
subst 2485 1214 2476 2630 2635
* 5 2494
+ 2637 137
= 1 2484
+ 137 2637
+ 262 1
+ 1 262
= 2641 2642
spec 15 137 1376
spec 2643 2637 2644
= 2484 2641
= 2483 1
* 2494 5
* 2565 17
= 2649 1
* 17 904
* 17 586
* 122 2652
= 2653 1
* 5 17
* 2655 579
* 2275 1
* 17 321
= 2657 2658
all 2586
spec 86 5 1376
spec 2660 17 2661
spec 2659 579 2662
* 69 579
* 416 586
= 2665 2515
spec 2397 5 2398
refl 2664
law 2668
subst 2666 69 2655 2667 2669
= 1 2665
* 416 1
* 122 70
= 2672 2673
spec 2590 5 2591
spec 2674 579 2675
subst 2671 2664 2651 2676 2669
subst 2654 2664 2656 2670 2677
subst 2654 2656 2637 2663 2678
* 17 2437
* 586 17
* 122 2681
= 2682 321
spec 2516 5 2517
refl 2680
law 2685
subst 2683 2437 904 2684 2686
spec 2605 5 2606
subst 2650 2680 2651 2687 2688
subst 2650 2651 2637 2679 2689
= 2483 2390
refl 2481
law 2692
subst 2691 2480 2494 2518 2693
subst 2647 2648 2637 2690 2694
subst 2646 2481 2637 2695 2634
subst 2485 2640 2638 2645 2696
subst 2639 2482 2638 2697 2634
= 2467 2641
= 2466 1
* 579 2655
* 586 2275
= 2702 1
* 5 2480
* 17 1895
= 2705 70
refl 2704
law 2707
subst 2706 2480 2494 2518 2708
* 904 17
* 2652 1
* 17 1333
= 2711 2712
spec 2660 579 2661
spec 2713 17 2714
* 2437 17
* 2681 122
= 2717 1025
refl 2716
law 2719
subst 2718 2437 904 2684 2720
= 1 2717
* 2681 1
* 586 70
= 2723 2724
spec 2544 5 2545
spec 2725 17 2726
subst 2722 2716 2701 2727 2720
subst 2703 2716 2710 2721 2728
subst 2703 2710 2704 2715 2729
subst 2703 2704 2637 2709 2730
= 2466 1333
refl 2473
law 2733
subst 2732 69 2655 2667 2734
subst 2700 2701 2637 2731 2735
refl 2474
law 2737
subst 2699 2473 2637 2736 2738
subst 2479 2640 2638 2645 2739
subst 2479 2638 2482 2698 2740
subst 2479 2482 2476 2636 2741
mp 2477 2478 2742
intro 2743
mp 2471 2472 2744
intro 2745
mp 2465 1376 2746
intro 2747
gen 2748
mp 1219 1376 2749
intro 2750
dne 2751
mp 2456 1376 2752
intro 2753
gen 2754
mp 1222 1376 2755
intro 2756
dne 2757
mp 2447 1376 2758
intro 2759
gen 2760
mp 1272 1376 2761
intro 2762
dne 2763
intro 2764
intro 2765
gen 2766
gen 2767
gen 2768
gen 2769
mp 1279 2436 2770
intro 2771
+ 137 1215
= 1224 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
+ 262 2439
= 2438 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
spec 2786 1 1376
= 1249 1247
spec 2775 5 1376
+ 137 1544
= 1 2792
refl 1247
law 2794
subst 2793 1247 1249 1376 2795
mp 2790 2791 2796
intro 2797
mp 2777 2789 2798
intro 2799
mp 2788 1376 2800
intro 2801
gen 2802
mp 1252 1376 2803
intro 2804
dne 2805
mp 2780 1376 2806
intro 2807
gen 2808
mp 1255 1376 2809
intro 2810
dne 2811
intro 2812
gen 2813
gen 2814
gen 2815
mp 1269 2772 2816
intro 2817
+ 262 2437
= 2819 2440
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
+ 579 1331
= 2827 2449
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
+ 586 1436
= 2835 2458
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
+ 757 1545
+ 579 1547
= 2843 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
* 757 143
+ 586 2852
= 2853 2458
imp 2854 89
all 2855
imp 2856 89
spec 2849 145 1376
* 586 145
+ 579 2859
* 586 25
+ 137 2861
= 2860 2862
spec 2855 25 1376
= 2853 1
+ 579 1895
+ 2866 1331
* 757 137
+ 586 2868
* 757 17
+ 2869 2870
= 2871 1
+ 262 2681
+ 2873 1331
+ 579 1949
+ 2875 2870
= 2876 1
+ 2448 2681
+ 579 2870
+ 2879 1949
= 2880 1
+ 2449 2681
+ 262 1436
+ 2883 1949
= 2884 1
+ 2652 137
+ 2515 2886
* 757 145
+ 262 2888
= 1 2889
= 2889 1
+ 2515 2652
+ 137 2892
* 122 757
+ 979 2894
+ 262 2895
= 2896 1
+ 137 2652
+ 2515 2898
+ 262 2894
+ 979 2900
+ 979 1
= 2901 2902
spec 2643 2652 2644
refl 2899
law 2905
subst 2903 2898 2886 2904 2906
+ 262 2902
+ 979 2641
= 2908 2909
+ 579 8
+ 579 1
+ 5 2912
= 2911 2913
all 2914
spec 34 137 1376
spec 2915 2515 2916
spec 2910 2652 2917
subst 2897 2899 2887 2907 2918
= 2889 2641
= 2888 1
* 586 42
+ 5 122
* 757 2923
= 2924 1
+ 1333 2681
+ 1436 1949
= 2927 1
+ 2515 2681
+ 979 1949
= 2930 2902
* 1 757
= 1438 2932
spec 66 586 1376
spec 2933 17 2934
refl 2929
law 2936
subst 2931 2681 2652 2935 2937
+ 1 1949
= 2927 2939
spec 2933 1 2934
refl 2926
law 2942
subst 2940 1333 2515 2941 2943
subst 2928 2929 2892 2938 2944
* 757 8
+ 1436 1438
= 2946 2947
* 790 8
+ 1545 1547
= 2949 2950
all 2951
spec 74 586 1376
spec 2952 1 2953
spec 2948 17 2954
subst 2925 2926 2892 2945 2955
= 2888 1438
+ 1 122
= 123 2958
spec 15 17 1376
spec 2959 1 2960
refl 2861
law 2962
subst 2957 25 42 2961 2963
subst 2921 2922 2892 2956 2964
refl 2862
law 2966
subst 2920 2861 2892 2965 2967
subst 2891 2893 2887 2919 2968
subst 2890 2862 2887 2969 2967
+ 2515 137
+ 2971 2652
+ 979 262
+ 2973 2894
= 2974 1
+ 2973 1
= 2976 2909
* 17 790
+ 2978 5
+ 2979 1
+ 2978 8
= 2980 2981
all 2982
spec 23 2515 1376
spec 2983 137 2984
spec 2977 2652 2985
subst 2975 2899 2887 2907 2986
+ 2971 2681
+ 2973 1949
= 2989 2976
refl 2988
law 2991
subst 2990 2681 2652 2935 2992
= 2884 2939
= 2883 1
+ 137 2515
spec 2643 2515 2644
= 2883 2641
refl 2449
law 2999
subst 2998 1333 2515 2941 3000
subst 2995 2996 2971 2997 3001
refl 2882
law 3003
subst 2994 2449 2971 3002 3004
subst 2885 2988 2972 2993 3005
subst 2885 2972 2887 2987 3006
subst 2885 2887 2862 2970 3007
= 2880 2939
refl 2878
law 3010
subst 3009 2448 2449 1376 3011
subst 2881 2882 2862 3008 3012
+ 2652 262
+ 825 3014
= 1 2880
+ 825 262
+ 3017 2652
* 17 757
+ 3019 579
+ 3020 2894
= 3021 1
+ 262 2652
+ 825 3023
+ 579 2894
+ 3019 3025
+ 3019 1
= 3026 3027
+ 1 579
= 2912 3029
spec 15 262 1376
spec 3030 2652 3031
refl 3024
law 3033
subst 3028 3023 3014 3032 3034
+ 3020 1
+ 3019 2912
= 3036 3037
* 122 790
+ 3039 5
+ 3040 1
+ 3039 8
= 3041 3042
all 3043
spec 23 825 1376
spec 3044 262 3045
spec 3038 2652 3046
subst 3022 3024 3015 3035 3047
+ 3017 2681
+ 3020 1949
= 3050 3036
refl 3049
law 3052
subst 3051 2681 2652 2935 3053
= 2879 1
+ 262 825
spec 3030 825 3031
= 2879 2912
spec 2933 5 2934
refl 2448
law 3060
subst 3058 1331 825 3059 3061
subst 3055 3056 3017 3057 3062
subst 3009 2448 3017 3063 3011
subst 2881 3049 3018 3054 3064
subst 2881 3018 3015 3048 3065
subst 3016 2878 3015 3066 3011
+ 3014 825
+ 2894 579
+ 3069 3019
= 3070 1
+ 2652 3017
+ 2894 3027
+ 2894 1
+ 3019 3074
= 3073 3075
* 137 790
+ 3077 8
+ 3077 1
+ 5 3079
= 3078 3080
all 3081
spec 34 2652 1376
spec 3082 825 3083
spec 3076 262 3084
+ 2652 3056
+ 579 3019
+ 2894 3087
= 3088 3074
refl 3086
law 3090
subst 3089 3056 3017 3057 3091
+ 3069 1
+ 2894 2912
= 3093 3094
+ 3077 5
+ 3096 1
= 3097 3078
all 3098
spec 23 2652 1376
spec 3099 262 3100
spec 3095 825 3101
subst 3071 3086 3072 3092 3102
subst 3071 3072 3015 3085 3103
+ 3014 1331
+ 3069 2870
= 3106 3093
refl 3105
law 3108
subst 3107 1331 825 3059 3109
+ 1 2870
= 2876 3111
= 2875 1
= 2875 2912
refl 2873
law 3115
subst 3114 2681 2652 2935 3116
subst 3113 3023 3014 3032 3117
refl 2874
law 3119
subst 3112 2873 3014 3118 3120
subst 2877 3105 3068 3110 3121
subst 2877 3068 3015 3104 3122
subst 2877 3015 2878 3067 3123
subst 2877 2878 2862 3013 3124
= 2871 3111
refl 2867
law 3127
subst 3126 2866 2873 1376 3128
subst 2872 2874 2862 3125 3129
+ 2565 579
+ 825 3131
= 1 2871
+ 3131 825
* 137 757
+ 3135 586
+ 3136 3019
= 3137 1
+ 825 579
+ 2565 3139
+ 3135 3027
+ 3135 1
+ 3019 3142
= 3141 3143
* 262 790
+ 3145 8
+ 3145 1
+ 5 3147
= 3146 3148
all 3149
spec 34 2565 1376
spec 3150 825 3151
spec 3144 579 3152
+ 579 825
+ 2565 3154
+ 586 3019
+ 3135 3156
= 3157 3142
+ 586 1
+ 1 586
= 3159 3160
spec 15 579 1376
spec 3161 825 3162
refl 3155
law 3164
subst 3158 3154 3139 3163 3165
+ 3136 1
+ 3135 3159
= 3167 3168
+ 3145 5
+ 3170 1
= 3171 3146
all 3172
spec 23 2565 1376
spec 3173 579 3174
spec 3169 825 3175
subst 3138 3155 3140 3166 3176
subst 3138 3140 3132 3153 3177
+ 3131 1331
+ 3136 2870
= 3180 3167
refl 3179
law 3182
subst 3181 1331 825 3059 3183
= 2869 1
+ 579 2565
spec 3161 2565 3162
= 2869 3159
spec 2933 122 2934
refl 2866
law 3190
subst 3188 1895 2565 3189 3191
subst 3185 3186 3131 3187 3192
subst 3126 2866 3131 3193 3128
subst 2872 3179 3134 3184 3194
subst 2872 3134 3132 3178 3195
subst 3133 2867 3132 3196 3128
+ 825 2565
+ 579 3198
+ 3019 3135
+ 586 3200
= 3201 1
+ 825 3186
+ 586 3135
+ 3019 3204
= 3205 3027
refl 3203
law 3207
subst 3206 3186 3131 3187 3208
+ 586 3027
+ 3019 3159
= 3210 3211
+ 757 8
+ 757 1
+ 5 3214
= 3213 3215
all 3216
spec 34 579 1376
spec 3217 825 3218
spec 3212 2565 3219
subst 3202 3203 3132 3209 3220
= 2853 3159
= 2852 1
* 586 2923
+ 17 137
* 757 3225
= 3226 1
+ 1331 1895
+ 2870 2868
= 3229 1
+ 825 1895
+ 3019 2868
= 3232 3027
refl 3231
law 3234
subst 3233 1895 2565 3189 3235
+ 1 2868
= 3229 3237
refl 3228
law 3239
subst 3238 1331 825 3059 3240
subst 3230 3231 3198 3236 3241
* 757 25
+ 2870 1438
= 3243 3244
spec 2952 5 2953
spec 3245 122 3246
subst 3227 3228 3198 3242 3247
= 2852 1438
spec 2503 5 2504
refl 2859
law 3251
subst 3249 145 2923 3250 3252
subst 3223 3224 3198 3248 3253
refl 2860
law 3255
subst 3222 2859 3198 3254 3256
subst 2865 3199 3132 3221 3257
subst 2865 3132 2867 3197 3258
subst 2865 2867 2862 3130 3259
mp 2863 2864 3260
intro 3261
mp 2857 2858 3262
intro 3263
mp 2851 1376 3264
intro 3265
gen 3266
mp 2452 1376 3267
intro 3268
dne 3269
mp 2842 1376 3270
intro 3271
gen 3272
mp 2455 1376 3273
intro 3274
dne 3275
mp 2834 1376 3276
intro 3277
gen 3278
mp 1219 1376 3279
intro 3280
dne 3281
mp 2826 1376 3282
intro 3283
gen 3284
mp 1222 1376 3285
intro 3286
dne 3287
intro 3288
intro 3289
gen 3290
gen 3291
gen 3292
gen 3293
mp 1245 2818 3294
intro 3295
+ 122 156
= 1248 3297
imp 3298 89
all 3299
imp 3300 89
= 1248 156
imp 3302 89
all 3303
imp 3304 89
= 1215 5
imp 3306 89
all 3307
imp 3308 89
+ 137 5
= 1215 3310
imp 3311 89
all 3312
imp 3313 89
= 1215 137
imp 3315 89
all 3316
imp 3317 89
imp 3314 3318
imp 3309 3319
= 2439 5
imp 3321 89
all 3322
imp 3323 89
= 2439 18
imp 3325 89
all 3326
imp 3327 89
= 2439 17
imp 3329 89
all 3330
imp 3331 89
imp 3328 3332
imp 3324 3333
all 3334
spec 1199 122 1376
spec 3335 17 3336
spec 3320 158 3337
= 158 158
spec 3303 5 1376
refl 158
law 3341
mp 3339 3340 3342
intro 3343
mp 3305 3338 3344
= 321 1201
spec 3299 1 1376
= 1 3297
refl 1201
law 3349
subst 3348 1201 1202 1376 3350
+ 0 1246
= 1 3352
= 3352 1
+ 0 1025
spec 3 1025 1376
= 3352 2
* 1 137
= 1248 3358
spec 66 122 1376
spec 3359 1 3360
refl 1202
law 3362
subst 3357 321 1025 3361 3363
subst 3354 3355 1025 3356 3364
subst 3353 1202 1025 3365 3363
subst 1711 1025 1202 3366 3361
subst 1711 1202 1201 3351 3367
mp 3346 3347 3368
intro 3369
mp 3301 3345 3370
mp 1273 1376 3371
intro 3372
gen 3373
mp 1205 1376 3374
intro 3375
dne 3376
mp 325 1376 3377
intro 3378
gen 3379
mp 1208 1376 3380
intro 3381
dne 3382
intro 3383
gen 3384
gen 3385
mp 1212 3296 3386
intro 3387
+ 5 17
= 321 3389
imp 3390 89
all 3391
imp 3392 89
= 1248 17
imp 3394 89
all 3395
imp 3396 89
= 1248 18
imp 3398 89
all 3399
imp 3400 89
= 1248 5
imp 3402 89
all 3403
imp 3404 89
imp 3401 3405
imp 3397 3406
= 1215 17
imp 3408 89
all 3409
imp 3410 89
= 1215 18
imp 3412 89
all 3413
imp 3414 89
imp 3415 3309
imp 3411 3416
all 3417
spec 1194 17 1376
spec 3418 1 3419
spec 3407 5 3420
mp 1190 3421 1376
= 25 42
spec 15 5 1376
spec 3423 1 3424
subst 3405 8 13 3425 1376
mp 3393 3422 3426
intro 3427
intro 3428
gen 3429
gen 3430
gen 3431
mp 1200 3388 3432
intro 3433
+ 122 17
= 1248 3435
imp 3436 89
all 3437
= 1215 122
imp 3439 89
all 3440
imp 3441 89
+ 137 122
+ 3443 1
= 3444 137
imp 3445 89
all 3446
imp 3447 89
= 17 0
= 1 122
refl 17
law 3451
subst 3450 17 0 1376 3452
spec 97 137 1376
subst 3324 0 17 3453 3454
intro 3455
= 123 0
imp 3457 89
all 3458
imp 3459 89
spec 1181 17 1376
+ 122 137
+ 3462 1
+ 0 137
= 3463 3464
imp 3465 89
all 3466
imp 3467 89
+ 3310 1
+ 0 5
= 3469 3470
imp 3471 89
all 3472
imp 3473 89
= 138 0
imp 3475 89
all 3476
imp 3477 89
imp 3474 3478
+ 542 1
= 3480 18
imp 3481 89
all 3482
imp 3483 89
= 2641 17
imp 3485 89
all 3486
imp 3487 89
imp 3484 3488
all 3489
spec 176 17 1376
spec 3490 0 3491
spec 3479 122 3492
= 3444 3464
imp 3494 89
all 3495
imp 3496 89
= 3463 3443
imp 3498 89
all 3499
imp 3500 89
+ 137 262
+ 3502 1
+ 262 137
= 3503 3504
imp 3505 89
all 3506
imp 3507 89
+ 3504 1
= 3509 5
imp 3510 89
all 3511
imp 3512 89
= 3503 5
imp 3514 89
all 3515
imp 3516 89
imp 3513 3517
imp 3508 3518
+ 0 122
+ 262 579
+ 3521 1
= 3522 17
imp 3523 89
all 3524
imp 3525 89
= 3522 5
imp 3527 89
all 3528
imp 3529 89
imp 118 3530
imp 3526 3531
all 3532
+ 17 122
spec 135 3534 1376
spec 3533 3435 3535
spec 3519 3520 3536
= 3534 3435
= 3462 1
imp 3539 3517
spec 120 3534 1376
spec 3540 3435 3541
= 1 3443
spec 2503 17 2504
refl 3435
law 3545
subst 3543 3435 3534 3544 3546
mp 3538 3542 3547
mp 3501 3537 3548
= 138 3464
imp 3550 89
all 3551
imp 3552 89
= 3509 262
imp 3554 89
all 3555
imp 3556 89
= 2641 5
imp 3558 89
all 3559
imp 3560 89
imp 3561 3513
imp 3557 3562
+ 579 262
+ 3564 1
= 3565 17
imp 3566 89
all 3567
imp 3568 89
= 3565 5
imp 3570 89
all 3571
imp 3572 89
imp 118 3573
imp 3569 3574
all 3575
spec 135 3435 1376
spec 3576 122 3577
spec 3563 3520 3578
mp 3448 3579 1376
= 122 3520
= 137 1
imp 3582 3561
spec 120 122 1376
spec 3583 3520 3584
= 1 3464
spec 3 122 1376
refl 3520
law 3588
subst 3586 3520 122 3587 3589
mp 3581 3585 3590
mp 3553 3580 3591
mp 3497 3549 3592
mp 3468 3493 3593
mp 3460 3461 3594
mp 3449 3456 3595
intro 3596
+ 1213 1
= 3598 137
imp 3599 89
all 3600
imp 3601 89
= 3444 1213
imp 3603 89
all 3604
imp 3605 89
= 3509 2480
imp 3607 89
all 3608
imp 3609 89
+ 2480 1
= 3611 5
imp 3612 89
all 3613
imp 3614 89
imp 3615 3513
imp 3610 3616
spec 3576 1248 3577
spec 3617 122 3618
= 3435 1248
= 3443 1
imp 3621 3513
spec 120 3435 1376
spec 3622 1248 3623
= 1 1213
refl 1248
law 3626
subst 3625 1248 3435 1376 3627
mp 3620 3624 3628
mp 3606 3619 3629
+ 1544 1
= 3631 137
imp 3632 89
all 3633
imp 3634 89
= 3598 1544
imp 3636 89
all 3637
imp 3638 89
= 3611 1556
imp 3640 89
all 3641
imp 3642 89
+ 1556 1
= 3644 5
imp 3645 89
all 3646
imp 3647 89
imp 3648 3615
imp 3643 3649
+ 1895 1
= 3651 17
imp 3652 89
all 3653
imp 3654 89
= 3651 5
imp 3656 89
all 3657
imp 3658 89
imp 118 3659
imp 3655 3660
all 3661
spec 135 1248 1376
spec 3662 1246 3663
spec 3650 122 3664
= 2641 262
imp 3666 89
all 3667
imp 3668 89
= 2912 579
imp 3670 89
all 3671
imp 3672 89
= 3611 2437
imp 3674 89
all 3675
imp 3676 89
imp 118 3677
imp 3673 3678
= 3159 586
imp 3680 89
all 3681
imp 3682 89
+ 2681 1
= 3684 1331
imp 3685 89
all 3686
imp 3687 89
imp 118 3688
imp 3683 3689
all 3690
= 3214 122
imp 3692 89
all 3693
imp 3694 89
+ 2870 1
= 3696 158
imp 3697 89
all 3698
imp 3699 89
imp 118 3700
imp 3695 3701
all 3702
all 3703
spec 167 137 1376
spec 3704 137 3705
spec 3691 1 3706
spec 3679 5 3707
spec 102 137 1376
mp 3669 3708 3709
imp 355 347
spec 216 5 1376
spec 3711 1 3712
mp 210 3713 1376
mp 214 3710 3714
mp 3639 3665 3715
= 1246 122
= 1544 1
imp 3718 3648
spec 120 1246 1376
spec 3719 122 3720
mp 3717 3721 1376
mp 3635 3716 3722
mp 3602 3630 3723
mp 3448 3597 3724
mp 3442 1376 3725
intro 3726
= 2439 137
imp 3728 89
all 3729
imp 3730 89
spec 3729 1 1376
= 2773 3443
+ 1 2437
= 3734 2502
= 2437 137
imp 3735 3736
+ 1 2681
= 3738 13
= 2681 5
imp 3739 3740
all 3741
spec 46 1215 1376
spec 3742 122 3743
spec 3737 137 3744
= 2819 1
+ 1544 1215
+ 1556 2437
= 3748 1
* 262 25
* 579 145
= 3751 1
= 3751 2439
refl 3750
law 3754
subst 3753 25 5 1376 3755
subst 3752 1213 3443 1376 3756
= 1 3751
* 579 123
+ 1556 2439
= 3759 3760
* 586 8
+ 1331 1333
= 3762 3763
all 3764
spec 74 262 1376
spec 3765 17 3766
spec 3761 1 3767
subst 3758 3750 3747 3768 3755
subst 3749 3750 3443 3757 3769
= 2819 3734
= 1 1556
refl 1544
law 3773
subst 3772 1544 137 1376 3774
refl 2773
law 3776
subst 3771 137 1544 3775 3777
subst 3746 3747 3443 3770 3778
mp 3733 3745 3779
mp 3439 3732 3780
intro 3781
mp 3731 1376 3782
intro 3783
gen 3784
mp 117 1376 3785
intro 3786
dne 3787
mp 3442 1376 3788
intro 3789
mp 210 3727 3790
intro 3791
dne 3792
mp 3442 1376 3793
intro 3794
gen 3795
mp 3438 1376 3796
intro 3797
dne 3798
mp 3397 1376 3799
intro 3800
gen 3801
mp 324 1376 3802
intro 3803
dne 3804
intro 3805
intro 3806
gen 3807
gen 3808
gen 3809
mp 1195 3434 3810
intro 3811
spec 224 1 1376
spec 223 0 3813
mp 1180 3814 1376
spec 107 1 1376
mp 107 3815 3816
intro 3817
gen 3818
mp 1182 3812 3819
intro 3820
spec 1169 1 1376
spec 1168 51 3822
mp 1174 3823 1376
spec 92 1 1376
mp 92 3824 3825
intro 3826
gen 3827
mp 1176 3821 3828
intro 3829
= 5 0
imp 3831 89
imp 347 2388
imp 131 3833
spec 224 5 1376
spec 3834 1 3835
imp 202 131
imp 1190 3837
spec 1159 5 1376
spec 3838 1 3839
mp 1156 3840 1376
mp 202 3841 1376
mp 118 3836 3842
spec 1159 1 1376
spec 1158 5 3844
mp 351 3845 1376
mp 3832 3846 1376
mp 214 3843 3847
mp 114 1376 3848
intro 3849
= 1 5
= 1 17
refl 5
law 3853
subst 3852 5 0 1376 3854
subst 114 0 5 3855 1376
intro 3856
= 48 17
imp 3858 89
all 3859
imp 3860 89
spec 1165 5 1376
subst 483 1 0 1376 1376
mp 3861 3862 3863
mp 3831 3857 3864
refl 1
law 3866
subst 3851 1 5 3865 3867
mp 114 1376 3868
intro 3869
mp 202 3850 3870
intro 3871
dne 3872
mp 114 1376 3873
intro 3874
subst 3851 1 0 1376 3867
subst 2388 0 1 3876 1376
intro 3877
spec 1165 1 1376
subst 351 5 0 1376 1376
mp 1164 3879 3880
mp 201 3878 3881
mp 114 1376 3882
intro 3883
mp 3832 3875 3884
intro 3885
dne 3886
intro 3887
intro 3888
gen 3889
gen 3890
mp 1170 3830 3891
intro 3892
spec 49 1 1376
* 0 5
= 1 3895
refl 48
law 3897
subst 3896 48 5 1376 3898
subst 2388 48 0 3894 3899
mp 3831 1376 3900
intro 3901
gen 3902
mp 1163 1376 3903
intro 3904
dne 3905
intro 3906
gen 3907
mp 1166 3893 3908
intro 3909
+ 158 1
= 3911 17
imp 3912 89
all 3913
imp 3914 89
= 123 158
imp 3916 89
all 3917
imp 3918 89
= 138 156
imp 3920 89
all 3921
imp 3922 89
= 157 5
imp 3924 89
all 3925
imp 3926 89
imp 3927 702
imp 3923 3928
imp 118 3561
imp 3488 3930
all 3931
spec 135 17 1376
spec 3932 70 3933
spec 3929 5 3934
= 138 1246
imp 3936 89
all 3937
imp 3938 89
imp 312 3939
spec 342 17 1376
spec 3940 1 3941
= 0 1
imp 3943 89
imp 3944 312
imp 107 3945
spec 220 0 1376
spec 3946 1 3947
mp 107 3948 3816
refl 0
law 3950
subst 201 0 1 1376 3951
mp 201 1376 3952
intro 3953
mp 3944 3949 3954
mp 312 3942 3955
mp 3919 3935 3956
imp 2389 3927
spec 120 70 1376
spec 3958 5 3959
mp 1153 3960 1376
mp 3915 3957 3961
intro 3962
= 158 321
subst 3964 1 0 1376 2408
subst 2389 2383 0 2416 3965
subst 2388 70 0 3966 2409
mp 3831 1376 3967
intro 3968
mp 202 3963 3969
mp 127 1376 3970
intro 3971
gen 3972
mp 1155 1376 3973
intro 3974
dne 3975
intro 3976
intro 3977
gen 3978
gen 3979
mp 1160 3910 3980
intro 3981
imp 564 1147
spec 3983 1 1376
mp 483 3984 1376
mp 351 3985 1376
intro 3986
intro 3987
gen 3988
intro 3989
gen 3990
gen 3991
mp 1152 3982 3992
intro 3993
imp 860 1082
all 3995
all 3996
imp 3997 963
imp 3998 89
imp 3999 89
imp 242 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
+ 757 856
= 179 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 1082
all 4014
all 4015
+ 579 628
s 4017
* 4018 5
s 4019
= 1107 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 1105
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
imp 4033 89
imp 4016 4034
imp 4035 89
imp 4036 89
imp 242 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4008 4045
all 4046
imp 1138 4047
all 4048
imp 246 994
all 4050
all 4051
imp 4052 935
imp 4053 89
imp 4054 89
imp 242 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
+ 586 0
= 179 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 994
all 4069
all 4070
* 137 122
s 4072
+ 4073 1
+ 262 0
s 4075
* 4076 5
s 4077
= 4074 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 4072
= 17 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
imp 4091 89
imp 4071 4092
imp 4093 89
imp 4094 89
imp 242 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4063 4103
all 4104
ind 1138
+ 757 0
= 179 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 1082
all 4112
all 4113
+ 579 0
s 4115
* 4116 5
s 4117
= 732 4118
imp 4119 89
all 4120
imp 4121 89
* 1 4118
+ 4123 122
= 17 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4122 4129
imp 4130 89
imp 4131 89
imp 4114 4132
imp 4133 89
imp 4134 89
imp 242 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
= 1 69
= 70 17
imp 246 1082
all 4146
all 4147
imp 4148 935
imp 4149 89
imp 4150 89
imp 242 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 947
spec 949 122 1376
spec 4160 1 4161
mp 4063 4162 1376
subst 3851 1 51 4163 3867
spec 53 5 1376
subst 4145 51 1 4164 4165
refl 59
law 4167
subst 4144 59 5 4166 4168
imp 578 1082
all 4170
all 4171
+ 630 1
= 4173 1847
imp 4174 89
all 4175
imp 4176 89
+ 1852 262
= 17 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 4185 89
imp 4172 4186
imp 4187 89
imp 4188 89
imp 242 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
+ 17 0
+ 122 0
= 1 4199
add0 17
law 4201
refl 4198
law 4203
subst 4200 4198 17 4202 4204
subst 4197 17 4198 4205 1376
subst 4143 5 59 4169 4206
intro 4207
gen 4208
mp 4105 4106 4209
imp 978 1404
all 4211
all 4212
imp 4213 1013
imp 4214 89
imp 4215 89
imp 242 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
* 1 262
= 5 4225
imp 4226 89
imp 4224 4227
imp 4228 89
imp 4229 89
all 4230
= 179 1408
imp 4232 89
all 4233
imp 4234 89
imp 4235 1404
all 4236
all 4237
s 630
* 4239 5
s 4240
= 732 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 122
= 17 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 89
imp 4238 4255
imp 4256 89
imp 4257 89
imp 242 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 1300 1475
all 4267
all 4268
imp 4269 1319
imp 4270 89
imp 4271 89
imp 242 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 5 2522
imp 4281 89
imp 4280 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4266 4287
imp 860 1475
all 4289
all 4290
imp 4291 963
imp 4292 89
imp 4293 89
imp 242 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 978 1508
all 4303
all 4304
imp 4305 1013
imp 4306 89
imp 4307 89
imp 242 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
= 5 2515
imp 4317 89
imp 4316 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4302 4323
all 4324
spec 1035 137 1376
spec 4325 5 4326
spec 4288 1 4327
mp 4008 4328 1376
+ 790 1408
= 179 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 1404
all 4335
all 4336
* 579 137
s 4338
+ 4339 1
+ 586 630
s 4341
* 4342 5
s 4343
= 4340 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 4338
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
imp 4357 89
imp 4337 4358
imp 4359 89
imp 4360 89
imp 242 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
+ 1388 1595
= 179 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 1475
all 4375
all 4376
s 4009
* 4378 5
s 4379
= 732 4380
imp 4381 89
all 4382
imp 4383 89
* 1 4380
+ 4385 122
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4384 4391
imp 4392 89
imp 4393 89
imp 4377 4394
imp 4395 89
imp 4396 89
imp 242 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
* 321 262
* 1246 579
= 4407 1
* 122 4225
* 137 904
= 4410 1248
subst 3852 5 4225 1376 3854
refl 4409
law 4413
subst 4411 4225 5 4412 4414
* 1 864
= 1 4410
= 4410 1
* 1025 262
* 5 137
* 4420 1
* 5 1248
= 4421 4422
spec 85 122 2527
spec 4423 262 4424
= 4407 2522
refl 4406
law 4427
subst 4426 321 1025 3361 4428
= 1 4407
* 1213 1
* 262 59
= 4431 4432
all 4433
spec 86 122 1376
spec 4434 1 4435
spec 2589 262 4436
subst 4430 4406 4409 4437 4428
subst 4418 4406 4419 4429 4438
subst 4418 4419 4416 4425 4439
subst 4417 4409 4416 4440 4414
subst 4408 4419 4416 4425 4429
subst 4408 4416 4409 4441 4442
subst 4408 4409 158 4415 4443
imp 578 1475
all 4445
all 4446
* 1656 790
s 4448
+ 4449 1
= 4450 1847
imp 4451 89
all 4452
imp 4453 89
+ 1852 4448
= 17 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4462 89
imp 4447 4463
imp 4464 89
imp 4465 89
imp 242 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
s 143
+ 137 178
+ 262 122
s 4477
= 4478 1
+ 51 3225
+ 262 366
= 1 4481
= 4481 1
+ 51 17
+ 137 4484
+ 51 122
+ 262 4486
= 4487 1
+ 51 143
+ 51 4477
= 4490 299
spec 2643 17 2644
refl 4489
law 4493
subst 4491 143 3225 4492 4494
+ 262 299
+ 51 2641
= 4496 4497
spec 2915 51 2916
spec 4498 17 4499
subst 4488 4489 4480 4495 4500
= 4481 2641
= 366 1
+ 17 51
spec 2959 51 2960
+ 122 51
= 1 4506
= 4506 1
s 4198
s 4199
= 4510 203
refl 4509
law 4512
subst 4511 4198 17 4202 4513
addS 17 0
law 4515
subst 4508 4509 178 4514 4516
refl 4504
law 4518
subst 4507 4504 178 4517 4519
subst 4503 4504 4484 4505 4520
refl 4476
law 4522
subst 4502 178 4484 4521 4523
subst 4483 4485 4480 4501 4524
subst 4482 4476 4480 4525 4523
+ 3225 51
+ 122 262
+ 4528 51
= 4529 1
+ 51 137
+ 17 4531
+ 122 299
+ 51 123
= 4533 4534
+ 137 8
+ 5 138
= 4536 4537
all 4538
spec 34 17 1376
spec 4539 51 4540
spec 4535 137 4541
+ 137 51
+ 17 4543
+ 262 51
+ 122 4545
= 4546 123
spec 2643 51 2644
refl 4544
law 4549
subst 4547 4543 4531 4548 4550
+ 4528 1
+ 122 2641
= 4552 4553
= 3469 4536
all 4555
spec 23 17 1376
spec 4556 137 4557
spec 4554 51 4558
subst 4530 4544 4532 4551 4559
subst 4530 4532 4480 4542 4560
s 3225
= 1 4529
+ 3225 0
s 4564
+ 4528 0
s 4566
= 4567 203
add0 3225
law 4569
refl 4565
law 4571
subst 4568 4564 3225 4570 4572
addS 3225 0
law 4574
subst 4530 4565 4562 4573 4575
refl 4527
law 4577
subst 4563 4527 4562 4576 4578
= 4478 203
refl 4475
law 4581
subst 4580 143 3225 4492 4582
subst 4479 4562 4527 4579 4583
subst 4479 4527 4480 4561 4584
subst 4479 4480 4476 4526 4585
+ 790 586
= 179 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 1404
all 4592
all 4593
+ 586 262
s 4595
* 4596 5
s 4597
= 1624 4598
imp 4599 89
all 4600
imp 4601 89
* 1 4598
+ 4603 1556
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
imp 4611 89
imp 4594 4612
imp 4613 89
imp 4614 89
imp 242 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 1891 1475
all 4624
all 4625
= 732 1900
imp 4627 89
all 4628
imp 4629 89
+ 1905 122
= 17 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
imp 4638 89
imp 4626 4639
imp 4640 89
imp 4641 89
imp 242 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
s 1887
= 179 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 1475
all 4656
all 4657
s 3039
+ 4659 1
s 1898
* 4661 5
s 4662
= 4660 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 3039
= 17 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
imp 4676 89
imp 4658 4677
imp 4678 89
imp 4679 89
imp 242 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4650 4688
imp 860 1508
all 4690
all 4691
* 122 1388
s 4693
+ 4694 1
= 4695 869
imp 4696 89
all 4697
imp 4698 89
+ 874 4693
= 17 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4699 4705
imp 4706 89
imp 4707 89
imp 4692 4708
imp 4709 89
imp 4710 89
imp 242 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 1522 4719
all 4720
spec 897 262 1376
spec 4721 143 4722
spec 4689 321 4723
imp 4626 1914
imp 4725 89
imp 4726 89
imp 242 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4280 4735
spec 4736 1 1376
mp 4224 4737 1376
mp 4623 4724 4738
subst 4474 4475 4476 4586 4739
subst 4405 4406 158 4444 4740
intro 4741
mp 4226 1376 1376
intro 4743
intro 4744
mp 4228 1376 4745
intro 4746
dne 4747
mp 4226 4742 4748
intro 4749
mp 4224 1376 1376
intro 4751
intro 4752
mp 4228 1376 4753
intro 4754
dne 4755
mp 4224 4750 4756
intro 4757
mp 4229 4758 1376
mp 4369 1376 4759
intro 4760
gen 4761
mp 4231 4329 4762
intro 4763
dne 4764
intro 4765
gen 4766
intro 4767
gen 4768
mp 4049 4210 4769
intro 4770
gen 4771
gen 4772
gen 4773
mp 1143 3994 4774
intro 4775
imp 4235 994
all 4777
all 4778
= 629 4241
imp 4780 89
all 4781
imp 4782 89
+ 4246 137
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4783 4789
imp 4790 89
imp 4791 89
imp 4779 4792
imp 4793 89
imp 4794 89
imp 242 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4779 4255
imp 4804 89
imp 4805 89
imp 242 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 114
imp 4803 4815
all 4816
all 4817
imp 1064 4818
all 4819
imp 246 840
all 4821
all 4822
= 629 229
imp 4824 89
all 4825
imp 4826 89
+ 234 137
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 4835 89
imp 4823 4836
imp 4837 89
imp 4838 89
imp 242 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4823 935
imp 4848 89
imp 4849 89
imp 242 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 114
imp 4847 4859
all 4860
all 4861
ind 1064
imp 4063 947
spec 949 17 1376
spec 4864 1 4865
mp 4858 4866 1376
subst 3851 1 51 4867 3867
spec 4864 5 4865
mp 4847 4869 1376
subst 2388 51 1 4868 4870
intro 4871
intro 4872
gen 4873
gen 4874
mp 4862 4863 4875
= 17 3358
imp 4877 89
imp 1330 4878
imp 4879 89
imp 4880 89
all 4881
= 179 1595
imp 4883 89
all 4884
imp 4885 89
imp 4886 1082
all 4887
all 4888
s 856
* 4890 5
s 4891
= 732 4892
imp 4893 89
all 4894
imp 4895 89
* 1 4892
+ 4897 122
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4896 4903
imp 4904 89
imp 4905 89
imp 4889 4906
imp 4907 89
imp 4908 89
imp 242 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 1435 4227
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4917 4922
imp 860 1404
all 4924
all 4925
imp 4926 963
imp 4927 89
imp 4928 89
imp 242 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 1489 4282
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4937 4942
all 4943
spec 1035 122 1376
spec 4944 17 4945
spec 4923 5 4946
mp 4803 4947 1376
= 17 4225
imp 4949 89
imp 1435 4950
imp 4951 89
imp 4952 89
all 4953
= 629 4892
imp 4955 89
all 4956
imp 4957 89
+ 4897 137
= 17 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4966 89
imp 4889 4967
imp 4968 89
imp 4969 89
imp 242 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
= 179 1659
imp 4979 89
all 4980
imp 4981 89
imp 4982 1404
all 4983
all 4984
s 1408
* 4986 5
s 4987
= 732 4988
imp 4989 89
all 4990
imp 4991 89
* 1 4988
+ 4993 122
= 17 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4992 4999
imp 5000 89
imp 5001 89
imp 4985 5002
imp 5003 89
imp 5004 89
imp 242 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 1594 2026
imp 5014 89
imp 5015 89
imp 242 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 4282
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5013 5029
spec 4325 122 4326
spec 5030 5 5031
mp 4978 5032 1376
= 122 17
= 2494 1
mp 4949 1376 1376
intro 5036
intro 5037
mp 4951 1376 5038
intro 5039
dne 5040
subst 3450 17 4225 5041 3452
= 2494 2522
= 629 1410
imp 5044 89
all 5045
imp 5046 89
+ 1415 137
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
imp 5055 89
imp 1407 5056
imp 5057 89
imp 5058 89
imp 242 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
= 4173 1597
imp 5068 89
all 5069
imp 5070 89
+ 1602 262
= 17 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5071 5077
imp 5078 89
imp 5079 89
imp 1594 5080
imp 5081 89
imp 5082 89
imp 242 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5024 2388
imp 5091 5092
= 629 1661
imp 5094 89
all 5095
imp 5096 89
+ 1666 137
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 5105 89
imp 1655 5106
imp 5107 89
imp 5108 89
imp 242 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 1710 114
imp 5117 5118
all 5119
spec 5120 5 1376
spec 5093 1 5121
= 122 263
imp 5123 89
imp 5067 5124
mp 5067 1376 1376
intro 5126
intro 5127
mp 5125 1376 5128
intro 5129
dne 5130
mp 5067 5122 5131
mp 4951 1376 2171
intro 5133
dne 5134
mp 1435 5132 5135
refl 263
law 5137
subst 5043 5 1 5136 5138
subst 5035 4225 17 5042 5139
mp 5123 1376 1376
intro 5141
intro 5142
mp 5125 1376 5143
intro 5144
dne 5145
subst 3582 263 17 5140 5146
mp 5034 1376 5147
intro 5148
gen 5149
mp 4954 5033 5150
intro 5151
dne 5152
mp 37 1376 5153
intro 5154
gen 5155
mp 4882 4948 5156
intro 5157
dne 5158
intro 5159
intro 5160
gen 5161
gen 5162
intro 5163
gen 5164
mp 4820 4876 5165
gen 5166
mp 1066 4776 5167
intro 5168
imp 4882 89
= 122 4225
imp 5171 89
imp 1435 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
* 630 17
s 5178
= 7 5179
imp 5180 89
all 5181
imp 5182 89
* 1 5179
+ 5184 5
= 122 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5183 5190
imp 5191 89
imp 5192 89
all 5193
= 262 254
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 252 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
all 5204
spec 403 5 1376
spec 5205 1 5206
spec 401 122 5207
= 137 2522
imp 5209 89
imp 5024 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
spec 5213 1 1376
= 137 235
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 233 5221
imp 5222 89
= 579 254
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 252 5228
imp 5229 89
= 579 1074
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 1073 5235
imp 5236 89
imp 5230 5237
imp 1300 5238
all 5239
all 5240
= 179 1305
imp 5242 89
all 5243
imp 5244 89
+ 1310 17
= 137 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
imp 5253 89
imp 5241 5254
imp 5255 89
imp 5256 89
imp 5223 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
spec 1433 17 1376
* 51 17
s 5264
= 227 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 51
= 122 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
* 266 137
s 5279
= 981 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 979
= 262 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
imp 814 5293
imp 978 5294
all 5295
all 5296
imp 5297 5193
imp 5298 89
imp 5299 89
imp 5278 5300
imp 5301 89
spec 5260 5 1376
mp 5278 1376 1376
= 732 1595
imp 5305 89
all 5306
imp 5307 89
= 7 451
imp 5309 89
all 5310
imp 5311 89
* 1 451
+ 5313 5
= 579 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5312 5319
imp 5320 89
s 366
* 5322 262
s 5323
= 1069 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 1067
= 579 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
imp 5321 5337
imp 5308 5338
* 266 579
s 5340
= 1391 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 1389
= 586 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
imp 595 5354
imp 4982 5355
all 5356
spec 5357 5 1376
spec 5339 1 5358
= 3159 1408
imp 5360 89
all 5361
imp 5362 89
= 732 757
imp 5364 89
all 5365
imp 5366 89
= 3214 5
imp 5368 89
all 5369
imp 5370 89
= 732 5
imp 5372 89
all 5373
imp 5374 89
imp 5371 5375
imp 5367 5376
= 629 17
imp 5378 89
all 5379
imp 5380 89
= 629 5
imp 5382 89
all 5383
imp 5384 89
imp 118 5385
imp 5381 5386
all 5387
spec 135 6 1376
spec 5388 579 5389
spec 5377 856 5390
mp 978 5391 1376
spec 112 579 1376
mp 5363 5392 5393
mp 4235 5359 5394
mp 814 5395 1376
intro 5396
intro 5397
gen 5398
gen 5399
mp 5297 1376 5400
mp 5192 5401 1376
intro 5402
mp 5299 5304 5403
intro 5404
mp 5302 5303 5405
intro 5406
mp 5262 5263 5407
intro 5408
mp 1435 1376 5409
* 4239 17
s 5411
= 906 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 904
= 122 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
= 629 5412
imp 5426 89
all 5427
imp 5428 89
+ 5417 137
= 122 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
* 4890 122
s 5438
= 4173 5439
imp 5440 89
all 5441
imp 5442 89
* 1 5439
+ 5444 262
= 137 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5443 5450
imp 5451 89
= 7 5439
imp 5453 89
all 5454
imp 5455 89
+ 5444 5
= 137 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
imp 5464 3582
imp 5452 5465
* 4986 137
s 5467
= 179 5468
imp 5469 89
all 5470
imp 5471 89
* 1 5468
+ 5473 17
= 262 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5472 5479
imp 5480 89
= 7 5468
imp 5482 89
all 5483
imp 5484 89
+ 5473 5
= 262 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 5493 114
imp 5481 5494
all 5495
= 179 451
imp 5497 89
all 5498
imp 5499 89
+ 5313 17
= 579 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5500 5506
imp 5507 89
imp 5321 114
imp 5508 5509
all 5510
all 5511
= 586 529
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 527 5517
imp 5518 89
= 586 684
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 683 5524
imp 5525 89
imp 5526 114
imp 5519 5527
all 5528
all 5529
all 5530
spec 697 17 1376
spec 5531 5 5532
spec 5512 628 5533
spec 5496 122 5534
spec 5466 4225 5535
mp 5437 5536 1376
= 4173 630
imp 5538 89
all 5539
imp 5540 89
= 1986 856
imp 5542 89
all 5543
imp 5544 89
* 856 122
s 5546
= 7 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 5
= 137 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
= 827 5439
imp 5561 89
all 5562
imp 5563 89
+ 5444 825
= 137 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5564 5570
imp 5571 89
imp 5560 5572
imp 5545 5573
imp 4235 5294
all 5575
spec 5576 137 1376
spec 5574 1 5577
spec 102 628 1376
mp 5541 5578 5579
mp 5192 5580 1376
mp 5425 5537 5581
mp 5171 5410 5582
intro 5583
mp 5174 5216 5584
intro 5585
mp 5215 1376 5586
intro 5587
gen 5588
mp 5194 5208 5589
intro 5590
dne 5591
intro 5592
mp 962 1376 1376
intro 5594
intro 5595
mp 964 1376 5596
intro 5597
dne 5598
mp 962 5593 5599
intro 5600
mp 863 1376 1376
intro 5602
intro 5603
mp 964 1376 5604
intro 5605
dne 5606
mp 863 5601 5607
intro 5608
mp 965 1376 1376
intro 5610
intro 5611
mp 967 1376 5612
intro 5613
dne 5614
mp 965 5609 5615
intro 5616
mp 242 1376 1376
intro 5618
intro 5619
mp 967 1376 5620
intro 5621
dne 5622
mp 242 5617 5623
intro 5624
mp 968 5625 1376
mp 5177 1376 5626
intro 5627
gen 5628
mp 970 1376 5629
intro 5630
dne 5631
mp 5170 1376 5632
intro 5633
gen 5634
mp 973 1376 5635
intro 5636
dne 5637
intro 5638
gen 5639
gen 5640
gen 5641
mp 1036 5169 5642
intro 5643
= 5 51
= 17 51
= 629 5265
imp 5647 89
all 5648
imp 5649 89
+ 5270 137
= 122 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
= 7 5265
imp 5659 89
all 5660
imp 5661 89
+ 5270 5
= 122 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5662 5668
imp 5669 89
= 122 1
imp 5670 5671
imp 5658 5672
* 51 122
s 5674
= 179 5675
imp 5676 89
all 5677
imp 5678 89
* 1 5675
+ 5680 17
= 137 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5679 5686
imp 5687 89
= 7 5675
imp 5689 89
all 5690
imp 5691 89
+ 5680 5
= 137 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5692 5698
imp 5699 89
imp 5700 114
imp 5688 5701
all 5702
= 579 529
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 527 5708
imp 5709 89
= 579 684
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 683 5715
imp 5716 89
imp 5717 114
imp 5710 5718
all 5719
all 5720
all 5721
spec 697 5 1376
spec 5722 1 5723
spec 695 0 5724
spec 5703 17 5725
spec 5673 51 5726
mp 934 5727 1376
mp 242 5728 1376
intro 5729
mp 934 1376 1376
intro 5731
intro 5732
mp 936 1376 5733
intro 5734
dne 5735
mp 934 5730 5736
intro 5737
mp 922 1376 1376
intro 5739
intro 5740
mp 936 1376 5741
intro 5742
dne 5743
mp 922 5738 5744
intro 5745
mp 937 1376 1376
intro 5747
intro 5748
mp 939 1376 5749
intro 5750
dne 5751
mp 937 5746 5752
intro 5753
mp 939 1376 5620
intro 5755
dne 5756
mp 242 5754 5757
intro 5758
mp 940 5759 1376
mp 5646 1376 5760
intro 5761
gen 5762
mp 942 1376 5763
intro 5764
dne 5765
mp 5645 1376 5766
intro 5767
gen 5768
mp 945 1376 5769
intro 5770
dne 5771
intro 5772
gen 5773
gen 5774
mp 950 5644 5775
intro 5776
imp 974 89
all 5778
imp 5779 89
imp 901 5780
all 5781
imp 946 89
all 5783
imp 5784 89
ind 901
spec 5783 51 1376
spec 297 1 1376
mp 297 5787 5788
intro 5789
mp 5785 5786 5790
imp 4814 89
all 5792
imp 5793 89
spec 5792 2390 1376
* 122 579
s 5796
+ 5797 1
= 5798 4241
imp 5799 89
all 5800
imp 5801 89
+ 4246 5796
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5802 5808
imp 5809 89
imp 5810 89
imp 4779 5811
imp 5812 89
imp 5813 89
imp 242 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 1024 5822
s 2565
+ 5824 1
= 5825 869
imp 5826 89
all 5827
imp 5828 89
+ 874 2565
= 17 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5829 5835
imp 5836 89
imp 5837 89
imp 3997 5838
imp 5839 89
imp 5840 89
imp 242 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 1096 5849
all 5850
spec 897 17 1376
spec 5851 5 5852
spec 5823 1 5853
mp 855 5854 1376
mp 894 5795 5855
intro 5856
mp 5794 1376 5857
intro 5858
gen 5859
mp 900 1376 5860
intro 5861
dne 5862
intro 5863
gen 5864
mp 5782 5791 5865
gen 5866
mp 903 5777 5867
intro 5868
* 137 579
s 5870
+ 5871 1
= 5872 4241
imp 5873 89
all 5874
imp 5875 89
+ 4246 5870
= 17 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
imp 5884 89
imp 4779 5885
imp 5886 89
imp 5887 89
imp 242 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
* 262 586
s 5897
+ 5898 1
= 5899 4892
imp 5900 89
all 5901
imp 5902 89
+ 4897 5897
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 89
imp 4889 5912
imp 5913 89
imp 5914 89
imp 242 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
= 7 448
imp 5924 89
all 5925
imp 5926 89
* 1 448
+ 5928 5
= 579 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
imp 5936 261
imp 4886 5937
all 5938
all 5939
imp 5940 89
imp 5911 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 595 261
imp 4982 5949
all 5950
all 5951
imp 5952 89
imp 5001 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
* 17 137
= 790 759
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 756 5967
imp 5968 89
imp 5969 261
imp 750 5970
all 5971
all 5972
imp 5973 89
imp 746 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
all 5982
all 5983
spec 782 5 1376
spec 5984 1 5985
spec 780 366 5986
spec 5961 5962 5987
* 579 757
s 5989
+ 5990 1
= 5991 4988
imp 5992 89
all 5993
imp 5994 89
+ 4993 5989
= 17 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5995 6001
imp 6002 89
imp 6003 89
imp 4985 6004
imp 6005 89
imp 6006 89
imp 242 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
= 179 1738
imp 6016 89
all 6017
imp 6018 89
imp 6019 1475
all 6020
all 6021
* 586 790
s 6023
+ 6024 1
s 1595
* 6026 5
s 6027
= 6025 6028
imp 6029 89
all 6030
imp 6031 89
* 1 6028
+ 6033 6023
= 17 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 6032 6039
imp 6040 89
imp 6041 89
imp 6022 6042
imp 6043 89
imp 6044 89
imp 242 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
= 122 235
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 233 6058
imp 6059 89
= 262 1396
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 1395 6065
imp 6066 89
imp 5201 6067
imp 4982 6068
all 6069
all 6070
= 122 5996
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 5995 6076
imp 6077 89
imp 6078 89
imp 6071 6079
imp 6080 89
imp 6081 89
imp 6060 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
spec 6051 5 1376
spec 6085 1 1376
= 227 5675
imp 6090 89
all 6091
imp 6092 89
+ 5680 51
= 137 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6093 6099
imp 6100 89
= 299 856
imp 6102 89
all 6103
imp 6104 89
= 299 1408
imp 6106 89
all 6107
imp 6108 89
* 51 137
s 6110
= 7 6111
imp 6112 89
all 6113
imp 6114 89
* 1 6111
+ 6116 5
= 262 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6115 6122
imp 6123 89
imp 6124 5670
imp 6109 6125
spec 5939 0 1376
spec 6126 51 6127
spec 303 262 1376
mp 6105 6128 6129
mp 6101 6130 1376
mp 242 1376 6131
= 5 586
imp 6133 89
* 266 262
s 6135
= 1069 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 1067
= 579 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
+ 266 1
= 6150 1595
imp 6151 89
all 6152
imp 6153 89
+ 5322 1
= 6155 1659
imp 6156 89
all 6157
imp 6158 89
* 5322 579
s 6160
= 7 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 5
= 586 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
* 5322 137
s 6175
= 7 6176
imp 6177 89
all 6178
imp 6179 89
* 1 6176
+ 6181 5
= 262 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6180 6187
imp 6188 89
imp 6174 6189
imp 6159 6190
imp 766 5936
imp 6019 6192
all 6193
spec 6194 6 1376
spec 6191 2932 6195
= 6155 6
imp 6197 89
all 6198
imp 6199 89
imp 5375 6200
spec 185 6 1376
spec 6201 586 6202
mp 1300 6203 1376
mp 6154 6196 6204
= 732 790
imp 6206 89
all 6207
imp 6208 89
* 366 579
s 6210
= 7 6211
imp 6212 89
all 6213
imp 6214 89
* 1 6211
+ 6216 5
= 586 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6215 6222
imp 6223 89
= 1391 6161
imp 6225 89
all 6226
imp 6227 89
+ 6166 1389
= 586 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6228 6234
imp 6235 89
imp 6224 6236
imp 6209 6237
* 266 586
s 6239
= 1462 6240
imp 6241 89
all 6242
imp 6243 89
* 1 6240
+ 6245 1460
= 757 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6244 6251
imp 6252 89
imp 766 6253
imp 1591 6254
all 6255
spec 6256 5 1376
spec 6238 1 6257
mp 1300 6258 1376
all 6194
s 1459
= 179 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 800
all 6266
all 6267
= 732 1659
imp 6269 89
all 6270
imp 6271 89
imp 691 6224
imp 6272 6273
imp 6268 6274
s 1492
= 179 6276
imp 6277 89
all 6278
imp 6279 89
* 178 790
s 6281
= 7 6282
imp 6283 89
all 6284
imp 6285 89
* 1 6282
+ 6287 5
= 1388 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6286 6293
imp 6294 89
imp 6295 766
imp 6280 6296
all 6297
all 6298
imp 5936 766
imp 6019 6300
imp 6299 6301
all 6302
* 178 1388
s 6304
= 7 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 5
= 1459 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 6318 799
imp 578 6319
all 6320
all 6321
imp 595 799
imp 807 6323
imp 6322 6324
all 6325
all 6326
* 178 1459
s 6328
= 7 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 5
= 1492 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
= 1388 588
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 585 6347
imp 6348 89
imp 6342 6349
imp 578 6350
all 6351
all 6352
= 757 710
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 708 6358
imp 6359 89
imp 6360 6295
imp 807 6361
imp 6353 6362
all 6363
all 6364
all 6365
* 178 1492
s 6367
= 7 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 5
= 1718 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
imp 6381 595
imp 578 6382
all 6383
all 6384
imp 814 6318
imp 807 6386
imp 6385 6387
all 6388
all 6389
all 6390
all 6391
= 1793 792
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 789 6397
imp 6398 89
imp 6399 595
imp 578 6400
all 6401
all 6402
= 1492 588
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 585 6408
imp 6409 89
imp 814 6410
imp 807 6411
imp 6403 6412
all 6413
all 6414
all 6415
all 6416
all 6417
spec 823 262 1376
spec 6418 137 6419
spec 6392 122 6420
spec 6366 17 6421
spec 6327 1408 6422
spec 6303 5 6423
spec 6275 1 6424
mp 6260 6425 1376
mp 4886 6426 1376
mp 261 6427 1376
mp 5936 6259 6428
mp 6149 6205 6429
intro 6430
= 25 757
imp 6432 89
all 6433
imp 6434 89
imp 2388 89
imp 6436 5375
imp 131 6437
spec 220 5 1376
spec 6438 586 6439
= 732 6
imp 6441 89
all 6442
imp 6443 89
imp 6444 131
spec 335 5 1376
spec 6445 586 6446
mp 4886 6447 1376
mp 6435 6440 6448
mp 6134 6449 1376
mp 1300 6431 6450
mp 1081 1376 6451
intro 6452
* 17 1388
s 6454
+ 6455 1
s 6
* 6457 137
s 6458
= 6456 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 6454
= 262 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
subst 3852 5 586 1376 3854
s 1659
* 6474 137
s 6475
= 1391 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 1389
= 262 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
* 1595 122
s 6490
= 7 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 5
= 137 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
+ 1408 1
= 6505 6491
imp 6506 89
all 6507
imp 6508 89
+ 6496 586
= 137 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6509 6515
imp 6516 89
+ 1595 1
* 1659 137
s 6519
= 6518 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 757
= 262 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
= 7 6520
imp 6534 89
all 6535
imp 6536 89
+ 6525 5
= 262 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6537 6543
imp 6544 89
= 586 1
imp 6545 6546
imp 6533 6547
* 1738 262
s 6549
= 179 6550
imp 6551 89
all 6552
imp 6553 89
* 1 6550
+ 6555 17
= 579 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6554 6561
imp 6562 89
= 7 6550
imp 6564 89
all 6565
imp 6566 89
+ 6555 5
= 579 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6567 6573
imp 6574 89
imp 6575 114
imp 6563 6576
all 6577
= 179 6211
imp 6579 89
all 6580
imp 6581 89
+ 6216 17
= 586 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6582 6588
imp 6589 89
imp 6224 114
imp 6590 6591
all 6592
all 6593
= 757 529
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 527 6599
imp 6600 89
= 757 684
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 683 6606
imp 6607 89
imp 6608 114
imp 6601 6609
all 6610
all 6611
all 6612
spec 697 122 1376
spec 6613 17 6614
spec 6594 586 6615
spec 6578 579 6616
spec 6548 1 6617
* 1595 262
s 6619
= 6505 6620
imp 6621 89
all 6622
imp 6623 89
* 1 6620
+ 6625 586
= 579 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
= 6518 1595
imp 6634 89
all 6635
imp 6636 89
+ 1659 1
= 6638 1659
imp 6639 89
all 6640
imp 6641 89
* 1659 579
s 6643
= 7 6644
imp 6645 89
all 6646
imp 6647 89
* 1 6644
+ 6649 5
= 586 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6648 6655
imp 6656 89
imp 6657 6545
imp 6642 6658
spec 6194 586 1376
spec 6659 579 6660
spec 102 1408 1376
mp 6637 6661 6662
mp 6633 6663 1376
mp 6517 6618 6664
= 179 492
imp 6666 89
all 6667
imp 6668 89
* 1 492
+ 6670 17
= 262 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6669 6676
imp 6677 89
subst 6678 5 586 1376 1376
mp 6504 6665 6679
subst 6489 579 1 6680 1376
subst 6472 586 5 6473 6681
mp 1081 1376 6682
intro 6683
mp 6134 6453 6684
intro 6685
dne 6686
intro 6687
intro 6688
gen 6689
gen 6690
mp 4889 1376 6691
mp 5911 6692 1376
intro 6693
mp 5914 6132 6694
intro 6695
mp 5917 6089 6696
intro 6697
mp 6087 6088 6698
intro 6699
intro 6700
mp 5940 1376 1376
intro 6702
intro 6703
mp 5942 1376 6704
intro 6705
dne 6706
mp 5940 6701 6707
intro 6708
mp 5911 1376 1376
intro 6710
intro 6711
mp 5942 1376 6712
intro 6713
dne 6714
mp 5911 6709 6715
intro 6716
mp 5943 6717 1376
mp 6053 1376 6718
intro 6719
gen 6720
mp 5945 1376 6721
intro 6722
dne 6723
mp 6015 1376 6724
intro 6725
gen 6726
mp 5948 5988 6727
intro 6728
dne 6729
intro 6730
mp 746 1376 1376
intro 6732
intro 6733
mp 845 1376 6734
intro 6735
dne 6736
mp 746 6731 6737
intro 6738
mp 843 1376 1376
intro 6740
intro 6741
mp 845 1376 6742
intro 6743
dne 6744
mp 843 6739 6745
intro 6746
mp 846 1376 1376
intro 6748
intro 6749
mp 848 1376 6750
intro 6751
dne 6752
mp 846 6747 6753
intro 6754
mp 848 1376 5620
intro 6756
dne 6757
mp 242 6755 6758
intro 6759
mp 849 6760 1376
mp 5923 1376 6761
intro 6762
gen 6763
mp 851 1376 6764
intro 6765
dne 6766
mp 5896 1376 6767
intro 6768
gen 6769
mp 854 1376 6770
intro 6771
dne 6772
intro 6773
gen 6774
gen 6775
gen 6776
mp 898 5869 6777
intro 6778
* 366 586
s 6780
= 7 6781
imp 6782 89
all 6783
imp 6784 89
* 1 6781
+ 6786 5
= 757 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6785 6792
imp 6793 89
imp 6794 89
all 6795
imp 799 89
all 6797
imp 6798 89
= 1388 254
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 252 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
all 6809
spec 403 579 1376
spec 6810 262 6811
spec 6799 5 6812
= 179 6781
imp 6814 89
all 6815
imp 6816 89
+ 6786 17
= 757 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6817 6823
imp 6824 89
* 628 757
s 6826
= 7 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 5
= 790 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
* 628 579
s 6841
= 179 6842
imp 6843 89
all 6844
imp 6845 89
* 1 6842
+ 6847 17
= 586 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6846 6853
imp 6854 89
= 7 6842
imp 6856 89
all 6857
imp 6858 89
+ 6847 5
= 586 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6859 6865
imp 6866 89
imp 6867 114
imp 6855 6868
* 630 586
s 6870
= 179 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 17
= 757 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
= 7 6871
imp 6885 89
all 6886
imp 6887 89
+ 6876 5
= 757 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 114
imp 6884 6897
all 6898
* 366 757
s 6900
= 179 6901
imp 6902 89
all 6903
imp 6904 89
* 1 6901
+ 6906 17
= 790 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6905 6912
imp 6913 89
= 7 6901
imp 6915 89
all 6916
imp 6917 89
+ 6906 5
= 790 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6918 6924
imp 6925 89
imp 6926 114
imp 6914 6927
all 6928
all 6929
= 1388 529
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 527 6935
imp 6936 89
= 1388 684
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 683 6942
imp 6943 89
imp 6944 114
imp 6937 6945
all 6946
all 6947
all 6948
spec 697 262 1376
spec 6949 137 6950
spec 6930 17 6951
spec 6899 1 6952
spec 6869 5 6953
= 732 137
imp 6955 89
all 6956
imp 6957 89
= 629 262
imp 6959 89
all 6960
imp 6961 89
imp 6840 6867
imp 6962 6963
imp 750 6296
all 6965
spec 6966 17 1376
spec 6964 1 6967
mp 6958 6968 1376
mp 6794 6969 1376
mp 5321 6954 6970
mp 5508 6971 1376
subst 6840 1 5 6972 1376
mp 6825 1376 6973
intro 6974
gen 6975
mp 6796 6813 6976
intro 6977
dne 6978
intro 6979
intro 6980
intro 6981
gen 6982
gen 6983
gen 6984
gen 6985
gen 6986
gen 6987
gen 6988
mp 824 6779 6989
intro 6990
imp 431 351
imp 312 6992
all 6993
+ 262 17
+ 6995 1
= 6996 5
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
imp 7003 89
imp 312 7004
imp 7005 89
imp 7006 89
all 7007
+ 579 122
+ 7009 1
= 7010 5
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 354 7015
imp 7016 89
imp 7017 89
imp 312 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
spec 364 123 1376
spec 7023 5 7024
imp 799 261
imp 978 7026
all 7027
all 7028
imp 7029 89
imp 1048 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 766 717
imp 750 7039
all 7040
all 7041
imp 7042 89
all 7043
= 8 262
imp 7045 89
all 7046
imp 7047 89
imp 7048 351
imp 312 7049
all 7050
= 2912 5
imp 7052 89
all 7053
imp 7054 89
imp 799 717
imp 978 7056
all 7057
all 7058
imp 7059 89
all 7060
imp 7061 89
imp 7055 7062
imp 7051 7063
imp 312 7064
= 3159 5
imp 7066 89
all 7067
imp 7068 89
imp 6295 717
imp 578 7070
all 7071
all 7072
imp 7073 89
all 7074
imp 7075 89
imp 7069 7076
imp 354 7077
imp 312 7078
all 7079
= 1459 588
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 585 7085
imp 7086 89
imp 7087 717
imp 578 7088
all 7089
all 7090
imp 7091 89
all 7092
imp 7093 89
imp 5371 7094
imp 354 7095
imp 312 7096
all 7097
all 7098
spec 730 137 1376
spec 7099 122 7100
spec 7080 17 7101
spec 7065 1 7102
mp 312 7103 1376
mp 6994 7104 1376
= 2641 6995
imp 7106 89
all 7107
imp 7108 89
= 2912 7009
imp 7110 89
all 7111
imp 7112 89
imp 7014 7055
imp 7113 7114
= 3159 17
imp 7116 89
all 7117
imp 7118 89
imp 118 7069
imp 7119 7120
all 7121
spec 135 137 1376
spec 7122 3310 7123
spec 7115 1 7124
= 3310 3310
spec 7107 5 1376
refl 3310
law 7128
mp 7126 7127 7129
intro 7130
mp 7109 7125 7131
mp 7000 7132 1376
mp 3561 7105 7133
= 4173 1305
imp 7135 89
all 7136
imp 7137 89
+ 1310 262
= 17 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 6295 261
imp 1300 7147
all 7148
all 7149
imp 7150 89
imp 7146 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
* 630 122
s 7160
= 629 7161
imp 7162 89
all 7163
imp 7164 89
* 1 7161
+ 7166 137
= 5 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7165 7172
imp 7173 89
= 137 5929
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 5927 7179
imp 7180 89
= 122 5929
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 5927 7186
imp 7187 89
imp 7181 7188
imp 978 7189
all 7190
all 7191
imp 7192 89
imp 7174 7193
imp 7194 89
imp 7195 89
all 7196
imp 7048 483
imp 312 7198
all 7199
= 8 579
imp 7201 89
all 7202
imp 7203 89
imp 7204 564
imp 312 7205
all 7206
* 856 137
s 7208
= 179 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 17
= 5 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
= 262 588
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 585 7227
imp 7228 89
imp 7229 602
imp 1300 7230
all 7231
all 7232
imp 7233 89
imp 7222 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 347 7239
imp 7207 7240
imp 560 7241
imp 347 435
imp 312 7243
all 7244
= 5 5501
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 5500 7250
imp 7251 89
= 579 759
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 756 7257
imp 7258 89
= 122 759
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 756 7264
imp 7265 89
imp 7259 7266
imp 578 7267
all 7268
all 7269
imp 7270 89
imp 7252 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 431 7276
imp 7245 7277
imp 427 7278
all 7279
spec 618 1 1376
spec 617 5 7281
spec 7280 122 7282
spec 7242 17 7283
mp 308 7284 1376
mp 7200 7285 1376
= 7010 17
imp 7287 89
all 7288
imp 7289 89
= 123 7009
imp 7291 89
all 7292
imp 7293 89
+ 586 137
= 138 7295
imp 7296 89
all 7297
imp 7298 89
+ 7295 1
= 7300 5
imp 7301 89
all 7302
imp 7303 89
imp 7304 702
imp 7299 7305
spec 3932 6995 3933
spec 7306 5 7307
+ 17 262
= 7309 6995
spec 7292 262 1376
spec 2959 262 2960
mp 7310 7311 7312
intro 7313
mp 7294 7308 7314
mp 7290 7315 1376
mp 127 7286 7316
imp 6318 261
imp 1387 7318
all 7319
all 7320
imp 7321 89
imp 1998 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
spec 7328 1 1376
imp 799 7188
imp 978 7332
all 7333
all 7334
imp 7335 89
imp 7174 7336
imp 7337 89
spec 7154 17 1376
mp 7174 1376 1376
= 262 6217
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 6215 7345
imp 7346 89
= 137 6217
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 6215 7352
imp 7353 89
imp 7347 7354
imp 5367 7355
= 262 759
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 756 7361
imp 7362 89
imp 7259 7363
imp 1387 7364
all 7365
spec 7366 5 1376
spec 7356 1 7367
mp 978 7368 1376
* 366 790
s 7370
= 7 7371
imp 7372 89
all 7373
imp 7374 89
* 1 7371
+ 7376 5
= 1388 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7375 7382
imp 7383 89
imp 7384 7347
imp 5367 7385
imp 6318 7259
imp 1387 7387
all 7388
spec 7389 5 1376
spec 7386 1 7390
mp 978 7391 1376
mp 799 7392 1376
mp 7181 7369 7393
intro 7394
intro 7395
gen 7396
gen 7397
mp 7335 7340 7398
intro 7399
mp 7338 7339 7400
intro 7401
mp 7156 7331 7402
intro 7403
intro 7404
mp 7192 1376 1376
intro 7406
intro 7407
mp 7194 1376 7408
intro 7409
dne 7410
mp 7192 7405 7411
intro 7412
intro 7340
intro 7414
mp 7194 1376 7415
intro 7416
dne 7417
mp 7174 7413 7418
intro 7419
mp 7195 7420 1376
mp 7330 1376 7421
intro 7422
gen 7423
mp 7197 7317 7424
intro 7425
dne 7426
mp 7159 1376 7427
intro 7428
gen 7429
mp 7044 7134 7430
intro 7431
dne 7432
intro 7433
mp 7000 1376 1376
intro 7435
intro 7436
mp 7002 1376 7437
intro 7438
dne 7439
mp 7000 7434 7440
intro 7441
mp 6994 1376 1376
intro 7443
intro 7444
mp 7002 1376 7445
intro 7446
dne 7447
mp 6994 7442 7448
intro 7449
mp 7003 1376 1376
intro 7451
intro 7452
mp 7005 1376 7453
intro 7454
dne 7455
mp 7003 7450 7456
intro 7457
mp 312 1376 1376
intro 7459
intro 7460
mp 7005 1376 7461
intro 7462
dne 7463
mp 312 7458 7464
intro 7465
mp 7006 7466 1376
mp 7038 1376 7467
intro 7468
gen 7469
mp 7008 7025 7470
intro 7471
dne 7472
gen 7473
gen 7474
gen 7475
gen 7476
mp 783 6991 7477
intro 7478
= 179 137
imp 7480 89
all 7481
imp 7482 89
imp 766 7188
imp 7483 7484
all 7485
all 7486
imp 7487 89
all 7488
imp 7489 89
imp 347 7490
all 7491
= 25 17
imp 7493 89
all 7494
imp 7495 89
spec 7491 5 1376
spec 102 5 1376
mp 7496 7497 7498
intro 7499
= 179 628
imp 7501 89
all 7502
imp 7503 89
imp 7504 7484
all 7505
all 7506
imp 7507 89
all 7508
imp 7509 89
imp 490 7510
imp 7491 7511
all 7512
= 2 17
imp 7514 89
all 7515
imp 7516 89
imp 246 718
all 7518
all 7519
imp 7520 89
all 7521
imp 7522 89
imp 7517 7523
ind 7491
= 0 254
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 252 7530
imp 7531 89
imp 5936 7532
imp 246 7533
all 7534
all 7535
spec 7521 0 1376
= 179 17
imp 7538 89
all 7539
imp 7540 89
spec 191 5 1376
= 732 0
imp 7543 89
all 7544
imp 7545 89
imp 107 5375
imp 7546 7547
spec 5388 0 5389
spec 7548 5 7549
mp 246 7550 1376
spec 107 5 1376
mp 7517 7551 7552
mp 7541 7542 7553
intro 7554
dne 7555
intro 7556
intro 7557
gen 7558
gen 7559
mp 7536 7537 7560
intro 7561
intro 7562
mp 7524 7525 7563
mp 347 1376 1376
= 179 630
imp 7566 89
all 7567
imp 7568 89
imp 799 602
imp 7569 7570
all 7571
all 7572
imp 7573 89
all 7574
imp 7575 89
imp 6224 89
all 7577
imp 766 89
all 7579
imp 7580 89
= 790 254
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 252 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
all 7591
spec 403 262 1376
spec 7592 137 7593
spec 7581 5 7594
imp 6295 7266
imp 860 7596
all 7597
all 7598
imp 7599 89
all 7600
imp 7601 89
* 628 262
s 7603
= 179 7604
imp 7605 89
all 7606
imp 7607 89
* 1 7604
+ 7609 17
= 5 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7608 7615
imp 7616 89
imp 7363 7266
imp 750 7618
all 7619
all 7620
imp 7621 89
imp 7617 7622
imp 7623 89
imp 7624 89
all 7625
= 299 262
imp 7627 89
all 7628
imp 7629 89
imp 7048 1365
imp 312 7631
all 7632
* 630 579
s 7634
= 179 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 17
= 5 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
= 579 792
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 789 7653
imp 7654 89
= 122 792
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 789 7660
imp 7661 89
imp 7655 7662
imp 978 7663
all 7664
all 7665
imp 7666 89
imp 7648 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7048 7672
imp 7633 7673
imp 7630 7674
= 299 579
imp 7676 89
all 7677
imp 7678 89
imp 347 1381
imp 312 7680
all 7681
= 5 6818
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 6817 7687
imp 7688 89
= 586 6288
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 6286 7694
imp 7695 89
= 122 6288
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 6286 7701
imp 7702 89
imp 7696 7703
imp 578 7704
all 7705
all 7706
imp 7707 89
imp 7689 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7204 7713
imp 7682 7714
imp 7679 7715
all 7716
= 757 588
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 585 7722
imp 7723 89
imp 7724 602
imp 578 7725
all 7726
all 7727
imp 7728 89
imp 574 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 347 7734
imp 567 7735
imp 560 7736
all 7737
all 7738
spec 618 5 1376
spec 7739 122 7740
spec 7717 17 7741
spec 7675 1 7742
mp 427 7743 1376
= 8 586
imp 7745 89
all 7746
imp 7747 89
imp 7748 1365
imp 312 7749
spec 7750 1 1376
mp 312 7751 1376
= 138 579
imp 7753 89
all 7754
imp 7755 89
= 25 262
imp 7757 89
all 7758
imp 7759 89
imp 3561 118
imp 7760 7761
spec 135 1 1376
spec 134 122 7763
spec 7762 262 7764
mp 431 7765 1376
mp 7756 7766 1376
mp 7204 7752 7767
intro 7768
intro 7769
gen 7770
mp 438 7744 7771
= 3159 137
imp 7773 89
all 7774
imp 7775 89
imp 5371 118
imp 6435 7777
spec 134 579 7763
spec 7778 122 7779
* 628 586
s 7781
= 7 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 5
= 757 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
= 8 757
imp 7796 89
all 7797
imp 7798 89
imp 7795 7799
= 8 790
imp 7801 89
all 7802
imp 7803 89
imp 799 7804
all 7805
= 8 1388
imp 7807 89
all 7808
imp 7809 89
imp 6806 7810
all 7811
all 7812
spec 623 579 1376
spec 7813 262 7814
spec 7806 17 7815
spec 7800 1 7816
mp 6224 7817 1376
mp 7748 7780 7818
mp 7776 7819 1376
mp 431 7772 7820
imp 6318 7662
imp 4235 7822
all 7823
all 7824
imp 7825 89
all 7826
imp 7827 89
spec 7826 1 1376
= 5 262
imp 7830 89
= 732 586
imp 7832 89
all 7833
imp 7834 89
= 579 6919
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 6918 7840
imp 7841 89
= 137 6919
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 6918 7847
imp 7848 89
imp 7842 7849
imp 7835 7850
= 262 6288
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 6286 7856
imp 7857 89
imp 7696 7858
imp 1300 7859
all 7860
spec 7861 5 1376
spec 7851 1 7862
mp 750 7863 1376
* 366 1388
s 7865
= 7 7866
imp 7867 89
all 7868
imp 7869 89
* 1 7866
+ 7871 5
= 1459 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7870 7877
imp 7878 89
imp 7879 7842
imp 7835 7880
imp 6342 7696
imp 1300 7882
all 7883
spec 7884 5 1376
spec 7881 1 7885
mp 750 7886 1376
mp 6295 7887 1376
mp 7363 7864 7888
intro 7889
= 25 579
imp 7891 89
all 7892
imp 7893 89
spec 6438 262 6439
spec 6445 262 6446
mp 860 7896 1376
mp 7894 7895 7897
mp 7831 7898 1376
mp 750 7890 7899
mp 7266 1376 7900
intro 7901
* 6 757
s 7903
= 179 7904
imp 7905 89
all 7906
imp 7907 89
* 1 7904
+ 7909 17
= 137 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7908 7915
imp 7916 89
subst 3852 5 262 1376 3854
* 856 790
s 7919
= 7 7920
imp 7921 89
all 7922
imp 7923 89
* 1 7920
+ 7925 5
= 1388 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7924 7931
imp 7932 89
* 1408 757
s 7934
= 7 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 5
= 137 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
= 629 7920
imp 7949 89
all 7950
imp 7951 89
+ 7925 137
= 1388 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7952 7958
imp 7959 89
* 1408 1388
s 7961
= 4173 7962
imp 7963 89
all 7964
imp 7965 89
* 1 7962
+ 7967 262
= 1459 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7966 7973
imp 7974 89
= 7 7962
imp 7976 89
all 7977
imp 7978 89
+ 7967 5
= 1459 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7979 7985
imp 7986 89
imp 7987 3582
imp 7975 7988
* 1595 1459
s 7990
= 179 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 17
= 1492 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
= 7 7991
imp 8005 89
all 8006
imp 8007 89
+ 7996 5
= 1492 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8008 8014
imp 8015 89
imp 8016 114
imp 8004 8017
all 8018
* 366 1492
s 8020
= 179 8021
imp 8022 89
all 8023
imp 8024 89
* 1 8021
+ 8026 17
= 1718 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 8025 8032
imp 8033 89
= 7 8021
imp 8035 89
all 8036
imp 8037 89
+ 8026 5
= 1718 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8038 8044
imp 8045 89
imp 8046 114
imp 8034 8047
all 8048
all 8049
= 1793 529
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 527 8055
imp 8056 89
= 1793 684
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 683 8062
imp 8063 89
imp 8064 114
imp 8057 8065
all 8066
all 8067
all 8068
spec 697 790 1376
spec 8069 757 8070
spec 8050 262 8071
spec 8019 122 8072
spec 7989 1 8073
mp 7960 8074 1376
mp 7933 8075 1376
subst 7948 122 1 8076 1376
intro 8077
* 6 1388
s 8079
= 179 8080
imp 8081 89
all 8082
imp 8083 89
* 1 8080
+ 8085 17
= 1459 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
= 1 579
refl 262
law 8095
subst 8094 262 5 7918 8096
subst 8093 5 262 8097 1376
mp 7933 8078 8098
subst 7917 262 5 7918 8099
mp 7266 1376 8100
intro 8101
mp 7831 7902 8102
intro 8103
dne 8104
intro 8105
intro 8106
gen 8107
gen 8108
mp 7599 7829 8109
intro 8110
intro 8111
mp 7621 1376 1376
intro 8113
intro 8114
mp 7623 1376 8115
intro 8116
dne 8117
mp 7621 8112 8118
intro 8119
mp 7617 1376 1376
intro 8121
intro 8122
mp 7623 1376 8123
intro 8124
dne 8125
mp 7617 8120 8126
intro 8127
mp 7624 8128 1376
mp 7828 1376 8129
intro 8130
gen 8131
mp 7626 7821 8132
intro 8133
dne 8134
mp 7602 1376 8135
intro 8136
gen 8137
mp 7578 7595 8138
intro 8139
dne 8140
mp 7576 1376 8141
intro 8142
gen 8143
mp 7489 7565 8144
intro 8145
dne 8146
intro 8147
= 25 178
imp 8149 89
all 8150
imp 8151 89
imp 196 118
imp 8152 8153
spec 134 203 7763
spec 8154 17 8155
spec 112 1 1376
mp 112 8156 8157
mp 490 8158 1376
mp 347 8148 8159
intro 8160
intro 8161
gen 8162
mp 7513 7564 8163
mp 7492 7500 8164
intro 8165
intro 8166
intro 8167
gen 8168
gen 8169
gen 8170
gen 8171
mp 731 7479 8172
intro 8173
+ 537 5
= 8175 262
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 683 8180
imp 8181 89
+ 537 17
= 8183 262
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 527 8188
imp 8189 89
= 732 7604
imp 8191 89
all 8192
imp 8193 89
* 7604 1
+ 8195 122
= 8196 579
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8194 8201
imp 8202 89
= 7 7604
imp 8204 89
all 8205
imp 8206 89
+ 8195 5
= 8208 579
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8207 8213
imp 8214 89
imp 8215 2388
imp 8203 8216
* 7635 1
+ 8218 17
= 8219 586
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 7639 8224
imp 8225 89
= 7 7635
imp 8227 89
all 8228
imp 8229 89
+ 8218 5
= 8231 586
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8230 8236
imp 8237 89
imp 8238 114
imp 8226 8239
all 8240
= 654 757
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 653 8246
imp 8247 89
= 372 757
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 370 8253
imp 8254 89
imp 8255 114
imp 8248 8256
all 8257
all 8258
spec 673 137 1376
spec 8259 247 8260
spec 8241 5 8261
spec 8217 1 8262
+ 7609 5
= 579 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8207 8269
imp 8270 89
imp 8271 8215
* 581 1
+ 8273 5
= 8274 586
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 585 8279
imp 8280 89
imp 595 8281
all 8282
= 757 254
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 252 8288
imp 8289 89
= 386 757
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 252 8295
imp 8296 89
imp 8290 8297
all 8298
all 8299
spec 678 137 1376
spec 8300 122 8301
spec 8283 17 8302
spec 8272 5 8303
mp 536 8304 1376
mp 8190 8263 8305
spec 8272 1 8303
mp 691 8307 1376
mp 8182 8306 8308
intro 8309
intro 8310
gen 8311
gen 8312
gen 8313
gen 8314
gen 8315
mp 698 8174 8316
intro 8317
mp 252 1376 1376
intro 8319
intro 8320
mp 260 1376 8321
intro 8322
dne 8323
mp 252 1376 8324
mp 258 1376 1376
intro 8326
intro 8327
mp 260 1376 8328
intro 8329
dne 8330
spec 8185 1 1376
* 495 5
+ 8333 17
= 8334 1
= 1 262
refl 137
law 8337
subst 8336 137 254 1376 8338
= 8334 42
= 537 528
spec 66 248 1376
spec 8341 1 8342
refl 386
law 8344
subst 8340 385 253 8343 8345
subst 8335 254 137 8339 8346
mp 387 8332 8347
intro 8348
mp 8187 1376 8349
intro 8350
gen 8351
mp 257 8331 8352
intro 8353
dne 8354
mp 390 8325 8355
intro 8356
intro 8357
gen 8358
gen 8359
gen 8360
gen 8361
mp 679 8318 8362
intro 8363
imp 640 89
all 8365
+ 635 17
= 636 8367
= 2502 2958
= 137 122
imp 8369 8370
= 2642 13
= 262 5
imp 8372 8373
all 8374
spec 46 122 1376
spec 8375 17 8376
spec 8371 635 8377
+ 5178 137
= 8379 1
= 579 1
* 630 1
+ 8382 122
+ 5178 122
= 8383 8384
= 732 630
imp 8386 89
all 8387
imp 8388 89
= 629 856
imp 8390 89
all 8391
imp 8392 89
+ 998 122
= 8394 579
+ 8382 137
= 8396 579
imp 8397 214
imp 8395 8398
imp 8393 8399
= 4173 1408
imp 8401 89
all 8402
imp 8403 89
+ 1304 137
= 8405 586
* 856 1
+ 8407 262
= 8408 586
imp 8409 214
imp 8406 8410
imp 8404 8411
all 8412
= 1986 1595
imp 8414 89
all 8415
imp 8416 89
+ 1409 262
= 8418 757
* 1408 1
+ 8420 17
= 8421 757
imp 8422 214
imp 8419 8423
imp 8417 8424
all 8425
all 8426
= 629 1659
imp 8428 89
all 8429
imp 8430 89
+ 1596 122
= 8432 790
* 1595 1
+ 8434 17
= 8435 790
imp 8436 214
imp 8433 8437
imp 8431 8438
all 8439
all 8440
all 8441
= 636 1388
= 639 1388
imp 8444 214
imp 8443 8445
imp 634 8446
all 8447
all 8448
all 8449
all 8450
spec 648 262 1376
spec 8451 137 8452
spec 8442 17 8453
spec 8427 122 8454
spec 8413 1 8455
spec 8400 5 8456
mp 8389 8457 1376
mp 640 8458 1376
mp 637 8459 1376
mp 118 3836 8460
= 4173 856
imp 8462 89
all 8463
imp 8464 89
= 8379 579
= 8383 579
imp 8467 347
imp 8466 8468
imp 8465 8469
= 1986 1408
imp 8471 89
all 8472
imp 8473 89
+ 1304 262
= 8475 586
+ 8407 137
= 8477 586
imp 8478 214
imp 8476 8479
imp 8474 8480
all 8481
= 6505 1595
imp 8483 89
all 8484
imp 8485 89
+ 1409 579
= 8487 757
imp 8488 8423
imp 8486 8489
all 8490
all 8491
spec 8442 122 8453
spec 8492 17 8493
spec 8482 5 8494
spec 8470 1 8495
mp 634 8496 1376
mp 637 8497 1376
mp 640 8498 1376
mp 214 8461 8499
subst 3852 5 1 8500 3854
subst 3851 1 5 8501 3867
refl 8367
law 8503
subst 8385 5 1 8502 8504
= 1 8394
refl 639
law 8507
subst 8506 639 262 1376 8508
subst 8381 639 8367 8505 8509
subst 8380 262 8367 8510 1376
mp 8368 8378 8511
mp 5034 1376 8512
intro 8513
gen 8514
mp 8366 1376 8515
intro 8516
dne 8517
mp 37 1376 8518
intro 8519
gen 8520
mp 657 1376 8521
intro 8522
dne 8523
intro 8524
mp 665 1376 1376
intro 8526
intro 8527
mp 667 1376 8528
intro 8529
dne 8530
mp 665 8525 8531
intro 8532
mp 370 1376 1376
intro 8534
intro 8535
mp 667 1376 8536
intro 8537
dne 8538
mp 370 8533 8539
intro 8540
mp 668 8541 1376
intro 8542
mp 658 1376 1376
intro 8544
intro 8545
mp 660 1376 8546
intro 8547
dne 8548
mp 658 8543 8549
intro 8550
mp 653 1376 1376
intro 8552
intro 8553
mp 660 1376 8554
intro 8555
dne 8556
mp 653 8551 8557
intro 8558
mp 661 8559 1376
intro 8560
intro 8561
gen 8562
gen 8563
gen 8564
gen 8565
mp 674 8364 8566
intro 8567
s 8379
+ 8569 1
= 8570 8379
imp 8571 89
all 8572
imp 8573 89
spec 191 636 1376
+ 8394 1
= 8576 8379
imp 8577 89
all 8578
imp 8579 89
= 8570 8394
imp 8581 89
all 8582
imp 8583 89
+ 5546 262
s 8585
+ 8586 1
* 856 17
+ 8588 137
= 8587 8589
imp 8590 89
all 8591
imp 8592 89
+ 8589 1
= 8594 5
imp 8595 89
all 8596
imp 8597 89
= 8587 5
imp 8599 89
all 8600
imp 8601 89
imp 8598 8602
imp 8593 8603
* 1408 137
+ 8605 579
s 8606
+ 8607 1
= 8608 17
imp 8609 89
all 8610
imp 8611 89
= 8608 5
imp 8613 89
all 8614
imp 8615 89
imp 118 8616
imp 8612 8617
all 8618
s 636
spec 135 8620 1376
spec 8619 639 8621
spec 8604 636 8622
+ 5178 630
+ 8624 1
= 8625 8394
imp 8626 89
all 8627
imp 8628 89
= 8570 8624
imp 8630 89
all 8631
imp 8632 89
+ 5546 856
= 8587 8634
imp 8635 89
all 8636
imp 8637 89
+ 8634 1
= 8639 5
imp 8640 89
all 8641
imp 8642 89
imp 8643 8602
imp 8638 8644
+ 635 628
spec 8619 8646 8621
spec 8645 639 8647
+ 5178 628
+ 8649 1
= 8650 8624
imp 8651 89
all 8652
imp 8653 89
= 8570 8649
imp 8655 89
all 8656
imp 8657 89
+ 5546 630
= 8587 8659
imp 8660 89
all 8661
imp 8662 89
+ 8659 1
= 8664 5
imp 8665 89
all 8666
imp 8667 89
imp 8668 8602
imp 8663 8669
+ 635 366
spec 8619 8671 8621
spec 8670 8646 8672
= 8620 8671
= 8569 1
imp 8675 8602
spec 120 8620 1376
spec 8676 8671 8677
= 1 8649
addS 635 122
law 8680
refl 8671
law 8682
subst 8679 8671 8620 8681 8683
mp 8674 8678 8684
mp 8658 8673 8685
+ 5178 1
= 8687 5178
imp 8688 89
all 8689
imp 8690 89
+ 5546 1
= 8692 5546
imp 8693 89
all 8694
imp 8695 89
= 4173 5
imp 8697 89
all 8698
imp 8699 89
+ 5546 5
= 8664 8701
imp 8702 89
all 8703
imp 8704 89
imp 8700 8705
imp 8696 8706
+ 8605 1
= 8708 8605
imp 8709 89
all 8710
imp 8711 89
+ 8605 17
+ 8713 1
+ 8605 5
= 8714 8715
imp 8716 89
all 8717
imp 8718 89
imp 118 8719
imp 8712 8720
all 8721
+ 6619 1
= 8723 122
imp 8724 89
all 8725
imp 8726 89
+ 6619 17
+ 8728 1
= 8729 145
imp 8730 89
all 8731
imp 8732 89
imp 118 8733
imp 8727 8734
all 8735
all 8736
spec 154 635 1376
spec 8737 635 8738
spec 8722 366 8739
spec 8707 628 8740
spec 102 635 1376
mp 8691 8741 8742
mp 634 8743 1376
mp 8654 8686 8744
mp 8633 8648 8745
+ 998 1
= 8747 8394
imp 8748 89
all 8749
imp 8750 89
= 8625 998
imp 8752 89
all 8753
imp 8754 89
= 8639 8588
imp 8756 89
all 8757
imp 8758 89
+ 8588 1
= 8760 5
imp 8761 89
all 8762
imp 8763 89
imp 8764 8643
imp 8759 8765
+ 8605 1408
+ 8767 1
= 8768 17
imp 8769 89
all 8770
imp 8771 89
= 8768 5
imp 8773 89
all 8774
imp 8775 89
imp 118 8776
imp 8772 8777
all 8778
spec 135 8646 1376
spec 8779 638 8780
spec 8766 639 8781
* 630 178
+ 8783 1
= 8784 998
imp 8785 89
all 8786
imp 8787 89
= 8625 8783
imp 8789 89
all 8790
imp 8791 89
* 856 366
= 8639 8793
imp 8794 89
all 8795
imp 8796 89
+ 8793 1
= 8798 5
imp 8799 89
all 8800
imp 8801 89
imp 8802 8643
imp 8797 8803
* 628 6
spec 8779 8805 8780
spec 8804 638 8806
= 8646 8805
= 8624 1
imp 8809 8643
spec 120 8646 1376
spec 8810 8805 8811
= 1 8783
mulS 628 5
law 8814
refl 8805
law 8816
subst 8813 8805 8646 8815 8817
mp 8808 8812 8818
mp 8792 8807 8819
= 8798 1304
imp 8821 89
all 8822
imp 8823 89
imp 5375 8824
imp 5545 8825
= 6505 1408
imp 8827 89
all 8828
imp 8829 89
* 1408 17
+ 8831 1
= 8832 1409
imp 8833 89
all 8834
imp 8835 89
imp 118 8836
imp 8830 8837
all 8838
= 6518 122
imp 8840 89
all 8841
imp 8842 89
* 1595 17
+ 8844 1
= 8845 158
imp 8846 89
all 8847
imp 8848 89
imp 118 8849
imp 8843 8850
all 8851
all 8852
spec 167 628 1376
spec 8853 628 8854
spec 8839 6 8855
spec 8826 1 8856
mp 5541 8857 5579
mp 196 8858 1376
mp 8788 8820 8859
mp 8755 8782 8860
= 639 639
spec 8749 17 1376
mp 8862 8863 8508
intro 8864
mp 8751 8861 8865
mp 8629 8746 8866
mp 8584 8623 8867
= 639 636
= 8394 1
imp 8870 8598
spec 120 639 1376
spec 8871 636 8872
= 1 8379
refl 636
law 8875
subst 8874 636 262 1376 8876
subst 8870 262 636 8877 1376
mp 8869 8873 8878
mp 8580 8868 8879
mp 8574 8575 8880
intro 8881
imp 214 89
spec 626 1 1376
spec 625 5 8884
mp 8883 8885 1376
mp 196 8882 8886
intro 8887
dne 8888
intro 8889
intro 8890
intro 8891
gen 8892
gen 8893
gen 8894
gen 8895
gen 8896
gen 8897
mp 649 8568 8898
intro 8899
imp 3851 89
spec 220 1 1376
spec 219 5 8902
mp 214 8903 3714
imp 2388 131
spec 120 5 1376
spec 8905 1 8906
subst 3851 1 5 1376 3867
mp 114 8907 8908
mp 118 1376 8909
intro 8910
mp 8901 8904 8911
intro 8912
gen 8913
gen 8914
mp 627 8900 8915
intro 8916
+ 5 253
= 8918 137
spec 7758 253 1376
* 5 495
+ 17 8921
= 8922 1
spec 3423 253 3424
subst 8923 254 137 8339 8924
mp 8919 8920 8925
intro 8926
mp 7760 1376 8927
intro 8928
gen 8929
mp 257 8331 8930
intro 8931
dne 8932
intro 8933
gen 8934
gen 8935
gen 8936
gen 8937
mp 624 8917 8938
intro 8939
= 7 137
imp 8941 89
all 8942
imp 8943 89
* 6 262
s 8945
* 8946 1
* 7604 17
s 8948
= 8947 8949
imp 8950 89
all 8951
imp 8952 89
imp 8944 8953
all 8954
imp 8955 89
all 8956
imp 214 435
imp 312 8958
all 8959
* 6 579
s 8961
* 8962 1
* 6211 17
s 8964
= 8963 8965
imp 8966 89
all 8967
imp 8968 89
imp 490 8969
all 8970
imp 8971 89
all 8972
imp 8973 89
imp 8960 8974
imp 427 8975
spec 509 17 1376
spec 8976 5 8977
mp 560 8978 1376
mp 567 8979 1376
+ 7609 122
= 5 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 8194 8986
imp 8987 89
imp 766 7266
imp 750 8989
all 8990
all 8991
imp 8992 89
imp 8988 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
s 8333
* 494 262
+ 9000 17
* 8999 9001
+ 262 9002
= 9003 529
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 527 9008
imp 9009 89
* 7635 122
s 9011
* 7634 586
+ 9013 137
* 9012 9014
+ 586 9015
= 9016 588
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
imp 585 9021
imp 9022 89
imp 595 9023
imp 578 9024
all 9025
all 9026
imp 9027 89
imp 9010 9028
imp 9029 89
s 385
* 247 137
+ 9032 5
* 9031 9033
+ 137 9034
spec 8996 9035 1376
= 25 494
imp 9037 89
all 9038
imp 9039 89
imp 131 6444
spec 185 5 1376
spec 9041 247 9042
= 138 494
imp 9044 89
all 9045
imp 9046 89
= 25 137
imp 9048 89
all 9049
imp 9050 89
= 123 262
imp 9052 89
all 9053
imp 9054 89
imp 3561 131
imp 9055 9056
= 138 17
imp 9058 89
all 9059
imp 9060 89
imp 118 702
imp 9061 9062
all 9063
spec 135 5 1376
spec 9064 122 9065
spec 9057 247 9066
mp 9051 9067 1376
+ 6110 1
= 9069 494
imp 9070 89
all 9071
imp 9072 89
= 138 6110
imp 9074 89
all 9075
imp 9076 89
* 51 262
= 2641 9078
imp 9079 89
all 9080
imp 9081 89
+ 9078 1
= 9083 5
imp 9084 89
all 9085
imp 9086 89
imp 9087 3561
imp 9082 9088
= 2912 17
imp 9090 89
all 9091
imp 9092 89
imp 118 7055
imp 9093 9094
all 9095
spec 135 122 1376
spec 9096 5674 9097
spec 9089 247 9098
= 122 5674
spec 3583 5674 3584
= 1 6110
spec 56 122 1376
refl 5674
law 9104
subst 9102 5674 122 9103 9105
mp 9100 9101 9106
mp 9077 9099 9107
= 138 137
imp 9109 89
all 9110
imp 9111 89
= 299 366
imp 9113 89
all 9114
imp 9115 89
= 299 628
imp 9117 89
all 9118
imp 9119 89
= 9083 635
imp 9121 89
all 9122
imp 9123 89
imp 3561 9124
imp 9120 9125
= 299 630
imp 9127 89
all 9128
imp 9129 89
+ 5264 1
= 9131 998
imp 9132 89
all 9133
imp 9134 89
imp 118 9135
imp 9130 9136
all 9137
= 9131 158
imp 9139 89
all 9140
imp 9141 89
imp 118 9142
imp 560 9143
all 9144
all 9145
spec 167 51 1376
spec 9146 178 9147
spec 9138 122 9148
spec 9126 122 9149
spec 303 17 1376
mp 9116 9150 9151
spec 102 122 1376
mp 9112 9152 9153
mp 9073 9108 9154
mp 9047 9068 9155
mp 9040 9043 9156
mp 527 1376 9157
* 1 9033
+ 9159 137
* 9160 248
+ 9161 5
= 9035 9162
spec 9005 9160 1376
s 537
* 9165 9001
+ 262 9166
* 1 9001
+ 9168 262
* 9169 495
+ 9170 17
= 9167 9171
s 8195
* 7603 579
+ 9174 5
* 9173 9175
+ 579 9176
* 1 9175
+ 9178 579
* 9179 7604
+ 9180 5
= 9177 9181
all 9182
s 8218
* 7634 17
+ 9185 5
* 9184 9186
+ 17 9187
* 1 9186
+ 9189 17
* 9190 7635
+ 9191 5
= 9188 9192
all 9193
all 9194
spec 522 247 1376
spec 9195 137 9196
spec 9183 5 9197
spec 9172 1 9198
mp 9163 9164 9199
intro 9200
mp 9007 9158 9201
intro 9202
mp 9010 1376 9203
= 8273 9015
imp 9205 89
all 9206
imp 9207 89
* 6781 1
= 9209 5
imp 9210 89
all 9211
imp 9212 89
+ 757 5
= 9214 6818
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 6817 9219
imp 9220 89
imp 9213 9221
imp 6825 9222
+ 9174 122
* 8949 9224
= 179 6827
imp 9226 89
all 9227
imp 9228 89
+ 6832 17
= 790 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 9229 9235
imp 9236 89
* 6827 1
= 9238 5
imp 9239 89
all 9240
imp 9241 89
+ 790 5
= 9243 9230
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9229 9248
imp 9249 89
imp 9242 9250
imp 9237 9251
all 9252
= 179 7371
imp 9254 89
all 9255
imp 9256 89
+ 7376 17
= 1388 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9257 9263
imp 9264 89
* 7371 1
= 9266 5
imp 9267 89
all 9268
imp 9269 89
+ 1388 5
= 9271 9258
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9257 9276
imp 9277 89
imp 9270 9278
imp 9265 9279
all 9280
all 9281
= 1459 529
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 527 9287
imp 9288 89
+ 1459 5
= 9290 529
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 527 9295
imp 9296 89
imp 541 9297
imp 9289 9298
all 9299
all 9300
all 9301
spec 555 579 1376
spec 9302 262 9303
spec 9282 5 9304
spec 9253 1 9305
spec 9223 9225 9306
mp 595 9307 1376
= 8273 9012
imp 9309 89
all 9310
imp 9311 89
* 856 586
s 9313
* 9314 137
s 9315
= 9209 9316
imp 9317 89
all 9318
imp 9319 89
* 9316 5
= 9209 9321
imp 9322 89
all 9323
imp 9324 89
imp 9320 9325
= 9238 17
imp 9327 89
all 9328
imp 9329 89
= 9238 69
imp 9331 89
all 9332
imp 9333 89
imp 9330 9334
all 9335
spec 332 8946 1376
spec 9336 8949 9337
spec 9326 9224 9338
= 7 579
imp 9340 89
all 9341
imp 9342 89
* 6 586
s 9344
* 9345 1
= 9346 9316
imp 9347 89
all 9348
imp 9349 89
imp 9343 9350
spec 9351 5 1376
mp 578 9352 1376
mp 9312 9339 9353
mp 9208 9308 9354
intro 9355
intro 9356
gen 9357
gen 9358
mp 9027 9204 9359
intro 9360
mp 9030 9036 9361
intro 9362
mp 8998 1376 9363
intro 9364
gen 9365
mp 8957 8980 9366
intro 9367
dne 9368
intro 9369
intro 9370
intro 9371
gen 9372
gen 9373
gen 9374
gen 9375
mp 619 8940 9376
intro 9377
mp 527 1376 1376
intro 9379
intro 9380
mp 535 1376 9381
intro 9382
dne 9383
mp 527 1376 9384
mp 533 1376 1376
intro 9386
intro 9387
mp 535 1376 9388
intro 9389
dne 9390
+ 579 17
= 9392 8981
imp 9393 89
all 9394
imp 9395 89
= 8195 17
imp 9397 89
all 9398
+ 586 122
+ 7640 137
= 9400 9401
imp 9402 89
all 9403
imp 9404 89
* 8 7604
+ 9406 122
= 9392 9407
spec 9403 8 1376
* 18 7635
+ 9410 137
= 2958 9411
* 5 7604
+ 9413 122
= 1 586
refl 579
law 9416
subst 9415 579 9414 1376 9417
* 17 7635
+ 9419 137
+ 9420 1
= 9421 9411
* 7635 5
= 1 9423
refl 8195
law 9425
subst 9424 8195 17 1376 9426
subst 3450 17 8195 9427 3452
+ 9420 9423
= 9429 1
* 1 2212
* 5 2212
+ 263 122
+ 9432 9433
+ 5 9434
+ 4225 9435
+ 9431 9436
+ 1 9437
= 1 9411
= 9411 1
+ 9432 263
+ 5 9441
+ 4225 9442
+ 9431 9443
+ 1 9444
+ 9445 122
* 5 2230
* 17 2230
+ 9448 2494
+ 17 9449
+ 904 9450
+ 9447 9451
+ 5 9452
+ 9453 137
= 9454 1
+ 9444 122
+ 1 9456
+ 9452 137
+ 5 9458
= 9459 8
= 9458 1
+ 9443 122
+ 9431 9462
+ 9451 137
+ 9447 9464
+ 9447 1
= 9465 9466
= 9464 1
+ 9442 122
+ 4225 9469
+ 9450 137
+ 904 9471
+ 904 1
= 9472 9473
= 9471 1
+ 9441 122
+ 5 9476
+ 9449 137
+ 17 9478
= 9479 25
+ 9449 1
+ 2494 1
+ 9448 9482
= 9481 9483
* 579 586
* 122 9485
+ 9486 5
+ 9487 1
+ 9486 8
= 9488 9489
all 9490
spec 23 9432 1376
spec 9491 263 9492
spec 9484 122 9493
refl 9477
law 9495
subst 9480 9476 9434 9494 9496
+ 9450 1
+ 17 9481
= 9498 9499
+ 122 8
= 169 9501
all 9502
spec 23 5 1376
spec 9503 9441 9504
spec 9500 122 9505
subst 9475 9477 9435 9497 9506
refl 9470
law 9508
subst 9474 9469 9435 9507 9509
+ 9451 1
+ 904 9498
= 9511 9512
+ 2652 5
+ 9514 1
+ 2652 8
= 9515 9516
all 9517
spec 23 4225 1376
spec 9518 9442 9519
spec 9513 122 9520
subst 9468 9470 9436 9510 9521
refl 9463
law 9523
subst 9467 9462 9436 9522 9524
+ 9452 1
+ 9447 9511
= 9526 9527
* 17 9485
+ 9529 5
+ 9530 1
+ 9529 8
= 9531 9532
all 9533
spec 23 9431 1376
spec 9534 9443 9535
spec 9528 122 9536
subst 9461 9463 9437 9525 9537
refl 9457
law 9539
subst 9460 9456 9437 9538 9540
+ 9453 1
+ 5 9526
= 9542 9543
spec 23 1 1376
spec 22 9444 9545
spec 9544 122 9546
subst 9455 9457 9438 9541 9547
= 9411 2502
= 9410 1
+ 2212 262
+ 51 9551
* 13 9552
+ 2230 579
+ 51 9554
* 3389 9555
= 9556 1
+ 9431 4225
+ 1 9558
+ 9559 9442
+ 9447 904
+ 5 9561
+ 9562 9450
= 9563 1
+ 9558 9442
+ 1 9565
+ 9561 9450
+ 5 9567
= 9568 8
+ 9561 1
+ 9447 9473
= 9570 9571
spec 9534 4225 9535
spec 9572 9442 9573
refl 9566
law 9575
subst 9569 9565 9444 9574 9576
+ 9562 1
+ 5 9570
= 9578 9579
spec 22 9558 9545
spec 9580 9442 9581
subst 9564 9566 9445 9577 9582
* 1 9552
* 5 9552
+ 9584 9585
* 5 9555
* 17 9555
+ 9587 9588
= 9589 1
+ 9559 9585
+ 9562 9588
= 9592 9578
= 9588 1
* 5 51
* 5 9551
+ 9595 9596
* 17 51
* 17 9554
+ 9598 9599
= 9600 1
+ 5 9596
+ 17 9599
= 9603 25
+ 2230 1
* 17 9605
+ 9448 70
= 9606 9607
* 122 8
+ 158 321
= 9609 9610
all 9611
spec 74 5 1376
spec 9612 2212 9613
spec 9608 262 9614
refl 9602
law 9616
subst 9604 9596 9441 9615 9617
+ 1 9599
= 9600 9619
refl 9597
law 9621
subst 9620 9595 5 4165 9622
subst 9601 9602 9442 9618 9623
* 17 299
+ 9598 70
= 9625 9626
spec 9612 51 9613
spec 9627 9551 9628
subst 9594 9597 9442 9624 9629
refl 9591
law 9631
subst 9593 9585 9442 9630 9632
+ 1 9588
= 9589 9634
= 9587 1
* 1 9551
+ 52 9637
* 5 9554
+ 9595 9639
= 9640 1
+ 1 9637
+ 5 9639
= 9643 8
* 5 9605
+ 9447 59
= 9645 9646
spec 74 1 1376
spec 73 2212 9648
spec 9647 262 9649
refl 9642
law 9651
subst 9644 9637 9558 9650 9652
+ 1 9639
= 9640 9654
spec 53 1 1376
refl 9638
law 9657
subst 9655 52 1 9656 9658
subst 9641 9642 9559 9653 9659
* 5 299
+ 9595 59
= 9661 9662
spec 73 51 9648
spec 9663 9551 9664
subst 9636 9638 9559 9660 9665
refl 9586
law 9667
subst 9635 9584 9559 9666 9668
subst 9590 9591 9560 9633 9669
* 3389 1
+ 59 70
= 9671 9672
spec 80 1 1376
spec 79 5 9674
spec 9673 9552 9675
subst 9557 9586 9560 9670 9676
subst 9557 9560 9445 9583 9677
* 13 7604
* 3389 7635
= 9680 9671
= 7635 1
+ 9551 51
+ 9554 51
= 9684 1
+ 51 262
+ 2212 9686
+ 2230 299
+ 51 9605
= 9688 9689
+ 9485 8
+ 9485 1
+ 5 9692
= 9691 9693
all 9694
spec 34 2212 1376
spec 9695 51 9696
spec 9690 262 9697
+ 2212 4545
+ 579 51
+ 2230 9700
= 9701 9605
spec 3030 51 3031
refl 9699
law 9704
subst 9702 4545 9686 9703 9705
+ 9554 1
+ 2230 2912
= 9707 9708
+ 9485 5
+ 9710 1
= 9711 9691
all 9712
spec 23 2212 1376
spec 9713 262 9714
spec 9709 51 9715
subst 9685 9699 9687 9706 9716
subst 9685 9687 9552 9698 9717
s 9551
= 1 9684
+ 9551 0
s 9721
+ 9554 0
s 9723
= 9724 203
add0 9551
law 9726
refl 9722
law 9728
subst 9725 9721 9551 9727 9729
addS 9551 0
law 9731
subst 9685 9722 9719 9730 9732
refl 9683
law 9734
subst 9720 9683 9719 9733 9735
= 7635 203
= 7634 1
* 4531 262
* 9686 579
= 9740 1
+ 262 2212
spec 3030 2212 3031
+ 9078 2212
* 51 579
+ 9745 2230
+ 1 2230
= 9746 9747
spec 56 262 1376
refl 9744
law 9750
subst 9748 9078 262 9749 9751
* 9686 1
+ 55 1215
= 9753 9754
+ 51 5
* 9756 1
+ 55 59
= 9757 9758
all 9759
spec 80 51 1376
spec 9760 137 9761
spec 9755 262 9762
subst 9741 9744 9742 9752 9763
subst 9741 9742 9551 9743 9764
= 7634 2522
= 630 1
= 1 4545
= 4545 1
+ 137 0
s 9770
= 4076 203
add0 137
law 9773
refl 9771
law 9775
subst 9772 9770 137 9774 9776
addS 137 0
law 9778
subst 9769 9771 628 9777 9779
refl 4543
law 9781
subst 9768 4543 628 9780 9782
subst 9767 4543 4531 4548 9783
refl 7603
law 9785
subst 9766 628 4531 9784 9786
subst 9738 9739 9551 9765 9787
refl 7604
law 9789
subst 9737 7603 9551 9788 9790
subst 9682 9719 9683 9736 9791
subst 9682 9683 9552 9718 9792
refl 9679
law 9794
subst 9681 7604 9552 9793 9795
= 9410 7640
refl 9406
law 9798
subst 9797 8 13 3425 9799
subst 9550 9679 9553 9796 9800
subst 9550 9553 9445 9678 9801
refl 9407
law 9803
subst 9549 9406 9445 9802 9804
subst 9440 9446 9438 9548 9805
subst 9439 9407 9438 9806 9804
+ 9435 9559
+ 2494 137
+ 9448 9809
+ 17 9810
+ 9811 9562
= 9812 1
+ 4225 9434
+ 9431 9814
+ 1 9815
+ 5 9816
+ 904 9810
+ 9447 9818
+ 5 9819
+ 17 9820
= 9821 1
+ 5 9815
+ 1 9823
+ 17 9819
+ 5 9825
= 9826 8
= 9825 1
+ 5 9814
+ 9431 9829
+ 17 9818
+ 9447 9831
= 9832 9466
+ 17 9473
+ 904 25
= 9834 9835
+ 5 123
= 9501 9837
all 9838
spec 34 5 1376
spec 9839 4225 9840
spec 9836 9434 9841
refl 9830
law 9843
subst 9833 9829 9436 9842 9844
+ 17 9466
+ 9447 25
= 9846 9847
spec 9839 9431 9840
spec 9848 9814 9849
subst 9828 9830 9437 9845 9850
refl 9824
law 9852
subst 9827 9823 9437 9851 9853
spec 9839 1 9840
spec 32 9815 9855
subst 9822 9824 9438 9854 9856
+ 9434 9559
+ 5 9858
+ 9810 9562
+ 17 9860
= 9861 25
= 9860 1
+ 4225 9433
+ 9431 9864
+ 1 9865
+ 9432 9866
+ 904 9809
+ 9447 9868
+ 5 9869
+ 9448 9870
= 9871 1
+ 9432 9865
+ 1 9873
+ 9448 9869
+ 5 9875
= 9876 8
= 9875 1
+ 9432 9864
+ 9431 9879
+ 9448 9868
+ 9447 9881
= 9882 9466
+ 9448 9473
+ 9448 1
+ 904 9885
= 9884 9886
+ 9486 1
+ 5 9888
= 9489 9889
all 9890
spec 34 9432 1376
spec 9891 4225 9892
spec 9887 9433 9893
refl 9880
law 9895
subst 9883 9879 9814 9894 9896
+ 9448 9466
+ 9447 9885
= 9898 9899
spec 9891 9431 9892
spec 9900 9864 9901
subst 9878 9880 9815 9897 9902
refl 9874
law 9904
subst 9877 9873 9815 9903 9905
+ 9448 8
+ 5 9885
= 9907 9908
spec 9891 1 9892
spec 9909 9865 9910
subst 9872 9874 9816 9906 9911
+ 9433 9559
+ 9432 9913
+ 9809 9562
+ 9448 9915
= 9916 9885
= 9915 1
+ 4225 122
+ 9431 9919
+ 1 9920
+ 263 9921
+ 904 137
+ 9447 9923
+ 5 9924
+ 2494 9925
= 9926 1
+ 263 9920
+ 1 9928
+ 2494 9924
+ 5 9930
= 9931 8
= 9930 1
+ 263 9919
+ 9431 9934
+ 2494 9923
+ 9447 9936
= 9937 9466
+ 2494 9473
+ 904 9482
= 9939 9940
+ 2565 8
+ 2565 1
+ 5 9943
= 9942 9944
all 9945
spec 34 263 1376
spec 9946 4225 9947
spec 9941 122 9948
refl 9935
law 9950
subst 9938 9934 9864 9949 9951
+ 2494 9466
+ 9447 9482
= 9953 9954
spec 9946 9431 9947
spec 9955 9919 9956
subst 9933 9935 9865 9952 9957
refl 9929
law 9959
subst 9932 9928 9865 9958 9960
+ 2494 8
+ 5 9482
= 9962 9963
spec 9946 1 9947
spec 9964 9920 9965
subst 9927 9929 9866 9961 9966
+ 122 9559
+ 263 9968
+ 137 9562
+ 2494 9970
= 9971 9482
= 9970 1
+ 122 9558
+ 1 9974
+ 137 9561
+ 5 9976
= 9977 8
= 9976 1
+ 122 4225
+ 9431 9980
+ 137 904
+ 9447 9982
= 9983 9466
spec 2503 4225 2504
refl 9981
law 9986
subst 9984 9980 9919 9985 9987
+ 137 9466
+ 9447 138
= 9989 9990
+ 262 8
+ 5 2641
= 9992 9993
all 9994
spec 34 122 1376
spec 9995 9431 9996
spec 9991 4225 9997
subst 9979 9981 9920 9988 9998
refl 9975
law 10000
subst 9978 9974 9920 9999 10001
spec 9995 1 9996
spec 4538 9558 10003
subst 9973 9975 9921 10002 10004
refl 9969
law 10006
subst 9972 9968 9921 10005 10007
+ 9809 1
+ 2494 138
= 10009 10010
+ 2565 5
+ 10012 1
= 10013 9942
all 10014
spec 23 263 1376
spec 10015 122 10016
spec 10011 9559 10017
subst 9918 9969 9922 10008 10018
subst 9918 9922 9866 9967 10019
refl 9914
law 10021
subst 9917 9913 9866 10020 10022
+ 9810 1
+ 9448 10009
= 10024 10025
spec 9491 9433 9492
spec 10026 9559 10027
subst 9863 9914 9867 10023 10028
subst 9863 9867 9816 9912 10029
refl 9859
law 10031
subst 9862 9858 9816 10030 10032
+ 9811 1
+ 17 10024
= 10034 10035
spec 9503 9434 9504
spec 10036 9559 10037
subst 9813 9859 9817 10033 10038
subst 9813 9817 9438 9857 10039
+ 9435 8195
+ 9811 9423
= 10042 10034
= 9423 1
* 9552 1
* 9555 5
= 10046 1
* 9551 1
+ 55 10048
* 9554 5
+ 228 10050
= 10051 1
+ 1 10048
+ 5 10050
= 10054 8
= 10050 1
* 2212 1
+ 10057 1215
* 2230 5
+ 10059 2437
= 10060 1
+ 9431 1215
+ 9447 2437
= 10063 9466
= 2439 2522
spec 66 262 1376
spec 10065 1 10066
refl 10062
law 10068
subst 10064 1215 4225 10067 10069
= 10060 3734
= 10059 1
* 137 4225
* 262 904
= 10074 1
* 3358 262
* 263 1
* 5 1215
= 10077 10078
spec 85 137 2527
spec 10079 262 10080
* 1248 262
* 1213 579
= 10083 2522
= 1215 4225
spec 66 137 1376
spec 10085 1 10086
refl 10082
law 10088
subst 10084 1248 3358 10087 10089
= 1 10083
* 2437 1
* 579 59
= 10092 10093
all 10094
spec 86 137 1376
spec 10095 1 10096
spec 4433 262 10097
subst 10091 10082 10073 10098 10089
subst 10075 10082 10076 10090 10099
subst 10075 10076 9431 10081 10100
* 137 1215
* 262 2437
= 10103 1215
refl 10102
law 10105
subst 10104 1215 4225 10067 10106
* 2230 1
* 262 2439
= 10108 10109
spec 10095 262 10096
spec 10110 1 10111
subst 10072 10102 10073 10107 10112
subst 10072 10073 9431 10101 10113
refl 10058
law 10115
subst 10071 10057 9431 10114 10116
subst 10061 10062 9558 10070 10117
* 9554 1
+ 10108 2439
= 10119 10120
* 9710 1
* 9485 1
+ 10123 59
= 10122 10124
all 10125
spec 80 2212 1376
spec 10126 262 10127
spec 10121 1 10128
subst 10056 10058 9558 10118 10129
refl 10053
law 10131
subst 10055 10048 9558 10130 10132
+ 1 10050
= 10051 10134
spec 56 1 1376
refl 10049
law 10137
subst 10135 55 1 10136 10138
subst 10052 10053 9559 10133 10139
* 9555 1
+ 55 10119
= 10141 10142
spec 9760 9551 9761
spec 10143 1 10144
subst 10047 10049 9559 10140 10145
= 9423 64
subst 10147 7604 9552 9793 9426
subst 10044 10045 9559 10146 10148
refl 10041
law 10150
subst 10043 8195 9559 10149 10151
+ 1 9423
= 9429 10153
= 9420 1
= 9420 2502
= 9419 1
= 9419 70
refl 9413
law 10159
subst 10158 7604 9552 9793 10160
subst 10157 9585 9442 9630 10161
refl 9414
law 10163
subst 10156 9413 9442 10162 10164
subst 10155 9469 9435 9507 10165
+ 9414 8195
refl 10167
law 10168
subst 10154 9414 9435 10166 10169
subst 9430 10041 9808 10152 10170
subst 9430 9808 9438 10040 10171
subst 9430 9438 9407 9807 10172
subst 9422 8195 17 9428 10173
subst 9412 9414 579 9418 10174
mp 9408 9409 10175
intro 10176
mp 9405 1376 10177
intro 10178
gen 10179
mp 9399 1376 10180
intro 10181
dne 10182
mp 9396 1376 10183
intro 10184
gen 10185
mp 532 9391 10186
intro 10187
dne 10188
mp 546 9385 10189
intro 10190
intro 10191
intro 10192
gen 10193
gen 10194
gen 10195
gen 10196
gen 10197
mp 556 9378 10198
intro 10199
+ 4072 17
* 733 10201
+ 122 10202
= 10203 1
* 1 2509
* 1 2275
* 122 122
* 17 10207
* 1 10208
+ 17 2275
+ 5 10210
+ 10209 10211
+ 10206 10212
+ 10205 10213
+ 64 10214
* 5 10201
+ 10216 122
* 10217 628
+ 10218 17
= 1 10219
= 10219 1
+ 10209 10210
+ 10206 10222
+ 10205 10223
+ 64 10224
+ 10225 5
* 5 5962
* 5 1283
* 137 137
* 122 10229
* 5 10230
+ 122 1283
+ 10231 10232
+ 10228 10233
+ 10227 10234
+ 2655 10235
+ 10236 17
= 10237 1
+ 10224 5
+ 64 10239
+ 10235 17
+ 2655 10241
+ 2655 1
= 10242 10243
= 10241 1
+ 10223 5
+ 10205 10246
+ 10234 17
+ 10227 10248
+ 10227 1
= 10249 10250
= 10248 1
+ 10222 5
+ 10206 10253
+ 10233 17
+ 10228 10255
+ 10228 1
= 10256 10257
= 10255 1
+ 10210 5
+ 10209 10260
+ 10232 17
+ 10231 10262
+ 10231 1
= 10263 10264
= 10262 1
+ 5 2275
+ 17 10267
+ 122 25
+ 17 123
= 10269 10270
spec 4539 5 4540
spec 10271 2275 10272
+ 2275 5
+ 17 10274
+ 1283 17
+ 122 10276
= 10277 123
+ 1283 1
+ 1 1283
= 10279 10280
spec 15 2275 1376
spec 10281 5 10282
refl 10275
law 10284
subst 10278 10274 10267 10283 10285
+ 10232 1
+ 122 10279
= 10287 10288
spec 4556 2275 4557
spec 10289 5 10290
subst 10266 10275 10268 10286 10291
subst 10266 10268 10211 10273 10292
refl 10261
law 10294
subst 10265 10260 10211 10293 10295
+ 10233 1
+ 10231 10287
= 10297 10298
* 262 262
* 137 10300
* 17 10301
+ 10302 5
+ 10303 1
+ 10302 8
= 10304 10305
all 10306
spec 23 10209 1376
spec 10307 10210 10308
spec 10299 5 10309
subst 10259 10261 10212 10296 10310
refl 10254
law 10312
subst 10258 10253 10212 10311 10313
+ 10234 1
+ 10228 10297
= 10315 10316
* 17 2212
+ 10318 5
+ 10319 1
+ 10318 8
= 10320 10321
all 10322
spec 23 10206 1376
spec 10323 10222 10324
spec 10317 5 10325
subst 10252 10254 10213 10314 10326
refl 10247
law 10328
subst 10251 10246 10213 10327 10329
+ 10235 1
+ 10227 10315
= 10331 10332
* 17 864
+ 10334 5
+ 10335 1
+ 10334 8
= 10336 10337
all 10338
spec 23 10205 1376
spec 10339 10223 10340
spec 10333 5 10341
subst 10245 10247 10214 10330 10342
refl 10240
law 10344
subst 10244 10239 10214 10343 10345
+ 10236 1
+ 2655 10331
= 10347 10348
+ 10274 1
+ 2275 8
= 10350 10351
all 10352
spec 23 64 1376
spec 10353 10224 10354
spec 10349 5 10355
subst 10238 10240 10215 10346 10356
= 10219 42
= 10218 1
+ 10206 17
+ 64 10360
* 10361 4486
+ 10228 122
+ 2655 10363
* 10364 4531
= 10365 1
+ 64 10205
+ 10367 10223
+ 2655 10227
+ 10369 1
+ 2655 10250
= 10370 10371
spec 10353 10205 10354
spec 10372 10223 10373
* 64 4486
* 10360 4486
+ 10375 10376
* 2655 4531
* 10363 4531
+ 10378 10379
= 10380 1
+ 10367 10376
+ 10369 10379
= 10383 10370
= 10379 1
+ 10206 10209
+ 10386 10210
+ 10228 10231
+ 10388 1
+ 10228 10264
= 10389 10390
spec 10323 10209 10324
spec 10391 10210 10392
* 10206 4486
* 17 4486
+ 10394 10395
* 10228 4531
* 122 4531
+ 10397 10398
= 10399 1
+ 10386 10395
+ 10388 10398
= 10402 10389
= 10398 1
+ 9598 2275
* 122 51
+ 10406 1283
= 10407 10280
spec 53 17 1376
refl 10405
law 10410
subst 10408 9598 17 10409 10411
* 122 299
+ 10406 321
= 10413 10414
* 137 8
+ 1246 1248
= 10416 10417
all 10418
spec 74 17 1376
spec 10419 51 10420
spec 10415 122 10421
subst 10404 10405 10210 10412 10422
refl 10401
law 10424
subst 10403 10395 10210 10423 10425
+ 1 10398
= 10399 10427
= 10397 1
* 10206 51
* 10206 122
+ 10430 10431
* 10228 51
* 10228 137
+ 10433 10434
= 10435 1
+ 10206 10431
+ 10228 10434
= 10438 10257
= 10434 1
* 2275 122
* 1 10441
* 1283 137
* 5 10443
= 10444 59
* 1283 1
* 122 1248
= 10446 10447
spec 2590 122 2591
spec 10448 122 10449
refl 10442
law 10451
subst 10445 10441 10208 10450 10452
* 10228 1
* 5 10446
= 10454 10455
spec 85 2275 2527
spec 10456 122 10457
subst 10440 10442 10209 10453 10458
refl 10437
law 10460
subst 10439 10431 10209 10459 10461
+ 1 10434
= 10435 10463
spec 53 10206 1376
refl 10432
law 10466
subst 10464 10430 10206 10465 10467
subst 10436 10437 10386 10462 10468
* 10228 299
+ 10433 10454
= 10470 10471
* 10318 8
* 10318 5
* 10318 1
+ 10474 10475
= 10473 10476
all 10477
spec 74 10206 1376
spec 10478 51 10479
spec 10472 122 10480
subst 10429 10432 10386 10469 10481
refl 10396
law 10483
subst 10428 10394 10386 10482 10484
subst 10400 10401 10387 10426 10485
* 10363 1
+ 10454 321
= 10487 10488
* 10319 1
+ 10475 59
= 10490 10491
all 10492
spec 80 10206 1376
spec 10493 17 10494
spec 10489 4486 10495
subst 10385 10396 10387 10486 10496
subst 10385 10387 10223 10393 10497
refl 10382
law 10499
subst 10384 10376 10223 10498 10500
+ 1 10379
= 10380 10502
= 10378 1
* 64 51
* 64 122
+ 10505 10506
* 2655 51
* 2655 137
+ 10508 10509
= 10510 1
+ 64 10506
+ 2655 10509
= 10513 10243
* 2655 1
* 5 70
= 10515 10516
spec 85 5 2527
spec 10517 122 10518
refl 10512
law 10520
subst 10514 10506 10205 10519 10521
+ 1 10509
= 10510 10523
spec 53 64 1376
refl 10507
law 10526
subst 10524 10505 64 10525 10527
subst 10511 10512 10367 10522 10528
* 2655 299
+ 10508 10515
= 10530 10531
* 2275 8
* 2275 5
+ 10534 2657
= 10533 10535
all 10536
spec 74 64 1376
spec 10537 51 10538
spec 10532 122 10539
subst 10504 10507 10367 10529 10540
refl 10377
law 10542
subst 10503 10375 10367 10541 10543
subst 10381 10382 10368 10501 10544
* 10364 1
+ 10515 10487
= 10546 10547
* 10274 1
+ 2657 59
= 10549 10550
all 10551
spec 80 64 1376
spec 10552 10360 10553
spec 10548 4486 10554
subst 10366 10377 10368 10545 10555
subst 10366 10368 10225 10374 10556
* 10361 366
* 10364 628
= 10559 10546
= 628 1
spec 2503 51 2504
= 1 4543
= 4543 1
= 9771 203
add0 122
law 10566
refl 4510
law 10568
subst 10565 4199 122 10567 10569
addS 122 0
law 10571
subst 10564 4510 366 10570 10572
refl 4506
law 10574
subst 10563 4506 366 10573 10575
subst 10561 4506 4486 10562 10576
refl 10558
law 10578
subst 10560 366 4486 10577 10579
* 1 628
= 10218 10581
= 10217 1
+ 64 10206
+ 10584 17
+ 2655 10228
+ 10586 1
+ 2655 10257
= 10587 10588
spec 10353 10206 10354
spec 10589 17 10590
= 10217 2958
= 10216 1
* 1 10267
* 5 25
+ 2655 59
= 10595 10596
spec 73 5 9648
spec 10597 2275 10598
= 10216 59
= 10201 1
= 10201 42
spec 3359 17 3360
refl 512
law 10604
subst 10602 416 2275 10603 10605
subst 10601 10274 10267 10283 10606
refl 515
law 10608
subst 10600 512 10267 10607 10609
subst 10593 10594 10584 10599 10610
refl 516
law 10612
subst 10592 515 10584 10611 10613
subst 10583 10585 10361 10591 10614
refl 517
law 10616
subst 10582 516 10361 10615 10617
subst 10359 10558 10362 10580 10618
subst 10359 10362 10225 10557 10619
refl 518
law 10621
subst 10358 517 10225 10620 10622
subst 10221 10226 10215 10357 10623
subst 10220 518 10215 10624 10622
+ 10209 10267
+ 10206 10626
+ 10205 10627
+ 64 10628
+ 17 10629
+ 17 1283
+ 10231 10631
+ 10228 10632
+ 10227 10633
+ 2655 10634
+ 122 10635
= 10636 1
+ 17 10628
+ 64 10638
+ 122 10634
+ 2655 10640
= 10641 10243
= 10640 1
+ 17 10627
+ 10205 10644
+ 122 10633
+ 10227 10646
= 10647 10250
= 10646 1
+ 17 10626
+ 10206 10650
+ 122 10632
+ 10228 10652
= 10653 10257
= 10652 1
+ 10209 10268
+ 122 10631
+ 10231 10657
= 10658 10264
refl 10656
law 10660
subst 10659 10268 10211 10273 10661
+ 122 10264
+ 10231 123
= 10663 10664
spec 4539 10209 4540
spec 10665 10267 10666
subst 10655 10656 10212 10662 10667
refl 10651
law 10669
subst 10654 10650 10212 10668 10670
+ 122 10257
+ 10228 123
= 10672 10673
spec 4539 10206 4540
spec 10674 10626 10675
subst 10649 10651 10213 10671 10676
refl 10645
law 10678
subst 10648 10644 10213 10677 10679
+ 122 10250
+ 10227 123
= 10681 10682
spec 4539 10205 4540
spec 10683 10627 10684
subst 10643 10645 10214 10680 10685
refl 10639
law 10687
subst 10642 10638 10214 10686 10688
+ 122 10243
+ 2655 123
= 10690 10691
spec 4539 64 4540
spec 10692 10628 10693
subst 10637 10639 10215 10689 10694
= 10203 123
= 10202 1
+ 1 1025
+ 51 10698
* 10699 10267
+ 5 4420
+ 51 10701
* 10702 10631
= 10703 1
+ 10205 10386
+ 64 10705
+ 10267 10706
+ 10227 10388
+ 2655 10708
+ 10631 10709
= 10710 1
+ 10209 2275
+ 10206 10712
+ 10205 10713
+ 64 10714
+ 5 10715
+ 10231 1283
+ 10228 10717
+ 10227 10718
+ 2655 10719
+ 17 10720
= 10721 1
+ 5 10714
+ 64 10723
+ 17 10719
+ 2655 10725
= 10726 10243
= 10725 1
+ 5 10713
+ 10205 10729
+ 17 10718
+ 10227 10731
= 10732 10250
= 10731 1
+ 5 10712
+ 10206 10735
+ 17 10717
+ 10228 10737
= 10738 10257
+ 17 10264
+ 10231 25
= 10740 10741
spec 9839 10209 9840
spec 10742 2275 10743
refl 10736
law 10745
subst 10739 10735 10626 10744 10746
+ 17 10257
+ 10228 25
= 10748 10749
spec 9839 10206 9840
spec 10750 10712 10751
subst 10734 10736 10627 10747 10752
refl 10730
law 10754
subst 10733 10729 10627 10753 10755
+ 17 10250
+ 10227 25
= 10757 10758
spec 9839 10205 9840
spec 10759 10713 10760
subst 10728 10730 10628 10756 10761
refl 10724
law 10763
subst 10727 10723 10628 10762 10764
+ 17 10243
+ 2655 25
= 10766 10767
spec 9839 64 9840
spec 10768 10714 10769
subst 10722 10724 10629 10765 10770
+ 2275 10706
+ 5 10772
+ 1283 10709
+ 17 10774
= 10775 25
= 10774 1
+ 2275 10705
+ 64 10778
+ 1283 10708
+ 2655 10780
= 10781 10243
= 10780 1
+ 2275 10386
+ 10205 10784
+ 1283 10388
+ 10227 10786
= 10787 10250
= 10786 1
+ 2275 10209
+ 10206 10790
+ 1283 10231
+ 10228 10792
= 10793 10257
spec 10281 10209 10282
refl 10791
law 10796
subst 10794 10790 10712 10795 10797
+ 1283 10257
+ 10228 10279
= 10799 10800
+ 2212 8
+ 2212 1
+ 5 10803
= 10802 10804
all 10805
spec 34 2275 1376
spec 10806 10206 10807
spec 10801 10209 10808
subst 10789 10791 10713 10798 10809
refl 10785
law 10811
subst 10788 10784 10713 10810 10812
+ 1283 10250
+ 10227 10279
= 10814 10815
spec 10806 10205 10807
spec 10816 10386 10817
subst 10783 10785 10714 10813 10818
refl 10779
law 10820
subst 10782 10778 10714 10819 10821
+ 1283 10243
+ 2655 10279
= 10823 10824
spec 10806 64 10807
spec 10825 10705 10826
subst 10777 10779 10715 10822 10827
refl 10773
law 10829
subst 10776 10772 10715 10828 10830
+ 10631 1
+ 17 10279
= 10832 10833
spec 9503 2275 9504
spec 10834 10706 10835
subst 10711 10773 10716 10831 10836
subst 10711 10716 10629 10771 10837
* 51 10267
* 10698 10267
+ 10839 10840
* 51 10631
* 10701 10631
+ 10842 10843
= 10844 1
+ 10267 10840
+ 10631 10843
= 10847 10832
= 10843 1
+ 10205 10209
+ 10584 10850
+ 10227 10231
+ 10586 10852
= 10853 1
+ 10206 10850
+ 64 10855
+ 10228 10852
+ 2655 10857
= 10858 10243
+ 10228 10250
+ 10227 10257
= 10860 10861
+ 10318 1
+ 5 10863
= 10321 10864
all 10865
spec 34 10206 1376
spec 10866 10205 10867
spec 10862 10209 10868
refl 10856
law 10870
subst 10859 10855 10705 10869 10871
spec 10589 10850 10590
subst 10854 10856 10706 10872 10873
* 1025 10267
+ 10594 10875
* 5 10631
* 4420 10631
+ 10877 10878
= 10879 1
+ 10584 10875
+ 10586 10878
= 10882 10587
= 10878 1
* 1025 5
* 1025 2275
+ 10885 10886
* 4420 17
* 4420 1283
+ 10888 10889
= 10890 1
+ 10205 10886
+ 10227 10889
= 10893 10250
= 10889 1
* 122 2275
* 1 10896
* 137 1283
* 5 10898
= 10899 59
= 10898 1
* 416 122
* 4072 137
= 10903 3358
refl 10902
law 10905
subst 10904 416 2275 10603 10906
= 1 10903
* 4072 1
* 137 321
= 10909 10910
spec 4434 17 4435
spec 10911 122 10912
subst 10908 10902 10896 10913 10906
subst 10901 10902 10441 10907 10914
subst 10901 10441 10208 10450 10915
refl 10897
law 10917
subst 10900 10896 10208 10916 10918
spec 4423 2275 4424
subst 10895 10897 10209 10919 10920
refl 10892
law 10922
subst 10894 10886 10209 10921 10923
+ 1 10889
= 10890 10925
= 10888 1
* 1 158
* 5 156
= 10929 59
spec 3359 5 3360
refl 10928
law 10932
subst 10930 158 2509 10931 10933
spec 4423 5 4424
subst 10927 10928 10205 10934 10935
refl 10887
law 10937
subst 10926 10885 10205 10936 10938
subst 10891 10892 10850 10924 10939
* 4420 25
+ 10888 4421
= 10941 10942
* 17 262
* 10944 8
* 10944 5
* 10944 1
+ 10946 10947
= 10945 10948
all 10949
spec 74 1025 1376
spec 10950 5 10951
spec 10943 2275 10952
subst 10884 10887 10850 10940 10953
refl 10881
law 10955
subst 10883 10875 10850 10954 10956
+ 1 10878
= 10879 10958
refl 10876
law 10960
subst 10959 10594 10584 10599 10961
subst 10880 10881 10851 10957 10962
* 10701 1
+ 59 4421
= 10964 10965
spec 79 1025 9674
spec 10966 10267 10967
subst 10849 10876 10851 10963 10968
subst 10849 10851 10706 10874 10969
refl 10846
law 10971
subst 10848 10840 10706 10970 10972
+ 1 10843
= 10844 10974
= 10842 1
* 51 2275
+ 228 10977
* 51 1283
+ 5264 10979
= 10980 1
+ 5 10977
+ 17 10979
= 10983 25
spec 56 2275 1376
refl 10982
law 10986
subst 10984 10977 2275 10985 10987
+ 1 10979
= 10980 10989
spec 56 5 1376
refl 10978
law 10992
subst 10990 228 5 10991 10993
subst 10981 10982 10267 10988 10994
* 51 25
+ 5264 55
= 10996 10997
* 51 8
+ 228 55
= 10999 11000
all 11001
spec 74 51 1376
spec 11002 5 11003
spec 10998 2275 11004
subst 10976 10978 10267 10995 11005
refl 10841
law 11007
subst 10975 10839 10267 11006 11008
subst 10845 10846 10707 10973 11009
* 10702 1
+ 55 10964
= 11011 11012
spec 9760 10698 9761
spec 11013 10267 11014
subst 10704 10841 10707 11010 11015
subst 10704 10707 10629 10838 11016
* 10699 512
* 10702 10201
= 11019 11011
refl 11018
law 11021
subst 11020 512 10267 10607 11022
* 1 10201
= 10202 11024
= 733 1
+ 10698 51
+ 10701 51
= 11028 1
+ 51 1025
+ 1 11030
+ 5 299
+ 51 8
= 11032 11033
spec 34 1 1376
spec 33 51 11035
spec 11034 1025 11036
+ 1025 51
+ 1 11038
+ 4420 51
+ 5 11040
= 11041 8
+ 4420 1
+ 1 4420
= 11043 11044
spec 15 1025 1376
spec 11045 51 11046
refl 11039
law 11048
subst 11042 11038 11030 11047 11049
+ 10701 1
+ 5 11043
= 11051 11052
spec 22 1025 9545
spec 11053 51 11054
subst 11029 11039 11031 11050 11055
subst 11029 11031 10699 11037 11056
s 10698
= 1 11028
+ 10698 0
s 11060
+ 10701 0
s 11062
= 11063 203
add0 10698
law 11065
refl 11061
law 11067
subst 11064 11060 10698 11066 11068
addS 10698 0
law 11070
subst 11029 11061 11058 11069 11071
refl 11027
law 11073
subst 11059 11027 11058 11072 11074
= 733 203
= 635 1
* 4486 1
* 4531 5
= 11079 1
+ 55 321
+ 228 1246
= 11082 1
+ 1 321
+ 5 1246
= 11085 8
refl 11084
law 11087
subst 11086 321 1025 3361 11088
+ 1 1246
= 11082 11090
refl 11081
law 11092
subst 11091 55 1 10136 11093
subst 11083 11084 10698 11089 11094
* 4531 1
+ 55 1248
= 11096 11097
spec 9760 122 9761
spec 11098 1 11099
subst 11080 11081 10698 11095 11100
= 635 64
refl 371
law 11103
subst 11102 366 4486 10577 11104
subst 11077 11078 10698 11101 11105
refl 511
law 11107
subst 11076 371 10698 11106 11108
subst 11026 11058 11027 11075 11109
subst 11026 11027 10699 11057 11110
refl 513
law 11112
subst 11025 511 10699 11111 11113
subst 10697 11018 10700 11023 11114
subst 10697 10700 10629 11017 11115
refl 514
law 11117
subst 10696 513 10629 11116 11118
subst 10204 10630 10215 10695 11119
subst 10204 10215 518 10625 11120
gen 11121
gen 11122
gen 11123
gen 11124
mp 523 10200 11125
intro 11126
imp 490 8953
all 11128
imp 11129 89
all 11130
imp 11131 89
imp 214 11132
all 11133
spec 11133 1 1376
spec 102 1 1376
mp 102 11135 11136
intro 11137
imp 370 8953
all 11139
imp 11140 89
all 11141
imp 11142 89
imp 446 11143
imp 11133 11144
all 11145
= 7 0
imp 11147 89
all 11148
imp 11149 89
imp 11150 501
all 11151
imp 11152 89
all 11153
imp 11154 89
imp 107 11155
ind 11133
* 6 122
s 11158
* 11159 1
* 248 0
s 11161
= 11160 11162
imp 11163 89
all 11164
imp 11165 89
imp 11150 11166
all 11167
spec 11153 0 1376
spec 191 1 1376
imp 107 196
imp 246 11171
= 732 17
imp 11173 89
all 11174
imp 11175 89
imp 118 5375
imp 11176 11177
all 11178
spec 135 203 1376
spec 11179 0 11180
spec 11172 1 11181
mp 11150 11182 1376
mp 107 11183 3816
mp 190 11170 11184
intro 11185
dne 11186
intro 11187
gen 11188
mp 11168 11169 11189
intro 11190
intro 11191
mp 11156 11157 11192
spec 8154 5 8155
mp 112 11194 8157
mp 446 11195 1376
mp 214 1376 11196
= 7 628
imp 11198 89
all 11199
imp 11200 89
* 7635 17
s 11202
= 8963 11203
imp 11204 89
all 11205
imp 11206 89
imp 11201 11207
all 11208
imp 11209 89
all 11210
imp 11211 89
* 451 5
= 11213 9173
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
= 123 122
imp 11220 89
all 11221
imp 11222 89
* 581 5
= 11224 9184
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 8944 11231
imp 9112 11232
imp 7633 11233
imp 7630 11234
imp 7204 1381
imp 312 11236
all 11237
* 752 5
s 9209
= 11239 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 446 11247
imp 7760 11248
imp 11238 11249
imp 7679 11250
all 11251
= 299 586
imp 11253 89
all 11254
imp 11255 89
imp 431 1455
imp 312 11257
all 11258
* 785 5
* 6901 1
s 11261
= 11260 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 446 11269
imp 442 11270
imp 11259 11271
imp 11256 11272
all 11273
all 11274
spec 467 122 1376
spec 11275 17 11276
spec 11252 17 11277
spec 11235 5 11278
mp 427 11279 1376
mp 438 11280 1376
spec 102 17 1376
mp 11223 11281 11282
mp 807 11283 1376
= 7 630
imp 11285 89
all 11286
imp 11287 89
* 9314 17
s 11289
= 9346 11290
imp 11291 89
all 11292
imp 11293 89
imp 11288 11294
all 11295
imp 11296 89
all 11297
imp 11298 89
= 7 856
imp 11300 89
all 11301
imp 11302 89
* 7904 1
* 7935 17
s 11305
= 11304 11306
imp 11307 89
all 11308
imp 11309 89
imp 11303 11310
all 11311
imp 11312 89
all 11313
imp 11314 89
* 137 11290
+ 11316 17
* 9314 11317
s 11318
= 9346 11319
imp 11320 89
all 11321
imp 11322 89
imp 11288 11323
all 11324
* 17 9173
+ 11326 1
spec 11313 11327 1376
* 785 1
= 11329 5
imp 11330 89
all 11331
imp 11332 89
s 9423
* 9012 11334
* 122 11334
+ 11336 5
* 7635 11337
s 11338
= 1 11319
* 9314 1
s 11341
* 137 11342
+ 11343 1
* 9314 11344
s 11345
* 9316 11342
= 11346 11347
* 7935 1
s 11349
* 5 11350
+ 11351 1
* 7935 11352
s 11353
* 7935 5
s 11355
* 11356 11350
= 11354 11357
all 11358
spec 478 7635 1376
spec 11359 122 11360
spec 11348 5 11361
refl 11339
law 11363
subst 11340 11339 11335 11362 11364
= 1 137
imp 11366 89
* 9316 11290
= 9346 11368
imp 11369 89
all 11370
imp 11371 89
* 7935 262
s 11373
= 11329 11374
imp 11375 89
all 11376
imp 11377 89
* 11374 5
= 11329 11379
imp 11380 89
all 11381
imp 11382 89
imp 11378 11383
= 9266 17
imp 11385 89
all 11386
imp 11387 89
= 9266 69
imp 11389 89
all 11390
imp 11391 89
imp 11388 11392
all 11393
* 203 579
s 11395
spec 332 11396 1376
spec 11394 9012 11397
spec 11384 11334 11398
= 7 262
imp 11400 89
all 11401
imp 11402 89
= 11304 11374
imp 11404 89
all 11405
imp 11406 89
imp 9343 11407
spec 11408 1 1376
spec 219 137 8902
spec 335 1 1376
spec 334 137 11411
mp 11288 11412 1376
mp 7048 11410 11413
mp 11367 11414 1376
mp 11403 11409 11415
mp 9350 11399 11416
mp 11372 1376 11417
intro 11418
* 7935 122
s 11420
* 11374 11421
= 11304 11422
imp 11423 89
all 11424
imp 11425 89
subst 3851 1 137 1376 3867
* 856 757
s 11428
* 11429 1
= 11430 5
imp 11431 89
all 11432
imp 11433 89
* 11334 9012
= 1 11368
* 9316 1
* 1 9316
= 11437 11438
spec 66 9012 1376
spec 11439 11334 11440
refl 11335
law 11442
subst 11436 11335 11435 11441 11443
* 6871 1
= 11445 11290
imp 11446 89
all 11447
imp 11448 89
= 11430 11421
imp 11450 89
all 11451
imp 11452 89
* 11421 5
= 11430 11454
imp 11455 89
all 11456
imp 11457 89
imp 11453 11458
* 1408 790
s 11460
* 11461 1
= 11462 17
imp 11463 89
all 11464
imp 11465 89
= 11462 69
imp 11467 89
all 11468
imp 11469 89
imp 11466 11470
all 11471
spec 332 6842 1376
spec 11472 11334 11473
spec 11459 9012 11474
* 6842 17
= 11476 11334
spec 11447 17 1376
mp 11477 11478 1376
intro 11479
mp 11449 11475 11480
subst 11434 11435 11335 11444 11481
subst 11426 137 1 11427 11482
mp 11372 1376 11483
intro 11484
mp 11367 11419 11485
intro 11486
dne 11487
subst 11333 11335 11339 11365 11488
intro 11489
gen 11490
mp 11325 11328 11491
intro 11492
mp 11315 1376 11493
intro 11494
gen 11495
mp 11216 1376 11496
intro 11497
dne 11498
mp 11299 1376 11499
intro 11500
gen 11501
mp 11219 11284 11502
intro 11503
dne 11504
mp 11212 1376 11505
intro 11506
gen 11507
mp 11131 11197 11508
intro 11509
dne 11510
intro 11511
intro 11512
gen 11513
mp 11146 11193 11514
mp 11134 11138 11515
intro 11516
intro 11517
gen 11518
gen 11519
mp 510 11127 11520
intro 11521
s 158
* 17 11523
+ 11524 5
* 122 11525
s 11526
= 11527 1
* 17 17
* 5 11529
* 1 11530
+ 2390 2655
+ 11531 11532
+ 51 11533
s 416
* 11535 11523
= 1 11536
= 11536 1
+ 51 2655
+ 51 2390
* 11539 11540
+ 51 2275
+ 51 2509
* 11542 11543
= 11544 1
+ 11531 2655
+ 11540 11546
* 5 10208
+ 11548 2275
+ 11543 11549
= 11550 1
+ 2390 11546
+ 51 11552
+ 2509 11549
+ 51 11554
= 11555 299
+ 11548 1
+ 2509 11557
+ 2509 1
+ 11548 11559
= 11558 11560
+ 5962 8
+ 5962 1
+ 5 11563
= 11562 11564
all 11565
spec 34 2390 1376
spec 11566 11531 11567
spec 11561 2655 11568
refl 11553
law 11570
subst 11556 11552 11533 11569 11571
+ 11543 1
+ 51 11559
= 11573 11574
+ 9756 1
= 11576 11033
all 11577
spec 23 51 1376
spec 11578 2390 11579
spec 11575 11546 11580
subst 11551 11553 11534 11572 11581
* 51 11540
* 2655 11540
+ 11583 11584
* 51 11543
* 2275 11543
+ 11586 11587
= 11588 1
+ 11540 11584
+ 11543 11587
= 11591 11573
= 11587 1
+ 2655 11531
+ 2275 1
+ 1 2275
= 11595 11596
spec 15 2655 1376
spec 11597 11531 11598
* 2655 2390
+ 10508 11600
* 2275 51
* 2275 2509
+ 11602 11603
= 11604 1
+ 2655 11600
+ 2275 11603
= 11607 11595
= 11603 1
* 1 11529
* 5 11610
* 5 10207
* 17 11612
= 11613 1
* 64 11529
spec 10517 11529 10518
* 59 11529
* 69 10207
* 1 10207
= 11618 11619
= 70 2390
spec 66 5 1376
spec 11621 1 11622
refl 11617
law 11624
subst 11620 59 64 11623 11625
= 1 11618
spec 2660 1 2661
spec 84 11529 11628
subst 11627 11617 11611 11629 11625
subst 11614 11617 11615 11626 11630
subst 11614 11615 11531 11616 11631
* 17 2390
* 5 11633
* 122 2509
* 17 11635
= 11636 70
= 11635 1
* 2390 17
spec 2574 17 2575
* 70 17
* 158 122
= 11642 1025
refl 11641
law 11644
subst 11643 70 2390 2399 11645
= 1 11642
spec 2586 17 2592
subst 11647 11641 11633 11648 11645
subst 11638 11641 11639 11646 11649
subst 11638 11639 11610 11640 11650
refl 11634
law 11652
subst 11637 11633 11610 11651 11653
spec 2659 2390 2662
subst 11609 11634 11611 11654 11655
subst 11609 11611 11531 11632 11656
refl 11606
law 11658
subst 11608 11600 11531 11657 11659
+ 1 11603
= 11604 11661
spec 53 2655 1376
refl 11601
law 11664
subst 11662 10508 2655 11663 11665
subst 11605 11606 11594 11660 11666
* 2275 299
+ 11602 2657
= 11668 11669
* 1283 8
* 1283 5
+ 11672 10446
= 11671 11673
all 11674
spec 74 2655 1376
spec 11675 51 11676
spec 11670 2390 11677
subst 11593 11601 11594 11667 11678
subst 11593 11594 11546 11599 11679
refl 11590
law 11681
subst 11592 11584 11546 11680 11682
+ 1 11587
= 11588 11684
= 11586 1
* 51 51
* 51 2390
+ 11687 11688
* 51 2509
+ 11687 11690
= 11691 1
+ 51 11688
+ 51 11690
= 11694 299
spec 56 2390 1376
refl 11693
law 11697
subst 11695 11688 2390 11696 11698
+ 1 11690
= 11691 11700
spec 56 51 1376
refl 11689
law 11703
subst 11701 11687 51 11702 11704
subst 11692 11693 11540 11699 11705
* 51 299
+ 11687 55
= 11707 11708
spec 11002 51 11003
spec 11709 2390 11710
subst 11686 11689 11540 11706 11711
refl 11585
law 11713
subst 11685 11583 11540 11712 11714
subst 11589 11590 11547 11683 11715
* 11542 1
+ 55 2657
= 11717 11718
spec 9760 2655 9761
spec 11719 11540 11720
subst 11545 11585 11547 11716 11721
subst 11545 11547 11534 11582 11722
* 11539 469
* 11542 11523
= 11725 11717
= 11523 1
+ 2390 51
+ 1 2509
= 11559 11729
spec 15 2390 1376
spec 11730 51 11731
s 2390
+ 2509 51
= 1 11734
= 11734 1
+ 2390 0
s 11737
+ 2509 0
s 11739
= 11740 203
add0 2390
law 11742
refl 11738
law 11744
subst 11741 11737 2390 11743 11745
addS 2390 0
law 11747
subst 11736 11738 11733 11746 11748
refl 11728
law 11750
subst 11735 11728 11733 11749 11751
= 11523 203
refl 469
law 11754
subst 11753 70 2390 2399 11755
subst 11727 11733 11728 11752 11756
subst 11727 11728 11540 11732 11757
refl 11724
law 11759
subst 11726 469 11540 11758 11760
* 1 11523
= 11536 11762
= 11535 1
+ 2655 51
spec 11597 51 11598
s 2655
+ 2275 51
= 1 11768
= 11768 1
+ 2655 0
s 11771
+ 2275 0
s 11773
= 11774 203
add0 2655
law 11776
refl 11772
law 11778
subst 11775 11771 2655 11777 11779
addS 2655 0
law 11781
subst 11770 11772 11767 11780 11782
refl 11765
law 11784
subst 11769 11765 11767 11783 11785
= 11535 203
refl 474
law 11788
subst 11787 69 2655 2667 11789
subst 11764 11767 11765 11786 11790
subst 11764 11765 11539 11766 11791
refl 475
law 11793
subst 11763 474 11539 11792 11794
subst 11538 11724 11541 11761 11795
subst 11538 11541 11534 11723 11796
subst 11537 475 11534 11797 11794
+ 11533 51
+ 2509 2275
+ 11548 11800
+ 11801 51
= 11802 1
+ 51 11532
+ 11531 11804
+ 11548 299
+ 51 11557
= 11806 11807
* 17 10230
+ 11809 8
+ 11809 1
+ 5 11811
= 11810 11812
all 11813
spec 34 11531 1376
spec 11814 51 11815
spec 11808 11532 11816
+ 11532 51
+ 11531 11818
+ 11800 51
+ 11548 11820
= 11821 11557
= 11820 1
+ 2390 11539
+ 2509 299
= 11825 11574
spec 11566 51 11567
spec 11826 2655 11827
+ 2390 11765
+ 2509 11768
= 11830 11559
refl 11829
law 11832
subst 11831 11765 11539 11766 11833
+ 11800 1
+ 2509 11595
= 11835 11836
+ 5962 5
+ 11838 1
= 11839 11562
all 11840
spec 23 2390 1376
spec 11841 2655 11842
spec 11837 51 11843
subst 11823 11829 11824 11834 11844
subst 11823 11824 11804 11828 11845
refl 11819
law 11847
subst 11822 11818 11804 11846 11848
+ 11801 1
+ 11548 11835
= 11850 11851
+ 11809 5
+ 11853 1
= 11854 11810
all 11855
spec 23 11531 1376
spec 11856 11532 11857
spec 11852 51 11858
subst 11803 11819 11805 11849 11859
subst 11803 11805 11534 11817 11860
s 11533
= 1 11802
+ 11533 0
s 11864
+ 11801 0
s 11866
= 11867 203
add0 11533
law 11869
refl 11865
law 11871
subst 11868 11864 11533 11870 11872
addS 11533 0
law 11874
subst 11803 11865 11862 11873 11875
refl 11799
law 11877
subst 11863 11799 11862 11876 11878
= 11527 203
= 11526 1
* 1 2655
+ 11882 5
+ 1 11883
* 17 11884
* 5 2275
+ 11886 17
+ 5 11887
* 122 11888
= 11889 1
* 17 11883
+ 70 11891
* 122 11887
+ 158 11893
= 11894 1
+ 2390 11891
+ 2509 11893
= 11897 11559
= 11893 1
* 17 11882
+ 11900 69
* 122 11886
+ 11902 416
= 11903 1
+ 11531 69
+ 11548 416
= 11906 11557
refl 11905
law 11908
subst 11907 69 2655 2667 11909
+ 1 416
= 11903 11911
= 11902 1
* 17 2655
* 1 11914
* 5 10896
= 11916 59
= 10896 1
* 2655 17
spec 2659 17 2662
* 69 17
= 10902 1025
refl 11921
law 11923
subst 11922 69 2655 2667 11924
= 1 10902
spec 2674 17 2675
subst 11926 11921 11914 11927 11924
subst 11918 11921 11919 11925 11928
subst 11918 11919 11530 11920 11929
refl 11915
law 11931
subst 11917 11914 11530 11930 11932
* 2390 2655
spec 2574 2655 2575
* 70 2655
* 158 2275
= 11937 10206
refl 11936
law 11939
subst 11938 70 2390 2399 11940
= 1 11937
spec 2586 2655 2592
subst 11942 11936 11900 11943 11940
subst 11913 11936 11934 11941 11944
subst 11913 11934 11915 11935 11945
subst 11913 11915 11531 11933 11946
refl 11901
law 11948
subst 11912 11900 11531 11947 11949
subst 11904 11905 11546 11910 11950
+ 11886 1
* 122 11952
+ 11902 321
= 11953 11954
spec 10419 11882 10420
spec 11955 5 11956
subst 11899 11901 11546 11951 11957
refl 11896
law 11959
subst 11898 11891 11546 11958 11960
+ 1 11893
= 11894 11962
refl 11892
law 11964
subst 11963 70 2390 2399 11965
subst 11895 11896 11552 11961 11966
spec 10419 1 10420
spec 9611 11883 11968
subst 11890 11892 11552 11967 11969
subst 11890 11552 11533 11569 11970
= 11526 321
= 11525 1
+ 11883 1
+ 11887 5
= 11975 1
+ 11882 13
+ 11886 8
+ 5 11952
= 11978 11979
* 17 1283
+ 11981 8
+ 11981 1
+ 5 11983
= 11982 11984
all 11985
spec 34 11882 1376
spec 11986 1 11987
spec 11980 5 11988
+ 11882 8
+ 11886 18
= 11991 11952
refl 11990
law 11993
subst 11992 8 13 3425 11994
+ 11887 1
+ 11886 25
= 11996 11997
+ 11981 5
+ 11999 1
= 12000 11982
all 12001
spec 23 11882 1376
spec 12002 5 12003
spec 11998 1 12004
subst 11976 11990 11977 11995 12005
subst 11976 11977 11884 11989 12006
= 11525 13
= 11524 1
* 5 11540
* 17 11543
= 12011 1
+ 5 11882
spec 3423 11882 3424
* 5 2390
+ 9595 12015
* 17 2509
+ 9598 12017
= 12018 1
+ 5 12015
+ 17 12017
= 12021 25
= 12017 1
* 64 17
spec 10517 17 10518
* 59 17
* 69 122
= 12027 1025
refl 12026
law 12029
subst 12028 59 64 11623 12030
= 1 12027
spec 84 17 11628
subst 12032 12026 12015 12033 12030
subst 12023 12026 12024 12031 12034
subst 12023 12024 11882 12025 12035
refl 12020
law 12037
subst 12022 12015 11882 12036 12038
+ 1 12017
= 12018 12040
refl 12016
law 12042
subst 12041 9595 5 4165 12043
subst 12019 12020 12013 12039 12044
spec 9627 2390 9628
subst 12012 12016 12013 12045 12046
subst 12012 12013 11883 12014 12047
= 11524 70
refl 470
law 12050
subst 12049 469 11540 11758 12051
subst 12009 12010 11883 12048 12052
refl 471
law 12054
subst 12008 470 11883 12053 12055
subst 11973 11974 11884 12007 12056
refl 472
law 12058
subst 11972 471 11884 12057 12059
subst 11881 11885 11533 11971 12060
refl 473
law 12062
subst 11880 472 11533 12061 12063
subst 11528 11862 11799 11879 12064
subst 11528 11799 11534 11861 12065
subst 11528 11534 475 11798 12066
gen 12067
gen 12068
gen 12069
mp 479 11522 12070
intro 12071
* 6211 5
* 6842 1
s 12074
= 12073 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
= 58 262
imp 12083 89
all 12084
spec 7632 203 1376
spec 303 1 1376
mp 303 12086 12087
= 123 137
imp 12089 89
all 12090
imp 12091 89
imp 702 196
imp 7483 12093
spec 11179 17 11180
spec 12094 122 12095
+ 203 5
= 12097 17
spec 488 5 1376
+ 6 17
= 12100 1
+ 51 13
+ 178 5
= 1 12103
= 12103 1
+ 4484 5
= 12106 1
+ 51 18
= 12108 299
refl 11033
law 12110
subst 12109 8 13 3425 12111
+ 4484 1
+ 51 25
= 12113 12114
spec 11578 5 11579
spec 12115 1 12116
subst 12107 11033 12102 12112 12117
= 12103 13
= 178 1
+ 5 51
spec 3423 51 3424
= 1 4504
= 4504 1
s 2411
= 4509 203
refl 12125
law 12127
subst 12126 2411 5 2413 12128
addS 5 0
law 12130
subst 12124 12125 6 12129 12131
refl 12121
law 12133
subst 12123 12121 6 12132 12134
subst 12120 12121 9756 12122 12135
refl 7
law 12137
subst 12119 6 9756 12136 12138
subst 12105 11576 12102 12118 12139
subst 12104 7 12102 12140 12138
+ 299 5
spec 11578 1 11579
spec 11577 5 12143
= 12100 42
= 6 1
+ 1 51
spec 15 1 1376
spec 14 51 12148
= 1 12121
= 12121 1
+ 1 0
s 12152
= 12125 203
add0 1
law 12155
refl 12153
law 12157
subst 12154 12152 1 12156 12158
addS 1 0
law 12160
subst 12151 12153 203 12159 12161
refl 12147
law 12163
subst 12150 12147 203 12162 12164
subst 12146 12147 299 12149 12165
refl 12097
law 12167
subst 12145 203 299 12166 12168
subst 12101 12142 12102 12144 12169
subst 12101 12102 7 12141 12170
subst 12101 7 17 1376 12171
mp 12098 12099 12172
intro 12173
mp 490 12096 12174
mp 12092 12175 1376
mp 8944 12088 12176
* 7782 5
s 11445
= 12178 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
* 6211 1
* 6210 6210
* 6210 12188
s 12189
= 12187 12190
imp 12191 89
all 12192
= 299 6210
imp 12194 89
all 12195
imp 12196 89
spec 414 447 1376
= 299 635
imp 12199 89
all 12200
imp 12201 89
imp 312 12202
imp 9120 12203
spec 319 178 1376
spec 12204 262 12205
mp 9116 12206 9151
mp 7679 12207 1376
mp 12197 12198 12208
* 630 757
s 12210
* 12211 5
s 11430
= 12212 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
* 628 17
* 628 7781
* 12221 12222
+ 12223 5
* 7782 12224
= 12225 12179
imp 12226 89
all 12227
imp 12228 89
* 366 6210
* 1846 12230
+ 12231 1
spec 12218 12232 1376
* 6211 12232
* 6842 12231
s 12235
= 12234 12236
spec 12227 12231 1376
= 12225 1
* 6211 12231
+ 12240 12187
* 7782 12223
+ 12242 12178
= 12243 1
+ 12240 12190
* 7781 7781
* 7781 12246
s 12247
+ 12242 12248
= 12249 1
* 580 12231
s 12251
+ 12240 12252
* 6780 12223
s 12254
+ 12242 12255
= 12256 1
+ 6211 580
* 12258 12231
s 12259
+ 7782 6780
* 12261 12223
s 12262
* 1 12223
s 12264
= 12263 12265
= 1 6871
= 6871 1
+ 366 178
* 12269 579
s 12270
+ 628 366
* 12272 586
s 12273
= 12274 1
+ 6210 580
s 12276
= 1 12261
+ 7782 1
+ 7781 1
s 12280
= 12279 12281
spec 11 6210 1376
spec 12282 580 12283
refl 12258
law 12285
subst 12278 12258 12277 12284 12286
= 12274 203
* 12272 1
+ 638 371
= 12289 12290
+ 630 5
* 12292 1
+ 8382 59
= 12293 12294
all 12295
spec 80 366 1376
spec 12296 178 12297
spec 12291 579 12298
refl 12271
law 12300
subst 12288 12270 12276 12299 12301
subst 12275 12277 12258 12287 12302
s 2515
= 6871 12304
+ 366 17
s 12306
= 1 12272
addS 366 17
law 12309
refl 12269
law 12311
subst 12308 12269 12307 12310 12312
= 630 203
+ 628 122
= 1 12315
refl 12306
law 12317
subst 12316 12306 137 1376 12318
refl 628
law 12320
subst 12314 137 12306 12319 12321
subst 9767 12307 12269 12313 12322
refl 6842
law 12324
subst 12305 628 12269 12323 12325
subst 12268 12271 12258 12303 12326
subst 12267 6842 12258 12327 12325
refl 12260
law 12329
subst 12266 12258 6842 12328 12330
+ 12240 12251
s 12332
+ 12242 12254
s 12334
= 12335 203
= 1 12262
* 12261 1
* 7782 1
* 6780 1
+ 12339 12340
= 12338 12341
+ 12211 5
* 12343 1
* 12211 1
+ 12345 59
= 12344 12346
all 12347
spec 80 6211 1376
spec 12348 580 12349
spec 12342 12231 12350
refl 12259
law 12352
subst 12337 12259 12332 12351 12353
refl 12333
law 12355
subst 12336 12332 12259 12354 12356
addS 12240 12251
law 12358
subst 12257 12333 12260 12357 12359
subst 12257 12260 12236 12331 12360
+ 12242 203
= 12249 12362
= 1 12254
= 12254 1
* 178 1846
* 579 12230
* 12366 12367
* 586 12222
* 1 12369
= 12370 12247
* 366 12221
= 1 12372
= 12372 1
* 178 5
* 366 12375
* 366 17
* 628 12377
= 12378 638
refl 12376
law 12380
subst 12379 12375 579 1376 12381
+ 11886 2509
+ 2655 12383
+ 5 12384
= 1 12378
= 12378 1
+ 5 2655
* 4486 12388
* 4531 10210
= 12390 1
+ 12388 12383
+ 10210 1
+ 17 11595
= 12393 12394
spec 9503 2655 9504
spec 12395 12383 12396
* 51 12388
* 122 12388
+ 12398 12399
* 51 10210
* 137 10210
+ 12401 12402
= 12403 1
+ 12388 12399
+ 10210 12402
= 12406 12393
= 12402 1
+ 2509 11886
+ 1 5962
= 11563 12410
spec 15 2509 1376
spec 12411 11886 12412
* 122 2655
+ 158 12414
* 137 2275
+ 156 12416
= 12417 1
+ 2509 12414
+ 5962 12416
= 12420 11563
= 12416 1
* 5 416
* 17 4072
= 12424 70
refl 12423
law 12426
subst 12425 416 2275 10603 12427
* 2509 17
* 5962 1
* 17 1248
= 12430 12431
spec 2660 122 2661
spec 12432 17 12433
* 158 17
* 156 122
= 12436 1025
refl 12435
law 12438
subst 12437 158 2509 10931 12439
= 1 12436
* 156 1
* 137 70
= 12442 12443
spec 4434 5 4435
spec 12444 17 12445
subst 12441 12435 12414 12446 12439
subst 12422 12435 12429 12440 12447
subst 12422 12429 12423 12434 12448
subst 12422 12423 11886 12428 12449
refl 12419
law 12451
subst 12421 12414 11886 12450 12452
+ 1 12416
= 12417 12454
refl 12415
law 12456
subst 12455 158 2509 10931 12457
subst 12418 12419 12409 12453 12458
* 137 25
+ 156 1248
= 12460 12461
* 262 8
+ 1213 1215
= 12463 12464
all 12465
spec 74 122 1376
spec 12466 5 12467
spec 12462 2655 12468
subst 12408 12415 12409 12459 12469
subst 12408 12409 12383 12413 12470
refl 12405
law 12472
subst 12407 12399 12383 12471 12473
+ 1 12402
= 12403 12475
= 12401 1
* 51 2655
+ 228 12478
+ 5264 10977
= 12480 1
+ 5 12478
+ 17 10977
= 12483 25
spec 56 2655 1376
refl 12482
law 12486
subst 12484 12478 2655 12485 12487
+ 1 10977
= 12480 12489
refl 12479
law 12491
subst 12490 228 5 10991 12492
subst 12481 12482 12388 12488 12493
spec 10998 2655 11004
subst 12477 12479 12388 12494 12495
refl 12400
law 12497
subst 12476 12398 12388 12496 12498
subst 12404 12405 12392 12474 12499
spec 11098 12388 11099
subst 12391 12400 12392 12500 12501
subst 12391 12392 12385 12397 12502
* 4486 12375
* 4531 12377
= 12505 11096
= 12377 1
* 4484 5
* 4486 17
= 12509 1
+ 228 69
+ 5264 416
= 12512 1
+ 5 69
+ 17 416
= 12515 25
refl 12514
law 12517
subst 12516 69 2655 2667 12518
= 12512 11911
refl 12511
law 12521
subst 12520 228 5 10991 12522
subst 12513 12514 12388 12519 12523
= 11078 11081
spec 9760 17 9761
spec 12525 5 12526
subst 12510 12511 12388 12524 12527
= 12377 2390
refl 12375
law 12530
subst 12529 178 4484 4521 12531
subst 12507 12508 12388 12528 12532
refl 12504
law 12534
subst 12506 12375 12388 12533 12535
* 1 12377
= 12378 12537
subst 12538 366 4486 10577 12381
subst 12387 12504 12389 12536 12539
subst 12387 12389 12385 12503 12540
subst 12386 12376 12385 12541 12381
+ 5 2509
* 4484 12543
+ 17 5962
* 4486 12545
= 12546 1
+ 2655 11886
+ 12543 12548
+ 2275 11981
+ 12545 12550
= 12551 1
+ 2509 12548
+ 5 12553
+ 5962 12550
+ 17 12555
= 12556 25
= 12555 1
+ 2655 12409
+ 5962 11981
+ 2275 12560
= 12561 11595
refl 12559
law 12563
subst 12562 12409 12383 12413 12564
+ 5962 11595
+ 2275 11563
= 12566 12567
+ 864 8
+ 864 1
+ 5 12570
= 12569 12571
all 12572
spec 34 2509 1376
spec 12573 2655 12574
spec 12568 11886 12575
subst 12558 12559 12384 12565 12576
refl 12554
law 12578
subst 12557 12553 12384 12577 12579
+ 12545 1
+ 17 11563
= 12581 12582
spec 9503 2509 9504
spec 12583 12548 12584
subst 12552 12554 12385 12580 12585
* 51 12543
* 17 12543
+ 12587 12588
* 51 12545
* 122 12545
+ 12590 12591
= 12592 1
+ 12543 12588
+ 12545 12591
= 12595 12581
= 12591 1
+ 69 12017
* 122 5962
+ 416 12599
= 12600 1
+ 2655 12017
+ 2275 12599
= 12603 11595
= 12599 1
* 2655 122
spec 2659 122 2662
* 416 137
= 12608 3358
refl 12027
law 12610
subst 12609 69 2655 2667 12611
= 1 12608
spec 2674 122 2675
subst 12613 12027 12017 12614 12611
subst 12605 12027 12606 12612 12615
subst 12605 12606 11886 12607 12616
refl 12602
law 12618
subst 12604 12017 11886 12617 12619
+ 1 12599
= 12600 12621
refl 12598
law 12623
subst 12622 69 2655 2667 12624
subst 12601 12602 12548 12620 12625
* 122 25
+ 416 321
= 12627 12628
spec 10419 5 10420
spec 12629 2509 12630
subst 12597 12598 12548 12626 12631
refl 12594
law 12633
subst 12596 12588 12548 12632 12634
+ 1 12591
= 12592 12636
= 12590 1
+ 228 11690
* 51 5962
+ 5264 12640
= 12641 1
+ 5 11690
+ 17 12640
= 12644 25
spec 56 2509 1376
refl 12643
law 12647
subst 12645 11690 2509 12646 12648
+ 1 12640
= 12641 12650
refl 12639
law 12652
subst 12651 228 5 10991 12653
subst 12642 12643 12543 12649 12654
spec 10998 2509 11004
subst 12638 12639 12543 12655 12656
refl 12589
law 12658
subst 12637 12587 12543 12657 12659
subst 12593 12594 12549 12635 12660
spec 12525 12543 12526
subst 12547 12589 12549 12661 12662
subst 12547 12549 12385 12586 12663
* 4484 1846
* 4486 12221
= 12666 11078
= 12221 1
* 4486 5
* 4531 17
= 12670 1
+ 228 158
+ 5264 156
= 12673 1
+ 5 158
+ 17 156
= 12676 25
refl 12675
law 12678
subst 12677 158 2509 10931 12679
+ 1 156
= 12673 12681
refl 12672
law 12683
subst 12682 228 5 10991 12684
subst 12674 12675 12543 12680 12685
spec 11098 5 11099
subst 12671 12672 12543 12686 12687
= 12221 2390
refl 1846
law 12690
subst 12689 366 4486 10577 12691
subst 12668 12669 12543 12688 12692
refl 12665
law 12694
subst 12667 1846 12543 12693 12695
* 1 12221
= 12372 12697
refl 12366
law 12699
subst 12698 178 4484 4521 12700
subst 12374 12665 12544 12696 12701
subst 12374 12544 12385 12664 12702
subst 12374 12385 12376 12542 12703
subst 12374 12376 6210 12382 12704
subst 12373 12366 6210 12705 12700
* 7781 1
= 12707 12247
= 1 12369
= 12369 1
* 579 366
* 12711 6210
* 586 628
* 12713 7781
* 1 7781
= 12714 12715
spec 2516 366 2517
refl 12712
law 12718
subst 12716 12711 6210 12717 12719
= 1 12714
* 12713 1
* 586 638
= 12722 12723
spec 2544 366 2545
spec 12724 6210 12725
subst 12721 12712 12367 12726 12719
subst 12710 12712 12188 12720 12727
refl 12367
law 12729
subst 12709 12367 12188 12728 12730
refl 12189
law 12732
subst 12708 12188 12367 12731 12733
subst 12371 6210 12366 12706 12734
* 12221 1
* 6780 12736
* 12372 1333
= 12737 12738
* 6826 59
* 635 1438
= 12740 12741
all 12742
* 5178 59
* 998 70
= 12744 12745
all 12746
all 12747
spec 422 178 1376
spec 12748 579 12749
spec 12743 1846 12750
spec 12739 12230 12751
subst 12365 12368 12189 12735 12752
refl 12251
law 12754
subst 12364 12251 12189 12753 12755
refl 12245
law 12757
subst 12363 12189 12251 12756 12758
subst 12250 12253 12236 12361 12759
+ 12242 1
= 12243 12761
refl 12241
law 12763
subst 12762 12187 12190 1376 12764
subst 12244 12245 12236 12760 12765
+ 12223 1
* 7782 12767
+ 12242 12339
= 12768 12769
* 12211 8
+ 12212 12345
= 12771 12772
all 12773
spec 74 6211 1376
spec 12774 12231 12775
spec 12770 1 12776
subst 12239 12241 12236 12766 12777
mp 12237 12238 12778
intro 12779
mp 12229 12233 12780
intro 12781
mp 12220 1376 12782
intro 12783
gen 12784
mp 12193 12209 12785
intro 12786
dne 12787
mp 12186 1376 12788
intro 12789
gen 12790
mp 12085 12177 12791
intro 12792
dne 12793
mp 12082 1376 12794
intro 12795
gen 12796
mp 445 1376 12797
intro 12798
dne 12799
intro 12800
intro 12801
intro 12802
intro 12803
gen 12804
gen 12805
gen 12806
gen 12807
mp 468 12072 12808
intro 12809
* 4072 69
= 12811 1
* 122 83
* 122 69
* 137 12814
= 12815 1
* 122 10516
* 156 158
= 1 12818
spec 12444 70 12445
refl 418
law 12821
subst 12819 418 12817 12820 12822
= 12815 1248
= 12814 1
* 17 158
= 1 12826
= 12826 1
= 12826 70
refl 10516
law 12830
subst 12829 70 2390 2399 12831
subst 12828 12015 11882 12036 12832
subst 12827 10516 11882 12833 12831
* 17 64
= 12414 1
* 1 69
= 12423 59
refl 12837
law 12839
subst 12838 69 2655 2667 12840
* 2390 5
spec 2574 5 2575
* 70 5
= 12435 2390
refl 12844
law 12846
subst 12845 70 2390 2399 12847
= 1 12435
spec 2586 5 2592
subst 12849 12844 12835 12850 12847
subst 12836 12844 12842 12848 12851
subst 12836 12842 12837 12843 12852
subst 12836 12837 11882 12841 12853
= 12814 321
refl 83
law 12856
subst 12855 59 64 11623 12857
subst 12825 12835 11882 12854 12858
subst 12825 11882 10516 12834 12859
refl 12813
law 12861
subst 12824 83 10516 12860 12862
subst 12816 12817 418 12823 12863
spec 10911 59 10912
subst 12812 12813 418 12864 12865
gen 12866
gen 12867
gen 12868
gen 12869
mp 423 12810 12870
intro 12871
spec 405 1 1376
mp 312 12873 1376
* 178 1
* 17 11529
s 12876
= 12875 12877
imp 12878 89
all 12879
imp 12880 89
s 59
* 6 12882
= 12883 409
spec 12879 12882 1376
s 64
* 203 12886
* 1 1
* 1 12888
s 12889
= 12887 12890
subst 3852 5 203 1376 3854
* 6 5
s 12893
* 6457 12894
= 12895 1
+ 12888 12889
+ 12888 12897
+ 12888 12898
+ 1 12899
+ 1 12900
+ 1 12901
+ 51 12902
+ 51 12903
* 203 203
* 203 12905
s 12906
* 6 6
* 6 12908
s 12909
= 1 12910
= 12910 1
+ 12903 51
+ 407 408
+ 407 12914
+ 407 12915
+ 5 12916
+ 5 12917
+ 5 12918
+ 51 12919
+ 12920 51
= 12921 1
+ 12902 51
+ 51 12923
+ 12919 51
+ 51 12925
= 12926 299
= 12925 1
+ 51 12901
+ 1 12929
spec 11034 12901 11036
+ 12901 51
+ 1 12932
+ 12918 51
+ 5 12934
= 12935 8
= 12934 1
+ 51 12900
+ 1 12938
spec 11034 12900 11036
+ 12900 51
+ 1 12941
+ 12917 51
+ 5 12943
= 12944 8
= 12943 1
+ 51 12899
+ 1 12947
spec 11034 12899 11036
+ 12899 51
+ 1 12950
+ 12916 51
+ 5 12952
= 12953 8
= 12952 1
+ 51 12898
+ 12888 12956
+ 407 299
+ 407 1
+ 51 12959
= 12958 12960
+ 11529 8
+ 11529 1
+ 5 12963
= 12962 12964
all 12965
spec 34 12888 1376
spec 12966 51 12967
spec 12961 12898 12968
+ 12898 51
+ 12888 12970
+ 12915 51
+ 407 12972
= 12973 12959
= 12972 1
+ 51 12897
+ 12888 12976
spec 12961 12897 12968
+ 12897 51
+ 12888 12979
+ 12914 51
+ 407 12981
= 12982 12959
= 12981 1
+ 51 12889
+ 12888 12985
spec 12961 12889 12968
+ 12889 51
+ 12888 12988
+ 408 51
+ 407 12990
= 12991 12959
+ 408 1
+ 1 408
= 12993 12994
spec 15 12889 1376
spec 12995 51 12996
refl 12989
law 12998
subst 12992 12988 12985 12997 12999
+ 12914 1
+ 407 12993
= 13001 13002
+ 11529 5
+ 13004 1
= 13005 12962
all 13006
spec 23 12888 1376
spec 13007 12889 13008
spec 13003 51 13009
subst 12984 12989 12986 13000 13010
subst 12984 12986 12976 12987 13011
refl 12980
law 13013
subst 12983 12979 12976 13012 13014
+ 12915 1
+ 407 13001
= 13016 13017
spec 13007 12897 13008
spec 13018 51 13019
subst 12975 12980 12977 13015 13020
subst 12975 12977 12956 12978 13021
refl 12971
law 13023
subst 12974 12970 12956 13022 13024
+ 12916 1
+ 407 13016
= 13026 13027
spec 13007 12898 13008
spec 13028 51 13029
subst 12955 12971 12957 13025 13030
subst 12955 12957 12947 12969 13031
refl 12951
law 13033
subst 12954 12950 12947 13032 13034
+ 12917 1
+ 5 13026
= 13036 13037
spec 22 12899 9545
spec 13038 51 13039
subst 12946 12951 12948 13035 13040
subst 12946 12948 12938 12949 13041
refl 12942
law 13043
subst 12945 12941 12938 13042 13044
+ 12918 1
+ 5 13036
= 13046 13047
spec 22 12900 9545
spec 13048 51 13049
subst 12937 12942 12939 13045 13050
subst 12937 12939 12929 12940 13051
refl 12933
law 13053
subst 12936 12932 12929 13052 13054
+ 12919 1
+ 5 13046
= 13056 13057
spec 22 12901 9545
spec 13058 51 13059
subst 12928 12933 12930 13055 13060
subst 12928 12930 12903 12931 13061
refl 12924
law 13063
subst 12927 12923 12903 13062 13064
+ 12920 1
+ 51 13056
= 13066 13067
spec 11578 12902 11579
spec 13068 51 13069
subst 12922 12924 12904 13065 13070
s 12903
= 1 12921
+ 12903 0
s 13074
+ 12920 0
s 13076
= 13077 203
add0 12903
law 13079
refl 13075
law 13081
subst 13078 13074 12903 13080 13082
addS 12903 0
law 13084
subst 12922 13075 13072 13083 13085
refl 12913
law 13087
subst 13073 12913 13072 13086 13088
= 12910 203
= 12909 1
+ 1 12888
+ 1 13092
+ 51 13093
* 299 13094
+ 5 407
+ 5 13096
+ 51 13097
* 9756 13098
= 13099 1
+ 1 12898
+ 13094 13101
+ 5 12915
+ 13098 13103
= 13104 1
+ 13093 13101
+ 51 13106
+ 13097 13103
+ 51 13108
= 13109 299
= 13108 1
+ 13092 13101
+ 1 13112
+ 13096 13103
+ 5 13114
= 13115 8
= 13114 1
+ 12888 13101
+ 1 13118
+ 407 13103
+ 5 13120
= 13121 8
+ 407 8
+ 5 12959
= 13123 13124
spec 12966 1 12967
spec 13125 12898 13126
refl 13119
law 13128
subst 13122 13118 12900 13127 13129
+ 13096 1
= 13131 13124
spec 22 12888 9545
spec 13132 13101 13133
subst 13117 13119 12901 13130 13134
refl 13113
law 13136
subst 13116 13112 12901 13135 13137
+ 13097 1
+ 5 13131
= 13139 13140
spec 22 13092 9545
spec 13141 13101 13142
subst 13111 13113 12902 13138 13143
refl 13107
law 13145
subst 13110 13106 12902 13144 13146
+ 13098 1
+ 51 13139
= 13148 13149
spec 11578 13093 11579
spec 13150 13101 13151
subst 13105 13107 12903 13147 13152
* 51 13094
* 1 13094
+ 13154 13155
* 51 13098
* 5 13098
+ 13157 13158
= 13159 1
+ 13094 13155
+ 13098 13158
= 13162 13148
= 13158 1
* 1 13093
+ 52 13165
* 5 13097
+ 9595 13167
= 13168 1
+ 1 13165
+ 5 13167
= 13171 8
= 13167 1
* 1 13092
+ 12888 13174
* 5 13096
+ 407 13176
= 13177 12959
* 5 8
+ 407 59
= 13179 13180
spec 73 1 9648
spec 13181 12888 13182
refl 13175
law 13184
subst 13178 13174 12897 13183 13185
spec 13181 13092 13182
subst 13173 13175 12898 13186 13187
refl 13170
law 13189
subst 13172 13165 12898 13188 13190
+ 1 13167
= 13168 13192
refl 13166
law 13194
subst 13193 52 1 9656 13195
subst 13169 13170 13101 13191 13196
spec 9663 13093 9664
subst 13164 13166 13101 13197 13198
refl 13161
law 13200
subst 13163 13155 13101 13199 13201
+ 1 13158
= 13159 13203
= 13157 1
* 51 13093
+ 11687 13206
* 51 13097
+ 11687 13208
= 13209 1
+ 51 13206
+ 51 13208
= 13212 299
= 13208 1
* 51 13092
+ 55 13215
* 51 13096
+ 228 13217
= 13218 1
+ 1 13215
+ 5 13217
= 13221 8
= 13217 1
* 51 12888
+ 55 13224
* 51 407
+ 228 13226
= 13227 1
+ 1 13224
+ 5 13226
= 13230 8
spec 56 12888 1376
refl 13229
law 13233
subst 13231 13224 12888 13232 13234
+ 1 13226
= 13227 13236
refl 13225
law 13238
subst 13237 55 1 10136 13239
subst 13228 13229 13092 13235 13240
spec 11002 1 11003
spec 11001 12888 13242
subst 13223 13225 13092 13241 13243
refl 13220
law 13245
subst 13222 13215 13092 13244 13246
+ 1 13217
= 13218 13248
refl 13216
law 13250
subst 13249 55 1 10136 13251
subst 13219 13220 13093 13247 13252
spec 11001 13092 13242
subst 13214 13216 13093 13253 13254
refl 13211
law 13256
subst 13213 13206 13093 13255 13257
+ 1 13208
= 13209 13259
refl 13207
law 13261
subst 13260 11687 51 11702 13262
subst 13210 13211 13094 13258 13263
spec 11709 13093 11710
subst 13205 13207 13094 13264 13265
refl 13156
law 13267
subst 13204 13154 13094 13266 13268
subst 13160 13161 13102 13202 13269
spec 9760 1 9761
spec 9759 13094 13271
subst 13100 13156 13102 13270 13272
subst 13100 13102 12903 13153 13273
* 299 12905
* 9756 12908
= 13276 9757
= 12908 1
* 299 299
* 9756 9756
= 13280 1
+ 299 13092
spec 11577 13092 12143
* 1 299
+ 11707 13284
* 51 9756
* 5 9756
+ 13286 13287
= 13288 1
+ 299 13284
+ 9756 13287
= 13291 11576
= 13287 1
+ 52 12888
+ 9595 407
+ 1 407
= 13295 13296
refl 13294
law 13298
subst 13297 52 1 9656 13299
spec 9663 1 9664
subst 13293 13294 13092 13300 13301
refl 13290
law 13303
subst 13292 13284 13092 13302 13304
+ 1 13287
= 13288 13306
= 13286 1
+ 11687 228
= 13309 1
+ 51 55
+ 51 228
= 13312 299
refl 13311
law 13314
subst 13313 55 1 10136 13315
+ 1 228
= 13309 13317
refl 11708
law 13319
subst 13318 11687 51 11702 13320
subst 13310 13311 299 13316 13321
spec 11709 1 11710
subst 13308 11708 299 13322 13323
refl 13285
law 13325
subst 13307 11707 299 13324 13326
subst 13289 13290 13282 13305 13327
spec 9759 299 13271
subst 13281 13285 13282 13328 13329
subst 13281 13282 13094 13283 13330
* 299 203
* 9756 6
= 13333 9757
refl 13332
law 13335
subst 13334 203 299 12166 13336
* 1 6
= 12908 13338
refl 12905
law 13340
subst 13339 203 299 12166 13341
subst 13278 13332 13279 13337 13342
subst 13278 13279 13094 13331 13343
refl 13275
law 13345
subst 13277 12905 13094 13344 13346
* 1 12908
= 12909 13348
refl 12906
law 13350
subst 13349 203 299 12166 13351
subst 13091 13275 13095 13347 13352
subst 13091 13095 12903 13274 13353
refl 12907
law 13355
subst 13090 12906 12903 13354 13356
subst 12912 13072 12913 13089 13357
subst 12912 12913 12904 13071 13358
subst 12911 12907 12904 13359 13356
+ 51 299
+ 51 13092
* 13361 13362
+ 51 9756
+ 51 13096
* 13364 13365
= 13366 1
+ 1 13101
+ 51 13368
+ 13362 13369
+ 5 13103
+ 51 13371
+ 13365 13372
= 13373 1
+ 13092 13369
+ 51 13375
+ 13096 13372
+ 51 13377
= 13378 299
= 13377 1
+ 12888 13369
+ 1 13381
+ 407 13372
+ 5 13383
= 13384 8
= 13383 1
+ 12888 13368
+ 51 13387
+ 407 13371
+ 51 13389
= 13390 299
= 13389 1
spec 13125 13101 13126
subst 13392 13119 12901 13130 13393
refl 13388
law 13395
subst 13391 13387 12901 13394 13396
spec 12961 13368 12968
subst 13386 13388 12929 13397 13398
refl 13382
law 13400
subst 13385 13381 12929 13399 13401
spec 13132 13369 13133
subst 13380 13382 12930 13402 13403
subst 13380 12930 12903 12931 13404
refl 13376
law 13406
subst 13379 13375 12903 13405 13407
+ 13365 1
+ 51 13131
= 13409 13410
spec 11578 13092 11579
spec 13411 13369 13412
subst 13374 13376 12904 13408 13413
* 51 13362
* 299 13362
+ 13415 13416
* 51 13365
* 9756 13365
+ 13418 13419
= 13420 1
+ 13362 13416
+ 13365 13419
= 13423 13409
= 13419 1
+ 1 12897
+ 13362 13426
+ 5 12914
+ 13365 13428
= 13429 1
+ 13092 13426
+ 51 13431
+ 13096 13428
+ 51 13433
= 13434 299
= 13433 1
+ 12888 13426
+ 1 13437
+ 407 13428
+ 5 13439
= 13440 8
spec 13125 12897 13126
refl 13438
law 13443
subst 13441 13437 13101 13442 13444
spec 13132 13426 13133
subst 13436 13438 13368 13445 13446
refl 13432
law 13448
subst 13435 13431 13368 13447 13449
spec 13411 13426 13412
subst 13430 13432 13369 13450 13451
* 1 13362
+ 13415 13453
* 5 13365
+ 13418 13455
= 13456 1
+ 13362 13453
+ 13365 13455
= 13459 13409
= 13455 1
+ 52 13174
+ 9595 13176
= 13463 1
+ 1 13174
+ 5 13176
= 13466 8
refl 13465
law 13468
subst 13467 13174 12897 13183 13469
+ 1 13176
= 13463 13471
refl 13462
law 13473
subst 13472 52 1 9656 13474
subst 13464 13465 13426 13470 13475
spec 9663 13092 9664
subst 13461 13462 13426 13476 13477
refl 13458
law 13479
subst 13460 13453 13426 13478 13480
+ 1 13455
= 13456 13482
= 13418 1
+ 11687 13215
+ 11687 13217
= 13486 1
+ 51 13215
+ 51 13217
= 13489 299
refl 13488
law 13491
subst 13490 13215 13092 13244 13492
= 13486 13248
refl 13485
law 13495
subst 13494 11687 51 11702 13496
subst 13487 13488 13362 13493 13497
spec 11709 13092 11710
subst 13484 13485 13362 13498 13499
refl 13454
law 13501
subst 13483 13415 13362 13500 13502
subst 13457 13458 13427 13481 13503
spec 9759 13362 13271
subst 13425 13454 13427 13504 13505
subst 13425 13427 13369 13452 13506
refl 13422
law 13508
subst 13424 13416 13369 13507 13509
+ 1 13419
= 13420 13511
refl 13417
law 13513
subst 13512 13415 13362 13500 13514
subst 13421 13422 13370 13510 13515
* 13364 1
+ 55 9757
= 13517 13518
spec 9760 299 9761
spec 13519 13362 13520
subst 13367 13417 13370 13516 13521
subst 13367 13370 12904 13414 13522
* 203 1
s 13524
* 13361 13525
* 13364 12894
= 13527 13517
= 12894 1
+ 13092 51
+ 13096 51
= 13531 1
+ 51 12888
+ 1 13533
spec 11034 12888 11036
+ 12888 51
+ 1 13536
+ 407 51
+ 5 13538
= 13539 8
= 12959 13296
spec 15 12888 1376
spec 13541 51 13542
refl 13537
law 13544
subst 13540 13536 13533 13543 13545
spec 13132 51 13133
subst 13532 13537 13534 13546 13547
subst 13532 13534 13362 13535 13548
s 13092
= 1 13531
+ 13092 0
s 13552
+ 13096 0
s 13554
= 13555 203
add0 13092
law 13557
refl 13553
law 13559
subst 13556 13552 13092 13558 13560
addS 13092 0
law 13562
subst 13532 13553 13550 13561 13563
refl 13530
law 13565
subst 13551 13530 13550 13564 13566
= 12894 203
= 12893 1
* 299 1
* 9756 5
= 13571 1
+ 55 12888
+ 228 407
= 13574 13296
refl 13573
law 13576
subst 13575 55 1 10136 13577
spec 9759 1 13271
subst 13572 13573 13092 13578 13579
= 12893 64
refl 13524
law 13582
subst 13581 203 299 12166 13583
subst 13569 13570 13092 13580 13584
refl 13525
law 13586
subst 13568 13524 13092 13585 13587
subst 13529 13550 13530 13567 13588
subst 13529 13530 13362 13549 13589
refl 13526
law 13591
subst 13528 13525 13362 13590 13592
* 1 12894
= 12895 13594
s 203
= 6457 1
+ 299 51
+ 9756 51
= 13599 1
+ 51 12147
+ 51 12121
= 13602 299
refl 13601
law 13604
subst 13603 12147 299 12149 13605
spec 11577 51 12143
subst 13600 13601 13361 13606 13607
s 299
= 1 13599
+ 299 0
s 13611
+ 9756 0
s 13613
= 13614 203
add0 299
law 13616
refl 13612
law 13618
subst 13615 13611 299 13617 13619
addS 299 0
law 13621
subst 13600 13612 13609 13620 13622
refl 13598
law 13624
subst 13610 13598 13609 13623 13625
= 6457 203
refl 13596
law 13628
subst 13627 203 299 12166 13629
subst 13597 13609 13598 13626 13630
subst 13597 13598 13361 13608 13631
* 13596 13525
refl 13633
law 13634
subst 13595 13596 13361 13632 13635
subst 12896 13526 13363 13593 13636
subst 12896 13363 12904 13523 13637
subst 12896 12904 12907 13360 13638
subst 12891 203 5 12892 13639
mp 12884 12885 13640
intro 13641
mp 12881 1376 13642
intro 13643
gen 13644
mp 206 12874 13645
intro 13646
dne 13647
intro 13648
gen 13649
mp 415 12872 13650
intro 13651
spec 208 1 1376
imp 312 3944
spec 199 0 1376
spec 13654 1 13655
mp 312 13656 1376
mp 3943 13657 3876
intro 13658
mp 202 13653 13659
intro 13660
gen 13661
mp 406 13652 13662
intro 13663
imp 393 89
all 13665
= 8175 17
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 683 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
* 203 5
spec 383 13677 1376
spec 13676 17 13678
imp 691 89
all 13680
imp 13681 89
spec 13680 1 1376
imp 8182 691
* 448 1
+ 13685 5
= 13686 579
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 5927 13691
imp 13692 89
imp 13693 5936
all 13694
= 386 586
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 252 13700
imp 13701 89
= 586 254
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 252 13707
imp 13708 89
imp 13702 13709
all 13710
all 13711
spec 397 122 1376
spec 13712 17 13713
spec 13695 5 13714
spec 13684 1 13715
mp 393 13716 1376
mp 261 13683 13717
intro 13718
mp 13682 1376 13719
intro 13720
gen 13721
mp 13666 13679 13722
intro 13723
dne 13724
gen 13725
gen 13726
gen 13727
mp 404 13664 13728
intro 13729
mp 392 1376 8321
intro 13731
dne 13732
mp 252 1376 13733
mp 390 1376 1376
intro 13735
intro 13736
mp 392 1376 13737
intro 13738
dne 13739
spec 531 1 1376
= 262 1
= 1 8334
subst 13743 386 137 1376 8345
subst 13742 386 254 8346 13744
mp 255 13741 13745
intro 13746
mp 533 1376 13747
intro 13748
gen 13749
mp 389 13740 13750
intro 13751
dne 13752
mp 258 13734 13753
intro 13754
intro 13755
gen 13756
gen 13757
gen 13758
gen 13759
mp 398 13730 13760
intro 13761
= 372 178
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 370 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 382 13772
all 13773
= 7 178
imp 13775 89
all 13776
imp 13777 89
+ 12875 5
= 13779 0
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 13778 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
ind 382
+ 58 0
= 13791 0
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 303 13796
imp 13797 89
spec 13787 0 1376
mp 303 1376 12087
* 203 0
+ 13801 0
= 13802 0
spec 13793 0 1376
* 6 0
+ 13805 0
= 13806 1
mul0 203
law 13808
add0 13801
law 13810
subst 13807 13801 0 13809 13811
mp 13803 13804 13812
intro 13813
mp 13795 13800 13814
intro 13815
mp 13798 13799 13816
intro 13817
mp 13789 13790 13818
+ 638 5
= 13820 366
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 11201 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
mp 376 1376 1376
intro 13831
intro 13832
mp 378 1376 13833
intro 13834
dne 13835
+ 8382 5
= 13837 628
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 11288 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
= 6 366
imp 13848 89
= 6150 628
imp 13850 89
all 13851
imp 13852 89
+ 638 178
= 13854 366
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13853 13859
imp 13860 89
spec 13845 6 1376
imp 12120 89
= 6155 5
imp 13864 89
all 13865
imp 13866 89
imp 13863 13867
imp 5375 13868
spec 220 6 1376
spec 13869 366 13870
mp 7504 13871 1376
mp 13849 13872 1376
mp 13853 1376 13873
+ 371 6
= 13875 178
spec 13856 1 1376
+ 635 178
= 13878 1
s 372
s 8367
= 13881 203
refl 13880
law 13883
subst 13882 372 17 1376 13884
addS 371 5
law 13886
subst 13879 13880 178 13885 13887
mp 13876 13877 13888
intro 13889
mp 13858 13874 13890
intro 13891
mp 13861 13862 13892
intro 13893
mp 13847 1376 13894
intro 13895
+ 638 0
= 13897 366
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 9120 13902
imp 13903 89
spec 13845 0 1376
spec 303 122 1376
mp 9120 1376 13906
* 366 203
+ 13908 0
= 13909 178
spec 13899 203 1376
+ 8805 0
= 13912 1
+ 371 366
= 8646 1
+ 64 1
+ 64 178
= 13916 13917
= 1 628
= 1 178
refl 6
law 13921
subst 13920 6 366 1376 13922
refl 366
law 13924
subst 13919 366 6 13923 13925
+ 58 6
refl 13927
law 13928
subst 13918 6 366 13926 13929
subst 13915 13875 178 13888 13930
mulS 366 1
law 13932
add0 13908
law 13934
subst 13913 13908 13914 13933 13935
subst 13913 13914 178 13931 13936
mp 13910 13911 13937
intro 13938
mp 13901 13907 13939
intro 13940
mp 13904 13905 13941
intro 13942
mp 13847 1376 13943
intro 13944
mp 13849 13896 13945
intro 13946
dne 13947
mp 13847 1376 13948
intro 13949
gen 13950
mp 375 13836 13951
intro 13952
dne 13953
intro 13954
mp 378 1376 8536
intro 13956
dne 13957
mp 370 13955 13958
mp 13830 1376 13959
intro 13960
gen 13961
mp 381 1376 13962
intro 13963
dne 13964
intro 13965
gen 13966
mp 13774 13819 13967
gen 13968
mp 384 13762 13969
intro 13970
= 8 366
imp 13972 89
all 13973
imp 13974 89
imp 13975 351
imp 312 13976
all 13977
imp 13978 355
imp 13979 89
imp 13980 89
imp 312 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 363 13986
all 13987
imp 1180 351
imp 312 13989
all 13990
imp 13991 210
imp 13992 89
imp 13993 89
imp 312 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
ind 363
= 59 178
imp 14001 89
all 14002
imp 14003 89
imp 1180 14004
imp 312 14005
all 14006
imp 112 89
imp 14007 14008
imp 14009 89
imp 14010 89
imp 303 14011
imp 14012 89
spec 13997 203 1376
= 299 0
imp 14015 89
all 14016
imp 14017 89
spec 191 0 1376
imp 118 312
imp 308 14020
all 14021
spec 135 51 1376
spec 14022 1 14023
spec 14021 0 14024
mp 312 14025 1376
mp 1180 14026 1376
mp 14018 14019 14027
intro 14028
dne 14029
intro 14030
intro 14031
gen 14032
mp 14007 1376 14033
mp 112 14034 8157
intro 14035
mp 14010 13800 14036
intro 14037
mp 14013 14014 14038
intro 14039
mp 13999 14000 14040
= 8 628
imp 14042 89
all 14043
imp 14044 89
imp 14045 351
imp 312 14046
all 14047
imp 702 89
imp 14048 14049
imp 14050 89
imp 14051 89
imp 312 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
* 5 178
= 299 14058
imp 14059 89
all 14060
imp 14061 89
* 17 366
= 59 14063
imp 14064 89
all 14065
imp 14066 89
imp 13975 14067
imp 312 14068
all 14069
= 123 14058
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 14070 14075
imp 14076 89
imp 14077 89
imp 14062 14078
imp 14079 89
spec 14055 13338 1376
= 299 178
imp 14082 89
all 14083
imp 14084 89
spec 319 1 1376
spec 318 6 14086
mp 312 14087 1376
spec 303 5 1376
mp 14085 14088 14089
mp 14062 1376 14090
imp 13920 89
= 70 158
imp 14093 89
all 14094
imp 14095 89
imp 2310 14096
spec 331 5 2351
spec 14097 178 14098
imp 431 483
imp 312 14100
spec 14101 1 1376
mp 312 14102 1376
spec 334 17 11411
spec 219 178 8902
mp 13975 14105 1376
mp 14092 14106 1376
mp 370 14104 14107
mp 347 14103 14108
mp 351 14099 14109
mp 14067 1376 14110
intro 14111
= 64 14058
spec 14065 5 1376
= 2390 14063
subst 3851 1 178 1376 3867
* 1 366
= 371 14117
spec 66 178 1376
spec 14118 5 14119
subst 14115 178 1 14116 14120
mp 14113 14114 14121
intro 14122
mp 14067 1376 14123
intro 14124
mp 14092 14112 14125
intro 14126
dne 14127
intro 14128
intro 14129
gen 14130
mp 14070 1376 14131
= 8 14058
imp 14133 89
all 14134
imp 14135 89
spec 3932 1 3933
spec 9063 13338 14137
mp 131 14138 1376
spec 342 1 1376
spec 341 6 14140
mp 14085 14141 14089
mp 14136 14139 14142
mp 14074 14132 14143
intro 14144
mp 14077 14091 14145
intro 14146
mp 14080 14081 14147
intro 14148
intro 14149
mp 131 1376 1376
intro 14151
intro 14152
mp 356 1376 14153
intro 14154
dne 14155
mp 131 14150 14156
intro 14157
mp 354 1376 1376
intro 14159
intro 14160
mp 356 1376 14161
intro 14162
dne 14163
mp 354 14158 14164
intro 14165
mp 357 1376 1376
intro 14167
intro 14168
mp 359 1376 14169
intro 14170
dne 14171
mp 357 14166 14172
intro 14173
mp 359 1376 7461
intro 14175
dne 14176
mp 312 14174 14177
intro 14178
mp 360 14179 1376
mp 14057 1376 14180
intro 14181
gen 14182
mp 362 1376 14183
intro 14184
dne 14185
intro 14186
gen 14187
mp 13988 14041 14188
gen 14189
mp 365 13971 14190
intro 14191
+ 9598 1
= 14193 69
imp 14194 89
all 14195
imp 14196 89
= 25 9598
imp 14198 89
all 14199
imp 14200 89
= 123 10406
imp 14202 89
all 14203
imp 14204 89
+ 10406 1
= 14206 5
imp 14207 89
all 14208
imp 14209 89
imp 14210 131
imp 14205 14211
spec 9064 9595 9065
spec 14212 59 14213
= 5 9595
spec 8905 9595 8906
= 1 9598
refl 9595
law 14218
subst 14217 9595 5 4165 14219
mp 14215 14216 14220
mp 14201 14214 14221
= 14206 158
imp 14223 89
all 14224
imp 14225 89
imp 312 14226
imp 11223 14227
= 157 1246
imp 14229 89
all 14230
imp 14231 89
imp 118 14232
imp 9112 14233
all 14234
= 2641 122
imp 14236 89
all 14237
imp 14238 89
= 3631 158
imp 14240 89
all 14241
imp 14242 89
imp 118 14243
imp 14239 14244
all 14245
all 14246
spec 167 5 1376
spec 14247 5 14248
spec 14235 51 14249
spec 14228 1 14250
mp 7496 14251 7498
mp 312 14252 1376
mp 14197 14222 14253
intro 14254
gen 14255
gen 14256
mp 343 14192 14257
intro 14258
+ 4504 1
= 14260 12121
imp 14261 89
all 14262
imp 14263 89
= 3469 18
imp 14265 89
all 14266
imp 14267 89
imp 14268 9061
all 14269
spec 176 5 1376
spec 14270 1 14271
spec 174 51 14272
= 179 12121
imp 14274 89
all 14275
imp 14276 89
= 14260 178
imp 14278 89
all 14279
imp 14280 89
+ 4506 1
= 14282 366
imp 14283 89
all 14284
imp 14285 89
= 14282 5
imp 14287 89
all 14288
imp 14289 89
imp 5375 14290
imp 14286 14291
+ 4543 1
= 14293 17
imp 14294 89
all 14295
imp 14296 89
= 14293 5
imp 14298 89
all 14299
imp 14300 89
imp 118 14301
imp 14297 14302
all 14303
spec 135 12121 1376
spec 14304 6 14305
spec 14292 12147 14306
= 12121 6
imp 12124 14290
spec 120 12121 1376
spec 14309 6 14310
subst 13920 6 9756 12136 13922
subst 12124 9756 6 14312 12122
mp 14308 14311 14313
mp 14281 14307 14314
= 7 12121
imp 14316 89
all 14317
imp 14318 89
= 732 178
imp 14320 89
all 14321
imp 14322 89
imp 196 5375
imp 14323 14324
spec 5388 203 5389
spec 14325 12147 14326
mp 183 14327 1376
= 203 12147
imp 12146 196
spec 120 203 1376
spec 14330 12147 14331
subst 12150 12147 299 12149 12164
subst 12146 299 12147 14333 12166
mp 14329 14332 14334
mp 14319 14328 14335
mp 14277 14315 14336
mp 14264 14273 14337
intro 14338
gen 14339
gen 14340
mp 336 14259 14341
intro 14342
= 1248 416
imp 14344 89
all 14345
imp 14346 89
* 122 64
= 14348 69
spec 14345 64 1376
* 137 2655
= 14351 1
* 321 5
* 1246 17
= 14354 2390
refl 14353
law 14356
subst 14355 321 17 1376 14357
= 1 14354
spec 2589 5 4436
subst 14359 14353 14348 14360 14357
subst 14352 14353 69 14358 14361
mp 14349 14350 14362
intro 14363
mp 14347 1376 14364
intro 14365
gen 14366
mp 324 1376 14367
intro 14368
dne 14369
intro 14370
gen 14371
gen 14372
gen 14373
mp 333 14343 14374
intro 14375
+ 11687 1
= 14377 69
imp 14378 89
all 14379
imp 14380 89
= 299 11687
imp 14382 89
all 14383
imp 14384 89
= 14377 5
imp 14386 89
all 14387
imp 14388 89
imp 14389 312
imp 14385 14390
spec 14022 11687 14023
spec 14391 59 14392
= 51 11687
= 51 1
imp 14395 312
spec 120 51 1376
spec 14396 11687 14397
= 1 11687
refl 11687
law 14400
subst 14399 11687 51 11702 14401
mp 14394 14398 14402
mp 14385 14393 14403
= 14377 158
imp 14405 89
all 14406
imp 14407 89
imp 312 14408
imp 560 14409
= 9131 1246
imp 14411 89
all 14412
imp 14413 89
imp 118 14414
imp 427 14415
all 14416
spec 9146 5 9147
spec 14417 51 14418
spec 14410 1 14419
mp 308 14420 1376
mp 312 14421 1376
mp 14381 14404 14422
intro 14423
intro 14424
gen 14425
gen 14426
mp 320 14376 14427
intro 14428
imp 107 303
spec 185 0 1376
spec 14430 1 14431
mp 107 14432 3816
gen 14433
mp 304 14429 14434
intro 14435
= 51 235
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 233 14441
imp 14442 89
= 51 254
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 252 14448
imp 14449 89
s 4420
+ 14451 1
= 14452 268
imp 14453 89
all 14454
imp 14455 89
+ 273 4420
= 51 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14456 14462
imp 14463 89
imp 14450 14464
imp 246 14465
all 14466
all 14467
imp 14443 89
imp 14468 14469
imp 14470 89
imp 14471 89
imp 14443 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
spec 295 51 1376
s 11687
= 227 14479
imp 14480 89
all 14481
imp 14482 89
* 1 14479
+ 14484 51
= 51 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14483 14490
imp 14491 89
* 178 51
s 14493
= 7 14494
imp 14495 89
all 14496
imp 14497 89
* 1 14494
+ 14499 5
= 51 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14498 14505
imp 14506 89
s 2509
+ 14508 1
* 266 51
s 14510
= 14509 14511
imp 14512 89
all 14513
imp 14514 89
* 1 14511
+ 14516 2509
= 51 14517
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 14515 14522
imp 14523 89
imp 14507 14524
imp 246 14525
all 14526
all 14527
imp 14492 89
imp 14528 14529
imp 14530 89
imp 14531 89
imp 14492 14532
imp 14533 89
spec 14475 51 1376
+ 226 0
= 14536 14479
spec 14481 0 1376
= 14536 1
+ 51 51
= 1 14479
= 14479 1
= 1 14540
= 14540 1
+ 51 0
s 14545
= 14546 203
add0 51
law 14548
refl 14546
law 14550
subst 14547 14545 51 14549 14551
addS 51 0
law 14553
subst 14544 14546 226 14552 14554
refl 14540
law 14556
subst 14543 14540 226 14555 14557
= 14479 203
refl 14479
law 14560
subst 14559 11687 51 11702 14561
subst 14542 226 14540 14558 14562
subst 14541 14479 14540 14563 14561
+ 14540 0
add0 14540
law 14566
= 14536 12152
refl 14536
law 14569
subst 14568 226 14540 14558 14570
subst 14539 14565 14540 14567 14571
subst 14539 14540 14479 14564 14572
mp 14537 14538 14573
intro 14574
mp 14483 1376 14575
* 0 14479
+ 14577 51
= 51 14578
spec 14487 0 1376
= 1 14578
= 14578 1
+ 0 51
spec 3 51 1376
= 14578 12147
= 14577 1
* 0 14540
spec 49 14540 1376
= 14577 48
refl 14577
law 14590
subst 14589 14479 14540 14563 14591
subst 14586 14587 0 14588 14592
refl 14578
law 14594
subst 14585 14577 0 14593 14595
subst 14582 14583 51 14584 14596
subst 14581 14578 51 14597 14595
mp 14579 14580 14598
intro 14599
mp 14489 14576 14600
intro 14601
mp 14492 1376 14602
mp 14528 1376 7560
mp 14492 14604 14602
intro 14605
mp 14531 14603 14606
intro 14607
mp 14534 14535 14608
intro 14609
mp 14477 14478 14610
intro 14611
gen 14612
mp 298 14436 14613
intro 14614
spec 5388 1 5389
spec 11178 5 14616
spec 6438 1 6439
mp 118 14618 1376
mp 197 14619 1376
mp 196 14617 14620
mp 214 14621 1376
mp 7541 7542 14622
intro 14623
dne 14624
intro 14625
intro 14626
gen 14627
gen 14628
mp 225 14615 14629
intro 14630
mp 202 13653 1376
= 629 122
imp 14633 89
all 14634
imp 14635 89
spec 14634 1 1376
+ 628 5
= 14638 1
= 1 143
refl 145
law 14641
subst 14640 145 17 1376 14642
subst 3450 17 145 14643 3452
= 14638 138
+ 51 2958
+ 122 203
+ 137 6
= 1 14648
= 14648 1
+ 137 9756
= 14651 1
+ 51 3310
= 14653 299
spec 2503 1 2504
refl 4534
law 14656
subst 14654 123 2958 14655 14657
+ 137 299
+ 51 138
= 14659 14660
spec 9995 51 9996
spec 14661 1 14662
subst 14652 4534 14646 14658 14663
= 14648 138
refl 14647
law 14666
subst 14665 203 299 12166 14667
subst 14650 4533 14646 14664 14668
subst 14649 14647 14646 14669 14667
+ 4486 1
+ 4531 5
= 14672 1
+ 4531 1
= 14674 14660
spec 11578 122 11579
spec 14675 1 14676
subst 14673 4534 14646 14658 14677
= 14638 13
refl 732
law 14680
subst 14679 366 4486 10577 14681
subst 14639 14671 14646 14678 14682
subst 14639 14646 14647 14670 14683
subst 14645 203 5 12892 14684
subst 14639 145 17 14644 14685
mp 11173 14637 14686
intro 14687
mp 14636 1376 14688
intro 14689
gen 14690
mp 206 14632 14691
intro 14692
dne 14693
mp 11176 1376 14694
intro 14695
= 122 123
subst 14697 0 1 3876 4205
subst 5671 25 5 1376 14698
mp 37 1376 14699
intro 14700
dne 14701
mp 11176 1376 14702
intro 14703
mp 202 14696 14704
intro 14705
dne 14706
mp 11176 1376 14707
intro 14708
gen 14709
mp 117 1376 14710
intro 14711
dne 14712
intro 14713
intro 14714
gen 14715
gen 14716
mp 221 14631 14717
intro 14718
imp 196 89
= 8 178
imp 14721 89
all 14722
imp 14723 89
imp 14720 14724
all 14725
imp 216 14726
all 14727
imp 107 89
imp 14729 1180
all 14730
ind 216
mp 107 1376 3816
intro 14733
dne 14734
intro 14735
gen 14736
mp 14731 14732 14737
= 25 366
imp 14739 89
all 14740
imp 14741 89
spec 185 1 1376
spec 184 17 14743
imp 14049 431
spec 14745 1 1376
= 629 6
imp 14747 89
all 14748
imp 14749 89
imp 702 14750
spec 185 17 1376
spec 14751 1 14752
mp 131 14753 1376
subst 5385 203 5 12892 14754
mp 11176 1376 14755
intro 14756
mp 355 14746 14757
mp 347 14744 14758
subst 14045 203 5 12892 14759
mp 14742 1376 14760
intro 14761
gen 14762
mp 206 14632 14763
intro 14764
dne 14765
mp 14724 1376 14766
intro 14767
spec 107 6 1376
subst 13975 0 1 3876 14769
mp 14724 1376 14770
intro 14771
mp 202 14768 14772
intro 14773
dne 14774
intro 14775
gen 14776
intro 14777
gen 14778
mp 14728 14738 14779
mp 217 14719 14780
intro 14781
= 203 0
imp 14783 89
= 6 203
imp 14785 89
all 14786
imp 14787 89
imp 14784 14788
imp 208 14789
all 14790
= 0 0
imp 14792 89
= 0 203
imp 14794 89
all 14795
imp 14796 89
imp 14793 14797
ind 208
mp 14792 1376 3951
intro 14800
dne 14801
intro 14802
mp 14798 14799 14803
= 203 203
spec 14786 1 1376
refl 203
law 14807
mp 14805 14806 14808
intro 14809
intro 14810
intro 14811
gen 14812
mp 14791 14804 14813
mp 209 14782 14814
intro 14815
mp 196 14617 1376
spec 120 1 1376
spec 119 5 14818
subst 3852 5 1 1376 3854
mp 3851 14819 14820
mp 214 14817 14821
mp 7541 7542 14822
intro 14823
intro 14824
gen 14825
gen 14826
mp 200 14816 14827
intro 14828
nz 1
law 14830
+ 5 203
= 14832 2411
+ 1 6
= 14834 12152
= 6 0
imp 14835 14836
+ 1 178
= 14838 13
= 178 5
imp 14839 14840
all 14841
spec 46 203 1376
spec 14842 0 14843
spec 14837 5 14844
+ 17 6
= 14846 1
= 1 4198
refl 2411
law 14849
subst 14848 2411 5 2413 14850
subst 12105 5 2411 14851 1376
+ 17 9756
= 14853 1
+ 17 299
= 14855 12114
spec 9839 51 9840
spec 14856 1 14857
subst 14854 11033 12102 12112 14858
= 14846 25
refl 14832
law 14861
subst 14860 203 299 12166 14862
subst 14847 11032 12102 14859 14863
subst 14847 12102 7 12141 14864
subst 14847 7 2411 14852 14865
mp 14833 14845 14866
mp 14783 14831 14867
mp 89 1376 14868
intro 14869
gen 14870
mp 189 1376 14871
intro 14872
dne 14873
intro 14874
gen 14875
mp 192 14829 14876
intro 14877
spec 14321 1 1376
+ 366 5
= 14880 203
= 1 145
refl 25
law 14883
subst 14882 25 5 1376 14884
subst 3852 5 25 14885 3854
= 14880 1
+ 51 42
s 25
s 145
= 1 14890
= 14890 1
+ 42 51
+ 2923 51
= 14894 1
+ 1 4484
spec 11034 17 11036
+ 1 4504
+ 5 4506
= 14899 8
refl 14898
law 14901
subst 14900 4504 4484 4505 14902
+ 2923 1
= 14904 9837
spec 22 17 9545
spec 14905 51 14906
subst 14895 14898 14896 14903 14907
subst 14895 14896 14888 14897 14908
s 42
= 1 14894
+ 42 0
s 14912
+ 2923 0
s 14914
= 14915 203
add0 42
law 14917
refl 14913
law 14919
subst 14916 14912 42 14918 14920
addS 42 0
law 14922
subst 14895 14913 14910 14921 14923
refl 14893
law 14925
subst 14911 14893 14910 14924 14926
= 14890 203
refl 14889
law 14929
subst 14928 25 42 2961 14930
subst 14892 14910 14893 14927 14931
subst 14892 14893 14888 14909 14932
subst 14891 14889 14888 14933 14930
+ 4486 5
= 14935 1
+ 51 145
= 14937 299
refl 12114
law 14939
subst 14938 25 42 2961 14940
= 14671 4534
spec 11578 17 11579
spec 14942 1 14943
subst 14936 12114 14888 14941 14944
= 14880 13
refl 179
law 14947
subst 14946 178 4484 4521 14948
subst 14887 12113 14888 14945 14949
subst 14887 14888 14889 14934 14950
subst 14881 25 5 14886 14951
mp 180 14879 14952
intro 14953
mp 14323 1376 14954
intro 14955
gen 14956
mp 117 1376 14957
intro 14958
dne 14959
intro 14960
gen 14961
gen 14962
mp 186 14878 14963
intro 14964
spec 140 1 1376
+ 123 5
= 14967 18
= 3469 123
= 3310 122
imp 14969 14970
= 6996 8
= 6995 5
imp 14972 14973
all 14974
spec 40 123 1376
spec 14975 17 14976
spec 14971 5 14977
+ 3310 17
= 14979 1
+ 1 2923
+ 143 5
= 1 14982
= 14982 1
+ 3225 5
= 14985 1
+ 5 2958
spec 32 122 9855
+ 17 3310
= 14989 25
refl 9837
law 14991
subst 14990 123 2958 14655 14992
+ 3225 1
+ 17 138
= 14994 14995
spec 9503 122 9504
spec 14996 1 14997
subst 14986 9837 14987 14993 14998
subst 14986 14987 14981 14988 14999
= 14982 13
refl 169
law 15002
subst 15001 145 2923 3250 15003
subst 14984 14904 14981 15000 15004
subst 14983 169 14981 15005 15003
+ 2958 5
+ 5 137
+ 15008 17
= 15009 1
+ 1 145
+ 5 143
= 15012 8
refl 15011
law 15014
subst 15013 145 2923 3250 15015
+ 15008 1
= 15017 4537
spec 22 122 9545
spec 15018 5 15019
subst 15010 15011 14981 15016 15020
= 14979 42
refl 14967
law 15023
subst 15022 123 2958 14655 15024
subst 14980 15007 14981 15021 15025
subst 14980 14981 169 15006 15026
subst 14980 169 18 1376 15027
mp 14968 14978 15028
mp 124 14966 15029
intro 15030
mp 142 1376 15031
intro 15032
gen 15033
mp 172 1376 15034
intro 15035
dne 15036
intro 15037
gen 15038
gen 15039
gen 15040
mp 177 14965 15041
intro 15042
+ 1105 1
= 15044 156
imp 15045 89
all 15046
imp 15047 89
+ 4338 1
= 15049 1105
imp 15050 89
all 15051
imp 15052 89
+ 2509 1248
+ 1105 15054
= 15055 156
spec 15051 15054 1376
+ 5962 64
+ 4338 15058
= 15059 1025
= 1 9392
refl 542
law 15062
subst 15061 542 137 1376 15063
subst 8336 137 542 15064 8338
* 9392 5
+ 5962 15066
+ 4338 15067
* 9392 1
= 15068 15069
= 1 3310
refl 123
law 15072
subst 15071 123 17 1376 15073
subst 3450 17 123 15074 3452
= 15068 1
+ 2509 864
+ 4225 15077
+ 64 15078
* 542 123
* 9392 3310
= 1 15081
= 15081 1
+ 5 262
* 15084 2958
+ 17 579
* 15086 15008
= 15087 1
+ 64 2509
+ 4225 864
+ 15089 15090
+ 2655 5962
+ 904 5870
+ 15092 15093
= 15094 1
+ 2509 15090
+ 64 15096
+ 5962 15093
+ 2655 15098
= 15099 10243
+ 5962 9473
+ 904 11563
= 15101 15102
spec 12573 4225 12574
spec 15103 864 15104
refl 15097
law 15106
subst 15100 15096 15078 15105 15107
+ 15092 1
+ 2655 11563
= 15109 15110
spec 10353 2509 10354
spec 15111 15090 15112
subst 15095 15097 15079 15108 15113
* 5 2958
* 262 2958
+ 15115 15116
* 17 15008
* 579 15008
+ 15118 15119
= 15120 1
+ 15089 15116
+ 15092 15119
= 15123 15109
= 15119 1
+ 1215 1105
+ 2437 4338
= 15127 1
+ 4225 1105
+ 904 4338
= 15130 9473
spec 10065 122 10066
refl 15129
law 15133
subst 15131 1105 864 15132 15134
+ 1 4338
= 15127 15136
refl 15126
law 15138
subst 15137 1215 4225 10067 15139
subst 15128 15129 15090 15135 15140
* 579 8
+ 2437 2439
= 15142 15143
spec 3765 1 3766
spec 15144 122 15145
subst 15125 15126 15090 15141 15146
refl 15122
law 15148
subst 15124 15116 15090 15147 15149
+ 1 15119
= 15120 15151
= 15118 1
+ 59 2509
+ 69 5962
= 15155 12410
refl 15154
law 15157
subst 15156 59 64 11623 15158
spec 9612 1 9613
spec 72 122 15160
subst 15153 15154 15089 15159 15161
refl 15117
law 15163
subst 15152 15115 15089 15162 15164
subst 15121 15122 15091 15150 15165
* 15086 1
+ 70 2439
= 15167 15168
* 145 1
+ 321 59
= 15170 15171
all 15172
spec 80 5 1376
spec 15173 262 15174
spec 15169 2958 15175
subst 15088 15117 15091 15166 15176
subst 15088 15091 15079 15114 15177
* 15084 123
* 15086 3310
= 15180 15167
refl 15179
law 15182
subst 15181 123 2958 14655 15183
* 1 3310
= 15081 15185
spec 3030 5 3031
refl 15080
law 15188
subst 15186 542 15084 15187 15189
subst 15083 15179 15085 15184 15190
subst 15083 15085 15079 15178 15191
subst 15082 15080 15079 15192 15189
+ 4225 2509
+ 64 15194
+ 864 15195
+ 904 5962
+ 2655 15197
+ 5870 15198
= 15199 1
+ 864 15194
+ 64 15201
+ 5870 15197
+ 2655 15203
= 15204 10243
= 15203 1
+ 864 2509
+ 4225 15207
+ 5870 5962
+ 904 15209
= 15210 9473
+ 5870 1
+ 1 5870
= 15212 15213
spec 15 864 1376
spec 15214 2509 15215
refl 15208
law 15217
subst 15211 15207 15077 15216 15218
+ 5870 9473
+ 904 15212
= 15220 15221
+ 5897 8
+ 5897 1
+ 5 15224
= 15223 15225
all 15226
spec 34 864 1376
spec 15227 4225 15228
spec 15222 2509 15229
subst 15206 15208 15078 15219 15230
refl 15202
law 15232
subst 15205 15201 15078 15231 15233
+ 5870 10243
+ 2655 15212
= 15235 15236
spec 15227 64 15228
spec 15237 15194 15238
subst 15200 15202 15079 15234 15239
* 542 1
+ 2509 15241
+ 864 15242
+ 5870 15067
= 15244 15212
= 15067 1
+ 64 4225
+ 2509 15247
+ 2655 904
+ 5962 15249
= 15250 1
+ 2509 4225
+ 64 15252
+ 5962 904
+ 2655 15254
= 15255 10243
spec 12411 4225 12412
refl 15253
law 15258
subst 15256 15252 15194 15257 15259
+ 5962 10243
= 15261 15110
spec 12573 64 12574
spec 15262 4225 15263
subst 15251 15253 15195 15260 15264
= 15067 11563
= 15066 1
* 15084 1
* 15086 5
= 15269 1
+ 59 1215
+ 69 2437
= 15272 1
+ 64 1215
+ 2655 2437
= 15275 10243
refl 15274
law 15277
subst 15276 1215 4225 10067 15278
= 15272 3734
refl 15271
law 15281
subst 15280 59 64 11623 15282
subst 15273 15274 15247 15279 15283
spec 15169 1 15175
subst 15270 15271 15247 15284 15285
= 15066 64
refl 15241
law 15288
subst 15287 542 15084 15187 15289
subst 15267 15268 15247 15286 15290
refl 15242
law 15292
subst 15266 15241 15247 15291 15293
subst 15246 15248 15195 15265 15294
refl 15243
law 15296
subst 15245 15242 15195 15295 15297
+ 1 15067
= 15068 15299
+ 1105 15242
refl 15301
law 15302
subst 15300 1105 864 15132 15303
subst 15076 15243 15196 15298 15304
subst 15076 15196 15079 15240 15305
subst 15076 15079 15080 15193 15306
subst 15070 123 17 15075 15307
subst 15060 542 137 15065 15308
mp 15056 15057 15309
intro 15310
mp 15053 1376 15311
intro 15312
gen 15313
mp 126 1376 15314
intro 15315
dne 15316
mp 15048 1376 15317
intro 15318
gen 15319
mp 141 1376 15320
intro 15321
dne 15322
intro 15323
intro 15324
gen 15325
gen 15326
gen 15327
gen 15328
mp 168 15043 15329
intro 15330
+ 4477 1
= 15332 143
imp 15333 89
all 15334
imp 15335 89
+ 1108 1
= 15337 4477
imp 15338 89
all 15339
imp 15340 89
+ 4477 8
= 15342 143
spec 15339 8 1376
+ 1108 18
= 15345 2958
+ 9392 1
= 15345 15347
= 15345 1
+ 5 4528
+ 1 15350
+ 542 123
+ 9392 3310
= 1 15353
= 15353 1
+ 15084 2958
+ 15086 15008
= 15357 1
+ 1 4528
+ 5 15359
spec 32 4528 9855
+ 262 2958
+ 5 15362
+ 579 15008
+ 17 15364
= 15365 25
= 15364 1
+ 1 4477
+ 5 1108
= 15369 8
spec 3030 122 3031
refl 15368
law 15372
subst 15370 4477 4528 15371 15373
+ 586 8
+ 5 3159
= 15375 15376
all 15377
spec 34 262 1376
spec 15378 1 15379
spec 2914 122 15380
subst 15367 15368 15359 15374 15381
refl 15363
law 15383
subst 15366 15362 15359 15382 15384
+ 15086 1
+ 17 2912
= 15386 15387
spec 9503 262 9504
spec 15388 2958 15389
subst 15358 15363 15360 15385 15390
subst 15358 15360 15351 15361 15391
+ 15084 123
+ 15086 3310
= 15394 15386
refl 15393
law 15396
subst 15395 123 2958 14655 15397
+ 1 3310
= 15353 15399
refl 15352
law 15401
subst 15400 542 15084 15187 15402
subst 15355 15393 15356 15398 15403
subst 15355 15356 15351 15392 15404
subst 15354 15352 15351 15405 15402
+ 4528 13
+ 137 579
+ 15408 3389
= 15409 1
+ 1 15084
+ 122 15411
+ 5 15086
+ 137 15413
= 15414 1
+ 122 15084
+ 1 15416
+ 137 15086
+ 5 15418
= 15419 8
+ 137 25
= 15421 14995
spec 9995 5 9996
spec 15422 262 15423
refl 15417
law 15425
subst 15420 15416 15350 15424 15426
spec 4538 15084 10003
subst 15415 15417 15351 15427 15428
+ 262 13
+ 122 15430
+ 579 3389
+ 137 15432
= 15433 138
= 15432 1
+ 1 542
+ 5 9392
= 15437 8
refl 15436
law 15439
subst 15438 542 15084 15187 15440
spec 2914 5 15380
subst 15435 15436 15411 15441 15442
refl 15431
law 15444
subst 15434 15430 15411 15443 15445
+ 15408 1
+ 137 2912
= 15447 15448
= 3480 9992
all 15450
spec 23 122 1376
spec 15451 262 15452
spec 15449 13 15453
subst 15410 15431 15412 15446 15454
subst 15410 15412 15351 15429 15455
+ 4528 8
+ 15408 18
= 15458 15447
refl 15457
law 15460
subst 15459 8 13 3425 15461
+ 1 18
= 15345 15463
refl 15342
law 15465
subst 15464 4477 4528 15371 15466
subst 15349 15457 15407 15462 15467
subst 15349 15407 15351 15456 15468
subst 15349 15351 15352 15406 15469
subst 15348 123 17 15075 15470
subst 15346 542 137 15065 15471
mp 15343 15344 15472
intro 15473
mp 15341 1376 15474
intro 15475
gen 15476
mp 126 1376 15477
intro 15478
dne 15479
mp 15336 1376 15480
intro 15481
gen 15482
mp 141 1376 15483
intro 15484
dne 15485
intro 15486
intro 15487
gen 15488
gen 15489
gen 15490
gen 15491
mp 155 15331 15492
intro 15493
= 4536 17
spec 14237 8 1376
+ 262 18
= 15497 1
= 15497 13
= 1 6995
subst 15500 3310 122 1376 7129
refl 122
law 15502
subst 11366 122 3310 15501 15503
+ 1 15008
+ 6995 5
= 1 15506
= 15506 1
+ 7309 5
= 15509 1
+ 5 2502
spec 32 137 9855
+ 17 542
= 15513 25
spec 2643 1 2644
refl 4537
law 15516
subst 15514 138 2502 15515 15517
+ 7309 1
+ 17 2641
= 15519 15520
spec 9503 137 9504
spec 15521 1 15522
subst 15510 4537 15511 15518 15523
subst 15510 15511 15505 15512 15524
= 15506 13
spec 2643 5 2644
refl 3469
law 15528
subst 15526 3310 15008 15527 15529
subst 15508 15017 15505 15525 15530
subst 15507 3469 15505 15531 15529
+ 137 13
+ 262 3389
= 15534 1
+ 5 6995
= 15536 8
refl 15399
law 15538
subst 15537 3310 15008 15527 15539
spec 2915 1 2916
spec 9994 5 15541
subst 15535 15399 15505 15540 15542
= 15497 2641
refl 4536
law 15545
subst 15544 8 13 3425 15546
subst 15498 15533 15505 15543 15547
subst 15498 15505 3469 15532 15548
subst 15499 3310 122 15504 15549
subst 15498 123 17 15075 15550
mp 15495 15496 15551
intro 15552
mp 14239 1376 15553
intro 15554
gen 15555
mp 126 1376 15556
intro 15557
dne 15558
mp 9061 1376 15559
intro 15560
gen 15561
mp 126 1376 15562
intro 15563
dne 15564
intro 15565
intro 15566
gen 15567
gen 15568
gen 15569
mp 136 15494 15570
intro 15571
= 2411 1
spec 116 0 1376
= 4198 1
subst 15575 5 1 1376 2413
mp 15573 15574 15576
intro 15577
intro 15578
gen 15579
gen 15580
mp 121 15572 15581
intro 15582
= 12147 203
spec 110 51 1376
= 1 6
subst 15586 203 299 12166 14808
subst 12151 299 203 15587 12149
mp 15584 15585 15588
intro 15589
gen 15590
mp 113 15583 15591
intro 15592
spec 105 1 1376
spec 3 1 1376
mp 3 15594 15595
intro 15596
gen 15597
mp 108 15593 15598
intro 15599
= 12152 1
spec 100 0 1376
mp 15601 15602 12156
intro 15603
gen 15604
mp 103 15600 15605
intro 15606
* 1 0
= 15608 0
spec 95 0 1376
mul0 1
law 15611
mp 15609 15610 15612
intro 15613
gen 15614
mp 98 15607 15615
intro 15616
spec 90 1 1376
mp 56 15618 10136
intro 15619
gen 15620
mp 93 15617 15621
intro 15622
* 69 203
* 5 203
* 17 15625
= 15624 15626
imp 84 15627
all 15628
* 59 0
* 5 15608
= 15630 15631
ind 84
* 69 0
= 15634 1
* 5 0
= 2383 70
= 1 15636
refl 15608
law 15639
subst 15638 15608 0 15612 15640
refl 15636
law 15642
subst 15637 0 15608 15641 15643
= 1 2383
mul0 5
law 15646
subst 15645 15636 0 15647 15643
subst 3943 15636 15631 15644 15648
mul0 59
law 15650
subst 15635 0 15631 15649 15651
mp 15632 15633 15652
* 416 6
= 15654 1
+ 82 69
* 416 5
+ 15657 416
= 15658 1
+ 83 69
+ 12814 416
= 15661 1
+ 59 5
* 17 15663
+ 69 17
* 122 15665
= 15666 321
* 17 6
= 1 15668
mulS 5 1
law 15670
refl 15625
law 15672
subst 15669 15625 15663 15671 15673
refl 15664
law 15675
subst 15667 15663 15625 15674 15676
= 1 15666
+ 69 1
* 122 15679
+ 12814 321
= 15680 15681
spec 10419 59 10420
spec 15682 5 15683
subst 15678 15664 15660 15684 15676
subst 15662 15664 15626 15677 15685
= 15658 11911
refl 15656
law 15688
subst 15687 82 83 1376 15689
subst 15659 15660 15626 15686 15690
mulS 69 1
law 15692
subst 15655 15656 15626 15691 15693
intro 15694
gen 15695
mp 15629 15653 15696
gen 15697
gen 15698
mp 87 15623 15699
intro 15700
* 3435 5
= 15702 1
* 1 18
* 5 3435
= 15705 1
+ 2390 64
+ 2509 2655
= 15708 1
+ 70 64
+ 158 2655
= 15711 3911
spec 66 1 1376
spec 65 5 15713
refl 15710
law 15715
subst 15712 64 59 15714 15716
+ 1 2655
= 15708 15718
spec 65 17 15713
refl 15707
law 15721
subst 15719 2390 70 15720 15722
subst 15709 15710 77 15717 15723
* 5 123
+ 2509 59
= 15725 15726
spec 73 17 9648
spec 15727 5 15728
subst 15706 15707 77 15724 15729
* 3435 1
* 1 3435
= 15731 15732
spec 66 18 1376
spec 15733 1 15734
subst 15703 15704 77 15730 15735
gen 15736
gen 15737
gen 15738
mp 81 15701 15739
intro 15740
* 17 14832
* 17 203
+ 69 15743
= 15742 15744
imp 72 15745
all 15746
* 5 12152
+ 59 15636
= 15748 15749
ind 72
* 17 2411
= 15752 1
= 69 1
+ 59 0
+ 69 0
= 15756 15679
refl 15755
law 15758
subst 15757 0 15636 15648 15759
= 1 15756
add0 59
law 15762
subst 15761 15755 59 15763 15759
subst 15754 15755 15749 15760 15764
= 15752 70
refl 15748
law 15767
subst 15766 12152 1 12156 15768
subst 15753 59 15749 15765 15769
mp 15750 15751 15770
* 122 14846
= 15772 1
* 17 9
s 18
* 122 15775
= 15776 1
+ 68 17
* 122 18
+ 15779 122
= 15780 1
+ 71 17
+ 416 158
+ 15783 122
= 15784 1
+ 70 17
+ 69 15786
+ 158 122
+ 416 15788
+ 416 1
= 15789 15790
* 122 6
= 1 15792
mulS 17 1
law 15794
refl 15743
law 15796
subst 15793 15743 15786 15795 15797
refl 15787
law 15799
subst 15791 15786 15743 15798 15800
+ 15783 1
+ 416 3911
= 15802 15803
+ 4072 5
+ 15805 1
+ 4072 8
= 15806 15807
all 15808
spec 23 69 1376
spec 15809 70 15810
spec 15804 17 15811
subst 15785 15787 15744 15801 15812
= 15780 2958
refl 15778
law 15815
subst 15814 68 71 1376 15816
subst 15781 15782 15744 15813 15817
mulS 17 8
law 15819
subst 15777 15778 15744 15818 15820
= 15772 321
addS 5 1
law 15823
refl 15742
law 15825
subst 15822 14832 9 15824 15826
subst 15773 15774 15744 15821 15827
intro 15828
gen 15829
mp 15747 15771 15830
gen 15831
gen 15832
mp 75 15741 15833
intro 15834
= 15625 13677
imp 65 15836
all 15837
= 15608 48
ind 65
= 15636 1
subst 3896 48 0 3894 3898
subst 15841 0 48 15842 15612
mp 15839 15840 15843
= 15668 1
= 15665 1
+ 64 5
* 6 17
= 1 15848
spec 62 1 1376
spec 61 5 15850
refl 13677
law 15852
subst 15849 13677 15847 15851 15853
= 15665 42
refl 15663
law 15856
subst 15855 59 64 1376 15857
subst 15846 15847 13677 15854 15858
subst 15845 15663 13677 15859 15671
intro 15860
gen 15861
mp 15838 15844 15862
gen 15863
mp 67 15835 15864
intro 15865
* 6 203
+ 15625 203
= 15867 15868
imp 61 15869
all 15870
+ 15608 0
= 13801 15872
ind 61
= 13805 1
+ 15636 0
= 1 15876
add0 15608
law 15878
refl 15872
law 15880
subst 15877 15872 15608 15879 15881
subst 3943 15608 15872 15882 15641
subst 15875 0 15872 15883 13809
mp 15873 15874 15884
* 178 6
= 15886 1
+ 12375 178
= 15888 1
+ 60 6
+ 69 5
+ 15891 178
= 15892 1
+ 60 5
s 15894
+ 15891 17
s 15896
= 15897 1
+ 15663 1
s 15899
+ 15665 5
s 15901
= 15902 1
+ 15663 203
+ 15665 6
= 15905 14834
refl 15904
law 15907
subst 15906 15663 15625 15674 15908
= 1 15905
addS 15663 1
law 15911
subst 15910 15904 15900 15912 15908
subst 15903 15904 15868 15909 15913
= 15897 203
+ 15891 1
+ 15679 5
= 15916 15917
+ 512 1
+ 15790 5
= 15919 15920
all 15921
spec 29 59 1376
spec 15922 1 15923
spec 15918 5 15924
refl 15895
law 15926
subst 15915 15894 15899 15925 15927
subst 15898 15900 15868 15914 15928
addS 60 5
law 15930
subst 15893 15895 15868 15929 15931
= 15888 14838
subst 15933 58 60 1376 13929
subst 15889 15890 15868 15932 15934
mulS 6 1
law 15936
subst 15887 13927 15868 15935 15937
intro 15938
gen 15939
mp 15871 15885 15940
gen 15941
mp 63 15866 15942
intro 15943
* 51 203
= 15945 203
imp 56 15946
all 15947
* 51 0
= 15949 0
ind 56
mul0 51
law 15952
mp 15950 15951 15953
* 51 6
= 15955 1
+ 55 51
+ 228 51
= 15958 1
+ 55 0
s 15960
+ 228 0
s 15962
= 15963 1
s 55
= 229 203
refl 15965
law 15967
subst 15966 55 1 1376 15968
= 15963 203
add0 55
law 15971
refl 15961
law 15973
subst 15970 15960 55 15972 15974
subst 15964 15965 203 15969 15975
addS 55 0
law 15977
subst 15959 15961 203 15976 15978
mulS 51 1
law 15980
subst 15956 15957 203 15979 15981
intro 15982
gen 15983
mp 15948 15954 15984
mp 57 15944 15985
intro 15986
= 9595 1
+ 15608 1
+ 15636 5
= 15990 1
= 15990 13
refl 15989
law 15993
subst 15992 15608 0 15612 15994
subst 15991 2 1 15595 15995
mulS 1 0
law 15997
subst 15988 15989 1 15996 15998
gen 15999
mp 54 15987 16000
intro 16001
* 0 203
= 16003 0
imp 49 16004
all 16005
* 0 0
= 16007 0
ind 49
mul0 0
law 16010
mp 16008 16009 16011
* 0 6
= 16013 1
+ 48 0
+ 3895 0
= 16016 1
add0 48
law 16018
subst 16017 48 0 1376 16019
mulS 0 1
law 16021
subst 16014 16015 0 16020 16022
intro 16023
gen 16024
mp 16006 16012 16025
mp 50 16002 16026
intro 16027
= 123 25
imp 16029 5034
= 138 8
= 137 5
imp 16031 16032
all 16033
spec 40 17 1376
spec 16034 5 16035
spec 16030 1 16036
= 145 1
= 2923 1
spec 14 5 12148
subst 16039 13 8 16040 1376
subst 16038 42 8 16041 2961
mp 36 16037 16042
intro 16043
gen 16044
gen 16045
gen 16046
mp 47 16028 16047
intro 16048
+ 17 203
= 16050 14832
imp 16051 37
imp 38 16052
all 16053
= 2411 12152
imp 16055 114
ind 38
subst 15575 12152 1 12156 1376
subst 2388 2411 1 16058 14851
intro 16059
mp 16056 16057 16060
= 14889 9
inj 25 8
law 16063
+ 122 6
= 16065 1
subst 16066 14832 9 15824 1376
= 1 16065
addS 17 1
law 16069
refl 16050
law 16071
subst 16068 16050 14889 16070 16072
subst 14892 16050 9 16067 16073
mp 16062 16064 16074
mp 36 1376 16075
intro 16076
intro 16077
gen 16078
mp 16054 16061 16079
gen 16080
gen 16081
mp 41 16049 16082
intro 16083
+ 122 18
= 16085 1
+ 3435 5
= 16087 1
+ 3389 1
+ 3534 1
= 16090 10270
spec 9503 17 9504
spec 16091 1 16092
= 16087 13
spec 2959 5 2960
refl 19
law 16096
subst 16094 18 3389 16095 16097
subst 16088 16089 31 16093 16098
= 1 16087
+ 3435 1
= 16101 10269
spec 4556 5 4557
spec 16102 1 16103
subst 16100 19 20 16104 16097
subst 16086 19 31 16099 16105
gen 16106
gen 16107
gen 16108
mp 35 16084 16109
intro 16110
+ 17 13
+ 145 17
= 1 16113
spec 4556 1 4557
spec 9502 5 16115
refl 26
law 16117
subst 16114 26 16112 16116 16118
= 16085 123
refl 20
law 16121
subst 16120 8 13 3425 16122
subst 16086 16112 26 16119 16123
subst 16088 20 26 16124 16104
gen 16125
gen 16126
gen 16127
mp 30 16111 16128
intro 16129
+ 18 203
+ 17 14832
= 16131 16132
imp 21 16133
all 16134
+ 8 0
+ 5 12152
= 16136 16137
ind 21
+ 18 0
= 16140 1
= 18 25
= 1 2411
refl 12152
law 16144
subst 16143 12152 1 12156 16145
refl 8
law 16147
subst 16142 1 12152 16146 16148
add0 8
law 16150
subst 16141 8 16137 16149 16151
mp 16138 16139 16152
+ 3435 6
= 16154 1
s 19
s 16087
= 16157 1
s 20
s 16085
= 16160 1
+ 17 9
+ 122 15775
= 16163 123
= 1 14846
subst 16165 14832 9 15824 14862
refl 16162
law 16167
subst 16164 9 14832 16166 16168
= 1 16163
addS 17 8
law 16171
subst 16170 16162 16159 16172 16168
subst 16161 16162 16132 16169 16173
= 16157 203
refl 16156
law 16176
subst 16175 19 20 1376 16177
subst 16158 16159 16132 16174 16178
addS 18 1
law 16180
subst 16155 16156 16132 16179 16181
intro 16182
gen 16183
mp 16135 16153 16184
gen 16185
gen 16186
mp 24 16130 16187
intro 16188
= 14832 12097
imp 14 16190
all 16191
= 12152 2
ind 14
= 1 3470
refl 2
law 16196
subst 16195 2 1 15595 16197
subst 15573 1 2 16198 12156
mp 16193 16194 16199
= 15775 1
s 13
= 1 12100
spec 11 1 1376
spec 10 5 16204
subst 16203 12097 16202 16205 12168
= 15775 203
refl 9
law 16208
subst 16207 8 13 1376 16209
subst 16201 16202 12097 16206 16210
subst 14847 9 12097 16211 15824
intro 16212
gen 16213
mp 16192 16200 16214
gen 16215
mp 16 16189 16216
intro 16217
+ 6 203
s 14832
= 16219 16220
imp 10 16221
all 16222
+ 203 0
= 16224 12153
ind 10
+ 6 0
= 16227 1
subst 14785 1 12152 16146 14808
add0 203
law 16230
subst 16228 203 12153 16229 16231
mp 16225 16226 16232
+ 178 6
= 16234 1
s 7
s 12103
= 16237 1
s 9
s 15775
= 16240 203
refl 16239
law 16242
subst 16241 9 14832 16166 16243
= 16237 203
refl 16236
law 16246
subst 16245 7 9 1376 16247
subst 16238 16239 16220 16244 16248
addS 6 1
law 16250
subst 16235 16236 16220 16249 16251
intro 16252
gen 16253
mp 16223 16233 16254
gen 16255
mp 12 16218 16256
intro 16257
+ 0 203
= 16259 203
imp 3 16260
all 16261
+ 0 0
= 16263 0
ind 3
add0 0
law 16266
mp 16264 16265 16267
+ 0 6
= 16269 1
s 2
s 3470
= 16272 203
refl 16271
law 16274
subst 16273 2 1 1376 16275
addS 0 1
law 16277
subst 16270 16271 203 16276 16278
intro 16279
gen 16280
mp 16262 16268 16281
mp 4 16258 16282"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))) :=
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
