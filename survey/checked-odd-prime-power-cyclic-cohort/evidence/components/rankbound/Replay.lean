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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
s 19
+ 29 1
v n8
= 30 31
imp 32 5
all 33
imp 34 5
s 12
+ 36 1
* 29 3
s 38
= 37 39
imp 40 5
all 41
imp 42 5
* 1 39
+ 44 12
= 0 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 43 50
imp 51 5
* 12 1
v n10
= 53 54
imp 55 5
all 56
imp 57 5
= 53 3
imp 59 5
all 60
imp 61 5
= 1 10
imp 62 63
imp 58 64
all 65
s 36
+ 67 1
s 29
* 69 3
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 36
= 0 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 66 84
imp 66 5
= 37 71
imp 87 5
all 88
imp 89 5
+ 76 12
= 0 91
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
imp 35 103
all 104
all 105
s 0
+ 107 1
v n6
s 109
* 110 12
s 111
= 108 112
imp 113 5
all 114
imp 115 5
* 1 112
+ 117 0
= 19 118
imp 119 5
all 120
imp 121 5
imp 122 5
imp 116 123
imp 124 5
imp 125 5
imp 106 126
imp 127 5
imp 128 5
imp 28 129
imp 130 5
imp 131 5
all 132
imp 133 5
imp 134 5
all 135
imp 136 5
v n7
= 30 138
imp 139 5
all 140
imp 141 5
imp 142 103
all 143
all 144
s 3
+ 146 1
v n5
s 148
* 149 12
s 150
= 147 151
imp 152 5
all 153
imp 154 5
* 1 151
+ 156 3
= 19 157
imp 158 5
all 159
imp 160 5
imp 161 5
imp 155 162
imp 163 5
imp 164 5
imp 145 165
imp 166 5
imp 167 5
imp 28 168
imp 169 5
imp 170 5
all 171
imp 172 5
imp 173 5
all 174
imp 175 5
+ 19 1
= 177 12
imp 178 5
all 179
imp 180 5
imp 176 181
imp 137 182
imp 8 183
all 184
all 185
all 186
all 187
all 188
= 147 0
imp 190 5
all 191
imp 192 5
= 53 148
imp 194 5
all 195
imp 196 5
= 53 0
imp 198 5
all 199
imp 200 5
imp 201 63
imp 197 202
all 203
v n9
= 53 205
imp 206 5
all 207
imp 208 5
imp 209 64
all 210
imp 211 84
imp 211 5
imp 213 98
imp 214 5
imp 212 215
imp 216 5
imp 52 217
imp 142 218
all 219
all 220
= 108 151
imp 222 5
all 223
imp 224 5
+ 156 0
= 19 226
imp 227 5
all 228
imp 229 5
imp 230 5
imp 225 231
imp 232 5
imp 233 5
imp 221 234
imp 235 5
imp 236 5
imp 28 237
imp 238 5
imp 239 5
all 240
imp 241 5
imp 242 5
all 243
imp 244 5
imp 35 218
all 246
all 247
= 147 112
imp 249 5
all 250
imp 251 5
+ 117 3
= 19 253
imp 254 5
all 255
imp 256 5
imp 257 5
imp 252 258
imp 259 5
imp 260 5
imp 248 261
imp 262 5
imp 263 5
imp 28 264
imp 265 5
imp 266 5
all 267
imp 268 5
imp 269 5
all 270
imp 271 5
= 30 12
imp 273 5
all 274
imp 275 5
imp 272 276
imp 245 277
imp 204 278
imp 193 279
all 280
all 281
all 282
all 283
imp 189 284"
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
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
v n8
= 169 232
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n10
= 59 252
imp 253 89
all 254
imp 255 89
= 59 112
imp 257 89
all 258
imp 259 89
= 1 51
imp 260 261
imp 256 262
all 263
s 6
+ 265 1
s 168
* 267 112
s 268
= 266 269
imp 270 89
all 271
imp 272 89
* 1 269
+ 274 6
= 127 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 273 280
imp 281 89
imp 264 282
imp 264 89
= 7 269
imp 285 89
all 286
imp 287 89
+ 274 5
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 288 294
imp 295 89
imp 284 296
imp 297 89
imp 283 298
imp 299 89
imp 251 300
imp 236 301
all 302
all 303
s 127
+ 305 1
v n6
s 307
* 308 5
s 309
= 306 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 127
= 17 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
imp 323 89
imp 304 324
imp 325 89
imp 326 89
imp 231 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 332 89
all 333
imp 334 89
v n7
= 169 336
imp 337 89
all 338
imp 339 89
imp 340 301
all 341
all 342
s 112
+ 344 1
v n5
s 346
* 347 5
s 348
= 345 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 112
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
imp 362 89
imp 343 363
imp 364 89
imp 365 89
imp 231 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 374 108
imp 335 375
imp 132 376
all 377
all 378
all 379
all 380
all 381
imp 382 377
all 383
all 384
all 385
all 386
all 387
= 216 6
imp 389 89
all 390
imp 391 89
all 392
= 216 17
imp 394 89
all 395
imp 396 89
= 216 5
imp 398 89
all 399
imp 400 89
= 216 69
imp 402 89
all 403
imp 404 89
imp 401 405
imp 397 406
all 407
all 408
* 112 1
= 410 17
imp 411 89
all 412
imp 413 89
= 410 69
imp 415 89
all 416
imp 417 89
imp 414 418
all 419
all 420
all 421
imp 173 108
all 423
all 424
= 25 69
imp 426 89
all 427
imp 428 89
imp 401 429
all 430
all 431
= 8 112
imp 433 89
all 434
imp 435 89
= 59 17
imp 437 89
all 438
imp 439 89
imp 436 440
imp 401 441
all 442
imp 121 89
imp 443 444
imp 445 89
imp 446 89
imp 401 447
imp 448 89
imp 449 89
all 450
imp 451 89
all 452
all 453
= 7 344
imp 455 89
all 456
imp 457 89
* 344 1
+ 459 5
= 460 17
imp 461 89
all 462
imp 463 89
imp 464 89
imp 458 465
imp 466 89
imp 467 89
all 468
imp 469 89
all 470
all 471
* 238 1
+ 473 5
= 474 127
imp 475 89
all 476
imp 477 89
imp 478 89
imp 242 479
imp 480 89
imp 481 251
all 482
all 483
all 484
all 485
imp 251 89
all 487
imp 488 89
all 489
all 490
all 491
imp 401 197
all 493
* 5 5
* 5 495
s 496
= 58 497
imp 498 89
all 499
imp 500 89
imp 401 501
all 502
* 112 17
* 504 59
* 148 70
= 505 506
all 507
all 508
all 509
all 510
= 216 127
imp 512 89
all 513
imp 514 89
= 8 127
imp 516 89
all 517
imp 518 89
= 59 346
imp 520 89
all 521
imp 522 89
imp 519 523
imp 401 524
all 525
= 25 112
imp 527 89
all 528
imp 529 89
= 7 17
imp 531 89
all 532
imp 533 89
* 168 346
s 535
* 536 5
* 344 346
s 538
* 539 1
s 540
= 537 541
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 534 548
imp 530 549
imp 526 550
imp 515 551
all 552
all 553
all 554
all 555
s 70
* 5 557
+ 558 1
* 17 559
s 560
s 69
* 562 557
= 561 563
all 564
all 565
all 566
imp 204 260
imp 401 568
all 569
= 7 112
imp 571 89
all 572
imp 573 89
* 6 127
s 575
* 576 1
* 344 127
s 578
* 579 17
s 580
= 577 581
imp 582 89
all 583
imp 584 89
imp 574 585
all 586
imp 587 89
all 588
imp 589 89
imp 570 590
imp 397 591
all 592
all 593
s 459
+ 504 5
* 595 596
+ 17 597
* 1 596
+ 599 17
* 600 344
+ 601 5
= 598 602
all 603
all 604
all 605
all 606
= 169 579
imp 608 89
all 609
imp 610 89
* 1 579
+ 612 17
= 346 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 611 618
imp 619 89
* 579 1
= 621 5
imp 622 89
all 623
imp 624 89
+ 346 5
= 626 613
imp 627 89
all 628
imp 629 89
imp 630 89
imp 611 631
imp 632 89
imp 625 633
imp 620 634
all 635
all 636
all 637
all 638
all 639
= 216 112
imp 641 89
all 642
imp 643 89
= 59 127
imp 645 89
all 646
imp 647 89
imp 436 648
imp 401 649
all 650
= 5 613
imp 652 89
all 653
imp 654 89
imp 655 89
imp 611 656
imp 657 89
= 169 346
imp 659 89
all 660
imp 661 89
* 168 307
s 663
= 7 664
imp 665 89
all 666
imp 667 89
* 1 664
+ 669 5
= 336 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 668 675
imp 676 89
= 112 670
imp 678 89
all 679
imp 680 89
imp 681 89
imp 668 682
imp 683 89
imp 677 684
imp 662 685
all 686
all 687
imp 688 89
imp 658 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 436 694
imp 651 695
imp 644 696
all 697
all 698
all 699
all 700
imp 251 519
all 702
all 703
all 704
all 705
imp 200 534
all 707
all 708
= 306 347
imp 710 89
all 711
imp 712 89
* 305 5
+ 714 112
= 715 346
* 305 1
+ 717 17
= 718 346
imp 719 204
imp 716 720
imp 713 721
all 722
all 723
all 724
all 725
all 726
all 727
= 169 344
imp 729 89
all 730
imp 731 89
+ 459 17
= 733 127
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
= 460 127
imp 741 89
all 742
imp 743 89
imp 744 89
imp 458 745
imp 746 89
imp 747 104
imp 740 748
all 749
all 750
all 751
all 752
imp 251 481
all 754
all 755
all 756
all 757
= 7 579
imp 759 89
all 760
imp 761 89
+ 612 5
= 346 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 762 768
imp 769 89
imp 770 104
imp 620 771
all 772
all 773
all 774
all 775
all 776
= 128 5
imp 778 89
all 779
imp 780 89
* 168 127
s 782
= 7 783
imp 784 89
all 785
imp 786 89
* 1 783
+ 788 5
= 112 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
imp 677 796
imp 662 797
all 798
all 799
imp 800 89
all 801
imp 802 89
imp 781 803
imp 443 804
imp 401 805
all 806
all 807
all 808
all 809
s 714
= 345 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 112
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
= 169 307
imp 825 89
all 826
imp 827 89
* 168 336
s 829
= 7 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 5
= 232 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
imp 843 251
imp 828 844
all 845
all 846
imp 847 89
imp 824 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 853 89
all 854
imp 855 89
all 856
all 857
all 858
all 859
* 168 232
s 861
= 7 862
imp 863 89
all 864
imp 865 89
v n9
* 1 862
+ 868 5
= 867 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 866 874
imp 875 89
imp 876 677
imp 662 877
all 878
all 879
= 169 112
imp 881 89
all 882
imp 883 89
= 346 789
imp 885 89
all 886
imp 887 89
imp 888 89
imp 787 889
imp 890 89
imp 891 677
imp 884 892
imp 880 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
= 59 232
imp 902 89
all 903
imp 904 89
imp 905 262
all 906
imp 907 282
imp 907 89
imp 909 296
imp 910 89
imp 908 911
imp 912 89
imp 251 913
imp 828 914
all 915
all 916
imp 824 89
imp 917 918
imp 919 89
imp 920 89
imp 231 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 648 262
all 930
= 169 308
imp 932 89
all 933
imp 934 89
imp 935 914
all 936
all 937
s 344
+ 939 1
s 305
* 941 5
s 942
= 940 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 344
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 89
imp 938 957
imp 958 89
imp 959 89
imp 231 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 931 968
imp 929 969
all 970
all 971
all 972
= 345 127
imp 974 89
all 975
imp 976 89
imp 648 261
imp 523 978
all 979
= 59 867
imp 981 89
all 982
imp 983 89
imp 984 262
all 985
imp 986 282
imp 986 89
imp 988 296
imp 989 89
imp 987 990
imp 991 89
imp 251 992
imp 340 993
all 994
all 995
= 306 349
imp 997 89
all 998
imp 999 89
+ 354 127
= 17 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 1000 1006
imp 1007 89
imp 1008 89
imp 996 1009
imp 1010 89
imp 1011 89
imp 231 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 236 993
all 1021
all 1022
= 345 310
imp 1024 89
all 1025
imp 1026 89
+ 315 112
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 1023 1036
imp 1037 89
imp 1038 89
imp 231 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 186
imp 1020 1048
imp 980 1049
imp 977 1050
imp 382 1051
all 1052
all 1053
all 1054
all 1055
= 306 346
imp 1057 89
all 1058
imp 1059 89
= 59 307
imp 1061 89
all 1062
imp 1063 89
imp 523 261
imp 1064 1065
all 1066
+ 347 1
= 1068 310
imp 1069 89
all 1070
imp 1071 89
+ 315 346
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 304 1081
imp 1082 89
imp 1083 89
imp 231 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 169 867
imp 1093 89
all 1094
imp 1095 89
imp 1096 301
all 1097
all 1098
s 336
* 1100 5
s 1101
= 345 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 112
= 17 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 89
imp 1099 1116
imp 1117 89
imp 1118 89
imp 231 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
= 345 5
imp 1128 89
all 1129
imp 1130 89
imp 1127 1131
imp 1092 1132
imp 1067 1133
imp 1060 1134
imp 382 1135
= 1068 307
imp 1137 89
all 1138
imp 1139 89
= 59 336
imp 1141 89
all 1142
imp 1143 89
imp 1064 261
imp 1144 1145
all 1146
v n11
= 59 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 262
all 1153
imp 1154 282
imp 1154 89
imp 1156 296
imp 1157 89
imp 1155 1158
imp 1159 89
imp 251 1160
imp 1096 1161
all 1162
all 1163
= 306 1102
imp 1165 89
all 1166
imp 1167 89
+ 1107 127
= 17 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1168 1174
imp 1175 89
imp 1176 89
imp 1164 1177
imp 1178 89
imp 1179 89
imp 231 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
= 169 252
imp 1189 89
all 1190
imp 1191 89
imp 1192 1161
all 1193
all 1194
s 232
* 1196 5
s 1197
= 345 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 112
= 17 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 89
imp 1195 1212
imp 1213 89
imp 1214 89
imp 231 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 186
imp 1188 1224
imp 1147 1225
imp 1140 1226
imp 382 1227
all 1228
= 345 336
imp 1230 89
all 1231
imp 1232 89
imp 905 978
all 1234
v n12
= 59 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 262
all 1241
imp 1242 282
imp 1242 89
imp 1244 296
imp 1245 89
imp 1243 1246
imp 1247 89
imp 251 1248
imp 340 1249
all 1250
all 1251
imp 1252 1009
imp 1253 89
imp 1254 89
imp 231 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
= 169 1148
imp 1264 89
all 1265
imp 1266 89
imp 1267 1249
all 1268
all 1269
s 867
* 1271 5
s 1272
= 345 1273
imp 1274 89
all 1275
imp 1276 89
* 1 1273
+ 1278 112
= 17 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1277 1284
imp 1285 89
imp 1286 89
imp 1270 1287
imp 1288 89
imp 1289 89
imp 231 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 186
imp 1263 1299
imp 1235 1300
imp 1233 1301
imp 382 1302
all 1303
all 1304
hyp
spec 1055 112 1306
spec 1305 17 1307
spec 1229 5 1308
spec 1136 1 1309
mp 382 1310 1306
gen 1311
gen 1312
gen 1313
gen 1314
intro 1315
intro 1316
= 169 1100
imp 1318 89
all 1319
imp 1320 89
imp 1321 993
all 1322
all 1323
+ 941 1
s 347
* 1326 5
s 1327
= 1325 1328
imp 1329 89
all 1330
imp 1331 89
* 1 1328
+ 1333 305
= 17 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1332 1339
imp 1340 89
imp 1341 89
imp 1324 1342
imp 1343 89
imp 1344 89
imp 231 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
= 169 1196
imp 1354 89
all 1355
imp 1356 89
imp 1357 301
all 1358
all 1359
+ 1326 1
s 308
* 1362 5
s 1363
= 1361 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 347
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
imp 1377 89
imp 1360 1378
imp 1379 89
imp 1380 89
imp 231 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 1132
imp 1060 1390
imp 382 1391
= 169 1271
imp 1393 89
all 1394
imp 1395 89
imp 1396 1161
all 1397
all 1398
s 1100
* 1400 5
s 1401
= 306 1402
imp 1403 89
all 1404
imp 1405 89
* 1 1402
+ 1407 127
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1406 1413
imp 1414 89
imp 1415 89
imp 1399 1416
imp 1417 89
imp 1418 89
imp 231 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1223 108
imp 1427 1428
imp 1140 1429
imp 382 1430
all 1431
+ 308 1
= 1433 112
imp 1434 89
all 1435
imp 1436 89
s 252
= 169 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 1249
all 1443
all 1444
s 1196
* 1446 5
s 1447
= 306 1448
imp 1449 89
all 1450
imp 1451 89
* 1 1448
+ 1453 127
= 17 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1452 1459
imp 1460 89
imp 1461 89
imp 1445 1462
imp 1463 89
imp 1464 89
imp 231 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1252 363
imp 1474 89
imp 1475 89
imp 231 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 108
imp 1473 1485
imp 1437 1486
imp 382 1487
all 1488
all 1489
v n13
= 59 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 262
all 1496
imp 1497 282
imp 1497 89
imp 1499 296
imp 1500 89
imp 1498 1501
imp 1502 89
imp 251 1503
imp 236 1504
all 1505
all 1506
imp 1507 324
imp 1508 89
imp 1509 89
imp 231 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 340 1504
all 1519
all 1520
imp 1521 363
imp 1522 89
imp 1523 89
imp 231 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 108
imp 1518 1533
imp 132 1534
imp 382 1535
all 1536
all 1537
all 1538
spec 387 112 1306
spec 1539 168 1540
spec 1490 112 1541
spec 1432 6 1542
spec 1392 1 1543
mp 382 1544 1306
mp 977 1545 1306
imp 304 1036
imp 1547 89
imp 1548 89
imp 231 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
= 940 1364
imp 1558 89
all 1559
imp 1560 89
+ 1369 344
= 17 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 1569 89
imp 1360 1570
imp 1571 89
imp 1572 89
imp 231 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1067 1581
imp 1557 1582
imp 828 1161
all 1584
all 1585
imp 1586 918
imp 1587 89
imp 1588 89
imp 231 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1144 262
all 1598
imp 935 1161
all 1600
all 1601
imp 1602 957
imp 1603 89
imp 1604 89
imp 231 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1599 1613
imp 1597 1614
all 1615
spec 972 112 1306
spec 1616 17 1617
spec 1583 5 1618
mp 1020 1619 1306
mp 980 1620 1306
mp 1353 1546 1621
mp 1047 1622 1306
intro 1623
intro 1624
intro 1625
intro 1626
intro 1627
gen 1628
gen 1629
gen 1630
gen 1631
mp 1056 1317 1632
intro 1633
= 7 536
imp 1635 89
all 1636
imp 1637 89
* 1 536
+ 1639 5
= 307 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 1647 251
imp 1357 1648
all 1649
all 1650
imp 1651 89
imp 1377 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
= 345 1402
imp 1660 89
all 1661
imp 1662 89
+ 1407 112
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1663 1669
imp 1670 89
imp 677 251
imp 1396 1672
all 1673
all 1674
imp 1675 89
imp 1671 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
= 867 836
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 834 1689
imp 1690 89
imp 1691 251
imp 828 1692
all 1693
all 1694
imp 1695 89
imp 824 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
all 1704
all 1705
spec 859 5 1306
spec 1706 1 1707
spec 857 344 1708
spec 1684 168 1709
+ 1362 1
= 1711 1402
imp 1712 89
all 1713
imp 1714 89
+ 1407 308
= 17 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1715 1721
imp 1722 89
imp 1723 89
imp 1399 1724
imp 1725 89
imp 1726 89
imp 231 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
+ 1400 1
= 1736 1448
imp 1737 89
all 1738
imp 1739 89
+ 1453 1100
= 17 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1740 1746
imp 1747 89
imp 1748 89
imp 1445 1749
imp 1750 89
imp 1751 89
imp 231 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1144 261
imp 905 1761
all 1762
imp 1763 1377
imp 1763 89
= 1068 1364
imp 1766 89
all 1767
imp 1768 89
+ 1369 346
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 1765 1777
imp 1778 89
imp 1764 1779
imp 1780 89
= 112 224
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 222 1786
imp 1787 89
= 346 244
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 242 1793
imp 1794 89
= 346 275
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 273 1800
imp 1801 89
imp 1154 1802
= 346 289
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 288 1808
imp 1809 89
imp 1156 1810
imp 1811 89
imp 1803 1812
imp 1813 89
imp 1795 1814
imp 1396 1815
all 1816
all 1817
= 112 1716
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1715 1823
imp 1824 89
imp 1825 89
imp 1818 1826
imp 1827 89
imp 1828 89
imp 1788 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
spec 1758 5 1306
spec 1832 1 1306
* 51 112
s 1837
= 216 1838
imp 1839 89
all 1840
imp 1841 89
* 1 1838
+ 1843 0
= 127 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1842 1849
imp 1850 89
= 216 308
imp 1852 89
all 1853
imp 1854 89
= 216 1100
imp 1856 89
all 1857
imp 1858 89
* 51 127
s 1860
= 7 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 5
= 346 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
* 51 17
s 1875
= 7 1876
imp 1877 89
all 1878
imp 1879 89
* 1 1876
+ 1881 5
= 112 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1880 1887
imp 1888 89
imp 1874 1889
imp 1859 1890
spec 1650 0 1306
spec 1891 0 1892
spec 392 346 1306
mp 1855 1893 1894
mp 1851 1895 1306
mp 231 1306 1896
= 5 336
imp 1898 89
* 267 346
s 1900
= 266 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 6
= 307 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
+ 267 1
= 1915 1196
imp 1916 89
all 1917
imp 1918 89
= 940 1271
imp 1920 89
all 1921
imp 1922 89
* 939 307
s 1924
= 7 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 5
= 336 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
* 939 127
s 1939
= 7 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 5
= 346 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
imp 1938 1953
imp 1923 1954
imp 843 1647
imp 1442 1956
all 1957
spec 1958 6 1306
spec 1955 193 1959
= 940 6
imp 1961 89
all 1962
imp 1963 89
imp 1131 1964
spec 175 6 1306
spec 1965 336 1966
mp 236 1967 1306
mp 1919 1960 1968
imp 264 1914
= 7 1901
imp 1971 89
all 1972
imp 1973 89
+ 1906 5
= 307 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1974 1980
imp 1981 89
imp 284 1982
imp 1983 89
imp 1970 1984
= 345 867
imp 1986 89
all 1987
imp 1988 89
* 344 307
s 1990
= 7 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 5
= 336 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 1152 978
all 2005
= 266 1925
imp 2007 89
all 2008
imp 2009 89
+ 1930 6
= 336 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 2006 2018
imp 2006 89
imp 2020 1938
imp 2021 89
imp 2019 2022
imp 2023 89
imp 2004 2024
imp 1989 2025
* 267 336
s 2027
= 266 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 6
= 232 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
imp 1242 2041
= 7 2028
imp 2043 89
all 2044
imp 2045 89
+ 2033 5
= 232 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 1244 2054
imp 2055 89
imp 2042 2056
imp 2057 89
imp 843 2058
imp 1192 2059
all 2060
spec 2061 5 1306
spec 2026 1 2062
mp 236 2063 1306
all 1958
s 1148
= 169 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 877
all 2071
all 2072
= 345 1271
imp 2074 89
all 2075
imp 2076 89
imp 770 2004
imp 2077 2078
imp 2073 2079
s 1236
= 169 2081
imp 2082 89
all 2083
imp 2084 89
* 168 867
s 2086
= 7 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 5
= 252 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
imp 2100 843
imp 2085 2101
all 2102
all 2103
imp 1647 843
imp 1442 2105
imp 2104 2106
all 2107
* 168 252
s 2109
= 7 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 5
= 1148 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
imp 2123 876
imp 662 2124
all 2125
all 2126
imp 677 876
imp 884 2128
imp 2127 2129
all 2130
all 2131
* 168 1148
s 2133
= 7 2134
imp 2135 89
all 2136
imp 2137 89
* 1 2134
+ 2139 5
= 1236 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2138 2145
imp 2146 89
= 252 670
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 668 2152
imp 2153 89
imp 2147 2154
imp 662 2155
all 2156
all 2157
= 232 789
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 787 2163
imp 2164 89
imp 2165 2100
imp 884 2166
imp 2158 2167
all 2168
all 2169
all 2170
* 168 1236
s 2172
= 7 2173
imp 2174 89
all 2175
imp 2176 89
* 1 2173
+ 2178 5
= 1491 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2177 2184
imp 2185 89
imp 2186 677
imp 662 2187
all 2188
all 2189
imp 891 2123
imp 884 2191
imp 2190 2192
all 2193
all 2194
all 2195
all 2196
v n14
= 2198 869
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 866 2203
imp 2204 89
imp 2205 677
imp 662 2206
all 2207
all 2208
= 1236 670
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 668 2214
imp 2215 89
imp 891 2216
imp 884 2217
imp 2209 2218
all 2219
all 2220
all 2221
all 2222
all 2223
spec 900 346 1306
spec 2224 127 2225
spec 2197 112 2226
spec 2171 17 2227
spec 2132 1100 2228
spec 2108 5 2229
spec 2080 1 2230
mp 2065 2231 1306
mp 1357 2232 1306
mp 251 2233 1306
mp 1647 2064 2234
mp 1970 1306 1306
intro 2236
intro 2237
mp 1985 2235 2238
intro 2239
dne 2240
mp 264 2241 1306
mp 1914 1969 2242
intro 2243
mp 283 1306 2244
spec 1955 1 1959
mp 1919 2246 1968
mp 1983 1306 1306
intro 2248
intro 2249
mp 1985 2235 2250
intro 2251
dne 2252
mp 284 2253 1306
mp 1982 2247 2254
intro 2255
mp 297 2245 2256
intro 2257
intro 2258
= 25 232
imp 2260 89
all 2261
imp 2262 89
= 17 1
imp 2264 89
imp 2265 1131
imp 121 2266
spec 210 5 1306
spec 2267 336 2268
= 345 6
imp 2270 89
all 2271
imp 2272 89
imp 2273 121
spec 424 5 1306
spec 2274 336 2275
mp 1357 2276 1306
mp 2263 2269 2277
mp 1899 2278 1306
mp 236 2259 2279
mp 300 1306 2280
intro 2281
imp 440 261
imp 1152 2283
all 2284
* 265 127
s 2286
= 1915 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 168
= 346 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
imp 2285 2300
imp 2285 89
= 169 2287
imp 2303 89
all 2304
imp 2305 89
+ 2292 17
= 346 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2302 2314
imp 2315 89
imp 2301 2316
imp 2317 89
= 1 17
refl 5
law 2320
subst 2319 5 336 1306 2321
imp 256 261
imp 1152 2323
all 2324
s 1271
* 2326 127
s 2327
= 266 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 6
= 346 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2325 2341
imp 2325 89
= 7 2328
imp 2344 89
all 2345
imp 2346 89
+ 2333 5
= 346 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2343 2355
imp 2356 89
imp 2342 2357
imp 2358 89
* 1196 112
s 2360
= 7 2361
imp 2362 89
all 2363
imp 2364 89
* 1 2361
+ 2366 5
= 127 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2365 2372
imp 2373 89
+ 1100 1
= 2375 2361
imp 2376 89
all 2377
imp 2378 89
+ 2366 336
= 127 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
+ 1196 1
* 1271 127
s 2389
= 2388 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 232
= 346 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
= 7 2390
imp 2404 89
all 2405
imp 2406 89
+ 2395 5
= 346 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
= 336 1
imp 2415 2416
imp 2403 2417
* 1438 346
s 2419
= 169 2420
imp 2421 89
all 2422
imp 2423 89
* 1 2420
+ 2425 17
= 307 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
= 7 2420
imp 2434 89
all 2435
imp 2436 89
+ 2425 5
= 307 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
imp 2445 104
imp 2433 2446
all 2447
= 169 1991
imp 2449 89
all 2450
imp 2451 89
+ 1996 17
= 336 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2004 104
imp 2460 2461
all 2462
all 2463
= 232 613
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 611 2469
imp 2470 89
= 232 763
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 762 2476
imp 2477 89
imp 2478 104
imp 2471 2479
all 2480
all 2481
all 2482
spec 776 112 1306
spec 2483 17 2484
spec 2464 336 2485
spec 2448 307 2486
spec 2418 1 2487
* 1196 346
s 2489
= 2375 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 336
= 307 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
= 2388 1196
imp 2504 89
all 2505
imp 2506 89
+ 1271 1
= 2508 1271
imp 2509 89
all 2510
imp 2511 89
* 1271 307
s 2513
= 7 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 5
= 336 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 2415
imp 2512 2528
spec 1958 336 1306
spec 2529 307 2530
spec 92 1100 1306
mp 2507 2531 2532
mp 2503 2533 1306
mp 2387 2488 2534
= 169 576
imp 2536 89
all 2537
imp 2538 89
* 1 576
+ 2540 17
= 346 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
subst 2548 5 336 1306 1306
mp 2374 2535 2549
subst 2359 307 1 2550 1306
subst 2318 336 5 2322 2551
mp 300 1306 2552
intro 2553
mp 1899 2282 2554
intro 2555
dne 2556
intro 2557
intro 2558
gen 2559
gen 2560
mp 1360 1306 2561
mp 1377 2562 1306
intro 2563
mp 1380 1897 2564
intro 2565
mp 1383 1836 2566
intro 2567
mp 1834 1835 2568
intro 2569
intro 2570
intro 1306
mp 1764 1306 2572
mp 1763 1306 1306
intro 2574
dne 2575
intro 2576
mp 1778 2573 2577
intro 2578
mp 1781 2571 2579
intro 2580
mp 1651 1306 1306
intro 2582
intro 2583
mp 1653 1306 2584
intro 2585
dne 2586
mp 1651 2581 2587
intro 2588
mp 1377 1306 1306
intro 2590
intro 2591
mp 1653 1306 2592
intro 2593
dne 2594
mp 1377 2589 2595
intro 2596
mp 1654 2597 1306
mp 1760 1306 2598
intro 2599
gen 2600
mp 1656 1306 2601
intro 2602
dne 2603
mp 1735 1306 2604
intro 2605
gen 2606
mp 1659 1710 2607
intro 2608
dne 2609
intro 2610
mp 824 1306 1306
intro 2612
intro 2613
mp 919 1306 2614
intro 2615
dne 2616
mp 824 2611 2617
intro 2618
mp 917 1306 1306
intro 2620
intro 2621
mp 919 1306 2622
intro 2623
dne 2624
mp 917 2619 2625
intro 2626
mp 920 1306 1306
intro 2628
intro 2629
mp 922 1306 2630
intro 2631
dne 2632
mp 920 2627 2633
intro 2634
mp 231 1306 1306
intro 2636
intro 2637
mp 922 1306 2638
intro 2639
dne 2640
mp 231 2635 2641
intro 2642
mp 923 2643 1306
mp 1389 1306 2644
intro 2645
gen 2646
mp 925 1306 2647
intro 2648
dne 2649
mp 1353 1306 2650
intro 2651
gen 2652
mp 928 1306 2653
intro 2654
dne 2655
intro 2656
intro 2657
gen 2658
gen 2659
gen 2660
mp 973 1634 2661
intro 2662
* 344 336
s 2664
= 7 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 5
= 232 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
all 2679
imp 876 89
all 2681
imp 2682 89
= 252 244
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 242 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
all 2693
spec 491 307 1306
spec 2694 346 2695
spec 2683 5 2696
= 169 2665
imp 2698 89
all 2699
imp 2700 89
+ 2670 17
= 232 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
* 305 232
s 2710
= 7 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 5
= 867 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
= 169 539
imp 2725 89
all 2726
imp 2727 89
* 1 539
+ 2729 17
= 307 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
= 7 539
imp 2738 89
all 2739
imp 2740 89
+ 2729 5
= 307 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
* 305 307
s 2750
= 169 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 17
= 336 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
= 7 2751
imp 2765 89
all 2766
imp 2767 89
+ 2756 5
= 336 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 104
imp 2764 2777
* 347 336
s 2779
= 169 2780
imp 2781 89
all 2782
imp 2783 89
* 1 2780
+ 2785 17
= 232 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
= 7 2780
imp 2794 89
all 2795
imp 2796 89
+ 2785 5
= 232 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 2805 104
imp 2793 2806
all 2807
* 344 232
s 2809
= 169 2810
imp 2811 89
all 2812
imp 2813 89
* 1 2810
+ 2815 17
= 867 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2814 2821
imp 2822 89
= 7 2810
imp 2824 89
all 2825
imp 2826 89
+ 2815 5
= 867 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 104
imp 2823 2836
all 2837
all 2838
= 252 613
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 611 2844
imp 2845 89
= 252 763
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 762 2851
imp 2852 89
imp 2853 104
imp 2846 2854
all 2855
all 2856
all 2857
spec 776 346 1306
spec 2858 127 2859
spec 2839 17 2860
spec 2808 1 2861
spec 2778 5 2862
imp 2724 2776
imp 1060 2864
imp 828 2101
all 2866
spec 2867 17 1306
spec 2865 1 2868
mp 977 2869 1306
mp 2678 2870 1306
mp 2749 2863 2871
mp 2737 2872 1306
subst 2724 1 5 2873 1306
mp 2709 1306 2874
intro 2875
gen 2876
mp 2680 2697 2877
intro 2878
dne 2879
intro 2880
intro 2881
intro 2882
gen 2883
gen 2884
gen 2885
gen 2886
gen 2887
gen 2888
gen 2889
mp 901 2663 2890
intro 2891
imp 519 440
imp 401 2893
all 2894
+ 346 17
+ 2896 1
= 2897 5
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
imp 2904 89
imp 401 2905
imp 2906 89
imp 2907 89
all 2908
+ 307 112
+ 2910 1
= 2911 5
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 443 2916
imp 2917 89
imp 2918 89
imp 401 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
spec 453 113 1306
spec 2924 5 2925
imp 876 251
imp 340 2927
all 2928
all 2929
imp 2930 89
imp 1008 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 843 796
imp 828 2940
all 2941
all 2942
imp 2943 89
all 2944
+ 346 1
= 2946 5
imp 2947 89
all 2948
imp 2949 89
= 8 346
imp 2951 89
all 2952
imp 2953 89
imp 2954 440
imp 401 2955
all 2956
+ 307 1
= 2958 5
imp 2959 89
all 2960
imp 2961 89
imp 876 796
imp 340 2963
all 2964
all 2965
imp 2966 89
all 2967
imp 2968 89
imp 2962 2969
imp 2957 2970
imp 401 2971
+ 336 1
= 2973 5
imp 2974 89
all 2975
imp 2976 89
imp 2100 796
imp 662 2978
all 2979
all 2980
imp 2981 89
all 2982
imp 2983 89
imp 2977 2984
imp 443 2985
imp 401 2986
all 2987
+ 232 1
= 2989 5
imp 2990 89
all 2991
imp 2992 89
= 1148 670
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 668 2998
imp 2999 89
imp 3000 796
imp 662 3001
all 3002
all 3003
imp 3004 89
all 3005
imp 3006 89
imp 2993 3007
imp 443 3008
imp 401 3009
all 3010
all 3011
spec 809 127 1306
spec 3012 112 3013
spec 2988 17 3014
spec 2972 1 3015
mp 401 3016 1306
mp 2895 3017 1306
= 2946 2896
imp 3019 89
all 3020
imp 3021 89
= 2958 2910
imp 3023 89
all 3024
imp 3025 89
imp 2915 2962
imp 3026 3027
= 2973 17
imp 3029 89
all 3030
imp 3031 89
imp 108 2977
imp 3032 3033
all 3034
+ 127 5
spec 125 127 1306
spec 3035 3036 3037
spec 3028 1 3038
= 3036 3036
spec 3020 5 1306
refl 3036
law 3042
mp 3040 3041 3043
intro 3044
mp 3022 3039 3045
mp 2901 3046 1306
mp 2950 3018 3047
imp 2100 251
imp 236 3049
all 3050
all 3051
imp 3052 89
imp 1080 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
* 347 112
s 3062
= 306 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 127
= 5 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
= 127 1640
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 1638 3081
imp 3082 89
= 112 1640
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 1638 3088
imp 3089 89
imp 3083 3090
imp 340 3091
all 3092
all 3093
imp 3094 89
imp 3076 3095
imp 3096 89
imp 3097 89
all 3098
imp 2954 260
imp 401 3100
all 3101
= 8 307
imp 3103 89
all 3104
imp 3105 89
imp 3106 648
imp 401 3107
all 3108
* 308 127
s 3110
= 169 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 17
= 5 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
= 346 670
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 668 3129
imp 3130 89
imp 3131 684
imp 236 3132
all 3133
all 3134
imp 3135 89
imp 3124 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 436 3141
imp 3109 3142
imp 644 3143
imp 436 523
imp 401 3145
all 3146
= 5 2730
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 2728 3152
imp 3153 89
= 307 836
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 834 3159
imp 3160 89
= 112 836
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 834 3166
imp 3167 89
imp 3161 3168
imp 662 3169
all 3170
all 3171
imp 3172 89
imp 3154 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 519 3178
imp 3147 3179
imp 515 3180
all 3181
spec 700 1 1306
spec 699 5 3183
spec 3182 112 3184
spec 3144 17 3185
mp 397 3186 1306
mp 3102 3187 1306
= 2911 17
imp 3189 89
all 3190
imp 3191 89
= 113 2910
imp 3193 89
all 3194
imp 3195 89
+ 336 127
= 128 3197
imp 3198 89
all 3199
imp 3200 89
+ 3197 1
= 3202 5
imp 3203 89
all 3204
imp 3205 89
imp 3206 781
imp 3201 3207
= 2946 17
imp 3209 89
all 3210
imp 3211 89
imp 108 2950
imp 3212 3213
all 3214
spec 125 17 1306
spec 3215 2896 3216
spec 3208 5 3217
+ 17 346
= 3219 2896
spec 3194 346 1306
+ 1 112
= 113 3222
spec 15 17 1306
spec 3223 346 3224
mp 3220 3221 3225
intro 3226
mp 3196 3218 3227
mp 3192 3228 1306
mp 117 3188 3229
= 1433 1102
imp 3231 89
all 3232
imp 3233 89
+ 1107 307
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 2123 251
imp 1096 3243
all 3244
all 3245
imp 3246 89
imp 3242 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
spec 3253 1 1306
imp 876 3090
imp 340 3257
all 3258
all 3259
imp 3260 89
imp 3076 3261
imp 3262 89
spec 3056 17 1306
mp 3076 1306 1306
= 345 232
imp 3266 89
all 3267
imp 3268 89
= 346 1997
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 1995 3274
imp 3275 89
= 127 1997
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 1995 3281
imp 3282 89
imp 3276 3283
imp 3269 3284
= 346 836
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 834 3290
imp 3291 89
imp 3161 3292
imp 1096 3293
all 3294
spec 3295 5 1306
spec 3285 1 3296
mp 340 3297 1306
* 344 867
s 3299
= 7 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 5
= 252 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
imp 3313 3276
imp 3269 3314
imp 2123 3161
imp 1096 3316
all 3317
spec 3318 5 1306
spec 3315 1 3319
mp 340 3320 1306
mp 876 3321 1306
mp 3083 3298 3322
intro 3323
intro 3324
gen 3325
gen 3326
mp 3260 3265 3327
intro 3328
mp 3263 3264 3329
intro 3330
mp 3058 3256 3331
intro 3332
intro 3333
mp 3094 1306 1306
intro 3335
intro 3336
mp 3096 1306 3337
intro 3338
dne 3339
mp 3094 3334 3340
intro 3341
intro 3265
intro 3343
mp 3096 1306 3344
intro 3345
dne 3346
mp 3076 3342 3347
intro 3348
mp 3097 3349 1306
mp 3255 1306 3350
intro 3351
gen 3352
mp 3099 3230 3353
intro 3354
dne 3355
mp 3061 1306 3356
intro 3357
gen 3358
mp 2945 3048 3359
intro 3360
dne 3361
intro 3362
mp 2901 1306 1306
intro 3364
intro 3365
mp 2903 1306 3366
intro 3367
dne 3368
mp 2901 3363 3369
intro 3370
mp 2895 1306 1306
intro 3372
intro 3373
mp 2903 1306 3374
intro 3375
dne 3376
mp 2895 3371 3377
intro 3378
mp 2904 1306 1306
intro 3380
intro 3381
mp 2906 1306 3382
intro 3383
dne 3384
mp 2904 3379 3385
intro 3386
mp 401 1306 1306
intro 3388
intro 3389
mp 2906 1306 3390
intro 3391
dne 3392
mp 401 3387 3393
intro 3394
mp 2907 3395 1306
mp 2939 1306 3396
intro 3397
gen 3398
mp 2909 2926 3399
intro 3400
dne 3401
gen 3402
gen 3403
gen 3404
gen 3405
mp 860 2892 3406
intro 3407
= 169 127
imp 3409 89
all 3410
imp 3411 89
imp 843 3090
imp 3412 3413
all 3414
all 3415
imp 3416 89
all 3417
imp 3418 89
imp 436 3419
all 3420
= 25 17
imp 3422 89
all 3423
imp 3424 89
spec 3420 5 1306
spec 92 5 1306
mp 3425 3426 3427
intro 3428
= 169 305
imp 3430 89
all 3431
imp 3432 89
imp 3433 3413
all 3434
all 3435
imp 3436 89
all 3437
imp 3438 89
imp 574 3439
imp 3420 3440
all 3441
= 2 17
imp 3443 89
all 3444
imp 3445 89
= 169 0
imp 3447 89
all 3448
imp 3449 89
imp 3450 797
all 3451
all 3452
imp 3453 89
all 3454
imp 3455 89
imp 3446 3456
ind 3420
= 0 244
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 242 3463
imp 3464 89
imp 1647 3465
imp 3450 3466
all 3467
all 3468
spec 3454 0 1306
= 169 17
imp 3471 89
all 3472
imp 3473 89
spec 181 5 1306
= 345 0
imp 3476 89
all 3477
imp 3478 89
imp 97 1131
imp 3479 3480
= 306 17
imp 3482 89
all 3483
imp 3484 89
= 306 5
imp 3486 89
all 3487
imp 3488 89
imp 108 3489
imp 3485 3490
all 3491
spec 125 6 1306
spec 3492 0 3493
spec 3481 5 3494
mp 3450 3495 1306
spec 97 5 1306
mp 3446 3496 3497
mp 3474 3475 3498
intro 3499
dne 3500
intro 3501
intro 3502
gen 3503
gen 3504
mp 3469 3470 3505
intro 3506
intro 3507
mp 3457 3458 3508
mp 436 1306 1306
= 169 347
imp 3511 89
all 3512
imp 3513 89
imp 876 684
imp 3514 3515
all 3516
all 3517
imp 3518 89
all 3519
imp 3520 89
imp 2004 89
all 3522
imp 843 89
all 3524
imp 3525 89
= 867 244
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 242 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
all 3536
spec 491 346 1306
spec 3537 127 3538
spec 3526 5 3539
imp 2100 3168
imp 935 3541
all 3542
all 3543
imp 3544 89
all 3545
imp 3546 89
* 305 346
s 3548
= 169 3549
imp 3550 89
all 3551
imp 3552 89
* 1 3549
+ 3554 17
= 5 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3553 3560
imp 3561 89
imp 3292 3168
imp 828 3563
all 3564
all 3565
imp 3566 89
imp 3562 3567
imp 3568 89
imp 3569 89
all 3570
= 216 346
imp 3572 89
all 3573
imp 3574 89
imp 2954 1064
imp 401 3576
all 3577
* 347 307
s 3579
= 169 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 17
= 5 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
= 307 869
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 866 3598
imp 3599 89
= 112 869
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 866 3605
imp 3606 89
imp 3600 3607
imp 340 3608
all 3609
all 3610
imp 3611 89
imp 3593 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 2954 3617
imp 3578 3618
imp 3575 3619
= 216 307
imp 3621 89
all 3622
imp 3623 89
imp 436 1144
imp 401 3625
all 3626
= 5 2702
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 2701 3632
imp 3633 89
= 336 2093
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 2091 3639
imp 3640 89
= 112 2093
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 2091 3646
imp 3647 89
imp 3641 3648
imp 662 3649
all 3650
all 3651
imp 3652 89
imp 3634 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3106 3658
imp 3627 3659
imp 3624 3660
all 3661
= 232 670
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 668 3667
imp 3668 89
imp 3669 684
imp 662 3670
all 3671
all 3672
imp 3673 89
imp 658 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 436 3679
imp 651 3680
imp 644 3681
all 3682
all 3683
spec 700 5 1306
spec 3684 112 3685
spec 3662 17 3686
spec 3620 1 3687
mp 515 3688 1306
= 8 336
imp 3690 89
all 3691
imp 3692 89
imp 3693 1064
imp 401 3694
spec 3695 1 1306
mp 401 3696 1306
= 128 307
imp 3698 89
all 3699
imp 3700 89
= 25 346
imp 3702 89
all 3703
imp 3704 89
imp 2950 108
imp 3705 3706
spec 125 1 1306
spec 124 112 3708
spec 3707 346 3709
mp 519 3710 1306
mp 3701 3711 1306
mp 3106 3697 3712
intro 3713
intro 3714
gen 3715
mp 526 3689 3716
= 2973 127
imp 3718 89
all 3719
imp 3720 89
imp 2993 108
imp 2263 3722
spec 124 307 3708
spec 3723 112 3724
* 305 336
s 3726
= 7 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 5
= 232 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
= 8 232
imp 3741 89
all 3742
imp 3743 89
imp 3740 3744
= 8 867
imp 3746 89
all 3747
imp 3748 89
imp 876 3749
all 3750
= 8 252
imp 3752 89
all 3753
imp 3754 89
imp 2690 3755
all 3756
all 3757
spec 705 307 1306
spec 3758 346 3759
spec 3751 17 3760
spec 3745 1 3761
mp 2004 3762 1306
mp 3693 3725 3763
mp 3721 3764 1306
mp 519 3717 3765
imp 2123 3607
imp 1321 3767
all 3768
all 3769
imp 3770 89
all 3771
imp 3772 89
spec 3771 1 1306
= 5 346
imp 3775 89
= 307 2828
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 2827 3781
imp 3782 89
= 127 2828
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 2827 3788
imp 3789 89
imp 3783 3790
imp 1233 3791
= 346 2093
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 2091 3797
imp 3798 89
imp 3641 3799
imp 236 3800
all 3801
spec 3802 5 1306
spec 3792 1 3803
mp 828 3804 1306
* 344 252
s 3806
= 7 3807
imp 3808 89
all 3809
imp 3810 89
* 1 3807
+ 3812 5
= 1148 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
imp 3820 3783
imp 1233 3821
imp 2147 3641
imp 236 3823
all 3824
spec 3825 5 1306
spec 3822 1 3826
mp 828 3827 1306
mp 2100 3828 1306
mp 3292 3805 3829
intro 3830
= 25 307
imp 3832 89
all 3833
imp 3834 89
spec 2267 346 2268
spec 2274 346 2275
mp 935 3837 1306
mp 3835 3836 3838
mp 3776 3839 1306
mp 828 3831 3840
mp 3168 1306 3841
intro 3842
* 6 232
s 3844
= 169 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 17
= 127 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
subst 2319 5 346 1306 2321
* 308 867
s 3860
= 7 3861
imp 3862 89
all 3863
imp 3864 89
* 1 3861
+ 3866 5
= 252 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3865 3872
imp 3873 89
* 1100 232
s 3875
= 7 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 5
= 127 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
= 306 3861
imp 3890 89
all 3891
imp 3892 89
+ 3866 127
= 252 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
* 1100 252
s 3902
= 1068 3903
imp 3904 89
all 3905
imp 3906 89
* 1 3903
+ 3908 346
= 1148 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3907 3914
imp 3915 89
= 7 3903
imp 3917 89
all 3918
imp 3919 89
+ 3908 5
= 1148 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
= 127 1
imp 3928 3929
imp 3916 3930
* 1196 1148
s 3932
= 169 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 17
= 1236 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
= 7 3933
imp 3947 89
all 3948
imp 3949 89
+ 3938 5
= 1236 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 3958 104
imp 3946 3959
all 3960
* 344 1236
s 3962
= 169 3963
imp 3964 89
all 3965
imp 3966 89
* 1 3963
+ 3968 17
= 1491 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3967 3974
imp 3975 89
= 7 3963
imp 3977 89
all 3978
imp 3979 89
+ 3968 5
= 1491 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 104
imp 3976 3989
all 3990
all 3991
= 2198 613
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 611 3997
imp 3998 89
= 2198 763
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 762 4004
imp 4005 89
imp 4006 104
imp 3999 4007
all 4008
all 4009
all 4010
spec 776 867 1306
spec 4011 232 4012
spec 3992 346 4013
spec 3961 112 4014
spec 3931 1 4015
mp 3901 4016 1306
mp 3874 4017 1306
subst 3889 112 1 4018 1306
intro 4019
* 6 252
s 4021
= 169 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 17
= 1148 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
= 1 307
refl 346
law 4037
subst 4036 346 5 3859 4038
subst 4035 5 346 4039 1306
mp 3874 4020 4040
subst 3858 346 5 3859 4041
mp 3168 1306 4042
intro 4043
mp 3776 3843 4044
intro 4045
dne 4046
intro 4047
intro 4048
gen 4049
gen 4050
mp 3544 3774 4051
intro 4052
intro 4053
mp 3566 1306 1306
intro 4055
intro 4056
mp 3568 1306 4057
intro 4058
dne 4059
mp 3566 4054 4060
intro 4061
mp 3562 1306 1306
intro 4063
intro 4064
mp 3568 1306 4065
intro 4066
dne 4067
mp 3562 4062 4068
intro 4069
mp 3569 4070 1306
mp 3773 1306 4071
intro 4072
gen 4073
mp 3571 3766 4074
intro 4075
dne 4076
mp 3547 1306 4077
intro 4078
gen 4079
mp 3523 3540 4080
intro 4081
dne 4082
mp 3521 1306 4083
intro 4084
gen 4085
mp 3418 3510 4086
intro 4087
dne 4088
intro 4089
= 25 168
imp 4091 89
all 4092
imp 4093 89
imp 186 108
imp 4094 4095
spec 124 193 3708
spec 4096 17 4097
spec 102 1 1306
mp 102 4098 4099
mp 574 4100 1306
mp 436 4090 4101
intro 4102
intro 4103
gen 4104
mp 3442 3509 4105
mp 3421 3429 4106
intro 4107
intro 4108
intro 4109
gen 4110
gen 4111
gen 4112
gen 4113
mp 810 3408 4114
intro 4115
+ 621 5
= 4117 346
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 762 4122
imp 4123 89
+ 621 17
= 4125 346
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 611 4130
imp 4131 89
= 345 3549
imp 4133 89
all 4134
imp 4135 89
* 3549 1
+ 4137 112
= 4138 307
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4136 4143
imp 4144 89
= 7 3549
imp 4146 89
all 4147
imp 4148 89
+ 4137 5
= 4150 307
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
imp 4157 2264
imp 4145 4158
* 3580 1
+ 4160 17
= 4161 336
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 3584 4166
imp 4167 89
= 7 3580
imp 4169 89
all 4170
imp 4171 89
+ 4160 5
= 4173 336
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 104
imp 4168 4181
all 4182
= 733 232
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 732 4188
imp 4189 89
= 460 232
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 458 4195
imp 4196 89
imp 4197 104
imp 4190 4198
all 4199
all 4200
spec 752 127 1306
spec 4201 237 4202
spec 4183 5 4203
spec 4159 1 4204
+ 3554 5
= 307 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4149 4211
imp 4212 89
imp 4213 4157
* 664 1
+ 4215 5
= 4216 336
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 668 4221
imp 4222 89
imp 677 4223
all 4224
= 232 244
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 242 4230
imp 4231 89
= 474 232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 242 4237
imp 4238 89
imp 4232 4239
all 4240
all 4241
spec 757 127 1306
spec 4242 112 4243
spec 4225 17 4244
spec 4214 5 4245
mp 620 4246 1306
mp 4132 4205 4247
spec 4214 1 4245
mp 770 4249 1306
mp 4124 4248 4250
intro 4251
intro 4252
gen 4253
gen 4254
gen 4255
gen 4256
gen 4257
mp 777 4116 4258
intro 4259
mp 242 1306 1306
intro 4261
intro 4262
mp 250 1306 4263
intro 4264
dne 4265
mp 242 1306 4266
mp 248 1306 1306
intro 4268
intro 4269
mp 250 1306 4270
intro 4271
dne 4272
spec 4127 1 1306
* 579 5
+ 4275 17
= 4276 1
= 1 346
refl 127
law 4279
subst 4278 127 244 1306 4280
= 4276 42
= 621 612
spec 66 238 1306
spec 4283 1 4284
refl 474
law 4286
subst 4282 473 243 4285 4287
subst 4277 244 127 4281 4288
mp 475 4274 4289
intro 4290
mp 4129 1306 4291
intro 4292
gen 4293
mp 247 4273 4294
intro 4295
dne 4296
mp 478 4267 4297
intro 4298
intro 4299
gen 4300
gen 4301
gen 4302
gen 4303
mp 758 4260 4304
intro 4305
imp 719 89
all 4307
= 112 17
+ 714 17
= 715 4310
+ 1 127
= 4312 3222
= 127 112
imp 4313 4314
+ 1 346
= 4316 13
= 346 5
imp 4317 4318
all 4319
spec 46 112 1306
spec 4320 17 4321
spec 4315 714 4322
* 347 17
+ 4324 127
= 4325 1
= 307 1
* 347 1
+ 4328 112
+ 4324 112
= 4329 4330
= 1 5
imp 436 2264
imp 121 4333
spec 214 5 1306
spec 4334 1 4335
= 345 347
imp 4337 89
all 4338
imp 4339 89
= 306 308
imp 4341 89
all 4342
imp 4343 89
+ 348 112
= 4345 307
+ 4328 127
= 4347 307
imp 4348 204
imp 4346 4349
imp 4344 4350
= 1068 1100
imp 4352 89
all 4353
imp 4354 89
+ 309 127
= 4356 336
* 308 1
+ 4358 346
= 4359 336
imp 4360 204
imp 4357 4361
imp 4355 4362
all 4363
= 1433 1196
imp 4365 89
all 4366
imp 4367 89
+ 1101 346
= 4369 232
* 1100 1
+ 4371 17
= 4372 232
imp 4373 204
imp 4370 4374
imp 4368 4375
all 4376
all 4377
= 306 1271
imp 4379 89
all 4380
imp 4381 89
+ 1197 112
= 4383 867
* 1196 1
+ 4385 17
= 4386 867
imp 4387 204
imp 4384 4388
imp 4382 4389
all 4390
all 4391
all 4392
= 715 252
= 718 252
imp 4395 204
imp 4394 4396
imp 713 4397
all 4398
all 4399
all 4400
all 4401
spec 727 346 1306
spec 4402 127 4403
spec 4393 17 4404
spec 4378 112 4405
spec 4364 1 4406
spec 4351 5 4407
mp 4340 4408 1306
mp 719 4409 1306
mp 716 4410 1306
mp 108 4336 4411
= 1068 308
imp 4413 89
all 4414
imp 4415 89
= 4325 307
= 4329 307
imp 4418 436
imp 4417 4419
imp 4416 4420
= 1433 1100
imp 4422 89
all 4423
imp 4424 89
+ 309 346
= 4426 336
+ 4358 127
= 4428 336
imp 4429 204
imp 4427 4430
imp 4425 4431
all 4432
= 2375 1196
imp 4434 89
all 4435
imp 4436 89
+ 1101 307
= 4438 232
imp 4439 4374
imp 4437 4440
all 4441
all 4442
spec 4393 112 4404
spec 4443 17 4444
spec 4433 5 4445
spec 4421 1 4446
mp 713 4447 1306
mp 716 4448 1306
mp 719 4449 1306
mp 204 4412 4450
subst 2319 5 1 4451 2321
refl 1
law 4453
subst 4332 1 5 4452 4454
refl 4310
law 4456
subst 4331 5 1 4455 4457
= 1 4345
refl 718
law 4460
subst 4459 718 346 1306 4461
subst 4327 718 4310 4458 4462
subst 4326 346 4310 4463 1306
mp 4311 4323 4464
mp 4309 1306 4465
intro 4466
gen 4467
mp 4308 1306 4468
intro 4469
dne 4470
mp 37 1306 4471
intro 4472
gen 4473
mp 736 1306 4474
intro 4475
dne 4476
intro 4477
mp 744 1306 1306
intro 4479
intro 4480
mp 746 1306 4481
intro 4482
dne 4483
mp 744 4478 4484
intro 4485
mp 458 1306 1306
intro 4487
intro 4488
mp 746 1306 4489
intro 4490
dne 4491
mp 458 4486 4492
intro 4493
mp 747 4494 1306
intro 4495
mp 737 1306 1306
intro 4497
intro 4498
mp 739 1306 4499
intro 4500
dne 4501
mp 737 4496 4502
intro 4503
mp 732 1306 1306
intro 4505
intro 4506
mp 739 1306 4507
intro 4508
dne 4509
mp 732 4504 4510
intro 4511
mp 740 4512 1306
intro 4513
intro 4514
gen 4515
gen 4516
gen 4517
gen 4518
mp 753 4306 4519
intro 4520
s 4325
+ 4522 1
= 4523 4325
imp 4524 89
all 4525
imp 4526 89
spec 181 715 1306
+ 4345 1
= 4529 4325
imp 4530 89
all 4531
imp 4532 89
= 4523 4345
imp 4534 89
all 4535
imp 4536 89
* 308 112
+ 4538 346
s 4539
+ 4540 1
* 308 17
+ 4542 127
= 4541 4543
imp 4544 89
all 4545
imp 4546 89
+ 4543 1
= 4548 5
imp 4549 89
all 4550
imp 4551 89
= 4541 5
imp 4553 89
all 4554
imp 4555 89
imp 4552 4556
imp 4547 4557
* 1100 127
+ 4559 307
s 4560
+ 4561 1
= 4562 17
imp 4563 89
all 4564
imp 4565 89
= 4562 5
imp 4567 89
all 4568
imp 4569 89
imp 108 4570
imp 4566 4571
all 4572
s 715
spec 125 4574 1306
spec 4573 718 4575
spec 4558 715 4576
+ 4324 347
+ 4578 1
= 4579 4345
imp 4580 89
all 4581
imp 4582 89
= 4523 4578
imp 4584 89
all 4585
imp 4586 89
+ 4538 308
= 4541 4588
imp 4589 89
all 4590
imp 4591 89
+ 4588 1
= 4593 5
imp 4594 89
all 4595
imp 4596 89
imp 4597 4556
imp 4592 4598
+ 714 305
spec 4573 4600 4575
spec 4599 718 4601
+ 4324 305
+ 4603 1
= 4604 4578
imp 4605 89
all 4606
imp 4607 89
= 4523 4603
imp 4609 89
all 4610
imp 4611 89
+ 4538 347
= 4541 4613
imp 4614 89
all 4615
imp 4616 89
+ 4613 1
= 4618 5
imp 4619 89
all 4620
imp 4621 89
imp 4622 4556
imp 4617 4623
+ 714 344
spec 4573 4625 4575
spec 4624 4600 4626
= 4574 4625
= 4522 1
imp 4629 4556
spec 110 4574 1306
spec 4630 4625 4631
= 1 4603
addS 714 112
law 4634
refl 4625
law 4636
subst 4633 4625 4574 4635 4637
mp 4628 4632 4638
mp 4612 4627 4639
+ 4324 1
= 4641 4324
imp 4642 89
all 4643
imp 4644 89
+ 4538 1
= 4646 4538
imp 4647 89
all 4648
imp 4649 89
= 1068 5
imp 4651 89
all 4652
imp 4653 89
+ 4538 5
= 4618 4655
imp 4656 89
all 4657
imp 4658 89
imp 4654 4659
imp 4650 4660
+ 4559 1
= 4662 4559
imp 4663 89
all 4664
imp 4665 89
+ 4559 17
+ 4667 1
+ 4559 5
= 4668 4669
imp 4670 89
all 4671
imp 4672 89
imp 108 4673
imp 4666 4674
all 4675
+ 2489 1
= 4677 112
imp 4678 89
all 4679
imp 4680 89
+ 2489 17
+ 4682 1
= 4683 135
imp 4684 89
all 4685
imp 4686 89
imp 108 4687
imp 4681 4688
all 4689
all 4690
spec 144 714 1306
spec 4691 714 4692
spec 4676 344 4693
spec 4661 305 4694
spec 92 714 1306
mp 4645 4695 4696
mp 713 4697 1306
mp 4608 4640 4698
mp 4587 4602 4699
+ 348 1
= 4701 4345
imp 4702 89
all 4703
imp 4704 89
= 4579 348
imp 4706 89
all 4707
imp 4708 89
= 4593 4542
imp 4710 89
all 4711
imp 4712 89
+ 4542 1
= 4714 5
imp 4715 89
all 4716
imp 4717 89
imp 4718 4597
imp 4713 4719
+ 4559 1100
+ 4721 1
= 4722 17
imp 4723 89
all 4724
imp 4725 89
= 4722 5
imp 4727 89
all 4728
imp 4729 89
imp 108 4730
imp 4726 4731
all 4732
spec 125 4600 1306
spec 4733 717 4734
spec 4720 718 4735
* 347 168
+ 4737 1
= 4738 348
imp 4739 89
all 4740
imp 4741 89
= 4579 4737
imp 4743 89
all 4744
imp 4745 89
* 308 344
= 4593 4747
imp 4748 89
all 4749
imp 4750 89
+ 4747 1
= 4752 5
imp 4753 89
all 4754
imp 4755 89
imp 4756 4597
imp 4751 4757
* 305 6
spec 4733 4759 4734
spec 4758 717 4760
= 4600 4759
= 4578 1
imp 4763 4597
spec 110 4600 1306
spec 4764 4759 4765
= 1 4737
mulS 305 5
law 4768
refl 4759
law 4770
subst 4767 4759 4600 4769 4771
mp 4762 4766 4772
mp 4746 4761 4773
= 1068 347
imp 4775 89
all 4776
imp 4777 89
= 1433 308
imp 4779 89
all 4780
imp 4781 89
= 4752 309
imp 4783 89
all 4784
imp 4785 89
imp 1131 4786
imp 4782 4787
= 2375 1100
imp 4789 89
all 4790
imp 4791 89
* 1100 17
+ 4793 1
= 4794 1101
imp 4795 89
all 4796
imp 4797 89
imp 108 4798
imp 4792 4799
all 4800
= 2388 112
imp 4802 89
all 4803
imp 4804 89
* 1196 17
+ 4806 1
= 4807 148
imp 4808 89
all 4809
imp 4810 89
imp 108 4811
imp 4805 4812
all 4813
all 4814
spec 157 305 1306
spec 4815 305 4816
spec 4801 6 4817
spec 4788 1 4818
spec 92 305 1306
mp 4778 4819 4820
mp 186 4821 1306
mp 4742 4774 4822
mp 4709 4736 4823
= 718 718
spec 4703 17 1306
mp 4825 4826 4461
intro 4827
mp 4705 4824 4828
mp 4583 4700 4829
mp 4537 4577 4830
= 718 715
= 4345 1
imp 4833 4552
spec 110 718 1306
spec 4834 715 4835
= 1 4325
refl 715
law 4838
subst 4837 715 346 1306 4839
subst 4833 346 715 4840 1306
mp 4832 4836 4841
mp 4533 4831 4842
mp 4527 4528 4843
intro 4844
imp 204 89
spec 708 1 1306
spec 707 5 4847
mp 4846 4848 1306
mp 186 4845 4849
intro 4850
dne 4851
intro 4852
intro 4853
intro 4854
gen 4855
gen 4856
gen 4857
gen 4858
gen 4859
gen 4860
mp 728 4521 4861
intro 4862
imp 4332 89
spec 210 1 1306
spec 209 5 4865
imp 444 436
spec 206 5 1306
spec 4867 1 4868
mp 200 4869 1306
mp 204 4866 4870
imp 2264 121
spec 110 5 1306
spec 4872 1 4873
subst 4332 1 5 1306 4454
mp 104 4874 4875
mp 108 1306 4876
intro 4877
mp 4864 4871 4878
intro 4879
gen 4880
gen 4881
mp 709 4863 4882
intro 4883
+ 5 243
= 4885 127
spec 3703 243 1306
* 5 579
+ 17 4888
= 4889 1
= 25 42
spec 15 5 1306
spec 4891 243 4892
subst 4890 244 127 4281 4893
mp 4886 4887 4894
intro 4895
mp 3705 1306 4896
intro 4897
gen 4898
mp 247 4273 4899
intro 4900
dne 4901
intro 4902
gen 4903
gen 4904
gen 4905
gen 4906
mp 706 4884 4907
intro 4908
= 7 127
imp 4910 89
all 4911
imp 4912 89
* 6 346
s 4914
* 4915 1
* 3549 17
s 4917
= 4916 4918
imp 4919 89
all 4920
imp 4921 89
imp 4913 4922
all 4923
imp 4924 89
all 4925
imp 204 523
imp 401 4927
all 4928
* 6 307
s 4930
* 4931 1
* 1991 17
s 4933
= 4932 4934
imp 4935 89
all 4936
imp 4937 89
imp 574 4938
all 4939
imp 4940 89
all 4941
imp 4942 89
imp 4929 4943
imp 515 4944
spec 593 17 1306
spec 4945 5 4946
mp 644 4947 1306
mp 651 4948 1306
+ 3554 112
= 5 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4136 4955
imp 4956 89
imp 843 3168
imp 828 4958
all 4959
all 4960
imp 4961 89
imp 4957 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
s 4275
* 578 346
+ 4969 17
* 4968 4970
+ 346 4971
= 4972 613
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 611 4977
imp 4978 89
* 3580 112
s 4980
* 3579 336
+ 4982 127
* 4981 4983
+ 336 4984
= 4985 670
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 668 4990
imp 4991 89
imp 677 4992
imp 662 4993
all 4994
all 4995
imp 4996 89
imp 4979 4997
imp 4998 89
s 473
* 237 127
+ 5001 5
* 5000 5002
+ 127 5003
spec 4965 5004 1306
= 25 578
imp 5006 89
all 5007
imp 5008 89
imp 121 2273
spec 175 5 1306
spec 5010 237 5011
= 128 578
imp 5013 89
all 5014
imp 5015 89
= 25 127
imp 5017 89
all 5018
imp 5019 89
= 113 346
imp 5021 89
all 5022
imp 5023 89
imp 2950 121
imp 5024 5025
= 128 17
imp 5027 89
all 5028
imp 5029 89
imp 108 781
imp 5030 5031
all 5032
spec 125 5 1306
spec 5033 112 5034
spec 5026 237 5035
mp 5020 5036 1306
+ 1860 1
= 5038 578
imp 5039 89
all 5040
imp 5041 89
= 128 1860
imp 5043 89
all 5044
imp 5045 89
* 51 346
= 2946 5047
imp 5048 89
all 5049
imp 5050 89
+ 5047 1
= 5052 5
imp 5053 89
all 5054
imp 5055 89
imp 5056 2950
imp 5051 5057
= 2958 17
imp 5059 89
all 5060
imp 5061 89
imp 108 2962
imp 5062 5063
all 5064
spec 125 112 1306
spec 5065 1837 5066
spec 5058 237 5067
= 112 1837
imp 3929 2950
spec 110 112 1306
spec 5070 1837 5071
= 1 1860
spec 56 112 1306
refl 1837
law 5075
subst 5073 1837 112 5074 5076
mp 5069 5072 5077
mp 5046 5068 5078
= 128 127
imp 5080 89
all 5081
imp 5082 89
= 216 344
imp 5084 89
all 5085
imp 5086 89
= 216 305
imp 5088 89
all 5089
imp 5090 89
= 5052 714
imp 5092 89
all 5093
imp 5094 89
imp 2950 5095
imp 5091 5096
= 216 347
imp 5098 89
all 5099
imp 5100 89
+ 1875 1
= 5102 348
imp 5103 89
all 5104
imp 5105 89
imp 108 5106
imp 5101 5107
all 5108
= 5102 148
imp 5110 89
all 5111
imp 5112 89
imp 108 5113
imp 644 5114
all 5115
all 5116
spec 157 51 1306
spec 5117 168 5118
spec 5109 112 5119
spec 5097 112 5120
spec 392 17 1306
mp 5087 5121 5122
spec 92 112 1306
mp 5083 5123 5124
mp 5042 5079 5125
mp 5016 5037 5126
mp 5009 5012 5127
mp 611 1306 5128
* 1 5002
+ 5130 127
* 5131 238
+ 5132 5
= 5004 5133
spec 4974 5131 1306
s 621
* 5136 4970
+ 346 5137
* 1 4970
+ 5139 346
* 5140 579
+ 5141 17
= 5138 5142
s 4137
* 3548 307
+ 5145 5
* 5144 5146
+ 307 5147
* 1 5146
+ 5149 307
* 5150 3549
+ 5151 5
= 5148 5152
all 5153
s 4160
* 3579 17
+ 5156 5
* 5155 5157
+ 17 5158
* 1 5157
+ 5160 17
* 5161 3580
+ 5162 5
= 5159 5163
all 5164
all 5165
spec 606 237 1306
spec 5166 127 5167
spec 5154 5 5168
spec 5143 1 5169
mp 5134 5135 5170
intro 5171
mp 4976 5129 5172
intro 5173
mp 4979 1306 5174
= 4215 4984
imp 5176 89
all 5177
imp 5178 89
* 2665 1
= 5180 5
imp 5181 89
all 5182
imp 5183 89
+ 232 5
= 5185 2702
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 2701 5190
imp 5191 89
imp 5184 5192
imp 2709 5193
+ 5145 112
* 4918 5195
= 169 2711
imp 5197 89
all 5198
imp 5199 89
+ 2716 17
= 867 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5200 5206
imp 5207 89
* 2711 1
= 5209 5
imp 5210 89
all 5211
imp 5212 89
+ 867 5
= 5214 5201
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5200 5219
imp 5220 89
imp 5213 5221
imp 5208 5222
all 5223
= 169 3300
imp 5225 89
all 5226
imp 5227 89
+ 3305 17
= 252 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
* 3300 1
= 5237 5
imp 5238 89
all 5239
imp 5240 89
+ 252 5
= 5242 5229
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5228 5247
imp 5248 89
imp 5241 5249
imp 5236 5250
all 5251
all 5252
= 1148 613
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 611 5258
imp 5259 89
+ 1148 5
= 5261 613
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 611 5266
imp 5267 89
imp 625 5268
imp 5260 5269
all 5270
all 5271
all 5272
spec 639 307 1306
spec 5273 346 5274
spec 5253 5 5275
spec 5224 1 5276
spec 5194 5196 5277
mp 677 5278 1306
= 4215 4981
imp 5280 89
all 5281
imp 5282 89
* 308 336
s 5284
* 5285 127
s 5286
= 5180 5287
imp 5288 89
all 5289
imp 5290 89
* 5287 5
= 5180 5292
imp 5293 89
all 5294
imp 5295 89
imp 5291 5296
= 5209 17
imp 5298 89
all 5299
imp 5300 89
= 5209 69
imp 5302 89
all 5303
imp 5304 89
imp 5301 5305
all 5306
spec 421 4915 1306
spec 5307 4918 5308
spec 5297 5195 5309
= 7 307
imp 5311 89
all 5312
imp 5313 89
* 6 336
s 5315
* 5316 1
= 5317 5287
imp 5318 89
all 5319
imp 5320 89
imp 5314 5321
spec 5322 5 1306
mp 662 5323 1306
mp 5283 5310 5324
mp 5179 5279 5325
intro 5326
intro 5327
gen 5328
gen 5329
mp 4996 5175 5330
intro 5331
mp 4999 5005 5332
intro 5333
mp 4967 1306 5334
intro 5335
gen 5336
mp 4926 4949 5337
intro 5338
dne 5339
intro 5340
intro 5341
intro 5342
gen 5343
gen 5344
gen 5345
gen 5346
mp 701 4909 5347
intro 5348
mp 611 1306 1306
intro 5350
intro 5351
mp 619 1306 5352
intro 5353
dne 5354
mp 611 1306 5355
mp 617 1306 1306
intro 5357
intro 5358
mp 619 1306 5359
intro 5360
dne 5361
+ 307 17
= 5363 4950
imp 5364 89
all 5365
imp 5366 89
= 4137 17
imp 5368 89
all 5369
+ 336 112
+ 3585 127
= 5371 5372
imp 5373 89
all 5374
imp 5375 89
* 8 3549
+ 5377 112
= 5363 5378
spec 5374 8 1306
* 18 3580
+ 5381 127
= 3222 5382
* 5 3549
+ 5384 112
= 1 336
refl 307
law 5387
subst 5386 307 5385 1306 5388
* 17 3580
+ 5390 127
+ 5391 1
= 5392 5382
= 1 112
* 3580 5
= 1 5395
refl 4137
law 5397
subst 5396 4137 17 1306 5398
refl 17
law 5400
subst 5394 17 4137 5399 5401
+ 5391 5395
= 5403 1
* 127 346
* 1 5405
* 1 346
* 5 5405
* 5 346
+ 5409 112
+ 5408 5410
+ 5 5411
+ 5407 5412
+ 5406 5413
+ 1 5414
= 1 5382
= 5382 1
+ 5408 5409
+ 5 5418
+ 5407 5419
+ 5406 5420
+ 1 5421
+ 5422 112
* 346 307
* 5 5424
* 5 307
* 17 5424
* 17 307
+ 5427 5428
+ 17 5429
+ 5426 5430
+ 5425 5431
+ 5 5432
+ 5433 127
= 5434 1
+ 5421 112
+ 1 5436
+ 5432 127
+ 5 5438
= 5439 8
= 5438 1
+ 5420 112
+ 5406 5442
+ 5431 127
+ 5425 5444
+ 5425 1
= 5445 5446
= 5444 1
+ 5419 112
+ 5407 5449
+ 5430 127
+ 5426 5451
+ 5426 1
= 5452 5453
= 5451 1
+ 5418 112
+ 5 5456
+ 5429 127
+ 17 5458
= 5459 25
+ 5429 1
+ 5428 1
+ 5427 5462
= 5461 5463
* 307 336
* 112 5465
+ 5466 5
+ 5467 1
+ 5466 8
= 5468 5469
all 5470
spec 23 5408 1306
spec 5471 5409 5472
spec 5464 112 5473
refl 5457
law 5475
subst 5460 5456 5411 5474 5476
+ 5430 1
+ 17 5461
= 5478 5479
+ 112 8
= 159 5481
all 5482
spec 23 5 1306
spec 5483 5418 5484
spec 5480 112 5485
subst 5455 5457 5412 5477 5486
refl 5450
law 5488
subst 5454 5449 5412 5487 5489
+ 5431 1
+ 5426 5478
= 5491 5492
* 17 336
+ 5494 5
+ 5495 1
+ 5494 8
= 5496 5497
all 5498
spec 23 5407 1306
spec 5499 5419 5500
spec 5493 112 5501
subst 5448 5450 5413 5490 5502
refl 5443
law 5504
subst 5447 5442 5413 5503 5505
+ 5432 1
+ 5425 5491
= 5507 5508
* 17 5465
+ 5510 5
+ 5511 1
+ 5510 8
= 5512 5513
all 5514
spec 23 5406 1306
spec 5515 5420 5516
spec 5509 112 5517
subst 5441 5443 5414 5506 5518
refl 5437
law 5520
subst 5440 5436 5414 5519 5521
+ 5433 1
+ 5 5507
= 5523 5524
spec 23 1 1306
spec 22 5421 5526
spec 5525 112 5527
subst 5435 5437 5415 5522 5528
= 5382 4312
= 5381 1
+ 5405 346
+ 51 5532
* 13 5533
+ 5 17
+ 5424 307
+ 51 5536
* 5535 5537
= 5538 1
+ 5406 5407
+ 1 5540
+ 5541 5419
+ 5425 5426
+ 5 5543
+ 5544 5430
= 5545 1
+ 5540 5419
+ 1 5547
+ 5543 5430
+ 5 5549
= 5550 8
+ 5543 1
+ 5425 5453
= 5552 5553
spec 5515 5407 5516
spec 5554 5419 5555
refl 5548
law 5557
subst 5551 5547 5421 5556 5558
+ 5544 1
+ 5 5552
= 5560 5561
spec 22 5540 5526
spec 5562 5419 5563
subst 5546 5548 5422 5559 5564
* 1 5533
* 5 5533
+ 5566 5567
* 5 5537
* 17 5537
+ 5569 5570
= 5571 1
+ 5541 5567
+ 5544 5570
= 5574 5560
= 5570 1
* 5 51
* 5 5532
+ 5577 5578
* 17 51
* 17 5536
+ 5580 5581
= 5582 1
+ 5 5578
+ 17 5581
= 5585 25
+ 5424 1
* 17 5587
+ 5427 70
= 5588 5589
* 112 8
+ 148 410
= 5591 5592
all 5593
spec 74 5 1306
spec 5594 5405 5595
spec 5590 346 5596
refl 5584
law 5598
subst 5586 5578 5418 5597 5599
+ 1 5581
= 5582 5601
spec 53 5 1306
refl 5579
law 5604
subst 5602 5577 5 5603 5605
subst 5583 5584 5419 5600 5606
* 17 216
+ 5580 70
= 5608 5609
spec 5594 51 5595
spec 5610 5532 5611
subst 5576 5579 5419 5607 5612
refl 5573
law 5614
subst 5575 5567 5419 5613 5615
+ 1 5570
= 5571 5617
= 5569 1
* 1 5532
+ 52 5620
* 5 5536
+ 5577 5622
= 5623 1
+ 1 5620
+ 5 5622
= 5626 8
* 5 5587
+ 5425 59
= 5628 5629
spec 74 1 1306
spec 73 5405 5631
spec 5630 346 5632
refl 5625
law 5634
subst 5627 5620 5540 5633 5635
+ 1 5622
= 5623 5637
spec 53 1 1306
refl 5621
law 5640
subst 5638 52 1 5639 5641
subst 5624 5625 5541 5636 5642
* 5 216
+ 5577 59
= 5644 5645
spec 73 51 5631
spec 5646 5532 5647
subst 5619 5621 5541 5643 5648
refl 5568
law 5650
subst 5618 5566 5541 5649 5651
subst 5572 5573 5542 5616 5652
* 5535 1
+ 59 70
= 5654 5655
spec 80 1 1306
spec 79 5 5657
spec 5656 5533 5658
subst 5539 5568 5542 5653 5659
subst 5539 5542 5422 5565 5660
* 13 3549
* 5535 3580
= 5663 5654
= 3580 1
+ 5532 51
+ 5536 51
= 5667 1
+ 51 346
+ 5405 5669
+ 5424 216
+ 51 5587
= 5671 5672
+ 5465 8
+ 5465 1
+ 5 5675
= 5674 5676
all 5677
spec 34 5405 1306
spec 5678 51 5679
spec 5673 346 5680
+ 346 51
+ 5405 5682
+ 307 51
+ 5424 5684
= 5685 5587
+ 1 307
= 2958 5687
spec 15 346 1306
spec 5688 51 5689
refl 5683
law 5691
subst 5686 5682 5669 5690 5692
+ 5536 1
+ 5424 2958
= 5694 5695
+ 5465 5
+ 5697 1
= 5698 5674
all 5699
spec 23 5405 1306
spec 5700 346 5701
spec 5696 51 5702
subst 5668 5683 5670 5693 5703
subst 5668 5670 5533 5681 5704
s 5532
= 1 5667
+ 5532 0
s 5708
+ 5536 0
s 5710
= 5711 193
add0 5532
law 5713
refl 5709
law 5715
subst 5712 5708 5532 5714 5716
addS 5532 0
law 5718
subst 5668 5709 5706 5717 5719
refl 5666
law 5721
subst 5707 5666 5706 5720 5722
= 3580 193
= 3579 1
+ 51 127
* 5726 346
* 5669 307
= 5728 1
+ 346 5405
spec 5688 5405 5689
+ 5047 5405
* 51 307
+ 5733 5424
+ 1 5424
= 5734 5735
spec 56 346 1306
refl 5732
law 5738
subst 5736 5047 346 5737 5739
* 5669 1
* 346 1
+ 55 5742
= 5741 5743
+ 51 5
* 5745 1
+ 55 59
= 5746 5747
all 5748
spec 80 51 1306
spec 5749 127 5750
spec 5744 346 5751
subst 5729 5732 5730 5740 5752
subst 5729 5730 5532 5731 5753
* 1 307
= 3579 5755
= 347 1
+ 127 51
= 2946 4316
spec 15 127 1306
spec 5759 51 5760
= 1 5682
= 5682 1
+ 127 0
s 5764
+ 346 0
s 5766
= 5767 193
add0 127
law 5769
refl 5765
law 5771
subst 5768 5764 127 5770 5772
addS 127 0
law 5774
subst 5763 5765 305 5773 5775
refl 5758
law 5777
subst 5762 5758 305 5776 5778
subst 5757 5758 5726 5761 5779
refl 3548
law 5781
subst 5756 305 5726 5780 5782
subst 5725 5727 5532 5754 5783
refl 3549
law 5785
subst 5724 3548 5532 5784 5786
subst 5665 5706 5666 5723 5787
subst 5665 5666 5533 5705 5788
refl 5662
law 5790
subst 5664 3549 5533 5789 5791
= 5381 3585
spec 4891 1 4892
refl 5377
law 5795
subst 5793 8 13 5794 5796
subst 5531 5662 5534 5792 5797
subst 5531 5534 5422 5661 5798
refl 5378
law 5800
subst 5530 5377 5422 5799 5801
subst 5417 5423 5415 5529 5802
subst 5416 5378 5415 5803 5801
+ 5412 5541
+ 5428 127
+ 5427 5806
+ 17 5807
+ 5808 5544
= 5809 1
+ 5407 5411
+ 5406 5811
+ 1 5812
+ 5 5813
+ 5426 5807
+ 5425 5815
+ 5 5816
+ 17 5817
= 5818 1
+ 5 5812
+ 1 5820
+ 17 5816
+ 5 5822
= 5823 8
= 5822 1
+ 5 5811
+ 5406 5826
+ 17 5815
+ 5425 5828
= 5829 5446
+ 17 5453
+ 5426 25
= 5831 5832
+ 5 113
= 5481 5834
all 5835
spec 34 5 1306
spec 5836 5407 5837
spec 5833 5411 5838
refl 5827
law 5840
subst 5830 5826 5413 5839 5841
+ 17 5446
+ 5425 25
= 5843 5844
spec 5836 5406 5837
spec 5845 5811 5846
subst 5825 5827 5414 5842 5847
refl 5821
law 5849
subst 5824 5820 5414 5848 5850
spec 5836 1 5837
spec 32 5812 5852
subst 5819 5821 5415 5851 5853
+ 5411 5541
+ 5 5855
+ 5807 5544
+ 17 5857
= 5858 25
= 5857 1
+ 5407 5410
+ 5406 5861
+ 1 5862
+ 5408 5863
+ 5426 5806
+ 5425 5865
+ 5 5866
+ 5427 5867
= 5868 1
+ 5408 5862
+ 1 5870
+ 5427 5866
+ 5 5872
= 5873 8
= 5872 1
+ 5408 5861
+ 5406 5876
+ 5427 5865
+ 5425 5878
= 5879 5446
+ 5427 5453
+ 5427 1
+ 5426 5882
= 5881 5883
+ 5466 1
+ 5 5885
= 5469 5886
all 5887
spec 34 5408 1306
spec 5888 5407 5889
spec 5884 5410 5890
refl 5877
law 5892
subst 5880 5876 5811 5891 5893
+ 5427 5446
+ 5425 5882
= 5895 5896
spec 5888 5406 5889
spec 5897 5861 5898
subst 5875 5877 5812 5894 5899
refl 5871
law 5901
subst 5874 5870 5812 5900 5902
+ 5427 8
+ 5 5882
= 5904 5905
spec 5888 1 5889
spec 5906 5862 5907
subst 5869 5871 5813 5903 5908
+ 5410 5541
+ 5408 5910
+ 5806 5544
+ 5427 5912
= 5913 5882
= 5912 1
+ 5407 112
+ 5406 5916
+ 1 5917
+ 5409 5918
+ 5426 127
+ 5425 5920
+ 5 5921
+ 5428 5922
= 5923 1
+ 5409 5917
+ 1 5925
+ 5428 5921
+ 5 5927
= 5928 8
= 5927 1
+ 5409 5916
+ 5406 5931
+ 5428 5920
+ 5425 5933
= 5934 5446
+ 5428 5453
+ 5426 5462
= 5936 5937
* 112 336
+ 5939 8
+ 5939 1
+ 5 5941
= 5940 5942
all 5943
spec 34 5409 1306
spec 5944 5407 5945
spec 5938 112 5946
refl 5932
law 5948
subst 5935 5931 5861 5947 5949
+ 5428 5446
+ 5425 5462
= 5951 5952
spec 5944 5406 5945
spec 5953 5916 5954
subst 5930 5932 5862 5950 5955
refl 5926
law 5957
subst 5929 5925 5862 5956 5958
+ 5428 8
+ 5 5462
= 5960 5961
spec 5944 1 5945
spec 5962 5917 5963
subst 5924 5926 5863 5959 5964
+ 112 5541
+ 5409 5966
+ 127 5544
+ 5428 5968
= 5969 5462
= 5968 1
+ 112 5540
+ 1 5972
+ 127 5543
+ 5 5974
= 5975 8
= 5974 1
+ 112 5407
+ 5406 5978
+ 127 5426
+ 5425 5980
= 5981 5446
= 128 4312
spec 15 112 1306
spec 5983 5407 5984
refl 5979
law 5986
subst 5982 5978 5916 5985 5987
+ 127 5446
+ 5425 128
= 5989 5990
+ 346 8
+ 5 2946
= 5992 5993
all 5994
spec 34 112 1306
spec 5995 5406 5996
spec 5991 5407 5997
subst 5977 5979 5917 5988 5998
refl 5973
law 6000
subst 5976 5972 5917 5999 6001
+ 127 8
+ 5 128
= 6003 6004
spec 5995 1 5996
spec 6005 5540 6006
subst 5971 5973 5918 6002 6007
refl 5967
law 6009
subst 5970 5966 5918 6008 6010
+ 5806 1
+ 5428 128
= 6012 6013
+ 5939 5
+ 6015 1
= 6016 5940
all 6017
spec 23 5409 1306
spec 6018 112 6019
spec 6014 5541 6020
subst 5915 5967 5919 6011 6021
subst 5915 5919 5863 5965 6022
refl 5911
law 6024
subst 5914 5910 5863 6023 6025
+ 5807 1
+ 5427 6012
= 6027 6028
spec 5471 5410 5472
spec 6029 5541 6030
subst 5860 5911 5864 6026 6031
subst 5860 5864 5813 5909 6032
refl 5856
law 6034
subst 5859 5855 5813 6033 6035
+ 5808 1
+ 17 6027
= 6037 6038
spec 5483 5411 5484
spec 6039 5541 6040
subst 5810 5856 5814 6036 6041
subst 5810 5814 5415 5854 6042
+ 5412 4137
+ 5808 5395
= 6045 6037
= 5395 1
* 5533 1
* 5537 5
= 6049 1
* 5532 1
+ 55 6051
* 5536 5
+ 217 6053
= 6054 1
+ 1 6051
+ 5 6053
= 6057 8
= 6053 1
* 5405 1
+ 6060 5742
* 5424 5
* 307 5
+ 6062 6063
= 6064 1
+ 5406 5742
+ 5425 6063
= 6067 5446
* 307 1
= 6069 5755
spec 66 346 1306
spec 6070 1 6071
refl 6066
law 6073
subst 6068 5742 5407 6072 6074
+ 1 6063
= 6064 6076
= 6062 1
* 127 5407
* 346 5426
= 6080 1
* 1 127
* 6082 346
* 5409 1
* 5 5742
= 6084 6085
spec 86 1 1306
spec 85 127 6087
spec 6086 346 6088
* 127 1
* 6090 346
* 346 5
* 6092 307
= 6093 5755
= 5742 5407
spec 66 127 1306
spec 6095 1 6096
refl 6091
law 6098
subst 6094 6090 6082 6097 6099
= 1 6093
* 6092 1
* 346 59
= 6102 6103
* 6063 1
* 307 59
= 6105 6106
all 6107
spec 86 127 1306
spec 6108 1 6109
spec 6104 346 6110
subst 6101 6091 6079 6111 6099
subst 6081 6091 6083 6100 6112
subst 6081 6083 5406 6089 6113
* 127 5742
* 346 6063
= 6116 5742
refl 6115
law 6118
subst 6117 5742 5407 6072 6119
* 5424 1
* 346 6069
= 6121 6122
spec 6108 346 6109
spec 6123 1 6124
subst 6078 6115 6079 6120 6125
subst 6078 6079 5406 6114 6126
refl 6061
law 6128
subst 6077 6060 5406 6127 6129
subst 6065 6066 5540 6075 6130
* 5536 1
+ 6121 6069
= 6132 6133
* 5697 1
* 5465 1
+ 6136 59
= 6135 6137
all 6138
spec 80 5405 1306
spec 6139 346 6140
spec 6134 1 6141
subst 6059 6061 5540 6131 6142
refl 6056
law 6144
subst 6058 6051 5540 6143 6145
+ 1 6053
= 6054 6147
spec 56 1 1306
refl 6052
law 6150
subst 6148 55 1 6149 6151
subst 6055 6056 5541 6146 6152
* 5537 1
+ 55 6132
= 6154 6155
spec 5749 5532 5750
spec 6156 1 6157
subst 6050 6052 5541 6153 6158
= 5395 64
subst 6160 3549 5533 5789 5398
subst 6047 6048 5541 6159 6161
refl 6044
law 6163
subst 6046 4137 5541 6162 6164
+ 1 5395
= 5403 6166
= 5391 1
= 5391 4312
= 5390 1
= 5390 70
refl 5384
law 6172
subst 6171 3549 5533 5789 6173
subst 6170 5567 5419 5613 6174
refl 5385
law 6176
subst 6169 5384 5419 6175 6177
subst 6168 5449 5412 5487 6178
+ 5385 4137
refl 6180
law 6181
subst 6167 5385 5412 6179 6182
subst 5404 6044 5805 6165 6183
subst 5404 5805 5415 6043 6184
subst 5404 5415 5378 5804 6185
subst 5393 4137 17 5402 6186
subst 5383 5385 307 5389 6187
mp 5379 5380 6188
intro 6189
mp 5376 1306 6190
intro 6191
gen 6192
mp 5370 1306 6193
intro 6194
dne 6195
mp 5367 1306 6196
intro 6197
gen 6198
mp 616 5362 6199
intro 6200
dne 6201
mp 630 5356 6202
intro 6203
intro 6204
intro 6205
gen 6206
gen 6207
gen 6208
gen 6209
gen 6210
mp 640 5349 6211
intro 6212
* 127 112
+ 6214 17
* 811 6215
+ 112 6216
= 6217 1
* 5 112
* 1 6219
* 17 112
* 1 6221
* 112 112
* 17 6223
* 1 6224
+ 17 6221
+ 5 6226
+ 6225 6227
+ 6222 6228
+ 6220 6229
+ 64 6230
* 5 6215
+ 6232 112
* 6233 305
+ 6234 17
= 1 6235
= 6235 1
+ 6225 6226
+ 6222 6238
+ 6220 6239
+ 64 6240
+ 6241 5
* 5 17
* 17 127
* 5 6244
* 112 127
* 5 6246
* 127 127
* 112 6248
* 5 6249
+ 112 6246
+ 6250 6251
+ 6247 6252
+ 6245 6253
+ 6243 6254
+ 6255 17
= 6256 1
+ 6240 5
+ 64 6258
+ 6254 17
+ 6243 6260
+ 6243 1
= 6261 6262
= 6260 1
+ 6239 5
+ 6220 6265
+ 6253 17
+ 6245 6267
+ 6245 1
= 6268 6269
= 6267 1
+ 6238 5
+ 6222 6272
+ 6252 17
+ 6247 6274
+ 6247 1
= 6275 6276
= 6274 1
+ 6226 5
+ 6225 6279
+ 6251 17
+ 6250 6281
+ 6250 1
= 6282 6283
= 6281 1
+ 5 6221
+ 17 6286
+ 112 25
+ 17 113
= 6288 6289
all 6005
spec 34 17 1306
spec 6291 5 6292
spec 6290 6221 6293
+ 6221 5
+ 17 6295
+ 6246 17
+ 112 6297
= 6298 113
+ 6246 1
+ 1 6246
= 6300 6301
spec 15 6221 1306
spec 6302 5 6303
refl 6296
law 6305
subst 6299 6295 6286 6304 6306
+ 6251 1
+ 112 6300
= 6308 6309
+ 3036 1
= 6311 6003
all 6312
spec 23 17 1306
spec 6313 6221 6314
spec 6310 5 6315
subst 6285 6296 6287 6307 6316
subst 6285 6287 6227 6294 6317
refl 6280
law 6319
subst 6284 6279 6227 6318 6320
+ 6252 1
+ 6250 6308
= 6322 6323
* 346 346
* 127 6325
* 17 6326
+ 6327 5
+ 6328 1
+ 6327 8
= 6329 6330
all 6331
spec 23 6225 1306
spec 6332 6226 6333
spec 6324 5 6334
subst 6278 6280 6228 6321 6335
refl 6273
law 6337
subst 6277 6272 6228 6336 6338
+ 6253 1
+ 6247 6322
= 6340 6341
* 17 5405
+ 6343 5
+ 6344 1
+ 6343 8
= 6345 6346
all 6347
spec 23 6222 1306
spec 6348 6238 6349
spec 6342 5 6350
subst 6271 6273 6229 6339 6351
refl 6266
law 6353
subst 6270 6265 6229 6352 6354
+ 6254 1
+ 6245 6340
= 6356 6357
* 112 346
* 17 6359
+ 6360 5
+ 6361 1
+ 6360 8
= 6362 6363
all 6364
spec 23 6220 1306
spec 6365 6239 6366
spec 6358 5 6367
subst 6264 6266 6230 6355 6368
refl 6259
law 6370
subst 6263 6258 6230 6369 6371
+ 6255 1
+ 6243 6356
= 6373 6374
+ 6295 1
+ 6221 8
= 6376 6377
all 6378
spec 23 64 1306
spec 6379 6240 6380
spec 6375 5 6381
subst 6257 6259 6231 6372 6382
= 6235 42
= 6234 1
+ 6222 17
+ 64 6386
+ 51 112
* 6387 6388
+ 6247 112
+ 6243 6390
* 6391 5726
= 6392 1
+ 64 6220
+ 6394 6239
+ 6243 6245
+ 6396 1
+ 6243 6269
= 6397 6398
spec 6379 6220 6380
spec 6399 6239 6400
* 64 6388
* 6386 6388
+ 6402 6403
* 6243 5726
* 6390 5726
+ 6405 6406
= 6407 1
+ 6394 6403
+ 6396 6406
= 6410 6397
= 6406 1
+ 6222 6225
+ 6413 6226
+ 6247 6250
+ 6415 1
+ 6247 6283
= 6416 6417
spec 6348 6225 6349
spec 6418 6226 6419
* 6222 6388
* 17 6388
+ 6421 6422
* 6247 5726
* 112 5726
+ 6424 6425
= 6426 1
+ 6413 6422
+ 6415 6425
= 6429 6416
= 6425 1
+ 5580 6221
* 112 51
+ 6433 6246
= 6434 6301
spec 53 17 1306
refl 6432
law 6437
subst 6435 5580 17 6436 6438
* 112 216
+ 6433 410
= 6440 6441
* 127 8
* 127 5
+ 6444 6090
= 6443 6445
all 6446
spec 74 17 1306
spec 6447 51 6448
spec 6442 112 6449
subst 6431 6432 6226 6439 6450
refl 6428
law 6452
subst 6430 6422 6226 6451 6453
+ 1 6425
= 6426 6455
= 6424 1
* 6222 51
* 6222 112
+ 6458 6459
* 6247 51
* 6247 127
+ 6461 6462
= 6463 1
+ 6222 6459
+ 6247 6462
= 6466 6276
= 6462 1
* 6221 112
* 1 6469
* 6246 127
* 5 6471
= 6472 59
* 6246 1
* 112 6090
= 6474 6475
* 6444 1
* 127 59
= 6477 6478
all 6479
spec 86 17 1306
spec 6480 112 6481
spec 6476 112 6482
refl 6470
law 6484
subst 6473 6469 6224 6483 6485
* 6247 1
* 5 6474
= 6487 6488
spec 85 6221 6087
spec 6489 112 6490
subst 6468 6470 6225 6486 6491
refl 6465
law 6493
subst 6467 6459 6225 6492 6494
+ 1 6462
= 6463 6496
spec 53 6222 1306
refl 6460
law 6499
subst 6497 6458 6222 6498 6500
subst 6464 6465 6413 6495 6501
* 6247 216
+ 6461 6487
= 6503 6504
* 6343 8
* 6343 5
* 6343 1
+ 6507 6508
= 6506 6509
all 6510
spec 74 6222 1306
spec 6511 51 6512
spec 6505 112 6513
subst 6457 6460 6413 6502 6514
refl 6423
law 6516
subst 6456 6421 6413 6515 6517
subst 6427 6428 6414 6454 6518
* 6390 1
+ 6487 410
= 6520 6521
* 6344 1
+ 6508 59
= 6523 6524
all 6525
spec 80 6222 1306
spec 6526 17 6527
spec 6522 6388 6528
subst 6412 6423 6414 6519 6529
subst 6412 6414 6239 6420 6530
refl 6409
law 6532
subst 6411 6403 6239 6531 6533
+ 1 6406
= 6407 6535
= 6405 1
* 64 51
* 64 112
+ 6538 6539
* 6243 51
* 6243 127
+ 6541 6542
= 6543 1
+ 64 6539
+ 6243 6542
= 6546 6262
* 6243 1
* 5 70
= 6548 6549
spec 85 5 6087
spec 6550 112 6551
refl 6545
law 6553
subst 6547 6539 6220 6552 6554
+ 1 6542
= 6543 6556
spec 53 64 1306
refl 6540
law 6559
subst 6557 6538 64 6558 6560
subst 6544 6545 6394 6555 6561
* 6243 216
+ 6541 6548
= 6563 6564
* 6221 8
* 6221 5
* 6221 1
+ 6567 6568
= 6566 6569
all 6570
spec 74 64 1306
spec 6571 51 6572
spec 6565 112 6573
subst 6537 6540 6394 6562 6574
refl 6404
law 6576
subst 6536 6402 6394 6575 6577
subst 6408 6409 6395 6534 6578
* 6391 1
+ 6548 6520
= 6580 6581
* 6295 1
+ 6568 59
= 6583 6584
all 6585
spec 80 64 1306
spec 6586 6386 6587
spec 6582 6388 6588
subst 6393 6404 6395 6579 6589
subst 6393 6395 6241 6401 6590
* 6387 344
* 6391 305
= 6593 6580
= 305 1
+ 112 51
spec 5983 51 5984
= 1 5758
= 5758 1
+ 112 0
s 6600
= 5765 193
add0 112
law 6603
refl 6601
law 6605
subst 6602 6600 112 6604 6606
addS 112 0
law 6608
subst 6599 6601 344 6607 6609
refl 6596
law 6611
subst 6598 6596 344 6610 6612
subst 6595 6596 6388 6597 6613
refl 6592
law 6615
subst 6594 344 6388 6614 6616
* 1 305
= 6234 6618
= 6233 1
+ 64 6222
+ 6621 17
+ 6243 6247
+ 6623 1
+ 6243 6276
= 6624 6625
spec 6379 6222 6380
spec 6626 17 6627
= 6233 3222
= 6232 1
* 1 6286
* 5 25
+ 6243 59
= 6632 6633
spec 73 5 5631
spec 6634 6221 6635
= 6232 59
= 6215 1
= 6215 42
= 6090 6082
spec 66 112 1306
spec 6640 17 6641
refl 596
law 6643
subst 6639 504 6221 6642 6644
subst 6638 6295 6286 6304 6645
refl 599
law 6647
subst 6637 596 6286 6646 6648
subst 6630 6631 6621 6636 6649
refl 600
law 6651
subst 6629 599 6621 6650 6652
subst 6620 6622 6387 6628 6653
refl 601
law 6655
subst 6619 600 6387 6654 6656
subst 6385 6592 6389 6617 6657
subst 6385 6389 6241 6591 6658
refl 602
law 6660
subst 6384 601 6241 6659 6661
subst 6237 6242 6231 6383 6662
subst 6236 602 6231 6663 6661
+ 6225 6286
+ 6222 6665
+ 6220 6666
+ 64 6667
+ 17 6668
+ 17 6246
+ 6250 6670
+ 6247 6671
+ 6245 6672
+ 6243 6673
+ 112 6674
= 6675 1
+ 17 6667
+ 64 6677
+ 112 6673
+ 6243 6679
= 6680 6262
= 6679 1
+ 17 6666
+ 6220 6683
+ 112 6672
+ 6245 6685
= 6686 6269
= 6685 1
+ 17 6665
+ 6222 6689
+ 112 6671
+ 6247 6691
= 6692 6276
= 6691 1
+ 6225 6287
+ 112 6670
+ 6250 6696
= 6697 6283
refl 6695
law 6699
subst 6698 6287 6227 6294 6700
+ 112 6283
+ 6250 113
= 6702 6703
spec 6291 6225 6292
spec 6704 6286 6705
subst 6694 6695 6228 6701 6706
refl 6690
law 6708
subst 6693 6689 6228 6707 6709
+ 112 6276
+ 6247 113
= 6711 6712
spec 6291 6222 6292
spec 6713 6665 6714
subst 6688 6690 6229 6710 6715
refl 6684
law 6717
subst 6687 6683 6229 6716 6718
+ 112 6269
+ 6245 113
= 6720 6721
spec 6291 6220 6292
spec 6722 6666 6723
subst 6682 6684 6230 6719 6724
refl 6678
law 6726
subst 6681 6677 6230 6725 6727
+ 112 6262
+ 6243 113
= 6729 6730
spec 6291 64 6292
spec 6731 6667 6732
subst 6676 6678 6231 6728 6733
= 6217 113
= 6216 1
* 1 112
+ 1 6737
+ 51 6738
* 6739 6286
* 5 127
+ 5 6741
+ 51 6742
* 6743 6670
= 6744 1
+ 6220 6413
+ 64 6746
+ 6286 6747
+ 6245 6415
+ 6243 6749
+ 6670 6750
= 6751 1
+ 6225 6221
+ 6222 6753
+ 6220 6754
+ 64 6755
+ 5 6756
+ 6250 6246
+ 6247 6758
+ 6245 6759
+ 6243 6760
+ 17 6761
= 6762 1
+ 5 6755
+ 64 6764
+ 17 6760
+ 6243 6766
= 6767 6262
= 6766 1
+ 5 6754
+ 6220 6770
+ 17 6759
+ 6245 6772
= 6773 6269
= 6772 1
+ 5 6753
+ 6222 6776
+ 17 6758
+ 6247 6778
= 6779 6276
+ 17 6283
+ 6250 25
= 6781 6782
spec 5836 6225 5837
spec 6783 6221 6784
refl 6777
law 6786
subst 6780 6776 6665 6785 6787
+ 17 6276
+ 6247 25
= 6789 6790
spec 5836 6222 5837
spec 6791 6753 6792
subst 6775 6777 6666 6788 6793
refl 6771
law 6795
subst 6774 6770 6666 6794 6796
+ 17 6269
+ 6245 25
= 6798 6799
spec 5836 6220 5837
spec 6800 6754 6801
subst 6769 6771 6667 6797 6802
refl 6765
law 6804
subst 6768 6764 6667 6803 6805
+ 17 6262
+ 6243 25
= 6807 6808
spec 5836 64 5837
spec 6809 6755 6810
subst 6763 6765 6668 6806 6811
+ 6221 6747
+ 5 6813
+ 6246 6750
+ 17 6815
= 6816 25
= 6815 1
+ 6221 6746
+ 64 6819
+ 6246 6749
+ 6243 6821
= 6822 6262
= 6821 1
+ 6221 6413
+ 6220 6825
+ 6246 6415
+ 6245 6827
= 6828 6269
= 6827 1
+ 6221 6225
+ 6222 6831
+ 6246 6250
+ 6247 6833
= 6834 6276
spec 6302 6225 6303
refl 6832
law 6837
subst 6835 6831 6753 6836 6838
+ 6246 6276
+ 6247 6300
= 6840 6841
+ 5405 8
+ 5405 1
+ 5 6844
= 6843 6845
all 6846
spec 34 6221 1306
spec 6847 6222 6848
spec 6842 6225 6849
subst 6830 6832 6754 6839 6850
refl 6826
law 6852
subst 6829 6825 6754 6851 6853
+ 6246 6269
+ 6245 6300
= 6855 6856
spec 6847 6220 6848
spec 6857 6413 6858
subst 6824 6826 6755 6854 6859
refl 6820
law 6861
subst 6823 6819 6755 6860 6862
+ 6246 6262
+ 6243 6300
= 6864 6865
spec 6847 64 6848
spec 6866 6746 6867
subst 6818 6820 6756 6863 6868
refl 6814
law 6870
subst 6817 6813 6756 6869 6871
+ 6670 1
+ 17 6300
= 6873 6874
spec 5483 6221 5484
spec 6875 6747 6876
subst 6752 6814 6757 6872 6877
subst 6752 6757 6668 6812 6878
* 51 6286
* 6738 6286
+ 6880 6881
* 51 6670
* 6742 6670
+ 6883 6884
= 6885 1
+ 6286 6881
+ 6670 6884
= 6888 6873
= 6884 1
+ 6220 6225
+ 6621 6891
+ 6245 6250
+ 6623 6893
= 6894 1
+ 6222 6891
+ 64 6896
+ 6247 6893
+ 6243 6898
= 6899 6262
+ 6247 6269
+ 6245 6276
= 6901 6902
+ 6343 1
+ 5 6904
= 6346 6905
all 6906
spec 34 6222 1306
spec 6907 6220 6908
spec 6903 6225 6909
refl 6897
law 6911
subst 6900 6896 6746 6910 6912
spec 6626 6891 6627
subst 6895 6897 6747 6913 6914
* 6737 6286
+ 6631 6916
* 5 6670
* 6741 6670
+ 6918 6919
= 6920 1
+ 6621 6916
+ 6623 6919
= 6923 6624
= 6919 1
* 6737 5
* 6737 6221
+ 6926 6927
* 6741 17
* 6741 6246
+ 6929 6930
= 6931 1
+ 6220 6927
+ 6245 6930
= 6934 6269
= 6930 1
* 112 6221
* 1 6937
* 127 6246
* 5 6939
= 6940 59
= 6939 1
* 504 112
* 6214 127
= 6944 6082
refl 6943
law 6946
subst 6945 504 6221 6642 6947
= 1 6944
* 6214 1
* 127 410
= 6950 6951
all 6104
spec 86 112 1306
spec 6953 17 6954
spec 6952 112 6955
subst 6949 6943 6937 6956 6947
subst 6942 6943 6469 6948 6957
subst 6942 6469 6224 6483 6958
refl 6938
law 6960
subst 6941 6937 6224 6959 6961
* 6741 1
* 5 6090
= 6963 6964
spec 85 112 6087
spec 6965 6221 6966
subst 6936 6938 6225 6962 6967
refl 6933
law 6969
subst 6935 6927 6225 6968 6970
+ 1 6930
= 6931 6972
= 6929 1
* 1 148
* 5 146
= 6976 59
spec 6640 5 6641
refl 6975
law 6979
subst 6977 148 6219 6978 6980
spec 6965 5 6966
subst 6974 6975 6220 6981 6982
refl 6928
law 6984
subst 6973 6926 6220 6983 6985
subst 6932 6933 6891 6971 6986
* 6741 25
+ 6929 6963
= 6988 6989
* 17 346
* 6991 8
* 6991 5
* 6991 1
+ 6993 6994
= 6992 6995
all 6996
spec 74 6737 1306
spec 6997 5 6998
spec 6990 6221 6999
subst 6925 6928 6891 6987 7000
refl 6922
law 7002
subst 6924 6916 6891 7001 7003
+ 1 6919
= 6920 7005
refl 6917
law 7007
subst 7006 6631 6621 6636 7008
subst 6921 6922 6892 7004 7009
* 6742 1
+ 59 6963
= 7011 7012
spec 79 6737 5657
spec 7013 6286 7014
subst 6890 6917 6892 7010 7015
subst 6890 6892 6747 6915 7016
refl 6887
law 7018
subst 6889 6881 6747 7017 7019
+ 1 6884
= 6885 7021
= 6883 1
* 51 6221
+ 217 7024
* 51 6246
+ 1875 7026
= 7027 1
+ 5 7024
+ 17 7026
= 7030 25
spec 56 6221 1306
refl 7029
law 7033
subst 7031 7024 6221 7032 7034
+ 1 7026
= 7027 7036
spec 56 5 1306
refl 7025
law 7039
subst 7037 217 5 7038 7040
subst 7028 7029 6286 7035 7041
* 51 25
+ 1875 55
= 7043 7044
* 51 8
+ 217 55
= 7046 7047
all 7048
spec 74 51 1306
spec 7049 5 7050
spec 7045 6221 7051
subst 7023 7025 6286 7042 7052
refl 6882
law 7054
subst 7022 6880 6286 7053 7055
subst 6886 6887 6748 7020 7056
* 6743 1
+ 55 7011
= 7058 7059
spec 5749 6738 5750
spec 7060 6286 7061
subst 6745 6882 6748 7057 7062
subst 6745 6748 6668 6879 7063
* 6739 596
* 6743 6215
= 7066 7058
refl 7065
law 7068
subst 7067 596 6286 6646 7069
* 1 6215
= 6216 7071
= 811 1
+ 6738 51
+ 6742 51
= 7075 1
+ 51 6737
+ 1 7077
+ 5 216
+ 51 8
= 7079 7080
spec 34 1 1306
spec 33 51 7082
spec 7081 6737 7083
+ 6737 51
+ 1 7085
+ 6741 51
+ 5 7087
= 7088 8
+ 6741 1
+ 1 6741
= 7090 7091
spec 15 6737 1306
spec 7092 51 7093
refl 7086
law 7095
subst 7089 7085 7077 7094 7096
+ 6742 1
+ 5 7090
= 7098 7099
spec 22 6737 5526
spec 7100 51 7101
subst 7076 7086 7078 7097 7102
subst 7076 7078 6739 7084 7103
s 6738
= 1 7075
+ 6738 0
s 7107
+ 6742 0
s 7109
= 7110 193
add0 6738
law 7112
refl 7108
law 7114
subst 7111 7107 6738 7113 7115
addS 6738 0
law 7117
subst 7076 7108 7105 7116 7118
refl 7074
law 7120
subst 7106 7074 7105 7119 7121
= 811 193
= 714 1
* 6388 1
* 5726 5
= 7126 1
+ 55 410
+ 217 6444
= 7129 1
+ 1 410
+ 5 6444
= 7132 8
spec 6640 1 6641
refl 7131
law 7135
subst 7133 410 6737 7134 7136
+ 1 6444
= 7129 7138
refl 7128
law 7140
subst 7139 55 1 6149 7141
subst 7130 7131 6738 7137 7142
* 5726 1
+ 55 6090
= 7144 7145
spec 5749 112 5750
spec 7146 1 7147
subst 7127 7128 6738 7143 7148
= 714 64
refl 459
law 7151
subst 7150 344 6388 6614 7152
subst 7124 7125 6738 7149 7153
refl 595
law 7155
subst 7123 459 6738 7154 7156
subst 7073 7105 7074 7122 7157
subst 7073 7074 6739 7104 7158
refl 597
law 7160
subst 7072 595 6739 7159 7161
subst 6736 7065 6740 7070 7162
subst 6736 6740 6668 7064 7163
refl 598
law 7165
subst 6735 597 6668 7164 7166
subst 6218 6669 6231 6734 7167
subst 6218 6231 602 6664 7168
gen 7169
gen 7170
gen 7171
gen 7172
mp 607 6213 7173
intro 7174
imp 574 4922
all 7176
imp 7177 89
all 7178
imp 7179 89
imp 204 7180
all 7181
spec 7181 1 1306
spec 92 1 1306
mp 92 7183 7184
intro 7185
imp 458 4922
all 7187
imp 7188 89
all 7189
imp 7190 89
imp 534 7191
imp 7181 7192
all 7193
= 7 0
imp 7195 89
all 7196
imp 7197 89
imp 7198 585
all 7199
imp 7200 89
all 7201
imp 7202 89
imp 97 7203
ind 7181
* 6 112
s 7206
* 7207 1
* 238 0
s 7209
= 7208 7210
imp 7211 89
all 7212
imp 7213 89
imp 7198 7214
all 7215
spec 7201 0 1306
spec 181 1 1306
imp 97 186
imp 3450 7219
= 345 17
imp 7221 89
all 7222
imp 7223 89
imp 108 1131
imp 7224 7225
all 7226
spec 125 193 1306
spec 7227 0 7228
spec 7220 1 7229
mp 7198 7230 1306
spec 97 1 1306
mp 97 7231 7232
mp 180 7218 7233
intro 7234
dne 7235
intro 7236
gen 7237
mp 7216 7217 7238
intro 7239
intro 7240
mp 7204 7205 7241
spec 4096 5 4097
mp 102 7243 4099
mp 534 7244 1306
mp 204 1306 7245
= 7 305
imp 7247 89
all 7248
imp 7249 89
* 3580 17
s 7251
= 4932 7252
imp 7253 89
all 7254
imp 7255 89
imp 7250 7256
all 7257
imp 7258 89
all 7259
imp 7260 89
* 539 5
= 7262 5144
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
= 113 112
imp 7269 89
all 7270
imp 7271 89
* 664 5
= 7273 5155
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 4913 7280
imp 5083 7281
imp 3578 7282
imp 3575 7283
imp 3106 1144
imp 401 7285
all 7286
* 830 5
s 5180
= 7288 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 534 7296
imp 3705 7297
imp 7287 7298
imp 3624 7299
all 7300
= 216 336
imp 7302 89
all 7303
imp 7304 89
imp 519 905
imp 401 7306
all 7307
* 862 5
* 2810 1
s 7310
= 7309 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 534 7318
imp 530 7319
imp 7308 7320
imp 7305 7321
all 7322
all 7323
spec 555 112 1306
spec 7324 17 7325
spec 7301 17 7326
spec 7284 5 7327
mp 515 7328 1306
mp 526 7329 1306
spec 92 17 1306
mp 7272 7330 7331
mp 884 7332 1306
= 7 347
imp 7334 89
all 7335
imp 7336 89
* 5285 17
s 7338
= 5317 7339
imp 7340 89
all 7341
imp 7342 89
imp 7337 7343
all 7344
imp 7345 89
all 7346
imp 7347 89
= 7 308
imp 7349 89
all 7350
imp 7351 89
* 3845 1
* 3876 17
s 7354
= 7353 7355
imp 7356 89
all 7357
imp 7358 89
imp 7352 7359
all 7360
imp 7361 89
all 7362
imp 7363 89
* 127 7339
+ 7365 17
* 5285 7366
s 7367
= 5317 7368
imp 7369 89
all 7370
imp 7371 89
imp 7337 7372
all 7373
* 17 5144
+ 7375 1
spec 7362 7376 1306
* 862 1
= 7378 5
imp 7379 89
all 7380
imp 7381 89
s 5395
* 4981 7383
* 112 7383
+ 7385 5
* 3580 7386
s 7387
= 1 7368
* 5285 1
s 7390
* 127 7391
+ 7392 1
* 5285 7393
s 7394
* 5287 7391
= 7395 7396
* 3876 1
s 7398
* 5 7399
+ 7400 1
* 3876 7401
s 7402
* 3876 5
s 7404
* 7405 7399
= 7403 7406
all 7407
spec 566 3580 1306
spec 7408 112 7409
spec 7397 5 7410
refl 7388
law 7412
subst 7389 7388 7384 7411 7413
= 1 127
imp 7415 89
* 5287 7339
= 5317 7417
imp 7418 89
all 7419
imp 7420 89
* 3876 346
s 7422
= 7378 7423
imp 7424 89
all 7425
imp 7426 89
* 7423 5
= 7378 7428
imp 7429 89
all 7430
imp 7431 89
imp 7427 7432
= 5237 17
imp 7434 89
all 7435
imp 7436 89
= 5237 69
imp 7438 89
all 7439
imp 7440 89
imp 7437 7441
all 7442
* 193 307
s 7444
spec 421 7445 1306
spec 7443 4981 7446
spec 7433 7383 7447
= 7 346
imp 7449 89
all 7450
imp 7451 89
= 7353 7423
imp 7453 89
all 7454
imp 7455 89
imp 5314 7456
spec 7457 1 1306
spec 209 127 4865
spec 424 1 1306
spec 423 127 7460
mp 7337 7461 1306
mp 2954 7459 7462
mp 7416 7463 1306
mp 7452 7458 7464
mp 5321 7448 7465
mp 7421 1306 7466
intro 7467
* 3876 112
s 7469
* 7423 7470
= 7353 7471
imp 7472 89
all 7473
imp 7474 89
subst 4332 1 127 1306 4454
* 308 232
s 7477
* 7478 1
= 7479 5
imp 7480 89
all 7481
imp 7482 89
* 7383 4981
= 1 7417
* 5287 1
* 1 5287
= 7486 7487
spec 66 4981 1306
spec 7488 7383 7489
refl 7384
law 7491
subst 7485 7384 7484 7490 7492
* 2780 1
= 7494 7339
imp 7495 89
all 7496
imp 7497 89
= 7479 7470
imp 7499 89
all 7500
imp 7501 89
* 7470 5
= 7479 7503
imp 7504 89
all 7505
imp 7506 89
imp 7502 7507
* 1100 867
s 7509
* 7510 1
= 7511 17
imp 7512 89
all 7513
imp 7514 89
= 7511 69
imp 7516 89
all 7517
imp 7518 89
imp 7515 7519
all 7520
spec 421 2751 1306
spec 7521 7383 7522
spec 7508 4981 7523
* 2751 17
= 7525 7383
spec 7496 17 1306
mp 7526 7527 1306
intro 7528
mp 7498 7524 7529
subst 7483 7484 7384 7493 7530
subst 7475 127 1 7476 7531
mp 7421 1306 7532
intro 7533
mp 7416 7468 7534
intro 7535
dne 7536
subst 7382 7384 7388 7414 7537
intro 7538
gen 7539
mp 7374 7377 7540
intro 7541
mp 7364 1306 7542
intro 7543
gen 7544
mp 7265 1306 7545
intro 7546
dne 7547
mp 7348 1306 7548
intro 7549
gen 7550
mp 7268 7333 7551
intro 7552
dne 7553
mp 7261 1306 7554
intro 7555
gen 7556
mp 7179 7246 7557
intro 7558
dne 7559
intro 7560
intro 7561
gen 7562
mp 7194 7242 7563
mp 7182 7186 7564
intro 7565
intro 7566
gen 7567
gen 7568
mp 594 7175 7569
intro 7570
s 148
* 17 7572
+ 7573 5
* 112 7574
s 7575
= 7576 1
* 17 17
* 5 7578
* 1 7579
* 1 17
+ 7581 6243
+ 7580 7582
+ 51 7583
s 504
* 7585 7572
= 1 7586
= 7586 1
+ 51 6243
+ 51 7581
* 7589 7590
+ 51 6221
+ 51 6219
* 7592 7593
= 7594 1
+ 7580 6243
+ 7590 7596
* 5 6224
+ 7598 6221
+ 7593 7599
= 7600 1
+ 7581 7596
+ 51 7602
+ 6219 7599
+ 51 7604
= 7605 216
+ 7598 1
+ 6219 7607
+ 6219 1
+ 7598 7609
= 7608 7610
+ 6244 8
+ 6244 1
+ 5 7613
= 7612 7614
all 7615
spec 34 7581 1306
spec 7616 7580 7617
spec 7611 6243 7618
refl 7603
law 7620
subst 7606 7602 7583 7619 7621
+ 7593 1
+ 51 7609
= 7623 7624
+ 5745 1
= 7626 7080
all 7627
spec 23 51 1306
spec 7628 7581 7629
spec 7625 7596 7630
subst 7601 7603 7584 7622 7631
* 51 7590
* 6243 7590
+ 7633 7634
* 51 7593
* 6221 7593
+ 7636 7637
= 7638 1
+ 7590 7634
+ 7593 7637
= 7641 7623
= 7637 1
+ 6243 7580
+ 6221 1
+ 1 6221
= 7645 7646
spec 15 6243 1306
spec 7647 7580 7648
* 6243 7581
+ 6541 7650
* 6221 51
* 6221 6219
+ 7652 7653
= 7654 1
+ 6243 7650
+ 6221 7653
= 7657 7645
= 7653 1
* 1 7578
* 5 7660
* 5 6223
* 17 7662
= 7663 1
* 64 7578
spec 6550 7578 6551
* 59 7578
* 69 6223
* 1 6223
= 7668 7669
= 70 7581
spec 66 5 1306
spec 7671 1 7672
refl 7667
law 7674
subst 7670 59 64 7673 7675
= 1 7668
* 148 1
* 112 59
= 7678 7679
all 7680
spec 86 5 1306
spec 7681 1 7682
spec 84 7578 7683
subst 7677 7667 7661 7684 7675
subst 7664 7667 7665 7676 7685
subst 7664 7665 7580 7666 7686
* 17 7581
* 5 7688
* 112 6219
* 17 7690
= 7691 70
= 7690 1
* 7581 17
* 6219 1
* 5 410
= 7695 7696
spec 85 17 6087
spec 7697 17 7698
* 70 17
* 148 112
= 7701 6737
= 410 6737
spec 66 17 1306
spec 7703 1 7704
refl 7700
law 7706
subst 7702 70 7581 7705 7707
= 1 7701
spec 6480 1 6481
spec 7680 17 7710
subst 7709 7700 7688 7711 7707
subst 7693 7700 7694 7708 7712
subst 7693 7694 7660 7699 7713
refl 7689
law 7715
subst 7692 7688 7660 7714 7716
* 17 410
= 6568 7718
spec 7681 17 7682
spec 7719 7581 7720
subst 7659 7689 7661 7717 7721
subst 7659 7661 7580 7687 7722
refl 7656
law 7724
subst 7658 7650 7580 7723 7725
+ 1 7653
= 7654 7727
spec 53 6243 1306
refl 7651
law 7730
subst 7728 6541 6243 7729 7731
subst 7655 7656 7644 7726 7732
* 6221 216
+ 7652 6568
= 7734 7735
* 6246 8
* 6246 5
+ 7738 6474
= 7737 7739
all 7740
spec 74 6243 1306
spec 7741 51 7742
spec 7736 7581 7743
subst 7643 7651 7644 7733 7744
subst 7643 7644 7596 7649 7745
refl 7640
law 7747
subst 7642 7634 7596 7746 7748
+ 1 7637
= 7638 7750
= 7636 1
* 51 51
* 51 7581
+ 7753 7754
* 51 6219
+ 7753 7756
= 7757 1
+ 51 7754
+ 51 7756
= 7760 216
spec 56 7581 1306
refl 7759
law 7763
subst 7761 7754 7581 7762 7764
+ 1 7756
= 7757 7766
spec 56 51 1306
refl 7755
law 7769
subst 7767 7753 51 7768 7770
subst 7758 7759 7590 7765 7771
* 51 216
+ 7753 55
= 7773 7774
spec 7049 51 7050
spec 7775 7581 7776
subst 7752 7755 7590 7772 7777
refl 7635
law 7779
subst 7751 7633 7590 7778 7780
subst 7639 7640 7597 7749 7781
* 7592 1
+ 55 6568
= 7783 7784
spec 5749 6243 5750
spec 7785 7590 7786
subst 7595 7635 7597 7782 7787
subst 7595 7597 7584 7632 7788
* 7589 557
* 7592 7572
= 7791 7783
= 7572 1
+ 7581 51
+ 1 6219
= 7609 7795
spec 15 7581 1306
spec 7796 51 7797
s 7581
+ 6219 51
= 1 7800
= 7800 1
+ 7581 0
s 7803
+ 6219 0
s 7805
= 7806 193
add0 7581
law 7808
refl 7804
law 7810
subst 7807 7803 7581 7809 7811
addS 7581 0
law 7813
subst 7802 7804 7799 7812 7814
refl 7794
law 7816
subst 7801 7794 7799 7815 7817
= 7572 193
refl 557
law 7820
subst 7819 70 7581 7705 7821
subst 7793 7799 7794 7818 7822
subst 7793 7794 7590 7798 7823
refl 7790
law 7825
subst 7792 557 7590 7824 7826
* 1 7572
= 7586 7828
= 7585 1
+ 6243 51
spec 7647 51 7648
s 6243
+ 6221 51
= 1 7834
= 7834 1
+ 6243 0
s 7837
+ 6221 0
s 7839
= 7840 193
add0 6243
law 7842
refl 7838
law 7844
subst 7841 7837 6243 7843 7845
addS 6243 0
law 7847
subst 7836 7838 7833 7846 7848
refl 7831
law 7850
subst 7835 7831 7833 7849 7851
= 7585 193
spec 7703 5 7704
refl 562
law 7855
subst 7853 69 6243 7854 7856
subst 7830 7833 7831 7852 7857
subst 7830 7831 7589 7832 7858
refl 563
law 7860
subst 7829 562 7589 7859 7861
subst 7588 7790 7591 7827 7862
subst 7588 7591 7584 7789 7863
subst 7587 563 7584 7864 7861
+ 7583 51
+ 6219 6221
+ 7598 7867
+ 7868 51
= 7869 1
+ 51 7582
+ 7580 7871
+ 7598 216
+ 51 7607
= 7873 7874
* 17 6249
+ 7876 8
+ 7876 1
+ 5 7878
= 7877 7879
all 7880
spec 34 7580 1306
spec 7881 51 7882
spec 7875 7582 7883
+ 7582 51
+ 7580 7885
+ 7867 51
+ 7598 7887
= 7888 7607
= 7887 1
+ 7581 7589
+ 6219 216
= 7892 7624
spec 7616 51 7617
spec 7893 6243 7894
+ 7581 7831
+ 6219 7834
= 7897 7609
refl 7896
law 7899
subst 7898 7831 7589 7832 7900
+ 7867 1
+ 6219 7645
= 7902 7903
+ 6244 5
+ 7905 1
= 7906 7612
all 7907
spec 23 7581 1306
spec 7908 6243 7909
spec 7904 51 7910
subst 7890 7896 7891 7901 7911
subst 7890 7891 7871 7895 7912
refl 7886
law 7914
subst 7889 7885 7871 7913 7915
+ 7868 1
+ 7598 7902
= 7917 7918
+ 7876 5
+ 7920 1
= 7921 7877
all 7922
spec 23 7580 1306
spec 7923 7582 7924
spec 7919 51 7925
subst 7870 7886 7872 7916 7926
subst 7870 7872 7584 7884 7927
s 7583
= 1 7869
+ 7583 0
s 7931
+ 7868 0
s 7933
= 7934 193
add0 7583
law 7936
refl 7932
law 7938
subst 7935 7931 7583 7937 7939
addS 7583 0
law 7941
subst 7870 7932 7929 7940 7942
refl 7866
law 7944
subst 7930 7866 7929 7943 7945
= 7576 193
= 7575 1
* 1 6243
+ 7949 5
+ 1 7950
* 17 7951
* 5 6221
+ 7953 17
+ 5 7954
* 112 7955
= 7956 1
* 17 7950
+ 70 7958
* 112 7954
+ 148 7960
= 7961 1
+ 7581 7958
+ 6219 7960
= 7964 7609
= 7960 1
* 17 7949
+ 7967 69
* 112 7953
+ 7969 504
= 7970 1
+ 7580 69
+ 7598 504
= 7973 7607
refl 7972
law 7975
subst 7974 69 6243 7854 7976
+ 1 504
= 7970 7978
= 7969 1
* 17 6243
* 1 7981
* 5 6937
= 7983 59
= 6937 1
* 6243 17
spec 7719 17 7720
* 69 17
= 6943 6737
refl 7988
law 7990
subst 7989 69 6243 7854 7991
= 1 6943
* 504 1
* 112 70
= 7994 7995
spec 6480 5 6481
spec 7996 17 7997
subst 7993 7988 7981 7998 7991
subst 7985 7988 7986 7992 7999
subst 7985 7986 7579 7987 8000
refl 7982
law 8002
subst 7984 7981 7579 8001 8003
* 7581 6243
spec 7697 6243 7698
* 70 6243
* 148 6221
= 8008 6222
refl 8007
law 8010
subst 8009 70 7581 7705 8011
= 1 8008
spec 7680 6243 7710
subst 8013 8007 7967 8014 8011
subst 7980 8007 8005 8012 8015
subst 7980 8005 7982 8006 8016
subst 7980 7982 7580 8004 8017
refl 7968
law 8019
subst 7979 7967 7580 8018 8020
subst 7971 7972 7596 7977 8021
+ 7953 1
* 112 8023
+ 7969 410
= 8024 8025
spec 6447 7949 6448
spec 8026 5 8027
subst 7966 7968 7596 8022 8028
refl 7963
law 8030
subst 7965 7958 7596 8029 8031
+ 1 7960
= 7961 8033
refl 7959
law 8035
subst 8034 70 7581 7705 8036
subst 7962 7963 7602 8032 8037
spec 6447 1 6448
spec 5593 7950 8039
subst 7957 7959 7602 8038 8040
subst 7957 7602 7583 7619 8041
= 7575 410
= 7574 1
+ 7950 1
+ 7954 5
= 8046 1
+ 7949 13
+ 7953 8
+ 5 8023
= 8049 8050
* 17 6246
+ 8052 8
+ 8052 1
+ 5 8054
= 8053 8055
all 8056
spec 34 7949 1306
spec 8057 1 8058
spec 8051 5 8059
+ 7949 8
+ 7953 18
= 8062 8023
refl 8061
law 8064
subst 8063 8 13 5794 8065
+ 7954 1
+ 7953 25
= 8067 8068
+ 8052 5
+ 8070 1
= 8071 8053
all 8072
spec 23 7949 1306
spec 8073 5 8074
spec 8069 1 8075
subst 8047 8061 8048 8066 8076
subst 8047 8048 7951 8060 8077
= 7574 13
= 7573 1
* 5 7590
* 17 7593
= 8082 1
+ 5 7949
spec 4891 7949 4892
* 5 7581
+ 5577 8086
* 17 6219
+ 5580 8088
= 8089 1
+ 5 8086
+ 17 8088
= 8092 25
= 8088 1
* 64 17
spec 6550 17 6551
* 59 17
* 69 112
= 8098 6737
refl 8097
law 8100
subst 8099 59 64 7673 8101
= 1 8098
spec 84 17 7683
subst 8103 8097 8086 8104 8101
subst 8094 8097 8095 8102 8105
subst 8094 8095 7949 8096 8106
refl 8091
law 8108
subst 8093 8086 7949 8107 8109
+ 1 8088
= 8089 8111
refl 8087
law 8113
subst 8112 5577 5 5603 8114
subst 8090 8091 8084 8110 8115
spec 5610 7581 5611
subst 8083 8087 8084 8116 8117
subst 8083 8084 7950 8085 8118
= 7573 70
refl 558
law 8121
subst 8120 557 7590 7824 8122
subst 8080 8081 7950 8119 8123
refl 559
law 8125
subst 8079 558 7950 8124 8126
subst 8044 8045 7951 8078 8127
refl 560
law 8129
subst 8043 559 7951 8128 8130
subst 7948 7952 7583 8042 8131
refl 561
law 8133
subst 7947 560 7583 8132 8134
subst 7577 7929 7866 7946 8135
subst 7577 7866 7584 7928 8136
subst 7577 7584 563 7865 8137
gen 8138
gen 8139
gen 8140
mp 567 7571 8141
intro 8142
* 1991 5
* 2751 1
s 8145
= 8144 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
= 58 346
imp 8154 89
all 8155
spec 3577 193 1306
spec 392 1 1306
mp 392 8157 8158
= 113 127
imp 8160 89
all 8161
imp 8162 89
imp 781 186
imp 3412 8164
spec 7227 17 7228
spec 8165 112 8166
+ 193 5
= 8168 17
spec 572 5 1306
+ 6 17
= 8171 1
+ 51 13
+ 168 5
= 1 8174
= 8174 1
+ 51 17
+ 8177 5
= 8178 1
+ 51 18
= 8180 216
refl 7080
law 8182
subst 8181 8 13 5794 8183
+ 8177 1
+ 51 25
= 8185 8186
spec 7628 5 7629
spec 8187 1 8188
subst 8179 7080 8173 8184 8189
= 8174 13
= 168 1
+ 5 51
spec 4891 51 4892
+ 17 51
= 1 8195
= 8195 1
+ 5 0
s 8198
+ 17 0
s 8200
= 8201 193
add0 5
law 8203
refl 8199
law 8205
subst 8202 8198 5 8204 8206
addS 5 0
law 8208
subst 8197 8199 6 8207 8209
refl 8193
law 8211
subst 8196 8193 6 8210 8212
subst 8192 8193 5745 8194 8213
refl 7
law 8215
subst 8191 6 5745 8214 8216
subst 8176 7626 8173 8190 8217
subst 8175 7 8173 8218 8216
+ 216 5
spec 7628 1 7629
spec 7627 5 8221
= 8171 42
= 6 1
+ 1 51
spec 15 1 1306
spec 14 51 8226
= 1 8193
= 8193 1
+ 1 0
s 8230
= 8199 193
add0 1
law 8233
refl 8231
law 8235
subst 8232 8230 1 8234 8236
addS 1 0
law 8238
subst 8229 8231 193 8237 8239
refl 8225
law 8241
subst 8228 8225 193 8240 8242
subst 8224 8225 216 8227 8243
refl 8168
law 8245
subst 8223 193 216 8244 8246
subst 8172 8220 8173 8222 8247
subst 8172 8173 7 8219 8248
subst 8172 7 17 1306 8249
mp 8169 8170 8250
intro 8251
mp 574 8167 8252
mp 8163 8253 1306
mp 4913 8159 8254
* 3727 5
s 7494
= 8256 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
* 1991 1
* 1990 1990
* 1990 8266
s 8267
= 8265 8268
imp 8269 89
all 8270
= 216 1990
imp 8272 89
all 8273
imp 8274 89
spec 502 535 1306
= 216 714
imp 8277 89
all 8278
imp 8279 89
imp 401 8280
imp 5091 8281
spec 408 168 1306
spec 8282 346 8283
mp 5087 8284 5122
mp 3624 8285 1306
mp 8275 8276 8286
* 347 232
s 8288
* 8289 5
s 7479
= 8290 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
* 305 17
* 305 3726
* 8299 8300
+ 8301 5
* 3727 8302
= 8303 8257
imp 8304 89
all 8305
imp 8306 89
* 344 5
* 344 1990
* 8308 8309
+ 8310 1
spec 8296 8311 1306
* 1991 8311
* 2751 8310
s 8314
= 8313 8315
spec 8305 8310 1306
= 8303 1
* 1991 8310
+ 8319 8265
* 3727 8301
+ 8321 8256
= 8322 1
+ 8319 8268
* 3726 3726
* 3726 8325
s 8326
+ 8321 8327
= 8328 1
* 663 8310
s 8330
+ 8319 8331
* 2664 8301
s 8333
+ 8321 8334
= 8335 1
+ 1991 663
* 8337 8310
s 8338
+ 3727 2664
* 8340 8301
s 8341
* 1 8301
s 8343
= 8342 8344
= 1 2780
= 2780 1
+ 344 168
* 8348 307
s 8349
+ 305 344
* 8351 336
s 8352
= 8353 1
+ 1990 663
s 8355
= 1 8340
+ 3727 1
+ 3726 1
s 8359
= 8358 8360
spec 11 1990 1306
spec 8361 663 8362
refl 8337
law 8364
subst 8357 8337 8356 8363 8365
= 8353 193
* 8351 1
+ 717 459
= 8368 8369
+ 347 5
* 8371 1
+ 4328 59
= 8372 8373
all 8374
spec 80 344 1306
spec 8375 168 8376
spec 8370 307 8377
refl 8350
law 8379
subst 8367 8349 8355 8378 8380
subst 8354 8356 8337 8366 8381
* 1 336
s 8383
= 2780 8384
+ 344 17
s 8386
= 1 8351
addS 344 17
law 8389
refl 8348
law 8391
subst 8388 8348 8387 8390 8392
= 347 193
+ 305 112
= 1 8395
refl 8386
law 8397
subst 8396 8386 127 1306 8398
refl 305
law 8400
subst 8394 127 8386 8399 8401
subst 5757 8387 8348 8393 8402
refl 2751
law 8404
subst 8385 305 8348 8403 8405
subst 8347 8350 8337 8382 8406
subst 8346 2751 8337 8407 8405
refl 8339
law 8409
subst 8345 8337 2751 8408 8410
+ 8319 8330
s 8412
+ 8321 8333
s 8414
= 8415 193
= 1 8341
* 8340 1
* 3727 1
* 2664 1
+ 8419 8420
= 8418 8421
+ 8289 5
* 8423 1
* 8289 1
+ 8425 59
= 8424 8426
all 8427
spec 80 1991 1306
spec 8428 663 8429
spec 8422 8310 8430
refl 8338
law 8432
subst 8417 8338 8412 8431 8433
refl 8413
law 8435
subst 8416 8412 8338 8434 8436
addS 8319 8330
law 8438
subst 8336 8413 8339 8437 8439
subst 8336 8339 8315 8411 8440
+ 8321 193
= 8328 8442
= 1 8333
= 8333 1
* 168 8308
* 307 8309
* 8446 8447
* 336 8300
* 1 8449
= 8450 8326
* 344 8299
= 1 8452
= 8452 1
* 168 5
* 344 8455
* 344 17
* 305 8457
= 8458 717
refl 8456
law 8460
subst 8459 8455 307 1306 8461
+ 7953 6219
+ 6243 8463
+ 5 8464
= 1 8458
= 8458 1
+ 5 6243
* 6388 8468
* 5726 6226
= 8470 1
+ 8468 8463
+ 6226 1
+ 17 7645
= 8473 8474
spec 5483 6243 5484
spec 8475 8463 8476
* 51 8468
* 112 8468
+ 8478 8479
* 51 6226
* 127 6226
+ 8481 8482
= 8483 1
+ 8468 8479
+ 6226 8482
= 8486 8473
= 8482 1
+ 6219 7953
+ 1 6244
= 7613 8490
spec 15 6219 1306
spec 8491 7953 8492
* 112 6243
+ 148 8494
* 127 6221
+ 146 8496
= 8497 1
+ 6219 8494
+ 6244 8496
= 8500 7613
= 8496 1
* 5 504
* 17 6214
= 8504 70
refl 8503
law 8506
subst 8505 504 6221 6642 8507
* 6219 17
* 6244 1
* 17 6090
= 8510 8511
spec 7681 112 7682
spec 8512 17 8513
* 148 17
* 146 112
= 8516 6737
refl 8515
law 8518
subst 8517 148 6219 6978 8519
= 1 8516
* 146 1
* 127 70
= 8522 8523
spec 6953 5 6954
spec 8524 17 8525
subst 8521 8515 8494 8526 8519
subst 8502 8515 8509 8520 8527
subst 8502 8509 8503 8514 8528
subst 8502 8503 7953 8508 8529
refl 8499
law 8531
subst 8501 8494 7953 8530 8532
+ 1 8496
= 8497 8534
refl 8495
law 8536
subst 8535 148 6219 6978 8537
subst 8498 8499 8489 8533 8538
* 127 25
+ 146 6090
= 8540 8541
* 346 8
+ 6092 5742
= 8543 8544
all 8545
spec 74 112 1306
spec 8546 5 8547
spec 8542 6243 8548
subst 8488 8495 8489 8539 8549
subst 8488 8489 8463 8493 8550
refl 8485
law 8552
subst 8487 8479 8463 8551 8553
+ 1 8482
= 8483 8555
= 8481 1
* 51 6243
+ 217 8558
+ 1875 7024
= 8560 1
+ 5 8558
+ 17 7024
= 8563 25
spec 56 6243 1306
refl 8562
law 8566
subst 8564 8558 6243 8565 8567
+ 1 7024
= 8560 8569
refl 8559
law 8571
subst 8570 217 5 7038 8572
subst 8561 8562 8468 8568 8573
spec 7045 6243 7051
subst 8557 8559 8468 8574 8575
refl 8480
law 8577
subst 8556 8478 8468 8576 8578
subst 8484 8485 8472 8554 8579
spec 7146 8468 7147
subst 8471 8480 8472 8580 8581
subst 8471 8472 8465 8477 8582
* 6388 8455
* 5726 8457
= 8585 7144
= 8457 1
* 8177 5
* 6388 17
= 8589 1
+ 217 69
+ 1875 504
= 8592 1
+ 5 69
+ 17 504
= 8595 25
refl 8594
law 8597
subst 8596 69 6243 7854 8598
= 8592 7978
refl 8591
law 8601
subst 8600 217 5 7038 8602
subst 8593 8594 8468 8599 8603
= 7125 7128
spec 5749 17 5750
spec 8605 5 8606
subst 8590 8591 8468 8604 8607
= 8457 7581
= 344 1
spec 3223 51 3224
= 1 6596
= 6596 1
= 6601 193
add0 17
law 8615
refl 8201
law 8617
subst 8614 8200 17 8616 8618
addS 17 0
law 8620
subst 8613 8201 168 8619 8621
refl 8195
law 8623
subst 8612 8195 168 8622 8624
subst 8610 8195 8177 8611 8625
refl 8455
law 8627
subst 8609 168 8177 8626 8628
subst 8587 8588 8468 8608 8629
refl 8584
law 8631
subst 8586 8455 8468 8630 8632
* 1 8457
= 8458 8634
subst 8635 344 6388 6614 8461
subst 8467 8584 8469 8633 8636
subst 8467 8469 8465 8583 8637
subst 8466 8456 8465 8638 8461
+ 5 6219
* 8177 8640
+ 17 6244
* 6388 8642
= 8643 1
+ 6243 7953
+ 8640 8645
+ 6221 8052
+ 8642 8647
= 8648 1
+ 6219 8645
+ 5 8650
+ 6244 8647
+ 17 8652
= 8653 25
= 8652 1
+ 6243 8489
+ 6244 8052
+ 6221 8657
= 8658 7645
refl 8656
law 8660
subst 8659 8489 8463 8493 8661
+ 6244 7645
+ 6221 7613
= 8663 8664
+ 6359 8
+ 6359 1
+ 5 8667
= 8666 8668
all 8669
spec 34 6219 1306
spec 8670 6243 8671
spec 8665 7953 8672
subst 8655 8656 8464 8662 8673
refl 8651
law 8675
subst 8654 8650 8464 8674 8676
+ 8642 1
+ 17 7613
= 8678 8679
spec 5483 6219 5484
spec 8680 8645 8681
subst 8649 8651 8465 8677 8682
* 51 8640
* 17 8640
+ 8684 8685
* 51 8642
* 112 8642
+ 8687 8688
= 8689 1
+ 8640 8685
+ 8642 8688
= 8692 8678
= 8688 1
+ 69 8088
* 112 6244
+ 504 8696
= 8697 1
+ 6243 8088
+ 6221 8696
= 8700 7645
= 8696 1
* 6243 112
spec 7719 112 7720
* 504 127
= 8705 6082
refl 8098
law 8707
subst 8706 69 6243 7854 8708
= 1 8705
spec 7996 112 7997
subst 8710 8098 8088 8711 8708
subst 8702 8098 8703 8709 8712
subst 8702 8703 7953 8704 8713
refl 8699
law 8715
subst 8701 8088 7953 8714 8716
+ 1 8696
= 8697 8718
refl 8695
law 8720
subst 8719 69 6243 7854 8721
subst 8698 8699 8645 8717 8722
* 112 25
+ 504 410
= 8724 8725
spec 6447 5 6448
spec 8726 6219 8727
subst 8694 8695 8645 8723 8728
refl 8691
law 8730
subst 8693 8685 8645 8729 8731
+ 1 8688
= 8689 8733
= 8687 1
+ 217 7756
* 51 6244
+ 1875 8737
= 8738 1
+ 5 7756
+ 17 8737
= 8741 25
spec 56 6219 1306
refl 8740
law 8744
subst 8742 7756 6219 8743 8745
+ 1 8737
= 8738 8747
refl 8736
law 8749
subst 8748 217 5 7038 8750
subst 8739 8740 8640 8746 8751
spec 7045 6219 7051
subst 8735 8736 8640 8752 8753
refl 8686
law 8755
subst 8734 8684 8640 8754 8756
subst 8690 8691 8646 8732 8757
spec 8605 8640 8606
subst 8644 8686 8646 8758 8759
subst 8644 8646 8465 8683 8760
* 8177 8308
* 6388 8299
= 8763 7125
= 8299 1
* 6388 5
* 5726 17
= 8767 1
+ 217 148
+ 1875 146
= 8770 1
+ 5 148
+ 17 146
= 8773 25
refl 8772
law 8775
subst 8774 148 6219 6978 8776
+ 1 146
= 8770 8778
refl 8769
law 8780
subst 8779 217 5 7038 8781
subst 8771 8772 8640 8777 8782
spec 7146 5 7147
subst 8768 8769 8640 8783 8784
= 8299 7581
refl 8308
law 8787
subst 8786 344 6388 6614 8788
subst 8765 8766 8640 8785 8789
refl 8762
law 8791
subst 8764 8308 8640 8790 8792
* 1 8299
= 8452 8794
refl 8446
law 8796
subst 8795 168 8177 8626 8797
subst 8454 8762 8641 8793 8798
subst 8454 8641 8465 8761 8799
subst 8454 8465 8456 8639 8800
subst 8454 8456 1990 8462 8801
subst 8453 8446 1990 8802 8797
* 3726 1
= 8804 8326
= 1 8449
= 8449 1
* 307 344
* 8808 1990
* 336 305
* 8810 3726
* 1 3726
= 8811 8812
* 336 1
= 8814 8383
spec 66 307 1306
spec 8815 344 8816
refl 8809
law 8818
subst 8813 8808 1990 8817 8819
= 1 8811
* 8810 1
* 336 717
= 8822 8823
* 232 5
* 8825 1
* 232 59
= 8826 8827
all 8828
spec 86 307 1306
spec 8829 344 8830
spec 8824 1990 8831
subst 8821 8809 8447 8832 8819
subst 8807 8809 8266 8820 8833
refl 8447
law 8835
subst 8806 8447 8266 8834 8836
refl 8267
law 8838
subst 8805 8266 8447 8837 8839
subst 8451 1990 8446 8803 8840
* 8299 1
* 2664 8842
* 8452 8814
= 8843 8844
* 2710 59
* 232 1
* 714 8847
= 8846 8848
all 8849
* 4324 59
* 348 70
= 8851 8852
all 8853
all 8854
spec 510 168 1306
spec 8855 307 8856
spec 8850 8308 8857
spec 8845 8309 8858
subst 8445 8448 8267 8841 8859
refl 8330
law 8861
subst 8444 8330 8267 8860 8862
refl 8324
law 8864
subst 8443 8267 8330 8863 8865
subst 8329 8332 8315 8441 8866
+ 8321 1
= 8322 8868
refl 8320
law 8870
subst 8869 8265 8268 1306 8871
subst 8323 8324 8315 8867 8872
+ 8301 1
* 3727 8874
+ 8321 8419
= 8875 8876
* 8289 8
+ 8290 8425
= 8878 8879
all 8880
spec 74 1991 1306
spec 8881 8310 8882
spec 8877 1 8883
subst 8318 8320 8315 8873 8884
mp 8316 8317 8885
intro 8886
mp 8307 8312 8887
intro 8888
mp 8298 1306 8889
intro 8890
gen 8891
mp 8271 8287 8892
intro 8893
dne 8894
mp 8264 1306 8895
intro 8896
gen 8897
mp 8156 8255 8898
intro 8899
dne 8900
mp 8153 1306 8901
intro 8902
gen 8903
mp 533 1306 8904
intro 8905
dne 8906
intro 8907
intro 8908
intro 8909
intro 8910
gen 8911
gen 8912
gen 8913
gen 8914
mp 556 8143 8915
intro 8916
* 6214 69
= 8918 1
* 112 83
* 112 69
* 127 8921
= 8922 1
* 112 6549
* 146 148
= 1 8925
spec 8524 70 8525
refl 506
law 8928
subst 8926 506 8924 8927 8929
= 8922 6090
= 8921 1
* 17 148
= 1 8933
= 8933 1
= 8933 70
refl 6549
law 8937
subst 8936 70 7581 7705 8938
subst 8935 8086 7949 8107 8939
subst 8934 6549 7949 8940 8938
* 17 64
= 8494 1
* 1 69
= 8503 59
refl 8944
law 8946
subst 8945 69 6243 7854 8947
* 7581 5
spec 7697 5 7698
* 70 5
= 8515 7581
refl 8951
law 8953
subst 8952 70 7581 7705 8954
= 1 8515
spec 7680 5 7710
subst 8956 8951 8942 8957 8954
subst 8943 8951 8949 8955 8958
subst 8943 8949 8944 8950 8959
subst 8943 8944 7949 8948 8960
= 8921 410
refl 83
law 8963
subst 8962 59 64 7673 8964
subst 8932 8942 7949 8961 8965
subst 8932 7949 6549 8941 8966
refl 8920
law 8968
subst 8931 83 6549 8967 8969
subst 8923 8924 506 8930 8970
spec 6952 59 6955
subst 8919 8920 506 8971 8972
gen 8973
gen 8974
gen 8975
gen 8976
mp 511 8917 8977
intro 8978
spec 493 1 1306
mp 401 8980 1306
* 168 1
* 17 7578
s 8983
= 8982 8984
imp 8985 89
all 8986
imp 8987 89
s 59
* 6 8989
= 8990 497
spec 8986 8989 1306
s 64
* 193 8993
* 1 1
* 1 8995
s 8996
= 8994 8997
subst 2319 5 193 1306 2321
* 6 5
s 9000
* 265 9001
= 9002 1
+ 8995 8996
+ 8995 9004
+ 8995 9005
+ 1 9006
+ 1 9007
+ 1 9008
+ 51 9009
+ 51 9010
* 193 193
* 193 9012
s 9013
* 6 6
* 6 9015
s 9016
= 1 9017
= 9017 1
+ 9010 51
+ 495 496
+ 495 9021
+ 495 9022
+ 5 9023
+ 5 9024
+ 5 9025
+ 51 9026
+ 9027 51
= 9028 1
+ 9009 51
+ 51 9030
+ 9026 51
+ 51 9032
= 9033 216
= 9032 1
+ 51 9008
+ 1 9036
spec 7081 9008 7083
+ 9008 51
+ 1 9039
+ 9025 51
+ 5 9041
= 9042 8
= 9041 1
+ 51 9007
+ 1 9045
spec 7081 9007 7083
+ 9007 51
+ 1 9048
+ 9024 51
+ 5 9050
= 9051 8
= 9050 1
+ 51 9006
+ 1 9054
spec 7081 9006 7083
+ 9006 51
+ 1 9057
+ 9023 51
+ 5 9059
= 9060 8
= 9059 1
+ 51 9005
+ 8995 9063
+ 495 216
+ 495 1
+ 51 9066
= 9065 9067
+ 7578 8
+ 7578 1
+ 5 9070
= 9069 9071
all 9072
spec 34 8995 1306
spec 9073 51 9074
spec 9068 9005 9075
+ 9005 51
+ 8995 9077
+ 9022 51
+ 495 9079
= 9080 9066
= 9079 1
+ 51 9004
+ 8995 9083
spec 9068 9004 9075
+ 9004 51
+ 8995 9086
+ 9021 51
+ 495 9088
= 9089 9066
= 9088 1
+ 51 8996
+ 8995 9092
spec 9068 8996 9075
+ 8996 51
+ 8995 9095
+ 496 51
+ 495 9097
= 9098 9066
+ 496 1
+ 1 496
= 9100 9101
spec 15 8996 1306
spec 9102 51 9103
refl 9096
law 9105
subst 9099 9095 9092 9104 9106
+ 9021 1
+ 495 9100
= 9108 9109
+ 7578 5
+ 9111 1
= 9112 9069
all 9113
spec 23 8995 1306
spec 9114 8996 9115
spec 9110 51 9116
subst 9091 9096 9093 9107 9117
subst 9091 9093 9083 9094 9118
refl 9087
law 9120
subst 9090 9086 9083 9119 9121
+ 9022 1
+ 495 9108
= 9123 9124
spec 9114 9004 9115
spec 9125 51 9126
subst 9082 9087 9084 9122 9127
subst 9082 9084 9063 9085 9128
refl 9078
law 9130
subst 9081 9077 9063 9129 9131
+ 9023 1
+ 495 9123
= 9133 9134
spec 9114 9005 9115
spec 9135 51 9136
subst 9062 9078 9064 9132 9137
subst 9062 9064 9054 9076 9138
refl 9058
law 9140
subst 9061 9057 9054 9139 9141
+ 9024 1
+ 5 9133
= 9143 9144
spec 22 9006 5526
spec 9145 51 9146
subst 9053 9058 9055 9142 9147
subst 9053 9055 9045 9056 9148
refl 9049
law 9150
subst 9052 9048 9045 9149 9151
+ 9025 1
+ 5 9143
= 9153 9154
spec 22 9007 5526
spec 9155 51 9156
subst 9044 9049 9046 9152 9157
subst 9044 9046 9036 9047 9158
refl 9040
law 9160
subst 9043 9039 9036 9159 9161
+ 9026 1
+ 5 9153
= 9163 9164
spec 22 9008 5526
spec 9165 51 9166
subst 9035 9040 9037 9162 9167
subst 9035 9037 9010 9038 9168
refl 9031
law 9170
subst 9034 9030 9010 9169 9171
+ 9027 1
+ 51 9163
= 9173 9174
spec 7628 9009 7629
spec 9175 51 9176
subst 9029 9031 9011 9172 9177
s 9010
= 1 9028
+ 9010 0
s 9181
+ 9027 0
s 9183
= 9184 193
add0 9010
law 9186
refl 9182
law 9188
subst 9185 9181 9010 9187 9189
addS 9010 0
law 9191
subst 9029 9182 9179 9190 9192
refl 9020
law 9194
subst 9180 9020 9179 9193 9195
= 9017 193
= 9016 1
+ 1 8995
+ 1 9199
+ 51 9200
* 216 9201
+ 5 495
+ 5 9203
+ 51 9204
* 5745 9205
= 9206 1
+ 1 9005
+ 9201 9208
+ 5 9022
+ 9205 9210
= 9211 1
+ 9200 9208
+ 51 9213
+ 9204 9210
+ 51 9215
= 9216 216
= 9215 1
+ 9199 9208
+ 1 9219
+ 9203 9210
+ 5 9221
= 9222 8
= 9221 1
+ 8995 9208
+ 1 9225
+ 495 9210
+ 5 9227
= 9228 8
+ 495 8
+ 5 9066
= 9230 9231
spec 9073 1 9074
spec 9232 9005 9233
refl 9226
law 9235
subst 9229 9225 9007 9234 9236
+ 9203 1
= 9238 9231
spec 22 8995 5526
spec 9239 9208 9240
subst 9224 9226 9008 9237 9241
refl 9220
law 9243
subst 9223 9219 9008 9242 9244
+ 9204 1
+ 5 9238
= 9246 9247
spec 22 9199 5526
spec 9248 9208 9249
subst 9218 9220 9009 9245 9250
refl 9214
law 9252
subst 9217 9213 9009 9251 9253
+ 9205 1
+ 51 9246
= 9255 9256
spec 7628 9200 7629
spec 9257 9208 9258
subst 9212 9214 9010 9254 9259
* 51 9201
* 1 9201
+ 9261 9262
* 51 9205
* 5 9205
+ 9264 9265
= 9266 1
+ 9201 9262
+ 9205 9265
= 9269 9255
= 9265 1
* 1 9200
+ 52 9272
* 5 9204
+ 5577 9274
= 9275 1
+ 1 9272
+ 5 9274
= 9278 8
= 9274 1
* 1 9199
+ 8995 9281
* 5 9203
+ 495 9283
= 9284 9066
* 5 8
+ 495 59
= 9286 9287
spec 73 1 5631
spec 9288 8995 9289
refl 9282
law 9291
subst 9285 9281 9004 9290 9292
spec 9288 9199 9289
subst 9280 9282 9005 9293 9294
refl 9277
law 9296
subst 9279 9272 9005 9295 9297
+ 1 9274
= 9275 9299
refl 9273
law 9301
subst 9300 52 1 5639 9302
subst 9276 9277 9208 9298 9303
spec 5646 9200 5647
subst 9271 9273 9208 9304 9305
refl 9268
law 9307
subst 9270 9262 9208 9306 9308
+ 1 9265
= 9266 9310
= 9264 1
* 51 9200
+ 7753 9313
* 51 9204
+ 7753 9315
= 9316 1
+ 51 9313
+ 51 9315
= 9319 216
= 9315 1
* 51 9199
+ 55 9322
* 51 9203
+ 217 9324
= 9325 1
+ 1 9322
+ 5 9324
= 9328 8
= 9324 1
* 51 8995
+ 55 9331
* 51 495
+ 217 9333
= 9334 1
+ 1 9331
+ 5 9333
= 9337 8
spec 56 8995 1306
refl 9336
law 9340
subst 9338 9331 8995 9339 9341
+ 1 9333
= 9334 9343
refl 9332
law 9345
subst 9344 55 1 6149 9346
subst 9335 9336 9199 9342 9347
spec 7049 1 7050
spec 7048 8995 9349
subst 9330 9332 9199 9348 9350
refl 9327
law 9352
subst 9329 9322 9199 9351 9353
+ 1 9324
= 9325 9355
refl 9323
law 9357
subst 9356 55 1 6149 9358
subst 9326 9327 9200 9354 9359
spec 7048 9199 9349
subst 9321 9323 9200 9360 9361
refl 9318
law 9363
subst 9320 9313 9200 9362 9364
+ 1 9315
= 9316 9366
refl 9314
law 9368
subst 9367 7753 51 7768 9369
subst 9317 9318 9201 9365 9370
spec 7775 9200 7776
subst 9312 9314 9201 9371 9372
refl 9263
law 9374
subst 9311 9261 9201 9373 9375
subst 9267 9268 9209 9309 9376
spec 5749 1 5750
spec 5748 9201 9378
subst 9207 9263 9209 9377 9379
subst 9207 9209 9010 9260 9380
* 216 9012
* 5745 9015
= 9383 5746
= 9015 1
* 216 216
* 5745 5745
= 9387 1
+ 216 9199
spec 7627 9199 8221
* 1 216
+ 7773 9391
* 51 5745
* 5 5745
+ 9393 9394
= 9395 1
+ 216 9391
+ 5745 9394
= 9398 7626
= 9394 1
+ 52 8995
+ 5577 495
+ 1 495
= 9402 9403
refl 9401
law 9405
subst 9404 52 1 5639 9406
spec 5646 1 5647
subst 9400 9401 9199 9407 9408
refl 9397
law 9410
subst 9399 9391 9199 9409 9411
+ 1 9394
= 9395 9413
= 9393 1
+ 7753 217
= 9416 1
+ 51 55
+ 51 217
= 9419 216
refl 9418
law 9421
subst 9420 55 1 6149 9422
+ 1 217
= 9416 9424
refl 7774
law 9426
subst 9425 7753 51 7768 9427
subst 9417 9418 216 9423 9428
spec 7775 1 7776
subst 9415 7774 216 9429 9430
refl 9392
law 9432
subst 9414 7773 216 9431 9433
subst 9396 9397 9389 9412 9434
spec 5748 216 9378
subst 9388 9392 9389 9435 9436
subst 9388 9389 9201 9390 9437
* 216 193
* 5745 6
= 9440 5746
refl 9439
law 9442
subst 9441 193 216 8244 9443
* 1 6
= 9015 9445
refl 9012
law 9447
subst 9446 193 216 8244 9448
subst 9385 9439 9386 9444 9449
subst 9385 9386 9201 9438 9450
refl 9382
law 9452
subst 9384 9012 9201 9451 9453
* 1 9015
= 9016 9455
refl 9013
law 9457
subst 9456 193 216 8244 9458
subst 9198 9382 9202 9454 9459
subst 9198 9202 9010 9381 9460
refl 9014
law 9462
subst 9197 9013 9010 9461 9463
subst 9019 9179 9020 9196 9464
subst 9019 9020 9011 9178 9465
subst 9018 9014 9011 9466 9463
+ 51 216
+ 51 9199
* 9468 9469
+ 51 5745
+ 51 9203
* 9471 9472
= 9473 1
+ 1 9208
+ 51 9475
+ 9469 9476
+ 5 9210
+ 51 9478
+ 9472 9479
= 9480 1
+ 9199 9476
+ 51 9482
+ 9203 9479
+ 51 9484
= 9485 216
= 9484 1
+ 8995 9476
+ 1 9488
+ 495 9479
+ 5 9490
= 9491 8
= 9490 1
+ 8995 9475
+ 51 9494
+ 495 9478
+ 51 9496
= 9497 216
= 9496 1
spec 9232 9208 9233
subst 9499 9226 9008 9237 9500
refl 9495
law 9502
subst 9498 9494 9008 9501 9503
spec 9068 9475 9075
subst 9493 9495 9036 9504 9505
refl 9489
law 9507
subst 9492 9488 9036 9506 9508
spec 9239 9476 9240
subst 9487 9489 9037 9509 9510
subst 9487 9037 9010 9038 9511
refl 9483
law 9513
subst 9486 9482 9010 9512 9514
+ 9472 1
+ 51 9238
= 9516 9517
spec 7628 9199 7629
spec 9518 9476 9519
subst 9481 9483 9011 9515 9520
* 51 9469
* 216 9469
+ 9522 9523
* 51 9472
* 5745 9472
+ 9525 9526
= 9527 1
+ 9469 9523
+ 9472 9526
= 9530 9516
= 9526 1
+ 1 9004
+ 9469 9533
+ 5 9021
+ 9472 9535
= 9536 1
+ 9199 9533
+ 51 9538
+ 9203 9535
+ 51 9540
= 9541 216
= 9540 1
+ 8995 9533
+ 1 9544
+ 495 9535
+ 5 9546
= 9547 8
spec 9232 9004 9233
refl 9545
law 9550
subst 9548 9544 9208 9549 9551
spec 9239 9533 9240
subst 9543 9545 9475 9552 9553
refl 9539
law 9555
subst 9542 9538 9475 9554 9556
spec 9518 9533 9519
subst 9537 9539 9476 9557 9558
* 1 9469
+ 9522 9560
* 5 9472
+ 9525 9562
= 9563 1
+ 9469 9560
+ 9472 9562
= 9566 9516
= 9562 1
+ 52 9281
+ 5577 9283
= 9570 1
+ 1 9281
+ 5 9283
= 9573 8
refl 9572
law 9575
subst 9574 9281 9004 9290 9576
+ 1 9283
= 9570 9578
refl 9569
law 9580
subst 9579 52 1 5639 9581
subst 9571 9572 9533 9577 9582
spec 5646 9199 5647
subst 9568 9569 9533 9583 9584
refl 9565
law 9586
subst 9567 9560 9533 9585 9587
+ 1 9562
= 9563 9589
= 9525 1
+ 7753 9322
+ 7753 9324
= 9593 1
+ 51 9322
+ 51 9324
= 9596 216
refl 9595
law 9598
subst 9597 9322 9199 9351 9599
= 9593 9355
refl 9592
law 9602
subst 9601 7753 51 7768 9603
subst 9594 9595 9469 9600 9604
spec 7775 9199 7776
subst 9591 9592 9469 9605 9606
refl 9561
law 9608
subst 9590 9522 9469 9607 9609
subst 9564 9565 9534 9588 9610
spec 5748 9469 9378
subst 9532 9561 9534 9611 9612
subst 9532 9534 9476 9559 9613
refl 9529
law 9615
subst 9531 9523 9476 9614 9616
+ 1 9526
= 9527 9618
refl 9524
law 9620
subst 9619 9522 9469 9607 9621
subst 9528 9529 9477 9617 9622
* 9471 1
+ 55 5746
= 9624 9625
spec 5749 216 5750
spec 9626 9469 9627
subst 9474 9524 9477 9623 9628
subst 9474 9477 9011 9521 9629
* 193 1
s 9631
* 9468 9632
* 9471 9001
= 9634 9624
= 9001 1
+ 9199 51
+ 9203 51
= 9638 1
+ 51 8995
+ 1 9640
spec 7081 8995 7083
+ 8995 51
+ 1 9643
+ 495 51
+ 5 9645
= 9646 8
= 9066 9403
spec 15 8995 1306
spec 9648 51 9649
refl 9644
law 9651
subst 9647 9643 9640 9650 9652
spec 9239 51 9240
subst 9639 9644 9641 9653 9654
subst 9639 9641 9469 9642 9655
s 9199
= 1 9638
+ 9199 0
s 9659
+ 9203 0
s 9661
= 9662 193
add0 9199
law 9664
refl 9660
law 9666
subst 9663 9659 9199 9665 9667
addS 9199 0
law 9669
subst 9639 9660 9657 9668 9670
refl 9637
law 9672
subst 9658 9637 9657 9671 9673
= 9001 193
= 9000 1
* 216 1
* 5745 5
= 9678 1
+ 55 8995
+ 217 495
= 9681 9403
refl 9680
law 9683
subst 9682 55 1 6149 9684
spec 5748 1 9378
subst 9679 9680 9199 9685 9686
= 9000 64
refl 9631
law 9689
subst 9688 193 216 8244 9690
subst 9676 9677 9199 9687 9691
refl 9632
law 9693
subst 9675 9631 9199 9692 9694
subst 9636 9657 9637 9674 9695
subst 9636 9637 9469 9656 9696
refl 9633
law 9698
subst 9635 9632 9469 9697 9699
* 1 9001
= 9002 9701
s 193
= 265 1
+ 216 51
+ 5745 51
= 9706 1
+ 51 8225
+ 51 8193
= 9709 216
refl 9708
law 9711
subst 9710 8225 216 8227 9712
spec 7627 51 8221
subst 9707 9708 9468 9713 9714
s 216
= 1 9706
+ 216 0
s 9718
+ 5745 0
s 9720
= 9721 193
add0 216
law 9723
refl 9719
law 9725
subst 9722 9718 216 9724 9726
addS 216 0
law 9728
subst 9707 9719 9716 9727 9729
refl 9705
law 9731
subst 9717 9705 9716 9730 9732
= 265 193
refl 9703
law 9735
subst 9734 193 216 8244 9736
subst 9704 9716 9705 9733 9737
subst 9704 9705 9468 9715 9738
* 9703 9632
refl 9740
law 9741
subst 9702 9703 9468 9739 9742
subst 9003 9633 9470 9700 9743
subst 9003 9470 9011 9630 9744
subst 9003 9011 9014 9467 9745
subst 8998 193 5 8999 9746
mp 8991 8992 9747
intro 9748
mp 8988 1306 9749
intro 9750
gen 9751
mp 196 8981 9752
intro 9753
dne 9754
intro 9755
gen 9756
mp 503 8979 9757
intro 9758
spec 198 1 1306
= 0 1
imp 9761 89
imp 401 9762
spec 189 0 1306
spec 9763 1 9764
mp 401 9765 1306
subst 4332 1 0 1306 4454
mp 9761 9766 9767
intro 9768
mp 192 9760 9769
intro 9770
gen 9771
mp 494 9759 9772
intro 9773
imp 481 89
all 9775
= 4117 17
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 762 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
* 193 5
spec 471 9787 1306
spec 9786 17 9788
imp 770 89
all 9790
imp 9791 89
spec 9790 1 1306
imp 4124 770
* 536 1
+ 9795 5
= 9796 307
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 1638 9801
imp 9802 89
imp 9803 1647
all 9804
= 474 336
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 242 9810
imp 9811 89
= 336 244
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 242 9817
imp 9818 89
imp 9812 9819
all 9820
all 9821
spec 485 112 1306
spec 9822 17 9823
spec 9805 5 9824
spec 9794 1 9825
mp 481 9826 1306
mp 251 9793 9827
intro 9828
mp 9792 1306 9829
intro 9830
gen 9831
mp 9776 9789 9832
intro 9833
dne 9834
gen 9835
gen 9836
gen 9837
mp 492 9774 9838
intro 9839
mp 480 1306 4263
intro 9841
dne 9842
mp 242 1306 9843
mp 478 1306 1306
intro 9845
intro 9846
mp 480 1306 9847
intro 9848
dne 9849
spec 615 1 1306
= 346 1
= 1 4276
subst 9853 474 127 1306 4287
subst 9852 474 244 4288 9854
mp 245 9851 9855
intro 9856
mp 617 1306 9857
intro 9858
gen 9859
mp 477 9850 9860
intro 9861
dne 9862
mp 248 9844 9863
intro 9864
intro 9865
gen 9866
gen 9867
gen 9868
gen 9869
mp 486 9840 9870
intro 9871
= 460 168
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 458 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 470 9882
all 9883
= 7 168
imp 9885 89
all 9886
imp 9887 89
+ 8982 5
= 9889 0
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 9888 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
ind 470
+ 58 0
= 9901 0
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 392 9906
imp 9907 89
spec 9897 0 1306
mp 392 1306 8158
* 193 0
+ 9911 0
= 9912 0
spec 9903 0 1306
* 6 0
+ 9915 0
= 9916 1
mul0 193
law 9918
add0 9911
law 9920
subst 9917 9911 0 9919 9921
mp 9913 9914 9922
intro 9923
mp 9905 9910 9924
intro 9925
mp 9908 9909 9926
intro 9927
mp 9899 9900 9928
+ 717 5
= 9930 344
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 7250 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
mp 464 1306 1306
intro 9941
intro 9942
mp 466 1306 9943
intro 9944
dne 9945
+ 4328 5
= 9947 305
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 7337 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
= 6 344
imp 9958 89
= 1915 305
imp 9960 89
all 9961
imp 9962 89
+ 717 168
= 9964 344
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9963 9969
imp 9970 89
spec 9955 6 1306
imp 8192 89
= 940 5
imp 9974 89
all 9975
imp 9976 89
imp 9973 9977
imp 1131 9978
spec 210 6 1306
spec 9979 344 9980
mp 3433 9981 1306
mp 9959 9982 1306
mp 9963 1306 9983
+ 459 6
= 9985 168
spec 9966 1 1306
+ 714 168
= 9988 1
s 460
s 4310
= 9991 193
refl 9990
law 9993
subst 9992 460 17 1306 9994
addS 459 5
law 9996
subst 9989 9990 168 9995 9997
mp 9986 9987 9998
intro 9999
mp 9968 9984 10000
intro 10001
mp 9971 9972 10002
intro 10003
mp 9957 1306 10004
intro 10005
+ 717 0
= 10007 344
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 5091 10012
imp 10013 89
spec 9955 0 1306
spec 392 112 1306
mp 5091 1306 10016
* 344 193
+ 10018 0
= 10019 168
spec 10009 193 1306
+ 4759 0
= 10022 1
+ 459 344
= 4600 1
+ 64 1
+ 64 168
= 10026 10027
= 1 305
= 1 168
refl 6
law 10031
subst 10030 6 344 1306 10032
refl 344
law 10034
subst 10029 344 6 10033 10035
+ 58 6
refl 10037
law 10038
subst 10028 6 344 10036 10039
subst 10025 9985 168 9998 10040
mulS 344 1
law 10042
add0 10018
law 10044
subst 10023 10018 10024 10043 10045
subst 10023 10024 168 10041 10046
mp 10020 10021 10047
intro 10048
mp 10011 10017 10049
intro 10050
mp 10014 10015 10051
intro 10052
mp 9957 1306 10053
intro 10054
mp 9959 10006 10055
intro 10056
dne 10057
mp 9957 1306 10058
intro 10059
gen 10060
mp 463 9946 10061
intro 10062
dne 10063
intro 10064
mp 466 1306 4489
intro 10066
dne 10067
mp 458 10065 10068
mp 9940 1306 10069
intro 10070
gen 10071
mp 469 1306 10072
intro 10073
dne 10074
intro 10075
gen 10076
mp 9884 9929 10077
gen 10078
mp 472 9872 10079
intro 10080
= 8 344
imp 10082 89
all 10083
imp 10084 89
imp 10085 440
imp 401 10086
all 10087
imp 10088 444
imp 10089 89
imp 10090 89
imp 401 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 452 10096
all 10097
= 8 0
imp 10099 89
all 10100
imp 10101 89
imp 10102 440
imp 401 10103
all 10104
imp 10105 200
imp 10106 89
imp 10107 89
imp 401 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
ind 452
= 59 168
imp 10115 89
all 10116
imp 10117 89
imp 10102 10118
imp 401 10119
all 10120
imp 102 89
imp 10121 10122
imp 10123 89
imp 10124 89
imp 392 10125
imp 10126 89
spec 10111 193 1306
= 216 0
imp 10129 89
all 10130
imp 10131 89
spec 181 0 1306
imp 108 401
imp 397 10134
all 10135
spec 125 51 1306
spec 10136 1 10137
spec 10135 0 10138
mp 401 10139 1306
mp 10102 10140 1306
mp 10132 10133 10141
intro 10142
dne 10143
intro 10144
intro 10145
gen 10146
mp 10121 1306 10147
mp 102 10148 4099
intro 10149
mp 10124 9910 10150
intro 10151
mp 10127 10128 10152
intro 10153
mp 10113 10114 10154
= 8 305
imp 10156 89
all 10157
imp 10158 89
imp 10159 440
imp 401 10160
all 10161
imp 781 89
imp 10162 10163
imp 10164 89
imp 10165 89
imp 401 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
* 5 168
= 216 10172
imp 10173 89
all 10174
imp 10175 89
* 17 344
= 59 10177
imp 10178 89
all 10179
imp 10180 89
imp 10085 10181
imp 401 10182
all 10183
= 113 10172
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10184 10189
imp 10190 89
imp 10191 89
imp 10176 10192
imp 10193 89
spec 10169 9445 1306
= 216 168
imp 10196 89
all 10197
imp 10198 89
spec 408 1 1306
spec 407 6 10200
mp 401 10201 1306
spec 392 5 1306
mp 10199 10202 10203
mp 10176 1306 10204
imp 10030 89
= 70 112
imp 10207 89
all 10208
imp 10209 89
= 70 148
imp 10211 89
all 10212
imp 10213 89
imp 10210 10214
spec 421 1 1306
spec 420 5 10216
spec 10215 168 10217
imp 519 260
imp 401 10219
spec 10220 1 1306
mp 401 10221 1306
spec 423 17 7460
spec 209 168 4865
mp 10085 10224 1306
mp 10206 10225 1306
mp 458 10223 10226
mp 436 10222 10227
mp 440 10218 10228
mp 10181 1306 10229
intro 10230
= 64 10172
spec 10179 5 1306
= 7581 10177
subst 4332 1 168 1306 4454
* 1 344
= 459 10236
spec 66 168 1306
spec 10237 5 10238
subst 10234 168 1 10235 10239
mp 10232 10233 10240
intro 10241
mp 10181 1306 10242
intro 10243
mp 10206 10231 10244
intro 10245
dne 10246
intro 10247
intro 10248
gen 10249
mp 10184 1306 10250
= 8 10172
imp 10252 89
all 10253
imp 10254 89
spec 3215 1 3216
spec 5032 9445 10256
mp 121 10257 1306
spec 431 1 1306
spec 430 6 10259
mp 10199 10260 10203
mp 10255 10258 10261
mp 10188 10251 10262
intro 10263
mp 10191 10205 10264
intro 10265
mp 10194 10195 10266
intro 10267
intro 10268
mp 121 1306 1306
intro 10270
intro 10271
mp 445 1306 10272
intro 10273
dne 10274
mp 121 10269 10275
intro 10276
mp 443 1306 1306
intro 10278
intro 10279
mp 445 1306 10280
intro 10281
dne 10282
mp 443 10277 10283
intro 10284
mp 446 1306 1306
intro 10286
intro 10287
mp 448 1306 10288
intro 10289
dne 10290
mp 446 10285 10291
intro 10292
mp 448 1306 3390
intro 10294
dne 10295
mp 401 10293 10296
intro 10297
mp 449 10298 1306
mp 10171 1306 10299
intro 10300
gen 10301
mp 451 1306 10302
intro 10303
dne 10304
intro 10305
gen 10306
mp 10098 10155 10307
gen 10308
mp 454 10081 10309
intro 10310
+ 5580 1
= 10312 69
imp 10313 89
all 10314
imp 10315 89
= 25 5580
imp 10317 89
all 10318
imp 10319 89
= 113 6433
imp 10321 89
all 10322
imp 10323 89
+ 6433 1
= 10325 5
imp 10326 89
all 10327
imp 10328 89
imp 10329 121
imp 10324 10330
spec 5033 5577 5034
spec 10331 59 10332
= 5 5577
spec 4872 5577 4873
= 1 5580
refl 5577
law 10337
subst 10336 5577 5 5603 10338
mp 10334 10335 10339
mp 10320 10333 10340
= 10325 148
imp 10342 89
all 10343
imp 10344 89
imp 401 10345
imp 7272 10346
= 147 6444
imp 10348 89
all 10349
imp 10350 89
imp 108 10351
imp 5083 10352
all 10353
= 2946 112
imp 10355 89
all 10356
imp 10357 89
* 346 17
+ 10359 1
= 10360 148
imp 10361 89
all 10362
imp 10363 89
imp 108 10364
imp 10358 10365
all 10366
all 10367
spec 157 5 1306
spec 10368 5 10369
spec 10354 51 10370
spec 10347 1 10371
mp 3425 10372 3427
mp 401 10373 1306
mp 10316 10341 10374
intro 10375
gen 10376
gen 10377
mp 432 10311 10378
intro 10379
+ 8195 1
= 10381 8193
imp 10382 89
all 10383
imp 10384 89
= 6311 18
imp 10386 89
all 10387
imp 10388 89
imp 10389 5030
all 10390
spec 166 5 1306
spec 10391 1 10392
spec 164 51 10393
= 169 8193
imp 10395 89
all 10396
imp 10397 89
= 10381 168
imp 10399 89
all 10400
imp 10401 89
+ 6596 1
= 10403 344
imp 10404 89
all 10405
imp 10406 89
= 10403 5
imp 10408 89
all 10409
imp 10410 89
imp 1131 10411
imp 10407 10412
+ 5758 1
= 10414 17
imp 10415 89
all 10416
imp 10417 89
= 10414 5
imp 10419 89
all 10420
imp 10421 89
imp 108 10422
imp 10418 10423
all 10424
spec 125 8193 1306
spec 10425 6 10426
spec 10413 8225 10427
= 8193 6
imp 8197 10411
spec 110 8193 1306
spec 10430 6 10431
subst 10030 6 5745 8214 10032
subst 8197 5745 6 10433 8194
mp 10429 10432 10434
mp 10402 10428 10435
= 7 8193
imp 10437 89
all 10438
imp 10439 89
= 345 168
imp 10441 89
all 10442
imp 10443 89
imp 186 1131
imp 10444 10445
spec 3492 193 3493
spec 10446 8225 10447
mp 173 10448 1306
= 193 8225
imp 8224 186
spec 110 193 1306
spec 10451 8225 10452
subst 8228 8225 216 8227 8242
subst 8224 216 8225 10454 8244
mp 10450 10453 10455
mp 10440 10449 10456
mp 10398 10436 10457
mp 10385 10394 10458
intro 10459
gen 10460
gen 10461
mp 425 10380 10462
intro 10463
= 6090 504
imp 10465 89
all 10466
imp 10467 89
* 112 64
= 10469 69
spec 10466 64 1306
* 127 6243
= 10472 1
* 410 5
* 6444 17
= 10475 7581
refl 10474
law 10477
subst 10476 410 17 1306 10478
= 1 10475
spec 6953 1 6954
spec 6479 5 10481
subst 10480 10474 10469 10482 10478
subst 10473 10474 69 10479 10483
mp 10470 10471 10484
intro 10485
mp 10468 1306 10486
intro 10487
gen 10488
mp 413 1306 10489
intro 10490
dne 10491
intro 10492
gen 10493
gen 10494
gen 10495
mp 422 10464 10496
intro 10497
+ 7753 1
= 10499 69
imp 10500 89
all 10501
imp 10502 89
= 216 7753
imp 10504 89
all 10505
imp 10506 89
= 10499 5
imp 10508 89
all 10509
imp 10510 89
imp 10511 401
imp 10507 10512
spec 10136 7753 10137
spec 10513 59 10514
= 51 7753
= 51 1
imp 10517 401
spec 110 51 1306
spec 10518 7753 10519
= 1 7753
refl 7753
law 10522
subst 10521 7753 51 7768 10523
mp 10516 10520 10524
mp 10507 10515 10525
= 10499 148
imp 10527 89
all 10528
imp 10529 89
imp 401 10530
imp 644 10531
= 5102 6444
imp 10533 89
all 10534
imp 10535 89
imp 108 10536
imp 515 10537
all 10538
spec 5117 5 5118
spec 10539 51 10540
spec 10532 1 10541
mp 397 10542 1306
mp 401 10543 1306
mp 10503 10526 10544
intro 10545
intro 10546
gen 10547
gen 10548
mp 409 10498 10549
intro 10550
imp 97 392
spec 175 0 1306
spec 10552 1 10553
mp 97 10554 7232
gen 10555
mp 393 10551 10556
intro 10557
= 2946 127
imp 10559 89
all 10560
imp 10561 89
= 1068 1102
imp 10563 89
all 10564
imp 10565 89
+ 1107 346
= 17 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10566 10572
imp 10573 89
imp 10574 89
imp 1164 10575
imp 10576 89
imp 10577 89
imp 231 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 236 1161
all 10587
all 10588
imp 10589 1036
imp 10590 89
imp 10591 89
imp 231 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 121
imp 10586 10601
imp 10562 10602
= 2958 346
imp 10604 89
all 10605
imp 10606 89
imp 1192 1249
all 10608
all 10609
= 306 1198
imp 10611 89
all 10612
imp 10613 89
+ 1203 127
= 17 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10614 10620
imp 10621 89
imp 10622 89
imp 10610 10623
imp 10624 89
imp 10625 89
imp 231 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 1096 1249
all 10635
all 10636
imp 10637 1116
imp 10638 89
imp 10639 89
imp 231 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 108
imp 10634 10649
imp 10607 10650
all 10651
= 2973 112
imp 10653 89
all 10654
imp 10655 89
imp 1267 1504
all 10657
all 10658
= 306 1273
imp 10660 89
all 10661
imp 10662 89
+ 1278 127
= 17 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10663 10669
imp 10670 89
imp 10671 89
imp 10659 10672
imp 10673 89
imp 10674 89
imp 231 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 1533
imp 10656 10684
all 10685
all 10686
= 59 2198
imp 10688 89
all 10689
imp 10690 89
imp 10691 262
all 10692
imp 10693 282
imp 10693 89
imp 10695 296
imp 10696 89
imp 10694 10697
imp 10698 89
imp 251 10699
imp 236 10700
all 10701
all 10702
imp 10703 324
imp 10704 89
imp 10705 89
imp 231 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 340 10700
all 10715
all 10716
imp 10717 363
imp 10718 89
imp 10719 89
imp 231 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 108
imp 10714 10729
imp 132 10730
all 10731
all 10732
all 10733
spec 381 127 1306
spec 10734 112 10735
spec 10687 17 10736
spec 10652 5 10737
spec 10603 1 10738
intro 10739
gen 10740
gen 10741
gen 10742
gen 10743
gen 10744
mp 388 10558 10745
intro 10746
spec 3492 1 3493
spec 7226 5 10748
spec 2267 1 2268
mp 108 10750 1306
mp 187 10751 1306
mp 186 10749 10752
mp 204 10753 1306
mp 3474 3475 10754
intro 10755
dne 10756
intro 10757
intro 10758
gen 10759
gen 10760
mp 215 10747 10761
intro 10762
mp 192 9760 1306
= 306 112
imp 10765 89
all 10766
imp 10767 89
spec 10766 1 1306
+ 305 5
= 10770 1
= 1 133
refl 135
law 10773
subst 10772 135 17 1306 10774
subst 5394 17 135 10775 5401
= 10770 128
+ 51 3222
+ 112 193
+ 127 6
= 1 10780
= 10780 1
+ 112 216
+ 127 5745
= 10784 1
+ 51 113
+ 51 3036
= 10787 216
spec 5983 1 5984
refl 10786
law 10790
subst 10788 113 3222 10789 10791
+ 127 216
+ 51 128
= 10793 10794
spec 5995 51 5996
spec 10795 1 10796
subst 10785 10786 10778 10792 10797
= 10780 128
refl 10779
law 10800
subst 10799 193 216 8244 10801
subst 10782 10783 10778 10798 10802
subst 10781 10779 10778 10803 10801
+ 6388 1
+ 5726 5
= 10806 1
+ 5726 1
= 10808 10794
spec 7628 112 7629
spec 10809 1 10810
subst 10807 10786 10778 10792 10811
= 10770 13
refl 345
law 10814
subst 10813 344 6388 6614 10815
subst 10771 10805 10778 10812 10816
subst 10771 10778 10779 10804 10817
subst 10777 193 5 8999 10818
subst 10771 135 17 10776 10819
mp 7221 10769 10820
intro 10821
mp 10768 1306 10822
intro 10823
gen 10824
mp 196 10764 10825
intro 10826
dne 10827
mp 7224 1306 10828
intro 10829
= 112 1
= 112 113
= 1 6600
refl 8200
law 10834
subst 10833 8200 17 8616 10835
subst 10832 0 1 9767 10836
subst 10831 25 5 1306 10837
mp 37 1306 10838
intro 10839
dne 10840
mp 7224 1306 10841
intro 10842
mp 192 10830 10843
intro 10844
dne 10845
mp 7224 1306 10846
intro 10847
gen 10848
mp 107 1306 10849
intro 10850
dne 10851
intro 10852
intro 10853
gen 10854
gen 10855
mp 211 10763 10856
intro 10857
imp 186 89
= 8 168
imp 10860 89
all 10861
imp 10862 89
imp 10859 10863
all 10864
imp 206 10865
all 10866
imp 97 89
imp 10868 10102
all 10869
ind 206
mp 97 1306 7232
intro 10872
dne 10873
intro 10874
gen 10875
mp 10870 10871 10876
= 25 344
imp 10878 89
all 10879
imp 10880 89
spec 175 1 1306
spec 174 17 10882
imp 10163 519
spec 10884 1 1306
= 306 6
imp 10886 89
all 10887
imp 10888 89
imp 781 10889
spec 175 17 1306
spec 10890 1 10891
mp 121 10892 1306
subst 3489 193 5 8999 10893
mp 7224 1306 10894
intro 10895
mp 444 10885 10896
mp 436 10883 10897
subst 10159 193 5 8999 10898
mp 10881 1306 10899
intro 10900
gen 10901
mp 196 10764 10902
intro 10903
dne 10904
mp 10863 1306 10905
intro 10906
spec 97 6 1306
subst 10085 0 1 9767 10908
mp 10863 1306 10909
intro 10910
mp 192 10907 10911
intro 10912
dne 10913
intro 10914
gen 10915
intro 10916
gen 10917
mp 10867 10877 10918
mp 207 10858 10919
intro 10920
= 193 0
imp 10922 89
= 6 193
imp 10924 89
all 10925
imp 10926 89
imp 10923 10927
imp 198 10928
all 10929
= 0 0
imp 10931 89
= 0 193
imp 10933 89
all 10934
imp 10935 89
imp 10932 10936
ind 198
refl 0
law 10939
mp 10931 1306 10940
intro 10941
dne 10942
intro 10943
mp 10937 10938 10944
= 193 193
spec 10925 1 1306
refl 193
law 10948
mp 10946 10947 10949
intro 10950
intro 10951
intro 10952
gen 10953
mp 10930 10945 10954
mp 199 10921 10955
intro 10956
mp 186 10749 1306
spec 110 1 1306
spec 109 5 10959
subst 2319 5 1 1306 2321
mp 4332 10960 10961
mp 204 10958 10962
mp 3474 3475 10963
intro 10964
intro 10965
gen 10966
gen 10967
mp 190 10957 10968
intro 10969
nz 1
law 10971
+ 5 193
= 10973 8198
+ 1 6
= 10975 8230
= 6 0
imp 10976 10977
+ 1 168
= 10979 13
= 168 5
imp 10980 10981
all 10982
spec 46 193 1306
spec 10983 0 10984
spec 10978 5 10985
+ 17 6
= 10987 1
= 1 8200
refl 8198
law 10990
subst 10989 8198 5 8204 10991
subst 8176 5 8198 10992 1306
+ 17 5745
= 10994 1
+ 17 216
= 10996 8186
spec 5836 51 5837
spec 10997 1 10998
subst 10995 7080 8173 8184 10999
= 10987 25
refl 10973
law 11002
subst 11001 193 216 8244 11003
subst 10988 7079 8173 11000 11004
subst 10988 8173 7 8219 11005
subst 10988 7 8198 10993 11006
mp 10974 10986 11007
mp 10922 10972 11008
mp 89 1306 11009
intro 11010
gen 11011
mp 179 1306 11012
intro 11013
dne 11014
intro 11015
gen 11016
mp 182 10970 11017
intro 11018
spec 10442 1 1306
+ 344 5
= 11021 193
= 1 135
refl 25
law 11024
subst 11023 25 5 1306 11025
subst 2319 5 25 11026 2321
= 11021 1
+ 51 42
s 25
s 135
= 1 11031
= 11031 1
+ 42 51
+ 5 112
+ 11035 51
= 11036 1
+ 1 8177
spec 7081 17 7083
+ 1 8195
+ 5 6596
= 11041 8
refl 11040
law 11043
subst 11042 8195 8177 8611 11044
+ 11035 1
= 11046 5834
spec 22 17 5526
spec 11047 51 11048
subst 11037 11040 11038 11045 11049
subst 11037 11038 11029 11039 11050
s 42
= 1 11036
+ 42 0
s 11054
+ 11035 0
s 11056
= 11057 193
add0 42
law 11059
refl 11055
law 11061
subst 11058 11054 42 11060 11062
addS 42 0
law 11064
subst 11037 11055 11052 11063 11065
refl 11034
law 11067
subst 11053 11034 11052 11066 11068
= 11031 193
spec 3223 1 3224
refl 11030
law 11072
subst 11070 25 42 11071 11073
subst 11033 11052 11034 11069 11074
subst 11033 11034 11029 11051 11075
subst 11032 11030 11029 11076 11073
+ 6388 5
= 11078 1
+ 51 135
= 11080 216
refl 8186
law 11082
subst 11081 25 42 11071 11083
= 10805 10786
spec 7628 17 7629
spec 11085 1 11086
subst 11079 8186 11029 11084 11087
= 11021 13
refl 169
law 11090
subst 11089 168 8177 8626 11091
subst 11028 8185 11029 11088 11092
subst 11028 11029 11030 11077 11093
subst 11022 25 5 11027 11094
mp 170 11020 11095
intro 11096
mp 10444 1306 11097
intro 11098
gen 11099
mp 107 1306 11100
intro 11101
dne 11102
intro 11103
gen 11104
gen 11105
mp 176 11019 11106
intro 11107
spec 130 1 1306
+ 113 5
= 11110 18
= 6311 113
= 3036 112
imp 11112 11113
= 2897 8
= 2896 5
imp 11115 11116
all 11117
spec 40 113 1306
spec 11118 17 11119
spec 11114 5 11120
+ 3036 17
= 11122 1
+ 1 11035
+ 133 5
= 1 11125
= 11125 1
+ 17 127
+ 11128 5
= 11129 1
+ 5 3222
spec 32 112 5852
+ 17 3036
= 11133 25
refl 5834
law 11135
subst 11134 113 3222 10789 11136
+ 11128 1
+ 17 128
= 11138 11139
spec 5483 112 5484
spec 11140 1 11141
subst 11130 5834 11131 11137 11142
subst 11130 11131 11124 11132 11143
= 11125 13
spec 5983 5 5984
refl 159
law 11147
subst 11145 135 11035 11146 11148
subst 11127 11046 11124 11144 11149
subst 11126 159 11124 11150 11148
+ 3222 5
+ 5 127
+ 11153 17
= 11154 1
+ 1 135
+ 5 133
= 11157 8
refl 11156
law 11159
subst 11158 135 11035 11146 11160
+ 11153 1
= 11162 6004
spec 22 112 5526
spec 11163 5 11164
subst 11155 11156 11124 11161 11165
= 11122 42
refl 11110
law 11168
subst 11167 113 3222 10789 11169
subst 11123 11152 11124 11166 11170
subst 11123 11124 159 11151 11171
subst 11123 159 18 1306 11172
mp 11111 11121 11173
mp 114 11109 11174
intro 11175
mp 132 1306 11176
intro 11177
gen 11178
mp 162 1306 11179
intro 11180
dne 11181
intro 11182
gen 11183
gen 11184
gen 11185
mp 167 11108 11186
intro 11187
* 346 112
+ 11189 1
= 11190 146
imp 11191 89
all 11192
imp 11193 89
* 307 127
+ 11195 1
= 11196 11189
imp 11197 89
all 11198
imp 11199 89
+ 6219 6090
+ 11189 11201
= 11202 146
spec 11198 11201 1306
+ 6244 64
+ 11195 11205
= 11206 6737
= 1 5363
refl 626
law 11209
subst 11208 626 127 1306 11210
subst 4278 127 626 11211 4280
* 5363 5
+ 6244 11213
+ 11195 11214
* 5363 1
= 11215 11216
= 1 3036
refl 113
law 11219
subst 11218 113 17 1306 11220
subst 5394 17 113 11221 5401
= 11215 1
+ 6219 6359
+ 5407 11224
+ 64 11225
* 626 113
* 5363 3036
= 1 11228
= 11228 1
+ 5 346
* 11231 3222
+ 17 307
* 11233 11153
= 11234 1
+ 64 6219
+ 5407 6359
+ 11236 11237
+ 6243 6244
* 127 307
+ 5426 11240
+ 11239 11241
= 11242 1
+ 6219 11237
+ 64 11244
+ 6244 11241
+ 6243 11246
= 11247 6262
+ 6244 5453
+ 5426 7613
= 11249 11250
spec 8670 5407 8671
spec 11251 6359 11252
refl 11245
law 11254
subst 11248 11244 11225 11253 11255
+ 11239 1
+ 6243 7613
= 11257 11258
spec 6379 6219 6380
spec 11259 11237 11260
subst 11243 11245 11226 11256 11261
* 5 3222
* 346 3222
+ 11263 11264
* 17 11153
* 307 11153
+ 11266 11267
= 11268 1
+ 11236 11264
+ 11239 11267
= 11271 11257
= 11267 1
+ 5742 11189
+ 6063 11195
= 11275 1
+ 5407 11189
+ 5426 11195
= 11278 5453
spec 6070 112 6071
refl 11277
law 11281
subst 11279 11189 6359 11280 11282
+ 1 11195
= 11275 11284
refl 11274
law 11286
subst 11285 5742 5407 6072 11287
subst 11276 11277 11237 11283 11288
* 307 8
+ 6063 6069
= 11290 11291
* 336 8
* 336 5
+ 11294 8814
= 11293 11295
all 11296
spec 74 346 1306
spec 11297 1 11298
spec 11292 112 11299
subst 11273 11274 11237 11289 11300
refl 11270
law 11302
subst 11272 11264 11237 11301 11303
+ 1 11267
= 11268 11305
= 11266 1
+ 59 6219
+ 69 6244
= 11309 8490
refl 11308
law 11311
subst 11310 59 64 7673 11312
spec 5594 1 5595
spec 72 112 11314
subst 11307 11308 11236 11313 11315
refl 11265
law 11317
subst 11306 11263 11236 11316 11318
subst 11269 11270 11238 11304 11319
* 11233 1
+ 70 6069
= 11321 11322
* 135 1
+ 410 59
= 11324 11325
all 11326
spec 80 5 1306
spec 11327 346 11328
spec 11323 3222 11329
subst 11235 11265 11238 11320 11330
subst 11235 11238 11226 11262 11331
* 11231 113
* 11233 3036
= 11334 11321
refl 11333
law 11336
subst 11335 113 3222 10789 11337
* 1 3036
= 11228 11339
spec 5688 5 5689
refl 11227
law 11342
subst 11340 626 11231 11341 11343
subst 11230 11333 11232 11338 11344
subst 11230 11232 11226 11332 11345
subst 11229 11227 11226 11346 11343
+ 5407 6219
+ 64 11348
+ 6359 11349
+ 5426 6244
+ 6243 11351
+ 11240 11352
= 11353 1
+ 6359 11348
+ 64 11355
+ 11240 11351
+ 6243 11357
= 11358 6262
= 11357 1
+ 6359 6219
+ 5407 11361
+ 11240 6244
+ 5426 11363
= 11364 5453
+ 11240 1
+ 1 11240
= 11366 11367
spec 15 6359 1306
spec 11368 6219 11369
refl 11362
law 11371
subst 11365 11361 11224 11370 11372
+ 11240 5453
+ 5426 11366
= 11374 11375
* 346 336
+ 11377 8
+ 11377 1
+ 5 11379
= 11378 11380
all 11381
spec 34 6359 1306
spec 11382 5407 11383
spec 11376 6219 11384
subst 11360 11362 11225 11373 11385
refl 11356
law 11387
subst 11359 11355 11225 11386 11388
+ 11240 6262
+ 6243 11366
= 11390 11391
spec 11382 64 11383
spec 11392 11348 11393
subst 11354 11356 11226 11389 11394
* 626 1
+ 6219 11396
+ 6359 11397
+ 11240 11214
= 11399 11366
= 11214 1
+ 64 5407
+ 6219 11402
+ 6243 5426
+ 6244 11404
= 11405 1
+ 6219 5407
+ 64 11407
+ 6244 5426
+ 6243 11409
= 11410 6262
spec 8491 5407 8492
refl 11408
law 11413
subst 11411 11407 11348 11412 11414
+ 6244 6262
= 11416 11258
spec 8670 64 8671
spec 11417 5407 11418
subst 11406 11408 11349 11415 11419
= 11214 7613
= 11213 1
* 11231 1
* 11233 5
= 11424 1
+ 59 5742
+ 69 6063
= 11427 1
+ 64 5742
+ 6243 6063
= 11430 6262
refl 11429
law 11432
subst 11431 5742 5407 6072 11433
= 11427 6076
refl 11426
law 11436
subst 11435 59 64 7673 11437
subst 11428 11429 11402 11434 11438
spec 11323 1 11329
subst 11425 11426 11402 11439 11440
= 11213 64
refl 11396
law 11443
subst 11442 626 11231 11341 11444
subst 11422 11423 11402 11441 11445
refl 11397
law 11447
subst 11421 11396 11402 11446 11448
subst 11401 11403 11349 11420 11449
refl 11398
law 11451
subst 11400 11397 11349 11450 11452
+ 1 11214
= 11215 11454
+ 11189 11397
refl 11456
law 11457
subst 11455 11189 6359 11280 11458
subst 11223 11398 11350 11453 11459
subst 11223 11350 11226 11395 11460
subst 11223 11226 11227 11347 11461
subst 11217 113 17 11222 11462
subst 11207 626 127 11212 11463
mp 11203 11204 11464
intro 11465
mp 11200 1306 11466
intro 11467
gen 11468
mp 116 1306 11469
intro 11470
dne 11471
mp 11194 1306 11472
intro 11473
gen 11474
mp 131 1306 11475
intro 11476
dne 11477
intro 11478
intro 11479
gen 11480
gen 11481
gen 11482
gen 11483
mp 158 11188 11484
intro 11485
+ 346 112
+ 11487 1
= 11488 133
imp 11489 89
all 11490
imp 11491 89
+ 307 127
+ 11493 1
= 11494 11487
imp 11495 89
all 11496
imp 11497 89
+ 11487 8
= 11499 133
spec 11496 8 1306
+ 11493 18
= 11502 3222
+ 5363 1
= 11502 11504
= 11502 1
+ 112 346
+ 5 11507
+ 1 11508
+ 626 113
+ 5363 3036
= 1 11511
= 11511 1
+ 11231 3222
+ 11233 11153
= 11515 1
+ 1 11507
+ 5 11517
spec 32 11507 5852
+ 346 3222
+ 5 11520
+ 307 11153
+ 17 11522
= 11523 25
= 11522 1
+ 1 11487
+ 5 11493
= 11527 8
spec 5688 112 5689
refl 11526
law 11530
subst 11528 11487 11507 11529 11531
+ 307 8
+ 5 2958
= 11533 11534
+ 336 8
+ 5 2973
= 11536 11537
all 11538
spec 34 346 1306
spec 11539 1 11540
spec 11535 112 11541
subst 11525 11526 11517 11532 11542
refl 11521
law 11544
subst 11524 11520 11517 11543 11545
+ 11233 1
+ 17 2958
= 11547 11548
spec 5483 346 5484
spec 11549 3222 11550
subst 11516 11521 11518 11546 11551
subst 11516 11518 11509 11519 11552
+ 11231 113
+ 11233 3036
= 11555 11547
refl 11554
law 11557
subst 11556 113 3222 10789 11558
+ 1 3036
= 11511 11560
refl 11510
law 11562
subst 11561 626 11231 11341 11563
subst 11513 11554 11514 11559 11564
subst 11513 11514 11509 11553 11565
subst 11512 11510 11509 11566 11563
+ 11507 13
+ 127 307
+ 11569 5535
= 11570 1
+ 1 11231
+ 112 11572
+ 5 11233
+ 127 11574
= 11575 1
+ 112 11231
+ 1 11577
+ 127 11233
+ 5 11579
= 11580 8
+ 127 25
= 11582 11139
spec 5995 5 5996
spec 11583 346 11584
refl 11578
law 11586
subst 11581 11577 11508 11585 11587
spec 6005 11231 6006
subst 11576 11578 11509 11588 11589
+ 346 13
+ 112 11591
+ 307 5535
+ 127 11593
= 11594 128
= 11593 1
+ 1 626
+ 5 5363
= 11598 8
refl 11597
law 11600
subst 11599 626 11231 11341 11601
spec 11535 5 11541
subst 11596 11597 11572 11602 11603
refl 11592
law 11605
subst 11595 11591 11572 11604 11606
+ 11569 1
+ 127 2958
= 11608 11609
+ 626 1
= 11611 5992
all 11612
spec 23 112 1306
spec 11613 346 11614
spec 11610 13 11615
subst 11571 11592 11573 11607 11616
subst 11571 11573 11509 11590 11617
+ 11507 8
+ 11569 18
= 11620 11608
refl 11619
law 11622
subst 11621 8 13 5794 11623
+ 1 18
= 11502 11625
refl 11499
law 11627
subst 11626 11487 11507 11529 11628
subst 11506 11619 11568 11624 11629
subst 11506 11568 11509 11618 11630
subst 11506 11509 11510 11567 11631
subst 11505 113 17 11222 11632
subst 11503 626 127 11212 11633
mp 11500 11501 11634
intro 11635
mp 11498 1306 11636
intro 11637
gen 11638
mp 116 1306 11639
intro 11640
dne 11641
mp 11492 1306 11642
intro 11643
gen 11644
mp 131 1306 11645
intro 11646
dne 11647
intro 11648
intro 11649
gen 11650
gen 11651
gen 11652
gen 11653
mp 145 11486 11654
intro 11655
= 6003 17
spec 10356 8 1306
+ 346 18
= 11659 1
= 11659 13
= 1 2896
subst 11662 3036 112 1306 3043
refl 112
law 11664
subst 7415 112 3036 11663 11665
+ 1 11153
+ 2896 5
= 1 11668
= 11668 1
+ 3219 5
= 11671 1
+ 5 4312
spec 32 127 5852
+ 17 626
= 11675 25
spec 5759 1 5760
refl 6004
law 11678
subst 11676 128 4312 11677 11679
+ 3219 1
+ 17 2946
= 11681 11682
spec 5483 127 5484
spec 11683 1 11684
subst 11672 6004 11673 11680 11685
subst 11672 11673 11667 11674 11686
= 11668 13
spec 5759 5 5760
refl 6311
law 11690
subst 11688 3036 11153 11689 11691
subst 11670 11162 11667 11687 11692
subst 11669 6311 11667 11693 11691
+ 127 13
+ 346 5535
= 11696 1
+ 5 2896
= 11698 8
refl 11560
law 11700
subst 11699 3036 11153 11689 11701
all 11535
spec 34 127 1306
spec 11703 1 11704
spec 5994 5 11705
subst 11697 11560 11667 11702 11706
= 11659 2946
refl 6003
law 11709
subst 11708 8 13 5794 11710
subst 11660 11695 11667 11707 11711
subst 11660 11667 6311 11694 11712
subst 11661 3036 112 11666 11713
subst 11660 113 17 11222 11714
mp 11657 11658 11715
intro 11716
mp 10358 1306 11717
intro 11718
gen 11719
mp 116 1306 11720
intro 11721
dne 11722
mp 5030 1306 11723
intro 11724
gen 11725
mp 116 1306 11726
intro 11727
dne 11728
intro 11729
intro 11730
gen 11731
gen 11732
gen 11733
mp 126 11656 11734
intro 11735
= 8198 1
spec 106 0 1306
= 8200 1
subst 11739 5 1 1306 8204
mp 11737 11738 11740
intro 11741
intro 11742
gen 11743
gen 11744
mp 111 11736 11745
intro 11746
= 8225 193
spec 100 51 1306
= 1 6
subst 11750 193 216 8244 10949
subst 8229 216 193 11751 8227
mp 11748 11749 11752
intro 11753
gen 11754
mp 103 11747 11755
intro 11756
spec 95 1 1306
spec 3 1 1306
mp 3 11758 11759
intro 11760
gen 11761
mp 98 11757 11762
intro 11763
= 8230 1
spec 90 0 1306
mp 11765 11766 8234
intro 11767
gen 11768
mp 93 11764 11769
intro 11770
* 69 193
* 5 193
* 17 11773
= 11772 11774
imp 84 11775
all 11776
* 59 0
* 1 0
* 5 11779
= 11778 11780
ind 84
* 69 0
= 11783 1
* 5 0
* 17 0
= 11786 70
= 1 11785
mul0 1
law 11789
refl 11779
law 11791
subst 11788 11779 0 11790 11792
refl 11785
law 11794
subst 11787 0 11779 11793 11795
= 1 11786
mul0 5
law 11798
subst 11797 11785 0 11799 11795
subst 9761 11785 11780 11796 11800
mul0 59
law 11802
subst 11784 0 11780 11801 11803
mp 11781 11782 11804
* 504 6
= 11806 1
+ 82 69
* 504 5
+ 11809 504
= 11810 1
+ 83 69
+ 8921 504
= 11813 1
+ 59 5
* 17 11815
+ 69 17
* 112 11817
= 11818 410
* 17 6
= 1 11820
mulS 5 1
law 11822
refl 11773
law 11824
subst 11821 11773 11815 11823 11825
refl 11816
law 11827
subst 11819 11815 11773 11826 11828
= 1 11818
+ 69 1
* 112 11831
+ 8921 410
= 11832 11833
spec 6447 59 6448
spec 11834 5 11835
subst 11830 11816 11812 11836 11828
subst 11814 11816 11774 11829 11837
= 11810 7978
refl 11808
law 11840
subst 11839 82 83 1306 11841
subst 11811 11812 11774 11838 11842
mulS 69 1
law 11844
subst 11807 11808 11774 11843 11845
intro 11846
gen 11847
mp 11777 11805 11848
gen 11849
gen 11850
mp 87 11771 11851
intro 11852
+ 112 17
* 11854 5
= 11855 1
* 1 18
* 5 11854
= 11858 1
+ 7581 64
+ 6219 6243
= 11861 1
+ 70 64
+ 148 6243
+ 148 1
= 11864 11865
spec 66 1 1306
spec 65 5 11867
refl 11863
law 11869
subst 11866 64 59 11868 11870
+ 1 6243
= 11861 11872
spec 65 17 11867
refl 11860
law 11875
subst 11873 7581 70 11874 11876
subst 11862 11863 77 11871 11877
* 5 113
+ 6219 59
= 11879 11880
spec 73 17 5631
spec 11881 5 11882
subst 11859 11860 77 11878 11883
* 11854 1
* 1 11854
= 11885 11886
spec 66 18 1306
spec 11887 1 11888
subst 11856 11857 77 11884 11889
gen 11890
gen 11891
gen 11892
mp 81 11853 11893
intro 11894
* 17 10973
* 17 193
+ 69 11897
= 11896 11898
imp 72 11899
all 11900
* 5 8230
+ 59 11785
= 11902 11903
ind 72
* 17 8198
= 11906 1
= 69 1
+ 59 0
+ 69 0
= 11910 11831
refl 11909
law 11912
subst 11911 0 11785 11800 11913
= 1 11910
add0 59
law 11916
subst 11915 11909 59 11917 11913
subst 11908 11909 11903 11914 11918
= 11906 70
refl 11902
law 11921
subst 11920 8230 1 8234 11922
subst 11907 59 11903 11919 11923
mp 11904 11905 11924
* 112 10987
= 11926 1
* 17 9
s 18
* 112 11929
= 11930 1
+ 68 17
* 112 18
+ 11933 112
= 11934 1
+ 71 17
+ 504 148
+ 11937 112
= 11938 1
+ 70 17
+ 69 11940
+ 148 112
+ 504 11942
+ 504 1
= 11943 11944
* 112 6
= 1 11946
mulS 17 1
law 11948
refl 11897
law 11950
subst 11947 11897 11940 11949 11951
refl 11941
law 11953
subst 11945 11940 11897 11952 11954
+ 11937 1
+ 504 11865
= 11956 11957
+ 6214 5
+ 11959 1
+ 6214 8
= 11960 11961
all 11962
spec 23 69 1306
spec 11963 70 11964
spec 11958 17 11965
subst 11939 11941 11898 11955 11966
= 11934 3222
refl 11932
law 11969
subst 11968 68 71 1306 11970
subst 11935 11936 11898 11967 11971
mulS 17 8
law 11973
subst 11931 11932 11898 11972 11974
= 11926 410
addS 5 1
law 11977
refl 11896
law 11979
subst 11976 10973 9 11978 11980
subst 11927 11928 11898 11975 11981
intro 11982
gen 11983
mp 11901 11925 11984
gen 11985
gen 11986
mp 75 11895 11987
intro 11988
= 11773 9787
imp 65 11990
all 11991
= 11779 48
ind 65
= 11785 1
* 0 5
= 1 11996
spec 49 1 1306
refl 48
law 11999
subst 11997 48 0 11998 12000
subst 11995 0 48 12001 11790
mp 11993 11994 12002
= 11820 1
= 11817 1
+ 64 5
* 6 17
= 1 12007
spec 62 1 1306
spec 61 5 12009
refl 9787
law 12011
subst 12008 9787 12006 12010 12012
= 11817 42
refl 11815
law 12015
subst 12014 59 64 1306 12016
subst 12005 12006 9787 12013 12017
subst 12004 11815 9787 12018 11823
intro 12019
gen 12020
mp 11992 12003 12021
gen 12022
mp 67 11989 12023
intro 12024
* 6 193
+ 11773 193
= 12026 12027
imp 61 12028
all 12029
+ 11779 0
= 9911 12031
ind 61
= 9915 1
+ 11785 0
= 1 12035
add0 11779
law 12037
refl 12031
law 12039
subst 12036 12031 11779 12038 12040
subst 9761 11779 12031 12041 11793
subst 12034 0 12031 12042 9919
mp 12032 12033 12043
* 168 6
= 12045 1
+ 8455 168
= 12047 1
+ 60 6
+ 69 5
+ 12050 168
= 12051 1
+ 60 5
s 12053
+ 12050 17
s 12055
= 12056 1
+ 11815 1
s 12058
+ 11817 5
s 12060
= 12061 1
+ 11815 193
+ 11817 6
= 12064 10975
refl 12063
law 12066
subst 12065 11815 11773 11826 12067
= 1 12064
addS 11815 1
law 12070
subst 12069 12063 12059 12071 12067
subst 12062 12063 12027 12068 12072
= 12056 193
+ 12050 1
+ 11831 5
= 12075 12076
+ 596 1
+ 11944 5
= 12078 12079
all 12080
spec 29 59 1306
spec 12081 1 12082
spec 12077 5 12083
refl 12054
law 12085
subst 12074 12053 12058 12084 12086
subst 12057 12059 12027 12073 12087
addS 60 5
law 12089
subst 12052 12054 12027 12088 12090
= 12047 10979
subst 12092 58 60 1306 10039
subst 12048 12049 12027 12091 12093
mulS 6 1
law 12095
subst 12046 10037 12027 12094 12096
intro 12097
gen 12098
mp 12030 12044 12099
gen 12100
mp 63 12025 12101
intro 12102
* 51 193
= 12104 193
imp 56 12105
all 12106
* 51 0
= 12108 0
ind 56
mul0 51
law 12111
mp 12109 12110 12112
* 51 6
= 12114 1
+ 55 51
+ 217 51
= 12117 1
+ 55 0
s 12119
+ 217 0
s 12121
= 12122 1
s 55
= 218 193
refl 12124
law 12126
subst 12125 55 1 1306 12127
= 12122 193
add0 55
law 12130
refl 12120
law 12132
subst 12129 12119 55 12131 12133
subst 12123 12124 193 12128 12134
addS 55 0
law 12136
subst 12118 12120 193 12135 12137
mulS 51 1
law 12139
subst 12115 12116 193 12138 12140
intro 12141
gen 12142
mp 12107 12113 12143
mp 57 12103 12144
intro 12145
= 5577 1
+ 11779 1
+ 11785 5
= 12149 1
= 12149 13
refl 12148
law 12152
subst 12151 11779 0 11790 12153
subst 12150 2 1 11759 12154
mulS 1 0
law 12156
subst 12147 12148 1 12155 12157
gen 12158
mp 54 12146 12159
intro 12160
* 0 193
= 12162 0
imp 49 12163
all 12164
* 0 0
= 12166 0
ind 49
mul0 0
law 12169
mp 12167 12168 12170
* 0 6
= 12172 1
+ 48 0
+ 11996 0
= 12175 1
add0 48
law 12177
subst 12176 48 0 1306 12178
mulS 0 1
law 12180
subst 12173 12174 0 12179 12181
intro 12182
gen 12183
mp 12165 12171 12184
mp 50 12161 12185
intro 12186
= 113 25
imp 12188 4309
= 128 8
= 127 5
imp 12190 12191
all 12192
spec 40 17 1306
spec 12193 5 12194
spec 12189 1 12195
= 135 1
= 11035 1
spec 14 5 8226
subst 12198 13 8 12199 1306
subst 12197 42 8 12200 11071
mp 36 12196 12201
intro 12202
gen 12203
gen 12204
gen 12205
mp 47 12187 12206
intro 12207
+ 17 193
= 12209 10973
imp 12210 37
imp 38 12211
all 12212
= 8198 8230
imp 12214 104
ind 38
subst 11739 8230 1 8234 1306
subst 2264 8198 1 12217 10992
intro 12218
mp 12215 12216 12219
= 11030 9
inj 25 8
law 12222
+ 112 6
= 12224 1
subst 12225 10973 9 11978 1306
= 1 12224
addS 17 1
law 12228
refl 12209
law 12230
subst 12227 12209 11030 12229 12231
subst 11033 12209 9 12226 12232
mp 12221 12223 12233
mp 36 1306 12234
intro 12235
intro 12236
gen 12237
mp 12213 12220 12238
gen 12239
gen 12240
mp 41 12208 12241
intro 12242
+ 112 18
= 12244 1
+ 11854 5
= 12246 1
+ 5535 1
+ 17 112
+ 12249 1
= 12250 6289
spec 5483 17 5484
spec 12251 1 12252
= 12246 13
spec 3223 5 3224
refl 19
law 12256
subst 12254 18 5535 12255 12257
subst 12247 12248 31 12253 12258
= 1 12246
+ 11854 1
= 12261 6288
spec 6313 5 6314
spec 12262 1 12263
subst 12260 19 20 12264 12257
subst 12245 19 31 12259 12265
gen 12266
gen 12267
gen 12268
mp 35 12243 12269
intro 12270
+ 17 13
+ 135 17
= 1 12273
spec 6313 1 6314
spec 5482 5 12275
refl 26
law 12277
subst 12274 26 12272 12276 12278
= 12244 113
refl 20
law 12281
subst 12280 8 13 5794 12282
subst 12245 12272 26 12279 12283
subst 12247 20 26 12284 12264
gen 12285
gen 12286
gen 12287
mp 30 12271 12288
intro 12289
+ 18 193
+ 17 10973
= 12291 12292
imp 21 12293
all 12294
+ 8 0
+ 5 8230
= 12296 12297
ind 21
+ 18 0
= 12300 1
= 18 25
= 1 8198
refl 8230
law 12304
subst 12303 8230 1 8234 12305
refl 8
law 12307
subst 12302 1 8230 12306 12308
add0 8
law 12310
subst 12301 8 12297 12309 12311
mp 12298 12299 12312
+ 11854 6
= 12314 1
s 19
s 12246
= 12317 1
s 20
s 12244
= 12320 1
+ 17 9
+ 112 11929
= 12323 113
= 1 10987
subst 12325 10973 9 11978 11003
refl 12322
law 12327
subst 12324 9 10973 12326 12328
= 1 12323
addS 17 8
law 12331
subst 12330 12322 12319 12332 12328
subst 12321 12322 12292 12329 12333
= 12317 193
refl 12316
law 12336
subst 12335 19 20 1306 12337
subst 12318 12319 12292 12334 12338
addS 18 1
law 12340
subst 12315 12316 12292 12339 12341
intro 12342
gen 12343
mp 12295 12313 12344
gen 12345
gen 12346
mp 24 12290 12347
intro 12348
= 10973 8168
imp 14 12350
all 12351
= 8230 2
ind 14
+ 0 5
= 1 12355
refl 2
law 12357
subst 12356 2 1 11759 12358
subst 11737 1 2 12359 8234
mp 12353 12354 12360
= 11929 1
s 13
= 1 8171
spec 11 1 1306
spec 10 5 12365
subst 12364 8168 12363 12366 8246
= 11929 193
refl 9
law 12369
subst 12368 8 13 1306 12370
subst 12362 12363 8168 12367 12371
subst 10988 9 8168 12372 11978
intro 12373
gen 12374
mp 12352 12361 12375
gen 12376
mp 16 12349 12377
intro 12378
+ 6 193
s 10973
= 12380 12381
imp 10 12382
all 12383
+ 193 0
= 12385 8231
ind 10
+ 6 0
= 12388 1
subst 10924 1 8230 12306 10949
add0 193
law 12391
subst 12389 193 8231 12390 12392
mp 12386 12387 12393
+ 168 6
= 12395 1
s 7
s 8174
= 12398 1
s 9
s 11929
= 12401 193
refl 12400
law 12403
subst 12402 9 10973 12326 12404
= 12398 193
refl 12397
law 12407
subst 12406 7 9 1306 12408
subst 12399 12400 12381 12405 12409
addS 6 1
law 12411
subst 12396 12397 12381 12410 12412
intro 12413
gen 12414
mp 12384 12394 12415
gen 12416
mp 12 12379 12417
intro 12418
+ 0 193
= 12420 193
imp 3 12421
all 12422
+ 0 0
= 12424 0
ind 3
add0 0
law 12427
mp 12425 12426 12428
+ 0 6
= 12430 1
s 2
s 12355
= 12433 193
refl 12432
law 12435
subst 12434 2 1 1306 12436
addS 0 1
law 12438
subst 12431 12432 193 12437 12439
intro 12440
gen 12441
mp 12423 12429 12442
mp 4 12419 12443"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))))) :=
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
