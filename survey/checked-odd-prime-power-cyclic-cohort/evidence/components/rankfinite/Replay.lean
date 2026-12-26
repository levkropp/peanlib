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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n4
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n5
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
= 12 4
imp 30 6
all 31
imp 32 6
imp 29 33
imp 9 34
all 35
all 36
s 4
+ 38 2
= 39 13
imp 40 6
all 41
imp 42 6
= 3 13
imp 44 6
all 45
imp 46 6
* 38 20
s 48
= 12 49
imp 50 6
all 51
imp 52 6
v n6
* 2 49
+ 55 10
= 54 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 53 61
imp 62 6
* 1 20
s 64
= 12 65
imp 66 6
all 67
imp 68 6
* 2 65
+ 70 10
= 54 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
= 0 10
imp 78 79
imp 63 80
imp 47 81
imp 43 82
all 83
all 84
all 85
= 12 0
imp 87 6
all 88
imp 89 6
* 11 13
s 91
= 3 92
imp 93 6
all 94
imp 95 6
* 2 92
+ 97 0
= 20 98
imp 99 6
all 100
imp 101 6
imp 102 6
imp 96 103
imp 104 6
imp 105 6
imp 33 106
imp 107 6
imp 108 6
all 109
imp 110 6
imp 90 111
all 112
imp 86 113
imp 37 114
all 115
all 116
all 117"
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 283 519
s 758
= 7 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 5
= 690 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 1 364
= 5 127
imp 773 774
imp 773 89
imp 776 104
imp 777 89
imp 775 778
imp 779 89
imp 780 89
imp 772 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 379 789
all 790
* 283 723
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
= 1 519
= 5 512
imp 808 809
imp 808 89
imp 811 104
imp 812 89
imp 810 813
imp 814 89
imp 815 89
imp 807 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 325 821
imp 511 822
all 823
all 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 791 831
all 832
all 833
all 834
all 835
all 836
= 127 112
= 1 17
imp 838 839
imp 838 89
= 1 5
imp 841 842
imp 843 89
imp 840 844
imp 845 89
imp 846 89
all 847
imp 848 89
all 849
all 850
all 851
all 852
all 831
all 854
all 855
all 856
all 857
= 113 127
imp 859 89
all 860
imp 861 89
= 25 127
imp 863 89
all 864
imp 865 89
= 5 17
imp 867 89
= 5 112
imp 869 839
imp 869 89
imp 871 842
imp 872 89
imp 870 873
imp 874 89
= 7 127
imp 876 89
all 877
imp 878 89
imp 875 879
imp 868 880
imp 866 881
imp 862 882
all 883
all 884
all 885
all 886
= 17 112
imp 888 89
= 17 127
= 1 112
imp 890 891
imp 890 89
imp 893 839
imp 894 89
imp 892 895
imp 896 89
imp 774 891
imp 774 89
imp 899 842
imp 900 89
imp 898 901
imp 902 89
imp 903 37
imp 897 904
imp 871 905
imp 889 906
all 907
all 908
all 909
all 910
all 911
= 169 563
imp 913 89
all 914
imp 915 89
= 7 561
imp 917 89
all 918
imp 919 89
imp 732 920
imp 916 921
all 922
all 923
s 512
= 665 925
imp 926 89
all 927
imp 928 89
= 169 925
imp 930 89
all 931
imp 932 89
* 168 723
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 798 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 37
imp 807 949
imp 933 950
imp 929 951
all 952
all 953
all 954
* 283 512
s 956
= 7 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 5
= 519 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
= 1 127
imp 971 869
imp 971 89
imp 973 104
imp 974 89
imp 972 975
imp 976 89
imp 977 89
imp 807 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 528 983
imp 511 984
all 985
all 986
imp 528 879
imp 511 988
all 989
all 990
= 665 512
imp 992 89
all 993
imp 994 89
imp 699 37
imp 772 996
imp 683 997
imp 995 998
all 999
all 1000
all 1001
imp 1002 89
imp 991 1003
imp 1004 89
imp 987 1005
imp 970 1006
imp 955 1007
imp 924 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
= 7 723
imp 1017 89
all 1018
imp 1019 89
imp 325 1020
imp 511 1021
all 1022
all 1023
imp 747 37
imp 624 1025
imp 683 1026
imp 995 1027
all 1028
all 1029
all 1030
= 113 519
imp 1032 89
all 1033
imp 1034 89
imp 1031 1035
imp 1024 1036
all 1037
all 1038
all 1039
= 7 925
imp 1041 89
all 1042
imp 1043 89
imp 325 1044
imp 916 1045
all 1046
all 1047
imp 933 1026
imp 929 1049
all 1050
all 1051
all 1052
= 665 561
imp 1054 89
all 1055
imp 1056 89
imp 1053 1057
imp 1048 1058
imp 1040 1059
all 1060
all 1061
all 1062
all 1063
= 7 512
imp 1065 89
all 1066
imp 1067 89
imp 325 1068
imp 511 1069
all 1070
all 1071
imp 1031 862
imp 1072 1073
all 1074
all 1075
all 1076
all 1077
* 6 364
s 1079
= 169 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 17
= 512 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
imp 1093 89
imp 879 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
= 665 17
imp 1101 89
all 1102
imp 1103 89
imp 1100 1104
imp 379 1105
imp 1002 1106
imp 991 1107
all 1108
all 1109
all 1110
all 1111
all 1112
imp 747 423
imp 740 1114
all 1115
all 1116
= 665 127
imp 1118 89
all 1119
imp 1120 89
= 169 127
imp 1122 89
all 1123
imp 1124 89
= 7 384
imp 1126 89
all 1127
imp 1128 89
* 1 384
+ 1130 5
= 512 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
= 7 381
imp 1139 89
all 1140
imp 1141 89
* 1 381
+ 1143 5
= 512 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
imp 1151 37
imp 1138 1152
imp 1125 1153
imp 1121 1154
all 1155
all 1156
all 1157
= 169 425
imp 1159 89
all 1160
imp 1161 89
* 1 425
+ 1163 17
= 364 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
imp 1171 89
imp 423 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 379 1177
all 1178
imp 1158 1179
imp 1117 1180
all 1181
all 1182
all 1183
hyp
intro 1185
= 169 17
imp 1187 89
all 1188
imp 1189 89
spec 181 5 1185
= 25 17
imp 1192 89
all 1193
imp 1194 89
= 665 112
imp 1196 89
all 1197
imp 1198 89
= 665 5
imp 1200 89
all 1201
imp 1202 89
imp 121 1203
imp 1199 1204
= 562 17
imp 1206 89
all 1207
imp 1208 89
= 562 5
imp 1210 89
all 1211
imp 1212 89
imp 108 1213
imp 1209 1214
all 1215
spec 125 6 1185
spec 1216 5 1217
spec 1205 5 1218
imp 1177 89
= 665 364
imp 1221 89
all 1222
imp 1223 89
imp 528 37
imp 970 1225
imp 511 1226
imp 1224 1227
all 1228
all 1229
all 1230
imp 1151 879
imp 1125 1232
all 1233
all 1234
= 7 364
imp 1236 89
all 1237
imp 1238 89
imp 528 1239
imp 511 1240
all 1241
all 1242
imp 1100 1199
imp 423 1244
imp 1002 1245
imp 1243 1246
imp 699 879
imp 683 1248
all 1249
all 1250
= 665 519
imp 1252 89
all 1253
imp 1254 89
= 169 519
imp 1256 89
all 1257
imp 1258 89
* 283 690
s 1260
= 7 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 5
= 723 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 732 37
imp 1274 1275
imp 1259 1276
imp 1255 1277
all 1278
all 1279
all 1280
* 6 512
s 1282
= 169 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 17
= 519 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1239 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1303 1209
imp 379 1304
imp 1281 1305
imp 1251 1306
all 1307
imp 732 879
imp 511 1309
all 1310
all 1311
imp 683 950
imp 995 1313
all 1314
all 1315
all 1316
* 6 519
s 1318
= 169 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 17
= 690 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
imp 1332 89
imp 879 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1339 1104
imp 379 1340
imp 1317 1341
imp 1312 1342
all 1343
all 1344
= 798 521
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 518 1350
imp 1351 89
imp 1352 879
imp 511 1353
all 1354
all 1355
v n11
= 1357 765
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 763 1362
imp 1363 89
= 1357 692
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 689 1369
imp 1370 89
imp 1371 37
imp 1364 1372
imp 683 1373
imp 995 1374
all 1375
all 1376
all 1377
= 723 1086
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1084 1383
imp 1384 89
imp 1385 89
imp 879 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1392 1104
imp 379 1393
imp 1378 1394
imp 1356 1395
all 1396
all 1397
all 1398
spec 1112 112 1185
spec 1399 17 1400
spec 1345 5 1401
spec 1308 5 1402
spec 1247 1 1403
mp 1235 1404 1185
mp 1231 1405 1185
mp 379 1406 1185
mp 1220 1407 1185
mp 1190 1219 1408
spec 92 5 1185
mp 1195 1409 1410
mp 1190 1191 1411
intro 1412
dne 1413
intro 1414
gen 1415
intro 1416
intro 1417
gen 1418
gen 1419
gen 1420
mp 1184 1186 1421
intro 1422
* 563 5
s 1424
= 665 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 112
= 17 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
imp 732 325
imp 1259 1439
all 1440
all 1441
imp 1442 89
imp 1438 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
* 925 5
s 1451
= 665 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 112
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
= 169 690
imp 1466 89
all 1467
imp 1468 89
imp 948 325
imp 1469 1470
all 1471
all 1472
imp 1473 89
imp 1465 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
* 168 798
s 1483
= 7 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 5
= 1357 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 325
imp 683 1498
all 1499
all 1500
imp 1501 89
imp 679 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
all 1510
v n12
= 1512 692
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 689 1517
imp 1518 89
imp 1519 325
imp 683 1520
all 1521
all 1522
imp 1523 89
imp 679 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
all 1532
all 1533
spec 715 127 1185
spec 1534 112 1535
spec 1511 17 1536
spec 1482 1 1537
= 562 112
imp 1539 89
all 1540
imp 1541 89
+ 563 1
= 1543 127
imp 1544 89
all 1545
imp 1546 89
s 690
= 665 1548
imp 1549 89
all 1550
imp 1551 89
= 169 1548
imp 1553 89
all 1554
imp 1555 89
imp 1556 1026
imp 1552 1557
all 1558
all 1559
all 1560
s 519
= 169 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 1069
all 1567
all 1568
= 364 318
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 307 1574
imp 1575 89
= 7 519
imp 1577 89
all 1578
imp 1579 89
imp 1576 1580
imp 1556 1581
all 1582
all 1583
s 723
= 665 1585
imp 1586 89
all 1587
imp 1588 89
= 169 1585
imp 1590 89
all 1591
imp 1592 89
= 512 617
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 616 1598
imp 1599 89
= 512 643
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 641 1605
imp 1606 89
imp 1607 37
imp 1600 1608
imp 1593 1609
imp 1589 1610
all 1611
all 1612
all 1613
+ 925 1
= 1615 364
imp 1616 89
all 1617
imp 1618 89
imp 1614 1619
imp 1584 1620
= 7 690
imp 1622 89
all 1623
imp 1624 89
imp 325 1625
imp 1593 1626
all 1627
all 1628
s 798
= 665 1630
imp 1631 89
all 1632
imp 1633 89
= 169 1630
imp 1635 89
all 1636
imp 1637 89
imp 1638 1026
imp 1634 1639
all 1640
all 1641
all 1642
+ 1562 1
= 1644 512
imp 1645 89
all 1646
imp 1647 89
imp 1643 1648
imp 1629 1649
all 1650
spec 1077 112 1185
spec 1039 561 1652
spec 1651 5 1653
spec 1621 1 1654
imp 809 89
= 665 690
imp 1657 89
all 1658
imp 1659 89
imp 807 1580
imp 1660 1661
= 169 723
imp 1663 89
all 1664
imp 1665 89
imp 1497 1625
imp 1666 1667
all 1668
spec 1669 5 1185
spec 1662 1 1670
mp 1259 1671 1185
imp 1497 1151
imp 1666 1673
all 1674
all 1675
= 169 798
imp 1677 89
all 1678
imp 1679 89
* 168 1357
s 1681
= 7 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 5
= 1512 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
imp 1695 528
imp 1680 1696
all 1697
all 1698
imp 624 807
imp 1660 1700
imp 1699 1701
= 169 1357
imp 1703 89
all 1704
imp 1705 89
* 168 1512
s 1707
= 7 1708
imp 1709 89
all 1710
imp 1711 89
v n13
* 1 1708
+ 1714 5
= 1713 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1712 1720
imp 1721 89
imp 1722 699
imp 1706 1723
all 1724
all 1725
imp 1151 1497
imp 1666 1727
imp 1726 1728
all 1729
* 168 1713
s 1731
= 7 1732
imp 1733 89
all 1734
imp 1735 89
v n14
* 1 1732
+ 1738 5
= 1737 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1736 1744
imp 1745 89
imp 1746 732
imp 511 1747
all 1748
all 1749
imp 528 1695
imp 740 1751
imp 1750 1752
all 1753
all 1754
* 168 1737
s 1756
= 7 1757
imp 1758 89
all 1759
imp 1760 89
v n15
* 1 1757
+ 1763 5
= 1762 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1761 1769
imp 1770 89
imp 1771 1352
imp 511 1772
all 1773
all 1774
= 690 643
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 641 1780
imp 1781 89
imp 1782 1722
imp 740 1783
imp 1775 1784
all 1785
all 1786
all 1787
* 168 1762
s 1789
= 7 1790
imp 1791 89
all 1792
imp 1793 89
v n16
* 1 1790
+ 1796 5
= 1795 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1794 1802
imp 1803 89
imp 1804 528
imp 511 1805
all 1806
all 1807
imp 747 1746
imp 740 1809
imp 1808 1810
all 1811
all 1812
all 1813
all 1814
v n17
= 1816 725
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 722 1821
imp 1822 89
imp 1823 528
imp 511 1824
all 1825
all 1826
= 1762 521
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 518 1832
imp 1833 89
imp 747 1834
imp 740 1835
imp 1827 1836
all 1837
all 1838
all 1839
all 1840
all 1841
spec 756 690 1185
spec 1842 519 1843
spec 1815 112 1844
spec 1788 17 1845
spec 1755 512 1846
spec 1730 5 1847
spec 1702 1 1848
mp 1676 1849 1185
mp 1259 1850 1185
mp 325 1851 1185
mp 732 1672 1852
intro 1853
= 25 519
imp 1855 89
all 1856
imp 1857 89
= 17 1
imp 1859 89
imp 1860 1203
imp 121 1861
spec 210 5 1185
spec 1862 512 1863
= 665 6
imp 1865 89
all 1866
imp 1867 89
imp 1868 121
spec 252 5 1185
spec 1869 512 1870
mp 1566 1871 1185
mp 1858 1864 1872
mp 1656 1873 1185
mp 1259 1854 1874
mp 1068 1185 1875
intro 1876
* 1562 112
s 1878
= 1543 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 364
= 127 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
= 7 1879
imp 1893 89
all 1894
imp 1895 89
+ 1884 5
= 127 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
* 1548 127
s 1905
= 169 1906
imp 1907 89
all 1908
imp 1909 89
* 1 1906
+ 1911 17
= 364 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1910 1917
imp 1918 89
= 7 1906
imp 1920 89
all 1921
imp 1922 89
+ 1911 5
= 364 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
imp 1931 104
imp 1919 1932
* 1585 364
s 1934
= 169 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 17
= 512 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
= 7 1935
imp 1949 89
all 1950
imp 1951 89
+ 1940 5
= 512 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1959 89
imp 1960 104
imp 1948 1961
all 1962
= 169 957
imp 1964 89
all 1965
imp 1966 89
+ 962 17
= 519 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 970 104
imp 1975 1976
all 1977
all 1978
= 690 462
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 460 1984
imp 1985 89
= 690 617
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 616 1991
imp 1992 89
imp 1993 104
imp 1986 1994
all 1995
all 1996
all 1997
spec 630 112 1185
spec 1998 17 1999
spec 1979 512 2000
spec 1963 1 2001
spec 1933 127 2002
subst 1171 5 512 1185 1185
mp 1904 2003 2004
mp 1892 2005 1185
refl 1
law 2007
subst 842 1 127 2006 2008
subst 1580 127 1 2009 1185
mp 1068 1185 2010
intro 2011
mp 1656 1877 2012
intro 2013
dne 2014
intro 2015
intro 2016
gen 2017
gen 2018
mp 1569 1655 2019
= 17 519
imp 2021 89
= 5 519
imp 2023 89
= 562 723
imp 2025 89
all 2026
imp 2027 89
= 665 723
imp 2029 89
all 2030
imp 2031 89
* 561 798
s 2033
= 7 2034
imp 2035 89
all 2036
imp 2037 89
* 1 2034
+ 2039 5
= 1357 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2038 2045
imp 2046 89
* 283 798
s 2048
= 7 2049
imp 2050 89
all 2051
imp 2052 89
* 1 2049
+ 2054 5
= 1357 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2053 2060
imp 2061 89
= 112 17
imp 2062 2063
imp 2047 2064
imp 2032 2065
imp 2028 2066
= 1543 798
imp 2068 89
all 2069
imp 2070 89
* 563 1357
s 2072
= 7 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 5
= 1512 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
= 127 5
imp 1695 2087
imp 2086 2088
imp 1680 2089
imp 2071 2090
all 2091
= 665 1357
imp 2093 89
all 2094
imp 2095 89
* 283 1512
s 2097
= 7 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 5
= 1713 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
imp 1722 37
imp 2111 2112
imp 1706 2113
imp 2096 2114
all 2115
all 2116
spec 2117 17 1185
spec 2092 5 2118
spec 2067 1 2119
mp 1660 2120 1185
mp 1469 2121 1185
* 561 364
s 2123
= 7 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 5
= 512 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 2047
imp 2028 2138
imp 1726 2139
= 169 1512
imp 2141 89
all 2142
imp 2143 89
imp 2144 1747
all 2145
all 2146
imp 1680 1751
imp 2147 2148
all 2149
imp 1771 948
imp 511 2151
all 2152
all 2153
imp 699 1722
imp 740 2155
imp 2154 2156
all 2157
all 2158
= 1357 521
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 518 2164
imp 2165 89
imp 1804 2166
imp 511 2167
all 2168
all 2169
= 723 643
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 641 2175
imp 2176 89
imp 2177 1746
imp 740 2178
imp 2170 2179
all 2180
all 2181
all 2182
* 168 1795
s 2184
= 7 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 5
= 1816 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 528
imp 511 2199
all 2200
all 2201
imp 747 1771
imp 740 2203
imp 2202 2204
all 2205
all 2206
all 2207
all 2208
v n18
= 2210 725
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 722 2215
imp 2216 89
imp 2217 528
imp 511 2218
all 2219
all 2220
= 1795 521
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 518 2226
imp 2227 89
imp 747 2228
imp 740 2229
imp 2221 2230
all 2231
all 2232
all 2233
all 2234
all 2235
spec 756 723 1185
spec 2236 690 2237
spec 2209 127 2238
spec 2183 112 2239
spec 2159 519 2240
spec 2150 17 2241
spec 2140 1 2242
mp 1699 2243 1185
mp 1660 2244 1185
mp 624 2245 1185
mp 807 2122 2246
imp 1138 2062
imp 2032 2248
imp 1726 2249
spec 2150 5 2241
spec 2250 1 2251
mp 1699 2252 1185
mp 1469 2253 1185
mp 747 2254 1185
mp 948 2247 2255
intro 2256
= 25 690
imp 2258 89
all 2259
imp 2260 89
spec 1862 519 1863
spec 1869 519 1870
mp 1556 2263 1185
mp 2261 2262 2264
mp 2024 2265 1185
mp 1469 2257 2266
mp 37 1185 2267
intro 2268
* 6 798
s 2270
= 1644 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 519
= 1357 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 2284 89
imp 1020 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 1615 793
imp 2291 89
all 2292
imp 2293 89
+ 799 512
= 798 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 1660 2303
imp 2304 89
spec 2288 17 1185
mp 1660 1185 1185
= 1615 1906
imp 2308 89
all 2309
imp 2310 89
+ 1911 512
= 364 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
* 1630 512
s 2320
= 169 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 17
= 519 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
= 7 2321
imp 2335 89
all 2336
imp 2337 89
+ 2326 5
= 519 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
imp 2346 104
imp 2334 2347
all 2348
= 169 759
imp 2350 89
all 2351
imp 2352 89
+ 764 17
= 690 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2353 2359
imp 2360 89
imp 772 104
imp 2361 2362
all 2363
all 2364
= 723 462
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 460 2370
imp 2371 89
= 723 617
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 616 2377
imp 2378 89
imp 2379 104
imp 2372 2380
all 2381
all 2382
all 2383
spec 630 127 1185
spec 2384 112 2385
spec 2365 519 2386
spec 2349 1 2387
spec 1962 364 2388
subst 1093 5 519 1185 1185
mp 1931 2389 2390
mp 2319 2391 1185
subst 2047 1 364 2392 2246
mp 2302 2307 2393
intro 2394
mp 2305 2306 2395
intro 2396
mp 2290 1185 2397
intro 2398
dne 2399
mp 37 1185 2400
intro 2401
mp 2024 2269 2402
intro 2403
dne 2404
intro 2405
= 113 690
imp 2407 89
all 2408
imp 2409 89
= 112 1
imp 2411 89
imp 2412 1213
imp 635 2413
spec 210 17 1185
spec 2414 519 2415
= 562 6
imp 2417 89
all 2418
imp 2419 89
imp 2420 635
spec 252 17 1185
spec 2421 519 2422
mp 1552 2423 1185
mp 2410 2416 2424
mp 2022 2425 1185
mp 1660 2406 2426
mp 37 1185 2427
intro 2428
= 1615 935
imp 2430 89
all 2431
imp 2432 89
+ 940 512
= 798 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2433 2439
imp 2440 89
imp 2441 89
imp 1469 2442
imp 2443 89
spec 2288 5 1185
mp 1469 1185 1185
subst 1093 17 519 1185 1185
mp 1931 2389 2447
mp 2319 2448 1185
subst 2062 1 364 2449 2255
mp 2441 2446 2450
intro 2451
mp 2444 2445 2452
intro 2453
mp 2290 1185 2454
intro 2455
dne 2456
intro 2457
mp 1469 2458 2266
mp 37 1185 2459
intro 2460
refl 5
law 2462
subst 839 5 519 1185 2463
subst 2411 519 5 2464 1185
mp 37 1185 2465
intro 2466
mp 2024 2461 2467
intro 2468
dne 2469
mp 37 1185 2470
intro 2471
mp 2022 2429 2472
intro 2473
dne 2474
intro 2475
intro 2476
intro 2477
intro 2478
gen 2479
gen 2480
gen 2481
mp 1561 2020 2482
intro 2483
mp 1442 1185 1185
intro 2485
intro 2486
mp 1444 1185 2487
intro 2488
dne 2489
mp 1442 2484 2490
intro 2491
mp 1438 1185 1185
intro 2493
intro 2494
mp 1444 1185 2495
intro 2496
dne 2497
mp 1438 2492 2498
intro 2499
mp 1445 2500 1185
mp 1547 1185 2501
intro 2502
gen 2503
mp 1447 1185 2504
intro 2505
dne 2506
mp 1542 1185 2507
intro 2508
gen 2509
mp 1450 1538 2510
intro 2511
dne 2512
intro 2513
intro 2514
intro 2515
intro 2516
gen 2517
gen 2518
gen 2519
gen 2520
gen 2521
mp 1113 1423 2522
intro 2523
imp 511 1045
all 2525
all 2526
= 113 561
imp 2528 89
all 2529
imp 2530 89
imp 1031 2531
imp 2527 2532
all 2533
all 2534
all 2535
imp 1077 2536
all 2537
= 7 0
imp 2539 89
all 2540
imp 2541 89
imp 325 2542
imp 511 2543
all 2544
all 2545
= 113 0
imp 2547 89
all 2548
imp 2549 89
imp 1031 2550
imp 2546 2551
all 2552
all 2553
all 2554
ind 1077
= 17 0
imp 2557 89
* 51 17
s 2559
= 7 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 5
= 112 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
imp 2573 89
all 2574
imp 1576 89
all 2576
imp 2577 89
all 2578
spec 335 5 1185
spec 2579 1 2580
spec 333 0 2581
= 128 0
imp 2583 89
all 2584
imp 2585 89
spec 181 1 1185
= 169 0
imp 2588 89
all 2589
imp 2590 89
imp 97 186
imp 2591 2592
imp 108 1203
imp 1104 2594
all 2595
spec 125 193 1185
spec 2596 0 2597
spec 2593 1 2598
= 216 364
imp 2600 89
all 2601
imp 2602 89
* 51 112
s 2604
= 7 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 5
= 127 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 2542
imp 2603 2619
imp 747 2542
imp 683 2621
all 2622
spec 2623 0 1185
spec 2620 1 2624
= 0 112
imp 2626 89
= 2 127
imp 2628 89
all 2629
imp 2630 89
= 0 1
imp 2632 89
imp 2633 229
imp 97 2634
spec 210 0 1185
spec 2635 112 2636
spec 97 112 1185
mp 2631 2637 2638
= 112 0
refl 0
law 2641
subst 191 0 112 1185 2642
mp 2640 1185 2643
intro 2644
mp 2627 2639 2645
mp 359 2625 2646
mp 2573 2647 1185
mp 2542 2599 2648
spec 97 1 1185
mp 97 2649 2650
mp 180 2587 2651
intro 2652
dne 2653
mp 2586 1185 2654
intro 2655
gen 2656
mp 2575 2582 2657
intro 2658
dne 2659
mp 2550 1185 2660
intro 2661
= 8 0
imp 2663 89
all 2664
imp 2665 89
refl 17
law 2667
subst 891 17 0 1185 2668
spec 97 0 1185
subst 2666 0 17 2669 2670
mp 2550 1185 2671
intro 2672
mp 2558 2662 2673
intro 2674
dne 2675
intro 2676
intro 2677
gen 2678
gen 2679
gen 2680
mp 2555 2556 2681
= 112 193
imp 2683 89
all 2684
spec 198 17 1185
mp 2558 2686 1185
= 128 563
imp 2688 89
all 2689
imp 2690 89
= 8 925
imp 2692 89
all 2693
imp 2694 89
refl 112
law 2696
subst 971 112 193 1185 2697
= 169 561
imp 2699 89
all 2700
imp 2701 89
imp 2702 1153
imp 1057 2703
all 2704
all 2705
all 2706
= 7 1562
imp 2708 89
all 2709
imp 2710 89
imp 747 2711
imp 586 2712
all 2713
all 2714
= 7 798
imp 2716 89
all 2717
imp 2718 89
imp 325 2719
imp 511 2720
all 2721
all 2722
imp 1031 2410
imp 2723 2724
all 2725
all 2726
all 2727
= 7 1357
imp 2729 89
all 2730
imp 2731 89
imp 325 2732
imp 511 2733
all 2734
all 2735
= 113 723
imp 2737 89
all 2738
imp 2739 89
imp 1031 2740
imp 2736 2741
all 2742
all 2743
all 2744
= 512 318
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 307 2750
imp 2751 89
= 7 1548
imp 2753 89
all 2754
imp 2755 89
imp 2752 2756
imp 2702 2757
all 2758
all 2759
= 665 563
imp 2761 89
all 2762
imp 2763 89
= 519 617
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 616 2769
imp 2770 89
= 519 643
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 641 2776
imp 2777 89
imp 2778 37
imp 2771 2779
imp 916 2780
imp 2764 2781
all 2782
all 2783
all 2784
imp 2785 933
imp 2760 2786
imp 2745 2787
= 7 1512
imp 2789 89
all 2790
imp 2791 89
imp 325 2792
imp 511 2793
all 2794
all 2795
= 113 798
imp 2797 89
all 2798
imp 2799 89
imp 1031 2800
imp 2796 2801
all 2802
all 2803
all 2804
= 7 1585
imp 2806 89
all 2807
imp 2808 89
imp 325 2809
imp 916 2810
all 2811
all 2812
= 665 1562
imp 2814 89
all 2815
imp 2816 89
imp 1053 2817
imp 2813 2818
imp 2805 2819
all 2820
= 7 1713
imp 2822 89
all 2823
imp 2824 89
imp 325 2825
imp 511 2826
all 2827
all 2828
= 113 1357
imp 2830 89
all 2831
imp 2832 89
imp 1031 2833
imp 2829 2834
all 2835
all 2836
all 2837
= 7 1630
imp 2839 89
all 2840
imp 2841 89
imp 325 2842
imp 916 2843
all 2844
all 2845
imp 1053 1552
imp 2846 2847
imp 2838 2848
all 2849
all 2850
spec 1063 127 1185
spec 2851 1 2852
spec 2821 17 2853
spec 2788 5 2854
mp 2728 2855 1185
imp 1151 2756
imp 740 2857
all 2858
all 2859
subst 2860 112 193 1185 1185
mp 2715 2856 2861
imp 1125 1226
imp 1121 2863
all 2864
all 2865
all 2866
subst 2867 112 193 1185 1185
mp 2707 2862 2868
subst 2695 193 112 2698 2869
mp 2691 1185 2870
intro 2871
gen 2872
mp 2685 2687 2873
intro 2874
dne 2875
mp 2531 1185 2876
intro 2877
= 8 563
imp 2879 89
all 2880
imp 2881 89
spec 97 283 1185
subst 2882 0 17 2669 2883
mp 2531 1185 2884
intro 2885
mp 2558 2878 2886
intro 2887
dne 2888
intro 2889
intro 2890
gen 2891
gen 2892
gen 2893
intro 2894
gen 2895
mp 2538 2682 2896
mp 1078 2524 2897
intro 2898
* 561 17
s 2900
= 7 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 5
= 112 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2914 89
all 2915
spec 333 17 2581
= 1 723
= 5 364
imp 2918 2919
imp 2918 89
imp 2921 104
imp 2922 89
imp 2920 2923
imp 2924 89
imp 2925 89
imp 772 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 325 2931
imp 1469 2932
all 2933
all 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
= 1 798
imp 2941 809
imp 2941 89
imp 2943 104
imp 2944 89
imp 2942 2945
imp 2946 89
imp 2947 89
imp 1274 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 325 2953
imp 511 2954
all 2955
all 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
= 1 1357
imp 2964 809
imp 2964 89
imp 2966 104
imp 2967 89
imp 2965 2968
imp 2969 89
imp 2970 89
imp 807 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 325 2976
imp 511 2977
all 2978
all 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
all 2986
imp 2062 816
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 325 2992
imp 511 2993
all 2994
all 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
all 3002
all 3003
= 1512 800
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 797 3009
imp 3010 89
imp 3011 816
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 325 3016
imp 511 3017
all 3018
all 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
all 3026
all 3027
all 3028
spec 857 17 1185
spec 3029 5 3030
spec 3004 127 3031
spec 2987 1 3032
spec 2963 112 3033
= 1543 925
imp 3035 89
all 3036
imp 3037 89
= 1615 1562
imp 3039 89
all 3040
imp 3041 89
imp 1469 1021
all 3043
all 3044
imp 1666 1026
imp 2032 3046
all 3047
all 3048
all 3049
imp 3050 89
imp 3045 3051
imp 3052 89
+ 512 1
= 3054 519
imp 3055 89
all 3056
imp 3057 89
+ 519 1
= 3059 5
imp 3060 89
all 3061
imp 3062 89
= 1644 6
imp 3064 89
all 3065
imp 3066 89
imp 3063 3067
spec 175 364 1185
spec 3068 512 3069
imp 1576 2719
imp 1666 3071
all 3072
all 3073
= 665 798
imp 3075 89
all 3076
imp 3077 89
imp 1680 1609
imp 3078 3079
all 3080
all 3081
all 3082
= 3059 690
imp 3084 89
all 3085
imp 3086 89
imp 3083 3087
imp 3074 3088
imp 1680 2733
all 3090
all 3091
imp 1706 1026
imp 2096 3093
all 3094
all 3095
all 3096
+ 690 1
= 3098 723
imp 3099 89
all 3100
imp 3101 89
imp 3097 3102
imp 3092 3103
all 3104
spec 2804 364 1185
spec 3105 5 3106
spec 3089 1 3107
mp 3045 3108 1185
mp 3050 3109 1185
mp 3058 3070 3110
intro 3111
mp 3050 1185 1185
intro 3113
intro 3114
mp 3052 1185 3115
intro 3116
dne 3117
mp 3050 3112 3118
intro 3119
mp 3045 1185 1185
intro 3121
intro 3122
mp 3052 1185 3123
intro 3124
dne 3125
mp 3045 3120 3126
intro 3127
* 925 127
s 3129
= 665 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 112
= 364 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
imp 1593 997
imp 1589 3144
all 3145
all 3146
all 3147
imp 528 2809
imp 1556 3149
all 3150
all 3151
imp 699 2842
imp 1593 3153
all 3154
all 3155
imp 1638 1276
imp 1634 3157
all 3158
all 3159
all 3160
* 1562 364
s 3162
= 7 3163
imp 3164 89
all 3165
imp 3166 89
* 1 3163
+ 3168 5
= 512 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3167 3174
imp 3175 89
imp 2941 869
imp 3177 2945
imp 3178 89
imp 3179 89
imp 1274 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 747 3185
imp 1666 3186
all 3187
all 3188
imp 747 2719
imp 1666 3190
all 3191
all 3192
imp 1680 1153
imp 3078 3194
all 3195
all 3196
all 3197
imp 3198 89
imp 3193 3199
imp 3200 89
imp 3189 3201
imp 3176 3202
imp 3161 3203
imp 3156 3204
imp 1638 921
all 3206
all 3207
s 1357
= 665 3209
imp 3210 89
all 3211
imp 3212 89
= 169 3209
imp 3214 89
all 3215
imp 3216 89
imp 3217 950
imp 3213 3218
all 3219
all 3220
all 3221
* 1548 512
s 3223
= 7 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 5
= 519 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 1151 983
imp 1680 3238
all 3239
all 3240
imp 1680 1232
all 3242
all 3243
imp 1706 1226
imp 2096 3245
all 3246
all 3247
all 3248
imp 3249 89
imp 3244 3250
imp 3251 89
imp 3241 3252
imp 3237 3253
imp 3222 3254
imp 3208 3255
all 3256
imp 948 920
imp 916 3258
all 3259
all 3260
imp 1497 37
imp 2062 3262
imp 933 3263
imp 929 3264
all 3265
all 3266
all 3267
imp 2062 978
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 528 3273
imp 511 3274
all 3275
all 3276
imp 3277 1005
imp 772 3278
imp 3268 3279
imp 3261 3280
all 3281
all 3282
imp 1497 920
imp 916 3284
all 3285
all 3286
* 283 1357
s 3288
= 7 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 5
= 1512 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 1695 37
imp 3302 3303
imp 933 3304
imp 929 3305
all 3306
all 3307
all 3308
= 690 521
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 518 3314
imp 3315 89
imp 3302 978
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3316 3321
imp 511 3322
all 3323
all 3324
imp 3316 879
imp 511 3326
all 3327
all 3328
= 723 765
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 763 3334
imp 3335 89
= 723 692
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 689 3341
imp 3342 89
imp 3343 37
imp 3336 3344
imp 683 3345
imp 995 3346
all 3347
all 3348
all 3349
imp 3350 89
imp 3329 3351
imp 3352 89
imp 3325 3353
imp 1274 3354
imp 3309 3355
imp 3287 3356
all 3357
all 3358
all 3359
imp 1695 920
imp 916 3361
all 3362
all 3363
imp 933 2113
imp 929 3365
all 3366
all 3367
all 3368
imp 2111 978
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 528 3374
imp 511 3375
all 3376
all 3377
imp 3378 1005
imp 807 3379
imp 3369 3380
imp 3364 3381
all 3382
all 3383
all 3384
all 3385
= 1713 725
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 722 3391
imp 3392 89
imp 3393 920
imp 916 3394
all 3395
all 3396
= 1737 800
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 797 3402
imp 3403 89
= 1737 941
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 939 3409
imp 3410 89
imp 3411 37
imp 3404 3412
imp 933 3413
imp 929 3414
all 3415
all 3416
all 3417
= 1357 963
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 961 3423
imp 3424 89
imp 3404 978
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 528 3430
imp 511 3431
all 3432
all 3433
imp 3434 1005
imp 3425 3435
imp 3418 3436
imp 3397 3437
all 3438
all 3439
all 3440
all 3441
all 3442
spec 1015 127 1185
spec 3443 112 3444
spec 3386 5 3445
spec 3360 1 3446
spec 3283 364 3447
spec 3257 512 3448
spec 3205 17 3449
mp 3152 3450 1185
mp 3148 3451 1185
mp 3143 3452 1185
mp 2935 3453 1185
mp 3053 3128 3454
mp 3042 1185 3455
intro 3456
gen 3457
mp 2937 1185 3458
intro 3459
dne 3460
mp 3038 1185 3461
intro 3462
gen 3463
mp 2940 3034 3464
intro 3465
dne 3466
mp 567 1185 3467
intro 3468
gen 3469
mp 2916 2917 3470
intro 3471
dne 3472
intro 3473
intro 3474
intro 3475
gen 3476
gen 3477
gen 3478
gen 3479
mp 1064 2899 3480
intro 3481
imp 2047 781
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 772 3487
imp 995 3488
= 1 512
imp 3490 2919
imp 3490 89
imp 3492 104
imp 3493 89
imp 3491 3494
imp 3495 89
imp 3496 89
imp 3302 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 732 3502
imp 1259 3503
all 3504
spec 3505 5 1185
spec 3489 1 3506
mp 511 3507 1185
mp 528 3508 1185
imp 891 89
= 8 364
imp 3511 89
all 3512
imp 3513 89
= 128 364
imp 3515 89
all 3516
imp 3517 89
+ 364 1
= 3519 512
imp 3520 89
all 3521
imp 3522 89
= 25 512
imp 3524 89
all 3525
imp 3526 89
imp 2919 971
imp 2919 89
imp 3529 842
imp 3530 89
imp 3528 3531
imp 3532 89
imp 3533 1068
imp 899 3534
imp 3527 3535
imp 3523 3536
imp 809 773
imp 1656 842
imp 3539 89
imp 3538 3540
imp 3541 89
imp 3542 1580
imp 3529 3543
imp 1858 3544
imp 3058 3545
all 3546
imp 2023 839
imp 2024 842
imp 3549 89
imp 3548 3550
imp 3551 89
imp 3552 1625
imp 868 3553
imp 2261 3554
imp 2410 3555
all 3556
all 3557
spec 886 127 1185
spec 3558 112 3559
spec 3547 1 3560
spec 3537 5 3561
= 1543 6
imp 3563 89
all 3564
imp 3565 89
= 3519 5
imp 3567 89
all 3568
imp 3569 89
imp 3566 3570
spec 252 112 1185
spec 3571 127 3572
* 925 723
s 3574
= 562 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 127
= 798 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
= 1615 925
imp 3589 89
all 3590
imp 3591 89
= 1644 1562
imp 3593 89
all 3594
imp 3595 89
* 1562 798
s 3597
= 7 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 5
= 1357 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 1044
imp 3596 3612
imp 1695 2711
imp 1556 3614
all 3615
spec 3616 364 1185
spec 3613 112 3617
spec 92 563 1185
mp 3592 3618 3619
mp 3588 3620 1185
mp 567 3573 3621
mp 3518 3562 3622
= 7 563
imp 3624 89
all 3625
imp 3626 89
spec 252 1 1185
spec 251 127 3628
= 562 1562
imp 3630 89
all 3631
imp 3632 89
imp 2047 1044
imp 3633 3634
spec 3616 17 1185
spec 3635 1 3636
= 3054 925
imp 3638 89
all 3639
imp 3640 89
= 562 519
imp 3642 89
all 3643
imp 3644 89
imp 3063 1213
imp 3645 3646
= 1543 17
imp 3648 89
all 3649
imp 3650 89
= 1543 5
imp 3652 89
all 3653
imp 3654 89
imp 108 3655
imp 3651 3656
all 3657
spec 125 168 1185
spec 3658 364 3659
spec 3647 563 3660
mp 995 3661 1185
spec 102 364 1185
mp 3641 3662 3663
mp 929 3637 3664
mp 807 3665 1185
mp 3627 3629 3666
mp 3514 3623 3667
= 17 364
imp 1213 2412
spec 189 17 1185
spec 3670 364 3671
mp 995 3672 1185
= 562 793
imp 3674 89
all 3675
imp 3676 89
+ 799 127
= 798 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
= 112 512
imp 3611 3686
imp 2047 3687
imp 3596 3688
imp 3633 3689
= 1543 1548
imp 3691 89
all 3692
imp 3693 89
imp 1556 2089
imp 3694 3695
all 3696
imp 1593 2113
imp 1589 3698
all 3699
all 3700
spec 3701 17 1185
spec 3697 364 3702
spec 3690 112 3703
mp 929 3704 3664
mp 3592 3705 3619
subst 2047 1 112 1185 1185
mp 3685 3706 3707
mp 3588 3708 1185
mp 3669 3673 3709
intro 3710
mp 3510 3668 3711
mp 977 3712 1185
intro 3713
mp 977 1185 1185
intro 3715
intro 3716
mp 979 1185 3717
intro 3718
dne 3719
mp 977 3714 3720
intro 3721
mp 807 1185 1185
intro 3723
intro 3724
mp 979 1185 3725
intro 3726
dne 3727
mp 807 3722 3728
intro 3729
mp 980 3730 1185
mp 511 1185 3731
intro 3732
gen 3733
mp 982 3509 3734
intro 3735
dne 3736
intro 3737
intro 3738
gen 3739
gen 3740
mp 991 1185 3741
* 561 690
s 3743
= 7 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 5
= 723 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 2086 3497
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3757 3762
imp 3645 3763
imp 2111 816
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 948 3769
imp 1469 3770
all 3771
spec 3772 17 1185
spec 3764 1 3773
mp 995 3774 1185
mp 772 3775 1185
* 561 1357
s 3777
= 7 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 5
= 1512 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
imp 3490 3669
imp 3492 1859
imp 3793 89
imp 3792 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
imp 3799 89
all 3800
= 169 1261
imp 3802 89
all 3803
imp 3804 89
+ 1266 17
= 723 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
= 562 690
imp 3814 89
all 3815
imp 3816 89
* 561 723
s 3818
= 7 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 5
= 798 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
* 563 1512
s 3833
= 7 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 5
= 1713 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
imp 3847 816
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3832 3852
imp 3817 3853
* 283 1713
s 3855
= 7 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 5
= 1737 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
= 1 690
imp 3870 2023
imp 3870 89
imp 3872 104
imp 3873 89
imp 3871 3874
imp 3875 89
imp 3876 89
imp 3869 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 1497 3882
imp 1666 3883
all 3884
spec 3885 17 1185
spec 3854 5 3886
mp 1255 3887 1185
mp 3813 3888 1185
= 562 1548
imp 3890 89
all 3891
imp 3892 89
= 1615 1585
imp 3894 89
all 3895
imp 3896 89
= 1543 1585
imp 3898 89
all 3899
imp 3900 89
* 925 1512
s 3902
= 7 3903
imp 3904 89
all 3905
imp 3906 89
* 1 3903
+ 3908 5
= 1713 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3907 3914
imp 3915 89
= 364 127
imp 3847 3917
imp 3916 3918
imp 3901 3919
imp 3897 3920
= 1644 1630
imp 3922 89
all 3923
imp 3924 89
* 1562 1713
s 3926
= 7 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 5
= 1737 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
= 512 5
imp 1746 3941
imp 3940 3942
imp 1638 3943
imp 3925 3944
all 3945
* 283 1737
s 3947
= 7 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 5
= 1762 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
imp 1771 37
imp 3961 3962
imp 3217 3963
imp 3213 3964
all 3965
all 3966
spec 3967 127 1185
spec 3946 112 3968
spec 3921 1 3969
= 3098 1548
imp 3971 89
all 3972
imp 3973 89
= 1543 690
imp 3975 89
all 3976
imp 3977 89
= 1615 723
imp 3979 89
all 3980
imp 3981 89
+ 723 1
= 3983 5
imp 3984 89
all 3985
imp 3986 89
= 1615 5
imp 3988 89
all 3989
imp 3990 89
imp 3987 3991
imp 3982 3992
= 1644 17
imp 3994 89
all 3995
imp 3996 89
= 1644 5
imp 3998 89
all 3999
imp 4000 89
imp 108 4001
imp 3997 4002
all 4003
spec 125 561 1185
spec 4004 519 4005
spec 3993 1562 4006
mp 3978 4007 1185
spec 102 519 1185
mp 3974 4008 4009
mp 3694 3970 4010
= 1543 723
imp 4012 89
all 4013
imp 4014 89
imp 3987 3655
imp 4015 4016
= 1615 17
imp 4018 89
all 4019
imp 4020 89
imp 108 3991
imp 4021 4022
all 4023
spec 125 283 1185
spec 4024 519 4025
spec 4017 1562 4026
mp 3817 4027 1185
mp 3974 4028 4009
mp 3893 4011 4029
imp 809 3669
imp 1656 37
imp 4032 89
imp 4031 4033
imp 4034 89
= 17 512
imp 4036 89
imp 2021 3490
imp 2022 839
imp 4039 89
imp 4038 4040
imp 4041 89
imp 2023 3490
imp 4043 3550
imp 4044 89
imp 4045 37
imp 4042 4046
imp 1656 4047
imp 4037 4048
= 112 519
imp 4050 89
= 112 690
imp 4052 808
imp 4052 89
imp 4054 891
imp 4055 89
imp 4053 4056
imp 4057 89
= 5 690
imp 4059 808
imp 4059 89
imp 4061 842
imp 4062 89
imp 4060 4063
imp 4064 89
= 112 5
imp 4065 4066
imp 4058 4067
imp 2024 4068
imp 4051 4069
all 4070
= 17 690
imp 4072 89
= 17 723
imp 4074 3870
imp 4074 89
imp 4076 839
imp 4077 89
imp 4075 4078
imp 4079 89
= 5 723
imp 4081 3870
imp 4081 89
imp 4083 842
imp 4084 89
imp 4082 4085
imp 4086 89
imp 4087 37
imp 4080 4088
imp 4061 4089
imp 4073 4090
all 4091
all 4092
= 17 798
imp 4094 891
imp 4094 89
imp 4096 839
imp 4097 89
imp 4095 4098
imp 4099 89
= 5 798
imp 4101 891
imp 4101 89
imp 4103 842
imp 4104 89
imp 4102 4105
imp 4106 89
imp 4107 37
imp 4100 4108
imp 871 4109
imp 889 4110
all 4111
all 4112
all 4113
spec 911 512 1185
spec 4114 364 4115
spec 4093 5 4116
spec 4071 1 4117
spec 4049 17 4118
= 127 519
= 364 1
imp 4121 89
imp 3991 4122
spec 189 127 1185
spec 4123 519 4124
mp 3978 4125 1185
* 1548 1357
s 4127
= 1615 4128
imp 4129 89
all 4130
imp 4131 89
* 1 4128
+ 4133 512
= 1512 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4132 4139
imp 4140 89
= 1615 2073
imp 4142 89
all 4143
imp 4144 89
+ 2078 512
= 1512 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
+ 1548 1
= 4154 1548
imp 4155 89
all 4156
imp 4157 89
+ 1585 1
= 4159 1585
imp 4160 89
all 4161
imp 4162 89
* 1585 1512
s 4164
= 7 4165
imp 4166 89
all 4167
imp 4168 89
* 1 4165
+ 4170 5
= 1713 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4169 4176
imp 4177 89
= 364 690
imp 4178 4179
imp 3916 4180
imp 4163 4181
imp 3897 4182
spec 3946 519 3968
spec 4183 364 4184
mp 3694 4185 4010
spec 92 1562 1185
mp 4158 4186 4187
subst 3916 5 364 1185 1185
mp 4153 4188 4189
mp 4141 4190 1185
mp 4120 4126 4191
intro 4192
mp 3529 4119 4193
= 127 1
imp 4195 89
imp 3655 4196
spec 189 112 1185
spec 4197 519 4198
mp 3817 4199 1185
= 1615 3778
imp 4201 89
all 4202
imp 4203 89
+ 3783 512
= 1512 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4204 4210
imp 4211 89
= 127 690
imp 4178 4213
imp 3847 4214
imp 4163 4215
imp 3901 4216
= 1615 1630
imp 4218 89
all 4219
imp 4220 89
* 925 1713
s 4222
= 7 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 5
= 1737 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
= 364 5
imp 1746 4237
imp 4236 4238
imp 1638 4239
imp 4221 4240
all 4241
spec 3967 112 1185
spec 4242 519 4243
spec 4217 364 4244
mp 3893 4245 4029
mp 4158 4246 4187
subst 3847 1 364 1185 1185
mp 4212 4247 4248
mp 4141 4249 1185
mp 4050 4200 4250
intro 4251
mp 776 4194 4252
mp 4035 4253 1185
mp 3796 4254 1185
subst 3916 5 1 4255 1185
mp 2086 4030 4256
mp 3791 4257 1185
intro 4258
mp 3796 1185 1185
intro 4260
intro 4261
mp 3798 1185 4262
intro 4263
dne 4264
mp 3796 4259 4265
intro 4266
mp 3791 1185 1185
intro 4268
intro 4269
mp 3798 1185 4270
intro 4271
dne 4272
mp 3791 4267 4273
intro 4274
mp 3799 4275 1185
mp 838 1185 4276
intro 4277
gen 4278
mp 3801 3889 4279
intro 4280
dne 4281
intro 4282
mp 780 1185 1185
intro 4284
intro 4285
mp 3483 1185 4286
intro 4287
dne 4288
mp 780 4283 4289
intro 4290
mp 2047 1185 1185
intro 4292
intro 4293
mp 3483 1185 4294
intro 4295
dne 4296
mp 2047 4291 4297
intro 4298
mp 3484 4299 1185
mp 2063 1185 4300
intro 4301
gen 4302
mp 3486 3776 4303
intro 4304
dne 4305
intro 4306
intro 4307
intro 4308
intro 4309
gen 4310
gen 4311
gen 4312
mp 1002 3742 4313
intro 4314
intro 4315
intro 4316
intro 4317
intro 4318
gen 4319
gen 4320
gen 4321
gen 4322
gen 4323
gen 4324
gen 4325
mp 1016 3482 4326
intro 4327
mp 900 1185 1185
intro 4329
intro 4330
mp 902 1185 4331
intro 4332
dne 4333
mp 899 4334 1185
mp 894 1185 1185
intro 4336
intro 4337
mp 896 1185 4338
intro 4339
dne 4340
mp 893 4341 1185
subst 842 1 17 4342 2008
subst 2411 1 5 4335 4343
mp 37 1185 4344
intro 4345
mp 898 1185 1185
intro 4347
intro 4348
mp 902 1185 4349
intro 4350
dne 4351
mp 774 4352 1185
subst 2411 1 112 4353 4343
mp 888 1185 4354
intro 4355
dne 4356
mp 37 1185 4357
intro 4358
mp 899 4346 4359
intro 4360
dne 4361
mp 37 1185 4362
intro 4363
mp 892 1185 1185
intro 4365
intro 4366
mp 896 1185 4367
intro 4368
dne 4369
mp 890 4370 1185
subst 842 1 5 4335 2008
subst 1859 1 112 4371 4372
mp 869 1185 4373
intro 4374
dne 4375
mp 37 1185 4376
intro 4377
subst 839 5 127 1185 2463
subst 2411 127 5 4379 1185
mp 37 1185 4380
intro 4381
mp 899 4378 4382
intro 4383
dne 4384
mp 37 1185 4385
intro 4386
mp 893 4364 4387
intro 4388
dne 4389
intro 4390
intro 4391
intro 4392
intro 4393
gen 4394
gen 4395
gen 4396
gen 4397
gen 4398
mp 912 4328 4399
intro 4400
mp 872 1185 1185
intro 4402
intro 4403
mp 874 1185 4404
intro 4405
dne 4406
mp 871 4407 1185
subst 842 1 5 4408 2008
spec 1862 112 1863
mp 866 4410 1185
mp 871 4411 1185
subst 1239 5 1 4409 4412
mp 879 1185 4413
intro 4414
mp 870 1185 1185
intro 4416
intro 4417
mp 874 1185 4418
intro 4419
dne 4420
mp 869 4421 1185
subst 842 1 17 4422 2008
spec 2414 112 2415
mp 862 4424 1185
subst 891 17 112 1185 2668
subst 1859 112 17 4426 1185
mp 867 1185 4427
intro 4428
mp 889 4425 4429
subst 1239 17 1 4423 4430
mp 879 1185 4431
intro 4432
mp 871 4415 4433
intro 4434
dne 4435
intro 4436
intro 4437
intro 4438
intro 4439
gen 4440
gen 4441
gen 4442
gen 4443
mp 887 4401 4444
intro 4445
imp 1274 3497
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 379 4454
all 4455
imp 2062 3877
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 325 4461
imp 511 4462
all 4463
all 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4456 4471
imp 808 774
imp 4473 813
imp 4474 89
imp 4475 89
imp 807 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 379 4484
all 4485
imp 2918 809
imp 4487 2923
imp 4488 89
imp 4489 89
imp 3302 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 325 4495
imp 511 4496
all 4497
all 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4486 4505
all 4506
imp 2062 781
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 379 4515
all 4516
imp 325 3769
imp 511 4518
all 4519
all 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4517 4527
all 4528
all 4529
= 1512 765
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 763 4535
imp 4536 89
imp 4537 781
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 379 4545
all 4546
imp 3404 816
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 325 4552
imp 511 4553
all 4554
all 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4547 4562
all 4563
all 4564
all 4565
spec 836 127 1185
spec 4566 112 4567
spec 4530 17 4568
spec 4507 5 4569
spec 4472 1 4570
imp 528 89
all 4572
imp 699 89
all 4574
imp 4575 89
= 723 318
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 307 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
all 4586
spec 335 364 1185
spec 4587 127 4588
spec 4576 1 4589
imp 3757 3497
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 3533 89
all 4599
imp 4036 773
imp 4037 842
imp 4602 89
imp 4601 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4050 839
imp 4051 842
imp 4610 89
imp 4609 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
all 4616
spec 852 1 1185
spec 851 127 4618
spec 4617 112 4619
spec 4608 1 4620
* 563 723
s 4622
= 7 4623
imp 4624 89
all 4625
imp 4626 89
* 1 4623
+ 4628 5
= 798 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4627 4634
imp 4635 89
imp 4636 816
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
spec 4642 1 1185
imp 2361 4599
imp 4646 89
spec 4593 5 1185
mp 2361 1185 1185
mp 3533 4649 1185
intro 4650
mp 4647 4648 4651
intro 4652
mp 4595 4645 4653
intro 4654
mp 4644 1185 4655
intro 4656
gen 4657
mp 4600 4621 4658
intro 4659
dne 4660
mp 4598 1185 4661
intro 4662
gen 4663
mp 4573 4590 4664
intro 4665
dne 4666
intro 4667
gen 4668
mp 791 4571 4669
gen 4670
gen 4671
gen 4672
gen 4673
gen 4674
mp 858 4446 4675
intro 4676
imp 2063 89
imp 2063 842
= 1 1
imp 4678 4680
imp 4681 89
imp 4679 4682
imp 4683 89
spec 847 1 1185
mp 2063 1185 1185
intro 4686
dne 4687
intro 4688
mp 4679 1185 4689
intro 2008
mp 4681 4690 4691
intro 4692
mp 4684 4685 4693
intro 4694
mp 849 1185 4695
intro 4696
= 5 5
imp 2063 4698
imp 4678 104
imp 4700 89
imp 4699 4701
imp 4702 89
spec 847 5 1185
intro 2463
mp 4699 1185 4705
mp 4700 4706 4689
intro 4707
mp 4703 4704 4708
intro 4709
mp 849 1185 4710
intro 4711
mp 4678 4697 4712
intro 4713
dne 4714
gen 4715
gen 4716
gen 4717
gen 4718
mp 853 4677 4719
intro 4720
= 7 168
imp 4722 89
all 4723
imp 4724 89
imp 4725 789
all 4726
imp 916 822
all 4728
all 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4727 4736
imp 832 4737
all 4738
imp 970 978
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 2542 4747
all 4748
imp 325 4451
imp 2591 4750
all 4751
all 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4749 4759
ind 832
= 0 318
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 307 4766
imp 4767 89
imp 4768 786
imp 2591 4769
all 4770
all 4771
imp 4772 89
all 4773
imp 4774 89
spec 4757 0 1185
* 168 0
s 4777
= 7 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 5
= 0 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
imp 4791 4744
imp 2591 4792
all 4793
all 4794
spec 4773 0 1185
= 2 17
imp 4797 89
all 4798
imp 4799 89
= 665 0
imp 4801 89
all 4802
imp 4803 89
imp 97 1203
imp 4804 4805
spec 1216 0 1217
spec 4806 5 4807
mp 2591 4808 1185
spec 97 5 1185
mp 4800 4809 4810
mp 1190 1191 4811
intro 4812
dne 4813
intro 4814
intro 4815
gen 4816
gen 4817
mp 4795 4796 4818
intro 4819
mp 4775 4776 4820
intro 4821
intro 4822
mp 4760 4761 4823
imp 287 4454
spec 4825 1 1185
= 25 168
imp 4827 89
all 4828
imp 4829 89
imp 121 186
imp 740 4831
spec 2596 5 2597
spec 4832 6 4833
mp 379 4834 1185
spec 102 5 1185
mp 4830 4835 4836
mp 4725 4826 4837
intro 4838
gen 4839
mp 791 1185 4840
imp 933 4462
all 4842
all 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 2918 4059
imp 4851 2923
imp 4852 89
imp 4853 89
imp 3302 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 325 4859
imp 1566 4860
all 4861
all 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
* 563 690
s 4870
= 7 4871
imp 4872 89
all 4873
imp 4874 89
* 1 4871
+ 4876 5
= 723 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4875 4882
imp 4883 89
imp 4884 3497
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
= 665 283
imp 4892 89
all 4893
imp 4894 89
imp 821 89
all 4896
imp 4897 89
imp 920 4898
spec 4899 17 1185
spec 92 168 1185
mp 4895 4900 4901
imp 2941 4081
imp 4903 2945
imp 4904 89
imp 4905 89
imp 2111 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 325 4911
imp 1556 4912
all 4913
all 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 528 325
imp 1469 4922
all 4923
all 4924
imp 4925 89
imp 1465 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
* 1562 5
s 4934
= 665 4935
imp 4936 89
all 4937
imp 4938 89
* 1 4935
+ 4940 112
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4939 4946
imp 4947 89
imp 1666 700
all 4949
all 4950
imp 4951 89
imp 4948 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 683 1439
all 4961
all 4962
imp 4963 89
imp 679 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
all 4972
= 798 692
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 689 4978
imp 4979 89
imp 4980 325
imp 683 4981
all 4982
all 4983
imp 4984 89
imp 679 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
all 4993
all 4994
spec 715 17 1185
spec 4995 5 4996
spec 4973 112 4997
spec 4960 1 4998
imp 2964 4101
imp 5000 2968
imp 5001 89
imp 5002 89
imp 3869 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 325 5008
imp 1593 5009
all 5010
all 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
= 1 1512
= 5 1357
imp 5019 5020
imp 5019 89
imp 5022 104
imp 5023 89
imp 5021 5024
imp 5025 89
imp 5026 89
imp 3961 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 325 5032
imp 1638 5033
all 5034
all 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 1576 5008
imp 1593 5043
all 5044
all 5045
imp 5046 89
all 5047
imp 5048 89
spec 5040 5 1185
spec 5047 1 1185
* 561 1713
s 5052
= 7 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 5
= 1737 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
imp 5066 5003
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 772 5071
imp 2032 5072
imp 732 5032
imp 1680 5074
all 5075
spec 5076 5 1185
spec 5073 1 5077
mp 1469 5078 1185
imp 732 1151
imp 1680 5080
all 5081
all 5082
imp 948 528
imp 1706 5084
all 5085
all 5086
imp 624 772
imp 2032 5088
imp 5087 5089
imp 1497 699
imp 2144 5091
all 5092
all 5093
imp 1151 732
imp 1680 5095
imp 5094 5096
all 5097
imp 1695 732
imp 511 5099
all 5100
all 5101
imp 528 948
imp 740 5103
imp 5102 5104
all 5105
all 5106
imp 1722 1352
imp 511 5108
all 5109
all 5110
imp 1782 1497
imp 740 5112
imp 5111 5113
all 5114
all 5115
all 5116
imp 1746 528
imp 511 5118
all 5119
all 5120
imp 747 1695
imp 740 5122
imp 5121 5123
all 5124
all 5125
all 5126
all 5127
= 1762 725
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 722 5133
imp 5134 89
imp 5135 528
imp 511 5136
all 5137
all 5138
= 1713 521
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 518 5144
imp 5145 89
imp 747 5146
imp 740 5147
imp 5139 5148
all 5149
all 5150
all 5151
all 5152
all 5153
spec 756 512 1185
spec 5154 364 5155
spec 5128 112 5156
spec 5117 17 5157
spec 5107 519 5158
spec 5098 5 5159
spec 5090 1 5160
mp 5083 5161 1185
mp 1469 5162 1185
mp 325 5163 1185
mp 528 5079 5164
intro 5165
mp 1469 5166 2266
mp 4911 1185 5167
intro 5168
imp 2964 4094
imp 2966 1859
imp 5171 89
imp 5170 5172
imp 5173 89
imp 5174 89
imp 1746 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
* 1630 1713
s 5181
= 7 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 5
= 1737 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
imp 5195 5003
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
* 1548 112
s 5201
= 7 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 5
= 127 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
= 1543 5202
imp 5216 89
all 5217
imp 5218 89
+ 5207 364
= 127 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
* 1585 127
s 5228
= 1615 5229
imp 5230 89
all 5231
imp 5232 89
* 1 5229
+ 5234 512
= 364 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5233 5240
imp 5241 89
= 7 5229
imp 5243 89
all 5244
imp 5245 89
+ 5234 5
= 364 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5246 5252
imp 5253 89
imp 5254 4121
imp 5242 5255
* 1630 364
s 5257
= 169 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 17
= 512 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
= 7 5258
imp 5272 89
all 5273
imp 5274 89
+ 5263 5
= 512 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5275 5281
imp 5282 89
imp 5283 104
imp 5271 5284
all 5285
spec 1979 519 2000
spec 5286 127 5287
spec 5256 1 5288
mp 5227 5289 1185
subst 1171 5 519 1185 1185
mp 5215 5290 5291
subst 5200 127 1 5292 1185
subst 5180 519 5 2464 5293
mp 4911 1185 5294
intro 5295
mp 2024 5169 5296
intro 5297
dne 5298
intro 5299
intro 5300
gen 5301
gen 5302
mp 4915 5051 5303
intro 5304
mp 5049 5050 5305
intro 5306
intro 5307
mp 4925 1185 1185
intro 5309
intro 5310
mp 4927 1185 5311
intro 5312
dne 5313
mp 4925 5308 5314
intro 5315
mp 1465 1185 1185
intro 5317
intro 5318
mp 4927 1185 5319
intro 5320
dne 5321
mp 1465 5316 5322
intro 5323
mp 4928 5324 1185
mp 5042 1185 5325
intro 5326
gen 5327
mp 4930 1185 5328
intro 5329
dne 5330
mp 5018 1185 5331
intro 5332
gen 5333
mp 4933 4999 5334
intro 5335
dne 5336
mp 4921 1185 5337
intro 5338
gen 5339
mp 4891 4902 5340
intro 5341
dne 5342
mp 4869 1185 5343
intro 5344
gen 5345
mp 827 1185 5346
intro 5347
dne 5348
mp 4850 1185 5349
intro 5350
gen 5351
mp 830 4841 5352
intro 5353
dne 5354
intro 5355
intro 5356
gen 5357
mp 4739 4824 5358
gen 5359
gen 5360
gen 5361
gen 5362
mp 837 4721 5363
intro 5364
imp 772 89
all 5366
imp 732 89
all 5368
imp 5369 89
= 798 318
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 307 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
all 5380
spec 335 512 1185
spec 5381 364 5382
spec 5370 5 5383
= 169 384
imp 5385 89
all 5386
imp 5387 89
+ 1130 17
= 512 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5388 5394
imp 5395 89
* 561 512
s 5397
= 169 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 17
= 519 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
= 7 5398
imp 5412 89
all 5413
imp 5414 89
+ 5403 5
= 519 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 104
imp 5411 5424
* 563 519
s 5426
= 169 5427
imp 5428 89
all 5429
imp 5430 89
* 1 5427
+ 5432 17
= 690 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5431 5438
imp 5439 89
= 7 5427
imp 5441 89
all 5442
imp 5443 89
+ 5432 5
= 690 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5452 104
imp 5440 5453
all 5454
imp 1274 104
imp 3813 5456
all 5457
all 5458
= 798 462
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 460 5464
imp 5465 89
= 798 617
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 616 5471
imp 5472 89
imp 5473 104
imp 5466 5474
all 5475
all 5476
all 5477
spec 630 364 1185
spec 5478 127 5479
spec 5459 17 5480
spec 5455 1 5481
spec 5425 5 5482
= 562 364
imp 5484 89
all 5485
imp 5486 89
imp 3757 5423
imp 5487 5488
imp 948 699
imp 683 5490
all 5491
spec 5492 17 1185
spec 5489 1 5493
mp 1121 5494 1185
mp 772 5495 1185
mp 1138 5483 5496
mp 5396 5497 1185
subst 3757 1 5 5498 1185
mp 2361 1185 5499
intro 5500
gen 5501
mp 5367 5384 5502
intro 5503
dne 5504
intro 5505
intro 5506
intro 5507
gen 5508
gen 5509
gen 5510
gen 5511
gen 5512
gen 5513
gen 5514
mp 757 5365 5515
intro 5516
imp 363 268
imp 229 5518
all 5519
+ 364 17
+ 5521 1
= 5522 5
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5520 5527
imp 5528 89
imp 5529 89
imp 229 5530
imp 5531 89
imp 5532 89
all 5533
+ 512 112
+ 5535 1
= 5536 5
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 271 5541
imp 5542 89
imp 5543 89
imp 229 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
spec 281 113 1185
spec 5549 5 5550
= 562 1425
imp 5552 89
all 5553
imp 5554 89
+ 1430 127
= 17 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5555 5561
imp 5562 89
imp 5563 1443
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 699 650
imp 683 5572
all 5573
all 5574
imp 5575 89
all 5576
imp 3514 268
imp 229 5578
all 5579
= 3054 5
imp 5581 89
all 5582
imp 5583 89
imp 732 650
imp 1259 5585
all 5586
all 5587
imp 5588 89
all 5589
imp 5590 89
imp 5584 5591
imp 5580 5592
imp 229 5593
imp 948 650
imp 511 5595
all 5596
all 5597
imp 5598 89
all 5599
imp 5600 89
imp 3063 5601
imp 271 5602
imp 229 5603
all 5604
= 3098 5
imp 5606 89
all 5607
imp 5608 89
imp 2166 650
imp 511 5610
all 5611
all 5612
imp 5613 89
all 5614
imp 5615 89
imp 5609 5616
imp 271 5617
imp 229 5618
all 5619
all 5620
spec 663 127 1185
spec 5621 112 5622
spec 5605 17 5623
spec 5594 1 5624
mp 229 5625 1185
mp 5520 5626 1185
= 3519 5521
imp 5628 89
all 5629
imp 5630 89
= 3054 5535
imp 5632 89
all 5633
imp 5634 89
imp 5540 5584
imp 5635 5636
= 3059 17
imp 5638 89
all 5639
imp 5640 89
imp 108 3063
imp 5641 5642
all 5643
+ 127 5
spec 125 127 1185
spec 5644 5645 5646
spec 5637 1 5647
= 5645 5645
spec 5629 5 1185
refl 5645
law 5651
mp 5649 5650 5652
intro 5653
mp 5631 5648 5654
mp 5526 5655 1185
mp 3570 5627 5656
= 1543 1452
imp 5658 89
all 5659
imp 5660 89
+ 1457 364
= 17 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5661 5667
imp 5668 89
imp 5669 1474
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
* 563 112
s 5678
= 562 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 127
= 5 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
= 127 1144
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 1142 5697
imp 5698 89
= 112 1144
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 1142 5704
imp 5705 89
imp 5699 5706
imp 1259 5707
all 5708
all 5709
imp 5710 89
imp 5692 5711
imp 5712 89
imp 5713 89
all 5714
imp 3514 416
imp 229 5716
all 5717
= 8 512
imp 5719 89
all 5720
imp 5721 89
imp 5722 497
imp 229 5723
all 5724
= 169 3130
imp 5726 89
all 5727
imp 5728 89
+ 3135 17
= 5 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5729 5735
imp 5736 89
= 364 521
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 518 5742
imp 5743 89
imp 5744 535
imp 1469 5745
all 5746
all 5747
imp 5748 89
imp 5737 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 264 5754
imp 5725 5755
imp 493 5756
imp 264 368
imp 229 5758
all 5759
= 5 5389
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5388 5765
imp 5766 89
= 512 692
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 689 5772
imp 5773 89
= 112 692
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 689 5779
imp 5780 89
imp 5774 5781
imp 511 5782
all 5783
all 5784
imp 5785 89
imp 5767 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 363 5791
imp 5760 5792
imp 359 5793
all 5794
spec 551 1 1185
spec 550 5 5796
spec 5795 112 5797
spec 5757 17 5798
mp 225 5799 1185
mp 5718 5800 1185
= 5536 17
imp 5802 89
all 5803
imp 5804 89
= 113 5535
imp 5806 89
all 5807
imp 5808 89
+ 519 127
= 128 5810
imp 5811 89
all 5812
imp 5813 89
+ 5810 1
= 5815 5
imp 5816 89
all 5817
imp 5818 89
imp 5819 635
imp 5814 5820
= 3519 17
imp 5822 89
all 5823
imp 5824 89
imp 108 3570
imp 5825 5826
all 5827
spec 125 17 1185
spec 5828 5521 5829
spec 5821 5 5830
+ 17 364
= 5832 5521
spec 5807 364 1185
+ 1 112
= 113 5835
spec 15 17 1185
spec 5836 364 5837
mp 5833 5834 5838
intro 5839
mp 5809 5831 5840
mp 5805 5841 1185
mp 117 5801 5842
= 1615 4935
imp 5844 89
all 5845
imp 5846 89
+ 4940 512
= 17 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5847 5853
imp 5854 89
imp 1666 1498
all 5856
all 5857
imp 5858 89
imp 5855 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
spec 5865 1 1185
imp 732 5706
imp 1259 5869
all 5870
all 5871
imp 5872 89
imp 5692 5873
imp 5874 89
spec 5672 17 1185
mp 5692 1185 1185
= 364 963
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 961 5882
imp 5883 89
= 127 963
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 961 5889
imp 5890 89
imp 5884 5891
imp 1660 5892
= 364 692
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 689 5898
imp 5899 89
imp 5774 5900
imp 1666 5901
all 5902
spec 5903 5 1185
spec 5893 1 5904
mp 1259 5905 1185
imp 807 5884
imp 1660 5907
imp 1497 5774
imp 1666 5909
all 5910
spec 5911 5 1185
spec 5908 1 5912
mp 1259 5913 1185
mp 732 5914 1185
mp 5699 5906 5915
intro 5916
intro 5917
gen 5918
gen 5919
mp 5872 5877 5920
intro 5921
mp 5875 5876 5922
intro 5923
mp 5674 5868 5924
intro 5925
intro 5926
mp 5710 1185 1185
intro 5928
intro 5929
mp 5712 1185 5930
intro 5931
dne 5932
mp 5710 5927 5933
intro 5934
intro 5877
intro 5936
mp 5712 1185 5937
intro 5938
dne 5939
mp 5692 5935 5940
intro 5941
mp 5713 5942 1185
mp 5867 1185 5943
intro 5944
gen 5945
mp 5715 5843 5946
intro 5947
dne 5948
mp 5677 1185 5949
intro 5950
gen 5951
mp 5577 5657 5952
intro 5953
dne 5954
intro 5955
mp 5526 1185 1185
intro 5957
intro 5958
mp 5528 1185 5959
intro 5960
dne 5961
mp 5526 5956 5962
intro 5963
mp 5520 1185 1185
intro 5965
intro 5966
mp 5528 1185 5967
intro 5968
dne 5969
mp 5520 5964 5970
intro 5971
mp 5529 1185 1185
intro 5973
intro 5974
mp 5531 1185 5975
intro 5976
dne 5977
mp 5529 5972 5978
intro 5979
mp 229 1185 1185
intro 5981
intro 5982
mp 5531 1185 5983
intro 5984
dne 5985
mp 229 5980 5986
intro 5987
mp 5532 5988 1185
mp 5571 1185 5989
intro 5990
gen 5991
mp 5534 5551 5992
intro 5993
dne 5994
gen 5995
gen 5996
gen 5997
gen 5998
mp 716 5517 5999
intro 6000
imp 699 5706
imp 1125 6002
all 6003
all 6004
imp 6005 89
all 6006
imp 6007 89
imp 264 6008
all 6009
spec 6009 5 1185
mp 1195 6011 1410
intro 6012
imp 2702 6002
all 6014
all 6015
imp 6016 89
all 6017
imp 6018 89
imp 423 6019
imp 6009 6020
all 6021
imp 2591 651
all 6023
all 6024
imp 6025 89
all 6026
imp 6027 89
imp 4800 6028
ind 6009
imp 1151 4768
imp 2591 6031
all 6032
all 6033
spec 6026 0 1185
mp 6034 6035 4818
intro 6036
intro 6037
mp 6029 6030 6038
mp 264 1185 1185
imp 732 535
imp 916 6041
all 6042
all 6043
imp 6044 89
all 6045
imp 6046 89
imp 970 89
all 6048
spec 4576 5 4589
imp 948 5781
imp 933 6051
all 6052
all 6053
imp 6054 89
all 6055
imp 6056 89
= 169 2124
imp 6058 89
all 6059
imp 6060 89
+ 2129 17
= 5 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6061 6067
imp 6068 89
imp 5900 5781
imp 683 6070
all 6071
all 6072
imp 6073 89
imp 6069 6074
imp 6075 89
imp 6076 89
all 6077
= 59 512
imp 6079 89
all 6080
imp 6081 89
imp 3514 6082
imp 229 6083
all 6084
* 563 512
s 6086
= 169 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 17
= 5 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
= 512 725
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 722 6105
imp 6106 89
= 112 725
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 722 6112
imp 6113 89
imp 6107 6114
imp 1259 6115
all 6116
all 6117
imp 6118 89
imp 6100 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 3514 6124
imp 6085 6125
imp 2603 6126
= 216 512
imp 6128 89
all 6129
imp 6130 89
= 59 519
imp 6132 89
all 6133
imp 6134 89
imp 264 6135
imp 229 6136
all 6137
= 5 2354
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 2353 6143
imp 6144 89
= 519 941
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 939 6150
imp 6151 89
= 112 941
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 939 6157
imp 6158 89
imp 6152 6159
imp 511 6160
all 6161
all 6162
imp 6163 89
imp 6145 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 5722 6169
imp 6138 6170
imp 6131 6171
all 6172
imp 3316 535
imp 511 6174
all 6175
all 6176
imp 6177 89
imp 507 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 264 6183
imp 500 6184
imp 493 6185
all 6186
all 6187
spec 551 5 1185
spec 6188 112 6189
spec 6173 17 6190
spec 6127 1 6191
mp 359 6192 1185
= 8 519
imp 6194 89
all 6195
imp 6196 89
imp 6197 6082
imp 229 6198
spec 6199 1 1185
mp 229 6200 1185
= 128 512
imp 6202 89
all 6203
imp 6204 89
= 25 364
imp 6206 89
all 6207
imp 6208 89
imp 3570 108
imp 6209 6210
spec 125 1 1185
spec 124 112 6212
spec 6211 364 6213
mp 363 6214 1185
mp 6205 6215 1185
mp 5722 6201 6216
intro 6217
intro 6218
gen 6219
mp 371 6193 6220
= 3059 127
imp 6222 89
all 6223
imp 6224 89
imp 5609 108
imp 2261 6226
spec 124 512 6212
spec 6227 112 6228
* 561 519
s 6230
= 7 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 5
= 690 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
= 8 690
imp 6245 89
all 6246
imp 6247 89
imp 6244 6248
= 8 723
imp 6250 89
all 6251
imp 6252 89
imp 732 6253
all 6254
= 8 798
imp 6256 89
all 6257
imp 6258 89
imp 5377 6259
all 6260
all 6261
spec 556 512 1185
spec 6262 364 6263
spec 6255 17 6264
spec 6249 1 6265
mp 970 6266 1185
mp 6197 6229 6267
mp 6225 6268 1185
mp 363 6221 6269
imp 1497 6114
imp 1566 6271
all 6272
all 6273
imp 6274 89
all 6275
imp 6276 89
spec 6275 1 1185
= 512 1267
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 1265 6283
imp 6284 89
= 127 1267
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 1265 6290
imp 6291 89
imp 6285 6292
imp 1255 6293
= 364 941
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 939 6299
imp 6300 89
imp 6152 6301
imp 1469 6302
all 6303
spec 6304 5 1185
spec 6294 1 6305
mp 683 6306 1185
imp 2062 6285
imp 1255 6308
imp 1695 6152
imp 1469 6310
all 6311
spec 6312 5 1185
spec 6309 1 6313
mp 683 6314 1185
mp 948 6315 1185
mp 5900 6307 6316
intro 6317
spec 1862 364 1863
spec 1869 364 1870
mp 933 6320 1185
mp 3527 6319 6321
mp 3529 6322 1185
mp 683 6318 6323
mp 5781 1185 6324
intro 6325
* 6 690
s 6327
= 169 6328
imp 6329 89
all 6330
imp 6331 89
* 1 6328
+ 6333 17
= 127 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
subst 839 5 364 1185 2463
= 7 3575
imp 6343 89
all 6344
imp 6345 89
+ 3580 5
= 798 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6346 6352
imp 6353 89
* 1562 690
s 6355
= 7 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 5
= 127 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
= 1543 3598
imp 6370 89
all 6371
imp 6372 89
+ 3603 364
= 1357 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6373 6379
imp 6380 89
imp 3611 4195
imp 6381 6382
= 169 4128
imp 6384 89
all 6385
imp 6386 89
+ 4133 17
= 1512 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6387 6393
imp 6394 89
= 7 4128
imp 6396 89
all 6397
imp 6398 89
+ 4133 5
= 1512 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
imp 6407 104
imp 6395 6408
all 6409
= 169 2098
imp 6411 89
all 6412
imp 6413 89
+ 2103 17
= 1713 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6414 6420
imp 6421 89
imp 2111 104
imp 6422 6423
all 6424
all 6425
= 1737 462
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 460 6431
imp 6432 89
= 1737 617
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 616 6438
imp 6439 89
imp 6440 104
imp 6433 6441
all 6442
all 6443
all 6444
spec 630 723 1185
spec 6445 690 6446
spec 6426 364 6447
spec 6410 112 6448
spec 6383 1 6449
mp 3588 6450 1185
mp 6354 6451 1185
subst 6369 112 1 6452 1185
intro 6453
= 169 2271
imp 6455 89
all 6456
imp 6457 89
+ 2276 17
= 1357 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6458 6464
imp 6465 89
refl 364
law 6467
subst 3490 364 5 6342 6468
subst 6466 5 364 6469 1185
mp 6354 6454 6470
subst 6341 364 5 6342 6471
mp 5781 1185 6472
intro 6473
mp 3529 6326 6474
intro 6475
dne 6476
intro 6477
intro 6478
gen 6479
gen 6480
mp 6054 6278 6481
intro 6482
intro 6483
mp 6073 1185 1185
intro 6485
intro 6486
mp 6075 1185 6487
intro 6488
dne 6489
mp 6073 6484 6490
intro 6491
mp 6069 1185 1185
intro 6493
intro 6494
mp 6075 1185 6495
intro 6496
dne 6497
mp 6069 6492 6498
intro 6499
mp 6076 6500 1185
mp 6277 1185 6501
intro 6502
gen 6503
mp 6078 6270 6504
intro 6505
dne 6506
mp 6057 1185 6507
intro 6508
gen 6509
mp 6049 6050 6510
intro 6511
dne 6512
mp 6047 1185 6513
intro 6514
gen 6515
mp 6007 6040 6516
intro 6517
dne 6518
intro 6519
imp 186 108
imp 4830 6521
spec 124 193 6212
spec 6522 17 6523
spec 102 1 1185
mp 102 6524 6525
mp 423 6526 1185
mp 264 6520 6527
intro 6528
intro 6529
gen 6530
mp 6022 6039 6531
mp 6010 6013 6532
intro 6533
intro 6534
intro 6535
gen 6536
gen 6537
gen 6538
gen 6539
mp 664 6001 6540
intro 6541
+ 470 5
= 6543 364
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 616 6548
imp 6549 89
+ 470 17
= 6551 364
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 460 6556
imp 6557 89
= 665 2124
imp 6559 89
all 6560
imp 6561 89
* 2124 1
+ 6563 112
= 6564 512
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6562 6569
imp 6570 89
+ 6563 5
= 6572 512
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 2128 6577
imp 6578 89
imp 6579 1859
imp 6571 6580
* 6087 1
+ 6582 17
= 6583 519
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6091 6588
imp 6589 89
= 7 6087
imp 6591 89
all 6592
imp 6593 89
+ 6582 5
= 6595 519
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 6601 89
imp 6602 104
imp 6590 6603
all 6604
= 587 690
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 586 6610
imp 6611 89
= 289 690
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 287 6617
imp 6618 89
imp 6619 104
imp 6612 6620
all 6621
all 6622
spec 606 127 1185
spec 6623 302 6624
spec 6605 5 6625
spec 6581 1 6626
imp 2137 6579
* 514 1
+ 6629 5
= 6630 519
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 518 6635
imp 6636 89
imp 528 6637
all 6638
= 690 318
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 307 6644
imp 6645 89
= 309 690
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 307 6651
imp 6652 89
imp 6646 6653
all 6654
all 6655
spec 611 127 1185
spec 6656 112 6657
spec 6639 17 6658
spec 6628 5 6659
mp 469 6660 1185
mp 6558 6627 6661
spec 6628 1 6659
mp 624 6663 1185
mp 6550 6662 6664
intro 6665
intro 6666
gen 6667
gen 6668
gen 6669
gen 6670
gen 6671
mp 631 6542 6672
intro 6673
mp 307 1185 1185
intro 6675
intro 6676
mp 324 1185 6677
intro 6678
dne 6679
mp 307 1185 6680
mp 322 1185 1185
intro 6682
intro 6683
mp 324 1185 6684
intro 6685
dne 6686
spec 6553 1 1185
* 428 5
+ 6689 17
= 6690 1
refl 127
law 6692
subst 773 127 318 1185 6693
= 6690 42
= 470 461
spec 66 303 1185
spec 6696 1 6697
refl 309
law 6699
subst 6695 308 317 6698 6700
subst 6691 318 127 6694 6701
mp 310 6688 6702
intro 6703
mp 6555 1185 6704
intro 6705
gen 6706
mp 321 6687 6707
intro 6708
dne 6709
mp 313 6681 6710
intro 6711
intro 6712
gen 6713
gen 6714
gen 6715
gen 6716
mp 612 6674 6717
intro 6718
imp 573 89
all 6720
+ 568 17
= 569 6722
+ 1 127
= 6724 5835
imp 6725 838
+ 1 364
= 6727 13
imp 6728 4237
all 6729
spec 46 112 1185
spec 6730 17 6731
spec 6726 568 6732
* 563 17
+ 6734 127
= 6735 1
= 512 1
* 563 1
+ 6738 112
+ 6734 112
= 6739 6740
imp 264 1859
imp 121 6742
spec 214 5 1185
spec 6743 1 6744
= 562 925
imp 6746 89
all 6747
imp 6748 89
+ 1424 112
= 6750 512
+ 6738 127
= 6752 512
imp 6753 204
imp 6751 6754
imp 6749 6755
= 1543 1562
imp 6757 89
all 6758
imp 6759 89
+ 1451 127
= 6761 519
* 925 1
+ 6763 364
= 6764 519
imp 6765 204
imp 6762 6766
imp 6760 6767
all 6768
= 1615 1548
imp 6770 89
all 6771
imp 6772 89
+ 4934 364
= 6774 690
* 1562 1
+ 6776 17
= 6777 690
imp 6778 204
imp 6775 6779
imp 6773 6780
all 6781
all 6782
= 562 1585
imp 6784 89
all 6785
imp 6786 89
* 1548 5
+ 6788 112
= 6789 723
* 1548 1
+ 6791 17
= 6792 723
imp 6793 204
imp 6790 6794
imp 6787 6795
all 6796
all 6797
all 6798
= 569 798
= 572 798
imp 6801 204
imp 6800 6802
imp 567 6803
all 6804
all 6805
all 6806
all 6807
spec 581 364 1185
spec 6808 127 6809
spec 6799 17 6810
spec 6783 112 6811
spec 6769 1 6812
spec 6756 5 6813
mp 2764 6814 1185
mp 573 6815 1185
mp 570 6816 1185
mp 108 6745 6817
= 6735 512
= 6739 512
imp 6820 264
imp 6819 6821
imp 3038 6822
+ 1451 364
= 6824 519
+ 6763 127
= 6826 519
imp 6827 204
imp 6825 6828
imp 3042 6829
all 6830
= 1644 1548
imp 6832 89
all 6833
imp 6834 89
+ 4934 512
= 6836 690
imp 6837 6779
imp 6835 6838
all 6839
all 6840
spec 6799 112 6810
spec 6841 17 6842
spec 6831 5 6843
spec 6823 1 6844
mp 567 6845 1185
mp 570 6846 1185
mp 573 6847 1185
mp 204 6818 6848
subst 839 5 1 6849 2463
subst 842 1 5 6850 2008
refl 6722
law 6852
subst 6741 5 1 6851 6853
= 1 6750
refl 572
law 6856
subst 6855 572 364 1185 6857
subst 6737 572 6722 6854 6858
subst 6736 364 6722 6859 1185
mp 6723 6733 6860
mp 2063 1185 6861
intro 6862
gen 6863
mp 6721 1185 6864
intro 6865
dne 6866
mp 37 1185 6867
intro 6868
gen 6869
mp 590 1185 6870
intro 6871
dne 6872
intro 6873
mp 598 1185 1185
intro 6875
intro 6876
mp 600 1185 6877
intro 6878
dne 6879
mp 598 6874 6880
intro 6881
mp 287 1185 1185
intro 6883
intro 6884
mp 600 1185 6885
intro 6886
dne 6887
mp 287 6882 6888
intro 6889
mp 601 6890 1185
intro 6891
mp 591 1185 1185
intro 6893
intro 6894
mp 593 1185 6895
intro 6896
dne 6897
mp 591 6892 6898
intro 6899
mp 586 1185 1185
intro 6901
intro 6902
mp 593 1185 6903
intro 6904
dne 6905
mp 586 6900 6906
intro 6907
mp 594 6908 1185
intro 6909
intro 6910
gen 6911
gen 6912
gen 6913
gen 6914
mp 607 6719 6915
intro 6916
s 6735
+ 6918 1
= 6919 6735
imp 6920 89
all 6921
imp 6922 89
spec 181 569 1185
+ 6750 1
= 6925 6735
imp 6926 89
all 6927
imp 6928 89
= 6919 6750
imp 6930 89
all 6931
imp 6932 89
* 925 112
+ 6934 364
s 6935
+ 6936 1
* 925 17
+ 6938 127
= 6937 6939
imp 6940 89
all 6941
imp 6942 89
+ 6939 1
= 6944 5
imp 6945 89
all 6946
imp 6947 89
= 6937 5
imp 6949 89
all 6950
imp 6951 89
imp 6948 6952
imp 6943 6953
* 1562 127
+ 6955 512
s 6956
+ 6957 1
= 6958 17
imp 6959 89
all 6960
imp 6961 89
= 6958 5
imp 6963 89
all 6964
imp 6965 89
imp 108 6966
imp 6962 6967
all 6968
s 569
spec 125 6970 1185
spec 6969 572 6971
spec 6954 569 6972
+ 6734 563
+ 6974 1
= 6975 6750
imp 6976 89
all 6977
imp 6978 89
= 6919 6974
imp 6980 89
all 6981
imp 6982 89
+ 6934 925
= 6937 6984
imp 6985 89
all 6986
imp 6987 89
+ 6984 1
= 6989 5
imp 6990 89
all 6991
imp 6992 89
imp 6993 6952
imp 6988 6994
+ 568 561
spec 6969 6996 6971
spec 6995 572 6997
+ 6734 561
+ 6999 1
= 7000 6974
imp 7001 89
all 7002
imp 7003 89
= 6919 6999
imp 7005 89
all 7006
imp 7007 89
+ 6934 563
= 6937 7009
imp 7010 89
all 7011
imp 7012 89
+ 7009 1
= 7014 5
imp 7015 89
all 7016
imp 7017 89
imp 7018 6952
imp 7013 7019
+ 568 283
spec 6969 7021 6971
spec 7020 6996 7022
= 6970 7021
= 6918 1
imp 7025 6952
spec 110 6970 1185
spec 7026 7021 7027
= 1 6999
addS 568 112
law 7030
refl 7021
law 7032
subst 7029 7021 6970 7031 7033
mp 7024 7028 7034
mp 7008 7023 7035
+ 6734 1
= 7037 6734
imp 7038 89
all 7039
imp 7040 89
+ 6934 1
= 7042 6934
imp 7043 89
all 7044
imp 7045 89
+ 6934 5
= 7014 7047
imp 7048 89
all 7049
imp 7050 89
imp 3655 7051
imp 7046 7052
+ 6955 1
= 7054 6955
imp 7055 89
all 7056
imp 7057 89
+ 6955 17
+ 7059 1
+ 6955 5
= 7060 7061
imp 7062 89
all 7063
imp 7064 89
imp 108 7065
imp 7058 7066
all 7067
* 1548 364
+ 7069 1
= 7070 112
imp 7071 89
all 7072
imp 7073 89
+ 7069 17
+ 7075 1
= 7076 135
imp 7077 89
all 7078
imp 7079 89
imp 108 7080
imp 7074 7081
all 7082
all 7083
spec 144 568 1185
spec 7084 568 7085
spec 7068 283 7086
spec 7053 561 7087
spec 92 568 1185
mp 7041 7088 7089
mp 567 7090 1185
mp 7004 7036 7091
mp 6983 6998 7092
+ 1424 1
= 7094 6750
imp 7095 89
all 7096
imp 7097 89
= 6975 1424
imp 7099 89
all 7100
imp 7101 89
= 6989 6938
imp 7103 89
all 7104
imp 7105 89
+ 6938 1
= 7107 5
imp 7108 89
all 7109
imp 7110 89
imp 7111 6993
imp 7106 7112
+ 6955 1562
+ 7114 1
= 7115 17
imp 7116 89
all 7117
imp 7118 89
= 7115 5
imp 7120 89
all 7121
imp 7122 89
imp 108 7123
imp 7119 7124
all 7125
spec 125 6996 1185
spec 7126 571 7127
spec 7113 572 7128
* 563 168
+ 7130 1
= 7131 1424
imp 7132 89
all 7133
imp 7134 89
= 6975 7130
imp 7136 89
all 7137
imp 7138 89
* 925 283
= 6989 7140
imp 7141 89
all 7142
imp 7143 89
+ 7140 1
= 7145 5
imp 7146 89
all 7147
imp 7148 89
imp 7149 6993
imp 7144 7150
* 561 6
spec 7126 7152 7127
spec 7151 571 7153
= 6996 7152
= 6974 1
imp 7156 6993
spec 110 6996 1185
spec 7157 7152 7158
= 1 7130
mulS 561 5
law 7161
refl 7152
law 7163
subst 7160 7152 6996 7162 7164
mp 7155 7159 7165
mp 7139 7154 7166
= 1543 563
imp 7168 89
all 7169
imp 7170 89
= 7145 1451
imp 7172 89
all 7173
imp 7174 89
imp 1203 7175
imp 3592 7176
* 1562 17
+ 7178 1
= 7179 4934
imp 7180 89
all 7181
imp 7182 89
imp 108 7183
imp 3596 7184
all 7185
= 4154 112
imp 7187 89
all 7188
imp 7189 89
* 1548 17
+ 7191 1
= 7192 148
imp 7193 89
all 7194
imp 7195 89
imp 108 7196
imp 7190 7197
all 7198
all 7199
spec 157 561 1185
spec 7200 561 7201
spec 7186 6 7202
spec 7177 1 7203
spec 92 561 1185
mp 7171 7204 7205
mp 186 7206 1185
mp 7135 7167 7207
mp 7102 7129 7208
= 572 572
spec 7096 17 1185
mp 7210 7211 6857
intro 7212
mp 7098 7209 7213
mp 6979 7093 7214
mp 6933 6973 7215
= 572 569
= 6750 1
imp 7218 6948
spec 110 572 1185
spec 7219 569 7220
= 1 6735
refl 569
law 7223
subst 7222 569 364 1185 7224
subst 7218 364 569 7225 1185
mp 7217 7221 7226
mp 6929 7216 7227
mp 6923 6924 7228
intro 7229
imp 204 89
spec 559 1 1185
spec 558 5 7232
mp 7231 7233 1185
mp 186 7230 7234
intro 7235
dne 7236
intro 7237
intro 7238
intro 7239
gen 7240
gen 7241
gen 7242
gen 7243
gen 7244
gen 7245
mp 582 6917 7246
intro 7247
imp 842 89
spec 210 1 1185
spec 209 5 7250
imp 272 264
spec 206 5 1185
spec 7252 1 7253
mp 200 7254 1185
mp 204 7251 7255
imp 1859 121
spec 110 5 1185
spec 7257 1 7258
subst 842 1 5 1185 2008
mp 104 7259 7260
mp 108 1185 7261
intro 7262
mp 7249 7256 7263
intro 7264
gen 7265
gen 7266
mp 560 7248 7267
intro 7268
+ 5 317
= 7270 127
spec 6207 317 1185
* 5 428
+ 17 7273
= 7274 1
= 25 42
spec 15 5 1185
spec 7276 317 7277
subst 7275 318 127 6694 7278
mp 7271 7272 7279
intro 7280
mp 6209 1185 7281
intro 7282
gen 7283
mp 321 6687 7284
intro 7285
dne 7286
intro 7287
gen 7288
gen 7289
gen 7290
gen 7291
mp 557 7269 7292
intro 7293
* 1080 1
* 2124 17
s 7296
= 7295 7297
imp 7298 89
all 7299
imp 7300 89
imp 879 7301
all 7302
imp 7303 89
all 7304
imp 204 368
imp 229 7306
all 7307
* 1283 1
* 957 17
s 7310
= 7309 7311
imp 7312 89
all 7313
imp 7314 89
imp 423 7315
all 7316
imp 7317 89
all 7318
imp 7319 89
imp 7308 7320
imp 359 7321
spec 442 17 1185
spec 7322 5 7323
mp 493 7324 1185
mp 500 7325 1185
+ 2129 112
= 5 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 6562 7332
imp 7333 89
imp 699 5781
imp 683 7335
all 7336
all 7337
imp 7338 89
imp 7334 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
s 6689
* 427 364
+ 7346 17
* 7345 7347
+ 364 7348
= 7349 462
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 460 7354
imp 7355 89
* 6087 112
s 7357
* 6086 519
+ 7359 127
* 7358 7360
+ 519 7361
= 7362 521
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 518 7367
imp 7368 89
imp 528 7369
imp 511 7370
all 7371
all 7372
imp 7373 89
imp 7356 7374
imp 7375 89
s 308
* 302 127
+ 7378 5
* 7377 7379
+ 127 7380
spec 7342 7381 1185
= 25 427
imp 7383 89
all 7384
imp 7385 89
imp 121 1868
spec 175 5 1185
spec 7387 302 7388
= 128 427
imp 7390 89
all 7391
imp 7392 89
= 113 364
imp 7394 89
all 7395
imp 7396 89
imp 3570 121
imp 7397 7398
= 128 17
imp 7400 89
all 7401
imp 7402 89
imp 108 635
imp 7403 7404
all 7405
spec 125 5 1185
spec 7406 112 7407
spec 7399 302 7408
mp 866 7409 1185
* 51 127
+ 7411 1
= 7412 427
imp 7413 89
all 7414
imp 7415 89
= 128 7411
imp 7417 89
all 7418
imp 7419 89
* 51 364
= 3519 7421
imp 7422 89
all 7423
imp 7424 89
+ 7421 1
= 7426 5
imp 7427 89
all 7428
imp 7429 89
imp 7430 3570
imp 7425 7431
= 3054 17
imp 7433 89
all 7434
imp 7435 89
imp 108 5584
imp 7436 7437
all 7438
spec 125 112 1185
spec 7439 2604 7440
spec 7432 302 7441
= 112 2604
imp 4195 3570
spec 110 112 1185
spec 7444 2604 7445
= 1 7411
spec 56 112 1185
refl 2604
law 7449
subst 7447 2604 112 7448 7450
mp 7443 7446 7451
mp 7420 7442 7452
= 128 127
imp 7454 89
all 7455
imp 7456 89
= 216 283
imp 7458 89
all 7459
imp 7460 89
= 216 561
imp 7462 89
all 7463
imp 7464 89
= 7426 568
imp 7466 89
all 7467
imp 7468 89
imp 3570 7469
imp 7465 7470
= 216 563
imp 7472 89
all 7473
imp 7474 89
+ 2559 1
= 7476 1424
imp 7477 89
all 7478
imp 7479 89
imp 108 7480
imp 7475 7481
all 7482
= 7476 148
imp 7484 89
all 7485
imp 7486 89
imp 108 7487
imp 493 7488
all 7489
all 7490
spec 157 51 1185
spec 7491 168 7492
spec 7483 112 7493
spec 7471 112 7494
spec 220 17 1185
mp 7461 7495 7496
spec 92 112 1185
mp 7457 7497 7498
mp 7416 7453 7499
mp 7393 7410 7500
mp 7386 7389 7501
mp 460 1185 7502
* 1 7379
+ 7504 127
* 7505 303
+ 7506 5
= 7381 7507
spec 7351 7505 1185
s 470
* 7510 7347
+ 364 7511
* 1 7347
+ 7513 364
* 7514 428
+ 7515 17
= 7512 7516
s 6563
* 2123 512
+ 7519 5
* 7518 7520
+ 512 7521
* 1 7520
+ 7523 512
* 7524 2124
+ 7525 5
= 7522 7526
all 7527
s 6582
* 6086 17
+ 7530 5
* 7529 7531
+ 17 7532
* 1 7531
+ 7534 17
* 7535 6087
+ 7536 5
= 7533 7537
all 7538
all 7539
spec 455 302 1185
spec 7540 127 7541
spec 7528 5 7542
spec 7517 1 7543
mp 7508 7509 7544
intro 7545
mp 7353 7503 7546
intro 7547
mp 7356 1185 7548
= 6629 7361
imp 7550 89
all 7551
imp 7552 89
* 759 1
= 7554 5
imp 7555 89
all 7556
imp 7557 89
+ 690 5
= 7559 2354
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 2353 7564
imp 7565 89
imp 7558 7566
imp 2361 7567
+ 7519 112
* 7297 7569
= 169 3744
imp 7571 89
all 7572
imp 7573 89
+ 3749 17
= 723 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 7574 7580
imp 7581 89
* 3744 1
= 7583 5
imp 7584 89
all 7585
imp 7586 89
+ 723 5
= 7588 7575
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7574 7593
imp 7594 89
imp 7587 7595
imp 7582 7596
all 7597
= 169 793
imp 7599 89
all 7600
imp 7601 89
+ 799 17
= 798 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7602 7608
imp 7609 89
* 793 1
= 7611 5
imp 7612 89
all 7613
imp 7614 89
+ 798 5
= 7616 7603
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7602 7621
imp 7622 89
imp 7615 7623
imp 7610 7624
all 7625
all 7626
= 1357 462
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 460 7632
imp 7633 89
+ 1357 5
= 7635 462
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 460 7640
imp 7641 89
imp 474 7642
imp 7634 7643
all 7644
all 7645
all 7646
spec 488 512 1185
spec 7647 364 7648
spec 7627 5 7649
spec 7598 1 7650
spec 7568 7570 7651
mp 528 7652 1185
= 6629 7358
imp 7654 89
all 7655
imp 7656 89
* 925 519
s 7658
* 7659 127
s 7660
= 7554 7661
imp 7662 89
all 7663
imp 7664 89
* 7661 5
= 7554 7666
imp 7667 89
all 7668
imp 7669 89
imp 7665 7670
= 7583 17
imp 7672 89
all 7673
imp 7674 89
= 7583 69
imp 7676 89
all 7677
imp 7678 89
imp 7675 7679
all 7680
spec 249 1080 1185
spec 7681 7297 7682
spec 7671 7569 7683
* 1319 1
= 7685 7661
imp 7686 89
all 7687
imp 7688 89
imp 1068 7689
spec 7690 5 1185
mp 511 7691 1185
mp 7657 7684 7692
mp 7553 7653 7693
intro 7694
intro 7695
gen 7696
gen 7697
mp 7373 7549 7698
intro 7699
mp 7376 7382 7700
intro 7701
mp 7344 1185 7702
intro 7703
gen 7704
mp 7305 7326 7705
intro 7706
dne 7707
intro 7708
intro 7709
intro 7710
gen 7711
gen 7712
gen 7713
gen 7714
mp 552 7294 7715
intro 7716
mp 460 1185 1185
intro 7718
intro 7719
mp 468 1185 7720
intro 7721
dne 7722
mp 460 1185 7723
mp 466 1185 1185
intro 7725
intro 7726
mp 468 1185 7727
intro 7728
dne 7729
+ 512 17
= 7731 7327
imp 7732 89
all 7733
imp 7734 89
= 6563 17
imp 7736 89
all 7737
+ 519 112
+ 6092 127
= 7739 7740
imp 7741 89
all 7742
imp 7743 89
* 8 2124
+ 7745 112
= 7731 7746
spec 7742 8 1185
* 18 6087
+ 7749 127
= 5835 7750
* 5 2124
+ 7752 112
refl 512
law 7754
subst 808 512 7753 1185 7755
* 17 6087
+ 7757 127
+ 7758 1
= 7759 7750
* 6087 5
= 1 7761
refl 6563
law 7763
subst 7762 6563 17 1185 7764
subst 891 17 6563 7765 2668
+ 7758 7761
= 7767 1
* 127 364
* 1 7769
* 1 364
* 5 7769
* 5 364
+ 7773 112
+ 7772 7774
+ 5 7775
+ 7771 7776
+ 7770 7777
+ 1 7778
= 1 7750
= 7750 1
+ 7772 7773
+ 5 7782
+ 7771 7783
+ 7770 7784
+ 1 7785
+ 7786 112
* 364 512
* 5 7788
* 5 512
* 17 7788
* 17 512
+ 7791 7792
+ 17 7793
+ 7790 7794
+ 7789 7795
+ 5 7796
+ 7797 127
= 7798 1
+ 7785 112
+ 1 7800
+ 7796 127
+ 5 7802
= 7803 8
= 7802 1
+ 7784 112
+ 7770 7806
+ 7795 127
+ 7789 7808
+ 7789 1
= 7809 7810
= 7808 1
+ 7783 112
+ 7771 7813
+ 7794 127
+ 7790 7815
+ 7790 1
= 7816 7817
= 7815 1
+ 7782 112
+ 5 7820
+ 7793 127
+ 17 7822
= 7823 25
+ 7793 1
+ 7792 1
+ 7791 7826
= 7825 7827
* 512 519
* 112 7829
+ 7830 5
+ 7831 1
+ 7830 8
= 7832 7833
all 7834
spec 23 7772 1185
spec 7835 7773 7836
spec 7828 112 7837
refl 7821
law 7839
subst 7824 7820 7775 7838 7840
+ 7794 1
+ 17 7825
= 7842 7843
+ 112 8
= 159 7845
all 7846
spec 23 5 1185
spec 7847 7782 7848
spec 7844 112 7849
subst 7819 7821 7776 7841 7850
refl 7814
law 7852
subst 7818 7813 7776 7851 7853
+ 7795 1
+ 7790 7842
= 7855 7856
* 17 519
+ 7858 5
+ 7859 1
+ 7858 8
= 7860 7861
all 7862
spec 23 7771 1185
spec 7863 7783 7864
spec 7857 112 7865
subst 7812 7814 7777 7854 7866
refl 7807
law 7868
subst 7811 7806 7777 7867 7869
+ 7796 1
+ 7789 7855
= 7871 7872
* 17 7829
+ 7874 5
+ 7875 1
+ 7874 8
= 7876 7877
all 7878
spec 23 7770 1185
spec 7879 7784 7880
spec 7873 112 7881
subst 7805 7807 7778 7870 7882
refl 7801
law 7884
subst 7804 7800 7778 7883 7885
+ 7797 1
+ 5 7871
= 7887 7888
spec 23 1 1185
spec 22 7785 7890
spec 7889 112 7891
subst 7799 7801 7779 7886 7892
= 7750 6724
= 7749 1
+ 7769 364
+ 51 7896
* 13 7897
+ 5 17
+ 7788 512
+ 51 7900
* 7899 7901
= 7902 1
+ 7770 7771
+ 1 7904
+ 7905 7783
+ 7789 7790
+ 5 7907
+ 7908 7794
= 7909 1
+ 7904 7783
+ 1 7911
+ 7907 7794
+ 5 7913
= 7914 8
+ 7907 1
+ 7789 7817
= 7916 7917
spec 7879 7771 7880
spec 7918 7783 7919
refl 7912
law 7921
subst 7915 7911 7785 7920 7922
+ 7908 1
+ 5 7916
= 7924 7925
spec 22 7904 7890
spec 7926 7783 7927
subst 7910 7912 7786 7923 7928
* 1 7897
* 5 7897
+ 7930 7931
* 5 7901
* 17 7901
+ 7933 7934
= 7935 1
+ 7905 7931
+ 7908 7934
= 7938 7924
= 7934 1
* 5 51
* 5 7896
+ 7941 7942
* 17 51
* 17 7900
+ 7944 7945
= 7946 1
+ 5 7942
+ 17 7945
= 7949 25
+ 7788 1
* 17 7951
+ 7791 70
= 7952 7953
* 112 8
+ 148 238
= 7955 7956
all 7957
spec 74 5 1185
spec 7958 7769 7959
spec 7954 364 7960
refl 7948
law 7962
subst 7950 7942 7782 7961 7963
+ 1 7945
= 7946 7965
spec 53 5 1185
refl 7943
law 7968
subst 7966 7941 5 7967 7969
subst 7947 7948 7783 7964 7970
* 17 216
+ 7944 70
= 7972 7973
spec 7958 51 7959
spec 7974 7896 7975
subst 7940 7943 7783 7971 7976
refl 7937
law 7978
subst 7939 7931 7783 7977 7979
+ 1 7934
= 7935 7981
= 7933 1
* 1 7896
+ 52 7984
* 5 7900
+ 7941 7986
= 7987 1
+ 1 7984
+ 5 7986
= 7990 8
* 5 7951
+ 7789 59
= 7992 7993
spec 74 1 1185
spec 73 7769 7995
spec 7994 364 7996
refl 7989
law 7998
subst 7991 7984 7904 7997 7999
+ 1 7986
= 7987 8001
spec 53 1 1185
refl 7985
law 8004
subst 8002 52 1 8003 8005
subst 7988 7989 7905 8000 8006
* 5 216
+ 7941 59
= 8008 8009
spec 73 51 7995
spec 8010 7896 8011
subst 7983 7985 7905 8007 8012
refl 7932
law 8014
subst 7982 7930 7905 8013 8015
subst 7936 7937 7906 7980 8016
* 7899 1
+ 59 70
= 8018 8019
spec 80 1 1185
spec 79 5 8021
spec 8020 7897 8022
subst 7903 7932 7906 8017 8023
subst 7903 7906 7786 7929 8024
* 13 2124
* 7899 6087
= 8027 8018
= 6087 1
+ 7896 51
+ 7900 51
= 8031 1
+ 51 364
+ 7769 8033
+ 7788 216
+ 51 7951
= 8035 8036
+ 7829 8
+ 7829 1
+ 5 8039
= 8038 8040
all 8041
spec 34 7769 1185
spec 8042 51 8043
spec 8037 364 8044
+ 364 51
+ 7769 8046
+ 512 51
+ 7788 8048
= 8049 7951
+ 1 512
= 3054 8051
spec 15 364 1185
spec 8052 51 8053
refl 8047
law 8055
subst 8050 8046 8033 8054 8056
+ 7900 1
+ 7788 3054
= 8058 8059
+ 7829 5
+ 8061 1
= 8062 8038
all 8063
spec 23 7769 1185
spec 8064 364 8065
spec 8060 51 8066
subst 8032 8047 8034 8057 8067
subst 8032 8034 7897 8045 8068
s 7896
= 1 8031
+ 7896 0
s 8072
+ 7900 0
s 8074
= 8075 193
add0 7896
law 8077
refl 8073
law 8079
subst 8076 8072 7896 8078 8080
addS 7896 0
law 8082
subst 8032 8073 8070 8081 8083
refl 8030
law 8085
subst 8071 8030 8070 8084 8086
= 6087 193
= 6086 1
+ 51 127
* 8090 364
* 8033 512
= 8092 1
+ 364 7769
spec 8052 7769 8053
+ 7421 7769
* 51 512
+ 8097 7788
+ 1 7788
= 8098 8099
spec 56 364 1185
refl 8096
law 8102
subst 8100 7421 364 8101 8103
* 8033 1
* 364 1
+ 55 8106
= 8105 8107
+ 51 5
* 8109 1
+ 55 59
= 8110 8111
all 8112
spec 80 51 1185
spec 8113 127 8114
spec 8108 364 8115
subst 8093 8096 8094 8104 8116
subst 8093 8094 7896 8095 8117
* 1 512
= 6086 8119
= 563 1
+ 127 51
= 3519 6727
spec 15 127 1185
spec 8123 51 8124
= 1 8046
= 8046 1
+ 127 0
s 8128
+ 364 0
s 8130
= 8131 193
add0 127
law 8133
refl 8129
law 8135
subst 8132 8128 127 8134 8136
addS 127 0
law 8138
subst 8127 8129 561 8137 8139
refl 8122
law 8141
subst 8126 8122 561 8140 8142
subst 8121 8122 8090 8125 8143
refl 2123
law 8145
subst 8120 561 8090 8144 8146
subst 8089 8091 7896 8118 8147
refl 2124
law 8149
subst 8088 2123 7896 8148 8150
subst 8029 8070 8030 8087 8151
subst 8029 8030 7897 8069 8152
refl 8026
law 8154
subst 8028 2124 7897 8153 8155
= 7749 6092
spec 7276 1 7277
refl 7745
law 8159
subst 8157 8 13 8158 8160
subst 7895 8026 7898 8156 8161
subst 7895 7898 7786 8025 8162
refl 7746
law 8164
subst 7894 7745 7786 8163 8165
subst 7781 7787 7779 7893 8166
subst 7780 7746 7779 8167 8165
+ 7776 7905
+ 7792 127
+ 7791 8170
+ 17 8171
+ 8172 7908
= 8173 1
+ 7771 7775
+ 7770 8175
+ 1 8176
+ 5 8177
+ 7790 8171
+ 7789 8179
+ 5 8180
+ 17 8181
= 8182 1
+ 5 8176
+ 1 8184
+ 17 8180
+ 5 8186
= 8187 8
= 8186 1
+ 5 8175
+ 7770 8190
+ 17 8179
+ 7789 8192
= 8193 7810
+ 17 7817
+ 7790 25
= 8195 8196
+ 5 113
= 7845 8198
all 8199
spec 34 5 1185
spec 8200 7771 8201
spec 8197 7775 8202
refl 8191
law 8204
subst 8194 8190 7777 8203 8205
+ 17 7810
+ 7789 25
= 8207 8208
spec 8200 7770 8201
spec 8209 8175 8210
subst 8189 8191 7778 8206 8211
refl 8185
law 8213
subst 8188 8184 7778 8212 8214
spec 8200 1 8201
spec 32 8176 8216
subst 8183 8185 7779 8215 8217
+ 7775 7905
+ 5 8219
+ 8171 7908
+ 17 8221
= 8222 25
= 8221 1
+ 7771 7774
+ 7770 8225
+ 1 8226
+ 7772 8227
+ 7790 8170
+ 7789 8229
+ 5 8230
+ 7791 8231
= 8232 1
+ 7772 8226
+ 1 8234
+ 7791 8230
+ 5 8236
= 8237 8
= 8236 1
+ 7772 8225
+ 7770 8240
+ 7791 8229
+ 7789 8242
= 8243 7810
+ 7791 7817
+ 7791 1
+ 7790 8246
= 8245 8247
+ 7830 1
+ 5 8249
= 7833 8250
all 8251
spec 34 7772 1185
spec 8252 7771 8253
spec 8248 7774 8254
refl 8241
law 8256
subst 8244 8240 8175 8255 8257
+ 7791 7810
+ 7789 8246
= 8259 8260
spec 8252 7770 8253
spec 8261 8225 8262
subst 8239 8241 8176 8258 8263
refl 8235
law 8265
subst 8238 8234 8176 8264 8266
+ 7791 8
+ 5 8246
= 8268 8269
spec 8252 1 8253
spec 8270 8226 8271
subst 8233 8235 8177 8267 8272
+ 7774 7905
+ 7772 8274
+ 8170 7908
+ 7791 8276
= 8277 8246
= 8276 1
+ 7771 112
+ 7770 8280
+ 1 8281
+ 7773 8282
+ 7790 127
+ 7789 8284
+ 5 8285
+ 7792 8286
= 8287 1
+ 7773 8281
+ 1 8289
+ 7792 8285
+ 5 8291
= 8292 8
= 8291 1
+ 7773 8280
+ 7770 8295
+ 7792 8284
+ 7789 8297
= 8298 7810
+ 7792 7817
+ 7790 7826
= 8300 8301
* 112 519
+ 8303 8
+ 8303 1
+ 5 8305
= 8304 8306
all 8307
spec 34 7773 1185
spec 8308 7771 8309
spec 8302 112 8310
refl 8296
law 8312
subst 8299 8295 8225 8311 8313
+ 7792 7810
+ 7789 7826
= 8315 8316
spec 8308 7770 8309
spec 8317 8280 8318
subst 8294 8296 8226 8314 8319
refl 8290
law 8321
subst 8293 8289 8226 8320 8322
+ 7792 8
+ 5 7826
= 8324 8325
spec 8308 1 8309
spec 8326 8281 8327
subst 8288 8290 8227 8323 8328
+ 112 7905
+ 7773 8330
+ 127 7908
+ 7792 8332
= 8333 7826
= 8332 1
+ 112 7904
+ 1 8336
+ 127 7907
+ 5 8338
= 8339 8
= 8338 1
+ 112 7771
+ 7770 8342
+ 127 7790
+ 7789 8344
= 8345 7810
= 128 6724
spec 15 112 1185
spec 8347 7771 8348
refl 8343
law 8350
subst 8346 8342 8280 8349 8351
+ 127 7810
+ 7789 128
= 8353 8354
+ 364 8
+ 5 3519
= 8356 8357
all 8358
spec 34 112 1185
spec 8359 7770 8360
spec 8355 7771 8361
subst 8341 8343 8281 8352 8362
refl 8337
law 8364
subst 8340 8336 8281 8363 8365
+ 127 8
+ 5 128
= 8367 8368
spec 8359 1 8360
spec 8369 7904 8370
subst 8335 8337 8282 8366 8371
refl 8331
law 8373
subst 8334 8330 8282 8372 8374
+ 8170 1
+ 7792 128
= 8376 8377
+ 8303 5
+ 8379 1
= 8380 8304
all 8381
spec 23 7773 1185
spec 8382 112 8383
spec 8378 7905 8384
subst 8279 8331 8283 8375 8385
subst 8279 8283 8227 8329 8386
refl 8275
law 8388
subst 8278 8274 8227 8387 8389
+ 8171 1
+ 7791 8376
= 8391 8392
spec 7835 7774 7836
spec 8393 7905 8394
subst 8224 8275 8228 8390 8395
subst 8224 8228 8177 8273 8396
refl 8220
law 8398
subst 8223 8219 8177 8397 8399
+ 8172 1
+ 17 8391
= 8401 8402
spec 7847 7775 7848
spec 8403 7905 8404
subst 8174 8220 8178 8400 8405
subst 8174 8178 7779 8218 8406
+ 7776 6563
+ 8172 7761
= 8409 8401
= 7761 1
* 7897 1
* 7901 5
= 8413 1
* 7896 1
+ 55 8415
* 51 5
* 7900 5
+ 8417 8418
= 8419 1
+ 1 8415
+ 5 8418
= 8422 8
= 8418 1
* 7769 1
+ 8425 8106
* 7788 5
* 512 5
+ 8427 8428
= 8429 1
+ 7770 8106
+ 7789 8428
= 8432 7810
* 512 1
= 8434 8119
spec 66 364 1185
spec 8435 1 8436
refl 8431
law 8438
subst 8433 8106 7771 8437 8439
+ 1 8428
= 8429 8441
= 8427 1
* 127 7771
* 364 7790
= 8445 1
* 1 127
* 8447 364
* 7773 1
* 5 8106
= 8449 8450
spec 86 1 1185
spec 85 127 8452
spec 8451 364 8453
* 127 1
* 8455 364
* 364 5
* 8457 512
= 8458 8119
= 8106 7771
spec 66 127 1185
spec 8460 1 8461
refl 8456
law 8463
subst 8459 8455 8447 8462 8464
= 1 8458
* 8457 1
* 364 59
= 8467 8468
* 8428 1
* 512 59
= 8470 8471
all 8472
spec 86 127 1185
spec 8473 1 8474
spec 8469 364 8475
subst 8466 8456 8444 8476 8464
subst 8446 8456 8448 8465 8477
subst 8446 8448 7770 8454 8478
* 127 8106
* 364 8428
= 8481 8106
refl 8480
law 8483
subst 8482 8106 7771 8437 8484
* 7788 1
* 364 8434
= 8486 8487
spec 8473 364 8474
spec 8488 1 8489
subst 8443 8480 8444 8485 8490
subst 8443 8444 7770 8479 8491
refl 8426
law 8493
subst 8442 8425 7770 8492 8494
subst 8430 8431 7904 8440 8495
* 7900 1
+ 8486 8434
= 8497 8498
* 8061 1
* 7829 1
+ 8501 59
= 8500 8502
all 8503
spec 80 7769 1185
spec 8504 364 8505
spec 8499 1 8506
subst 8424 8426 7904 8496 8507
refl 8421
law 8509
subst 8423 8415 7904 8508 8510
+ 1 8418
= 8419 8512
spec 56 1 1185
refl 8416
law 8515
subst 8513 55 1 8514 8516
subst 8420 8421 7905 8511 8517
* 7901 1
+ 55 8497
= 8519 8520
spec 8113 7896 8114
spec 8521 1 8522
subst 8414 8416 7905 8518 8523
= 7761 64
subst 8525 2124 7897 8153 7764
subst 8411 8412 7905 8524 8526
refl 8408
law 8528
subst 8410 6563 7905 8527 8529
+ 1 7761
= 7767 8531
= 7758 1
= 7758 6724
= 7757 1
= 7757 70
refl 7752
law 8537
subst 8536 2124 7897 8153 8538
subst 8535 7931 7783 7977 8539
refl 7753
law 8541
subst 8534 7752 7783 8540 8542
subst 8533 7813 7776 7851 8543
+ 7753 6563
refl 8545
law 8546
subst 8532 7753 7776 8544 8547
subst 7768 8408 8169 8530 8548
subst 7768 8169 7779 8407 8549
subst 7768 7779 7746 8168 8550
subst 7760 6563 17 7766 8551
subst 7751 7753 512 7756 8552
mp 7747 7748 8553
intro 8554
mp 7744 1185 8555
intro 8556
gen 8557
mp 7738 1185 8558
intro 8559
dne 8560
mp 7735 1185 8561
intro 8562
gen 8563
mp 465 7730 8564
intro 8565
dne 8566
mp 479 7724 8567
intro 8568
intro 8569
intro 8570
gen 8571
gen 8572
gen 8573
gen 8574
gen 8575
mp 489 7717 8576
intro 8577
* 127 112
+ 8579 17
* 666 8580
+ 112 8581
= 8582 1
* 5 112
* 1 8584
* 17 112
* 1 8586
* 112 112
* 17 8588
* 1 8589
+ 17 8586
+ 5 8591
+ 8590 8592
+ 8587 8593
+ 8585 8594
+ 64 8595
* 5 8580
+ 8597 112
* 8598 561
+ 8599 17
= 1 8600
= 8600 1
+ 8590 8591
+ 8587 8603
+ 8585 8604
+ 64 8605
+ 8606 5
* 5 17
* 17 127
* 5 8609
* 112 127
* 5 8611
* 127 127
* 112 8613
* 5 8614
+ 112 8611
+ 8615 8616
+ 8612 8617
+ 8610 8618
+ 8608 8619
+ 8620 17
= 8621 1
+ 8605 5
+ 64 8623
+ 8619 17
+ 8608 8625
+ 8608 1
= 8626 8627
= 8625 1
+ 8604 5
+ 8585 8630
+ 8618 17
+ 8610 8632
+ 8610 1
= 8633 8634
= 8632 1
+ 8603 5
+ 8587 8637
+ 8617 17
+ 8612 8639
+ 8612 1
= 8640 8641
= 8639 1
+ 8591 5
+ 8590 8644
+ 8616 17
+ 8615 8646
+ 8615 1
= 8647 8648
= 8646 1
+ 5 8586
+ 17 8651
+ 112 25
+ 17 113
= 8653 8654
all 8369
spec 34 17 1185
spec 8656 5 8657
spec 8655 8586 8658
+ 8586 5
+ 17 8660
+ 8611 17
+ 112 8662
= 8663 113
+ 8611 1
+ 1 8611
= 8665 8666
spec 15 8586 1185
spec 8667 5 8668
refl 8661
law 8670
subst 8664 8660 8651 8669 8671
+ 8616 1
+ 112 8665
= 8673 8674
+ 5645 1
= 8676 8367
all 8677
spec 23 17 1185
spec 8678 8586 8679
spec 8675 5 8680
subst 8650 8661 8652 8672 8681
subst 8650 8652 8592 8659 8682
refl 8645
law 8684
subst 8649 8644 8592 8683 8685
+ 8617 1
+ 8615 8673
= 8687 8688
* 364 364
* 127 8690
* 17 8691
+ 8692 5
+ 8693 1
+ 8692 8
= 8694 8695
all 8696
spec 23 8590 1185
spec 8697 8591 8698
spec 8689 5 8699
subst 8643 8645 8593 8686 8700
refl 8638
law 8702
subst 8642 8637 8593 8701 8703
+ 8618 1
+ 8612 8687
= 8705 8706
* 17 7769
+ 8708 5
+ 8709 1
+ 8708 8
= 8710 8711
all 8712
spec 23 8587 1185
spec 8713 8603 8714
spec 8707 5 8715
subst 8636 8638 8594 8704 8716
refl 8631
law 8718
subst 8635 8630 8594 8717 8719
+ 8619 1
+ 8610 8705
= 8721 8722
* 112 364
* 17 8724
+ 8725 5
+ 8726 1
+ 8725 8
= 8727 8728
all 8729
spec 23 8585 1185
spec 8730 8604 8731
spec 8723 5 8732
subst 8629 8631 8595 8720 8733
refl 8624
law 8735
subst 8628 8623 8595 8734 8736
+ 8620 1
+ 8608 8721
= 8738 8739
+ 8660 1
+ 8586 8
= 8741 8742
all 8743
spec 23 64 1185
spec 8744 8605 8745
spec 8740 5 8746
subst 8622 8624 8596 8737 8747
= 8600 42
= 8599 1
+ 8587 17
+ 64 8751
+ 51 112
* 8752 8753
+ 8612 112
+ 8608 8755
* 8756 8090
= 8757 1
+ 64 8585
+ 8759 8604
+ 8608 8610
+ 8761 1
+ 8608 8634
= 8762 8763
spec 8744 8585 8745
spec 8764 8604 8765
* 64 8753
* 8751 8753
+ 8767 8768
* 8608 8090
* 8755 8090
+ 8770 8771
= 8772 1
+ 8759 8768
+ 8761 8771
= 8775 8762
= 8771 1
+ 8587 8590
+ 8778 8591
+ 8612 8615
+ 8780 1
+ 8612 8648
= 8781 8782
spec 8713 8590 8714
spec 8783 8591 8784
* 8587 8753
* 17 8753
+ 8786 8787
* 8612 8090
* 112 8090
+ 8789 8790
= 8791 1
+ 8778 8787
+ 8780 8790
= 8794 8781
= 8790 1
+ 7944 8586
* 112 51
+ 8798 8611
= 8799 8666
spec 53 17 1185
refl 8797
law 8802
subst 8800 7944 17 8801 8803
* 112 216
+ 8798 238
= 8805 8806
* 127 8
* 127 5
+ 8809 8455
= 8808 8810
all 8811
spec 74 17 1185
spec 8812 51 8813
spec 8807 112 8814
subst 8796 8797 8591 8804 8815
refl 8793
law 8817
subst 8795 8787 8591 8816 8818
+ 1 8790
= 8791 8820
= 8789 1
* 8587 51
* 8587 112
+ 8823 8824
* 8612 51
* 8612 127
+ 8826 8827
= 8828 1
+ 8587 8824
+ 8612 8827
= 8831 8641
= 8827 1
* 8586 112
* 1 8834
* 8611 127
* 5 8836
= 8837 59
* 8611 1
* 112 8455
= 8839 8840
* 8809 1
* 127 59
= 8842 8843
all 8844
spec 86 17 1185
spec 8845 112 8846
spec 8841 112 8847
refl 8835
law 8849
subst 8838 8834 8589 8848 8850
* 8612 1
* 5 8839
= 8852 8853
spec 85 8586 8452
spec 8854 112 8855
subst 8833 8835 8590 8851 8856
refl 8830
law 8858
subst 8832 8824 8590 8857 8859
+ 1 8827
= 8828 8861
spec 53 8587 1185
refl 8825
law 8864
subst 8862 8823 8587 8863 8865
subst 8829 8830 8778 8860 8866
* 8612 216
+ 8826 8852
= 8868 8869
* 8708 8
* 8708 5
* 8708 1
+ 8872 8873
= 8871 8874
all 8875
spec 74 8587 1185
spec 8876 51 8877
spec 8870 112 8878
subst 8822 8825 8778 8867 8879
refl 8788
law 8881
subst 8821 8786 8778 8880 8882
subst 8792 8793 8779 8819 8883
* 8755 1
+ 8852 238
= 8885 8886
* 8709 1
+ 8873 59
= 8888 8889
all 8890
spec 80 8587 1185
spec 8891 17 8892
spec 8887 8753 8893
subst 8777 8788 8779 8884 8894
subst 8777 8779 8604 8785 8895
refl 8774
law 8897
subst 8776 8768 8604 8896 8898
+ 1 8771
= 8772 8900
= 8770 1
* 64 51
* 64 112
+ 8903 8904
* 8608 51
* 8608 127
+ 8906 8907
= 8908 1
+ 64 8904
+ 8608 8907
= 8911 8627
* 8608 1
* 5 70
= 8913 8914
spec 85 5 8452
spec 8915 112 8916
refl 8910
law 8918
subst 8912 8904 8585 8917 8919
+ 1 8907
= 8908 8921
spec 53 64 1185
refl 8905
law 8924
subst 8922 8903 64 8923 8925
subst 8909 8910 8759 8920 8926
* 8608 216
+ 8906 8913
= 8928 8929
* 8586 8
* 8586 5
* 8586 1
+ 8932 8933
= 8931 8934
all 8935
spec 74 64 1185
spec 8936 51 8937
spec 8930 112 8938
subst 8902 8905 8759 8927 8939
refl 8769
law 8941
subst 8901 8767 8759 8940 8942
subst 8773 8774 8760 8899 8943
* 8756 1
+ 8913 8885
= 8945 8946
* 8660 1
+ 8933 59
= 8948 8949
all 8950
spec 80 64 1185
spec 8951 8751 8952
spec 8947 8753 8953
subst 8758 8769 8760 8944 8954
subst 8758 8760 8606 8766 8955
* 8752 283
* 8756 561
= 8958 8945
= 561 1
+ 112 51
spec 8347 51 8348
= 1 8122
= 8122 1
+ 112 0
s 8965
= 8129 193
add0 112
law 8968
refl 8966
law 8970
subst 8967 8965 112 8969 8971
addS 112 0
law 8973
subst 8964 8966 283 8972 8974
refl 8961
law 8976
subst 8963 8961 283 8975 8977
subst 8960 8961 8753 8962 8978
refl 8957
law 8980
subst 8959 283 8753 8979 8981
* 1 561
= 8599 8983
= 8598 1
+ 64 8587
+ 8986 17
+ 8608 8612
+ 8988 1
+ 8608 8641
= 8989 8990
spec 8744 8587 8745
spec 8991 17 8992
= 8598 5835
= 8597 1
* 1 8651
* 5 25
+ 8608 59
= 8997 8998
spec 73 5 7995
spec 8999 8586 9000
= 8597 59
= 8580 1
= 8580 42
= 8455 8447
spec 66 112 1185
spec 9005 17 9006
refl 445
law 9008
subst 9004 348 8586 9007 9009
subst 9003 8660 8651 8669 9010
refl 448
law 9012
subst 9002 445 8651 9011 9013
subst 8995 8996 8986 9001 9014
refl 449
law 9016
subst 8994 448 8986 9015 9017
subst 8985 8987 8752 8993 9018
refl 450
law 9020
subst 8984 449 8752 9019 9021
subst 8750 8957 8754 8982 9022
subst 8750 8754 8606 8956 9023
refl 451
law 9025
subst 8749 450 8606 9024 9026
subst 8602 8607 8596 8748 9027
subst 8601 451 8596 9028 9026
+ 8590 8651
+ 8587 9030
+ 8585 9031
+ 64 9032
+ 17 9033
+ 17 8611
+ 8615 9035
+ 8612 9036
+ 8610 9037
+ 8608 9038
+ 112 9039
= 9040 1
+ 17 9032
+ 64 9042
+ 112 9038
+ 8608 9044
= 9045 8627
= 9044 1
+ 17 9031
+ 8585 9048
+ 112 9037
+ 8610 9050
= 9051 8634
= 9050 1
+ 17 9030
+ 8587 9054
+ 112 9036
+ 8612 9056
= 9057 8641
= 9056 1
+ 8590 8652
+ 112 9035
+ 8615 9061
= 9062 8648
refl 9060
law 9064
subst 9063 8652 8592 8659 9065
+ 112 8648
+ 8615 113
= 9067 9068
spec 8656 8590 8657
spec 9069 8651 9070
subst 9059 9060 8593 9066 9071
refl 9055
law 9073
subst 9058 9054 8593 9072 9074
+ 112 8641
+ 8612 113
= 9076 9077
spec 8656 8587 8657
spec 9078 9030 9079
subst 9053 9055 8594 9075 9080
refl 9049
law 9082
subst 9052 9048 8594 9081 9083
+ 112 8634
+ 8610 113
= 9085 9086
spec 8656 8585 8657
spec 9087 9031 9088
subst 9047 9049 8595 9084 9089
refl 9043
law 9091
subst 9046 9042 8595 9090 9092
+ 112 8627
+ 8608 113
= 9094 9095
spec 8656 64 8657
spec 9096 9032 9097
subst 9041 9043 8596 9093 9098
= 8582 113
= 8581 1
* 1 112
+ 1 9102
+ 51 9103
* 9104 8651
* 5 127
+ 5 9106
+ 51 9107
* 9108 9035
= 9109 1
+ 8585 8778
+ 64 9111
+ 8651 9112
+ 8610 8780
+ 8608 9114
+ 9035 9115
= 9116 1
+ 8590 8586
+ 8587 9118
+ 8585 9119
+ 64 9120
+ 5 9121
+ 8615 8611
+ 8612 9123
+ 8610 9124
+ 8608 9125
+ 17 9126
= 9127 1
+ 5 9120
+ 64 9129
+ 17 9125
+ 8608 9131
= 9132 8627
= 9131 1
+ 5 9119
+ 8585 9135
+ 17 9124
+ 8610 9137
= 9138 8634
= 9137 1
+ 5 9118
+ 8587 9141
+ 17 9123
+ 8612 9143
= 9144 8641
+ 17 8648
+ 8615 25
= 9146 9147
spec 8200 8590 8201
spec 9148 8586 9149
refl 9142
law 9151
subst 9145 9141 9030 9150 9152
+ 17 8641
+ 8612 25
= 9154 9155
spec 8200 8587 8201
spec 9156 9118 9157
subst 9140 9142 9031 9153 9158
refl 9136
law 9160
subst 9139 9135 9031 9159 9161
+ 17 8634
+ 8610 25
= 9163 9164
spec 8200 8585 8201
spec 9165 9119 9166
subst 9134 9136 9032 9162 9167
refl 9130
law 9169
subst 9133 9129 9032 9168 9170
+ 17 8627
+ 8608 25
= 9172 9173
spec 8200 64 8201
spec 9174 9120 9175
subst 9128 9130 9033 9171 9176
+ 8586 9112
+ 5 9178
+ 8611 9115
+ 17 9180
= 9181 25
= 9180 1
+ 8586 9111
+ 64 9184
+ 8611 9114
+ 8608 9186
= 9187 8627
= 9186 1
+ 8586 8778
+ 8585 9190
+ 8611 8780
+ 8610 9192
= 9193 8634
= 9192 1
+ 8586 8590
+ 8587 9196
+ 8611 8615
+ 8612 9198
= 9199 8641
spec 8667 8590 8668
refl 9197
law 9202
subst 9200 9196 9118 9201 9203
+ 8611 8641
+ 8612 8665
= 9205 9206
+ 7769 8
+ 7769 1
+ 5 9209
= 9208 9210
all 9211
spec 34 8586 1185
spec 9212 8587 9213
spec 9207 8590 9214
subst 9195 9197 9119 9204 9215
refl 9191
law 9217
subst 9194 9190 9119 9216 9218
+ 8611 8634
+ 8610 8665
= 9220 9221
spec 9212 8585 9213
spec 9222 8778 9223
subst 9189 9191 9120 9219 9224
refl 9185
law 9226
subst 9188 9184 9120 9225 9227
+ 8611 8627
+ 8608 8665
= 9229 9230
spec 9212 64 9213
spec 9231 9111 9232
subst 9183 9185 9121 9228 9233
refl 9179
law 9235
subst 9182 9178 9121 9234 9236
+ 9035 1
+ 17 8665
= 9238 9239
spec 7847 8586 7848
spec 9240 9112 9241
subst 9117 9179 9122 9237 9242
subst 9117 9122 9033 9177 9243
* 51 8651
* 9103 8651
+ 9245 9246
* 51 9035
* 9107 9035
+ 9248 9249
= 9250 1
+ 8651 9246
+ 9035 9249
= 9253 9238
= 9249 1
+ 8585 8590
+ 8986 9256
+ 8610 8615
+ 8988 9258
= 9259 1
+ 8587 9256
+ 64 9261
+ 8612 9258
+ 8608 9263
= 9264 8627
+ 8612 8634
+ 8610 8641
= 9266 9267
+ 8708 1
+ 5 9269
= 8711 9270
all 9271
spec 34 8587 1185
spec 9272 8585 9273
spec 9268 8590 9274
refl 9262
law 9276
subst 9265 9261 9111 9275 9277
spec 8991 9256 8992
subst 9260 9262 9112 9278 9279
* 9102 8651
+ 8996 9281
* 5 9035
* 9106 9035
+ 9283 9284
= 9285 1
+ 8986 9281
+ 8988 9284
= 9288 8989
= 9284 1
* 9102 5
* 9102 8586
+ 9291 9292
* 9106 17
* 9106 8611
+ 9294 9295
= 9296 1
+ 8585 9292
+ 8610 9295
= 9299 8634
= 9295 1
* 112 8586
* 1 9302
* 127 8611
* 5 9304
= 9305 59
= 9304 1
* 348 112
* 8579 127
= 9309 8447
refl 9308
law 9311
subst 9310 348 8586 9007 9312
= 1 9309
* 8579 1
* 127 238
= 9315 9316
all 8469
spec 86 112 1185
spec 9318 17 9319
spec 9317 112 9320
subst 9314 9308 9302 9321 9312
subst 9307 9308 8834 9313 9322
subst 9307 8834 8589 8848 9323
refl 9303
law 9325
subst 9306 9302 8589 9324 9326
* 9106 1
* 5 8455
= 9328 9329
spec 85 112 8452
spec 9330 8586 9331
subst 9301 9303 8590 9327 9332
refl 9298
law 9334
subst 9300 9292 8590 9333 9335
+ 1 9295
= 9296 9337
= 9294 1
* 1 148
* 5 146
= 9341 59
spec 9005 5 9006
refl 9340
law 9344
subst 9342 148 8584 9343 9345
spec 9330 5 9331
subst 9339 9340 8585 9346 9347
refl 9293
law 9349
subst 9338 9291 8585 9348 9350
subst 9297 9298 9256 9336 9351
* 9106 25
+ 9294 9328
= 9353 9354
* 17 364
* 9356 8
* 9356 5
* 9356 1
+ 9358 9359
= 9357 9360
all 9361
spec 74 9102 1185
spec 9362 5 9363
spec 9355 8586 9364
subst 9290 9293 9256 9352 9365
refl 9287
law 9367
subst 9289 9281 9256 9366 9368
+ 1 9284
= 9285 9370
refl 9282
law 9372
subst 9371 8996 8986 9001 9373
subst 9286 9287 9257 9369 9374
* 9107 1
+ 59 9328
= 9376 9377
spec 79 9102 8021
spec 9378 8651 9379
subst 9255 9282 9257 9375 9380
subst 9255 9257 9112 9280 9381
refl 9252
law 9383
subst 9254 9246 9112 9382 9384
+ 1 9249
= 9250 9386
= 9248 1
* 51 8586
+ 8417 9389
* 51 8611
+ 2559 9391
= 9392 1
+ 5 9389
+ 17 9391
= 9395 25
spec 56 8586 1185
refl 9394
law 9398
subst 9396 9389 8586 9397 9399
+ 1 9391
= 9392 9401
spec 56 5 1185
refl 9390
law 9404
subst 9402 8417 5 9403 9405
subst 9393 9394 8651 9400 9406
* 51 25
+ 2559 55
= 9408 9409
* 51 8
+ 8417 55
= 9411 9412
all 9413
spec 74 51 1185
spec 9414 5 9415
spec 9410 8586 9416
subst 9388 9390 8651 9407 9417
refl 9247
law 9419
subst 9387 9245 8651 9418 9420
subst 9251 9252 9113 9385 9421
* 9108 1
+ 55 9376
= 9423 9424
spec 8113 9103 8114
spec 9425 8651 9426
subst 9110 9247 9113 9422 9427
subst 9110 9113 9033 9244 9428
* 9104 445
* 9108 8580
= 9431 9423
refl 9430
law 9433
subst 9432 445 8651 9011 9434
* 1 8580
= 8581 9436
= 666 1
+ 9103 51
+ 9107 51
= 9440 1
+ 51 9102
+ 1 9442
+ 5 216
+ 51 8
= 9444 9445
spec 34 1 1185
spec 33 51 9447
spec 9446 9102 9448
+ 9102 51
+ 1 9450
+ 9106 51
+ 5 9452
= 9453 8
+ 9106 1
+ 1 9106
= 9455 9456
spec 15 9102 1185
spec 9457 51 9458
refl 9451
law 9460
subst 9454 9450 9442 9459 9461
+ 9107 1
+ 5 9455
= 9463 9464
spec 22 9102 7890
spec 9465 51 9466
subst 9441 9451 9443 9462 9467
subst 9441 9443 9104 9449 9468
s 9103
= 1 9440
+ 9103 0
s 9472
+ 9107 0
s 9474
= 9475 193
add0 9103
law 9477
refl 9473
law 9479
subst 9476 9472 9103 9478 9480
addS 9103 0
law 9482
subst 9441 9473 9470 9481 9483
refl 9439
law 9485
subst 9471 9439 9470 9484 9486
= 666 193
= 568 1
* 8753 1
* 8090 5
= 9491 1
+ 55 238
+ 8417 8809
= 9494 1
+ 1 238
+ 5 8809
= 9497 8
spec 9005 1 9006
refl 9496
law 9500
subst 9498 238 9102 9499 9501
+ 1 8809
= 9494 9503
refl 9493
law 9505
subst 9504 55 1 8514 9506
subst 9495 9496 9103 9502 9507
* 8090 1
+ 55 8455
= 9509 9510
spec 8113 112 8114
spec 9511 1 9512
subst 9492 9493 9103 9508 9513
= 568 64
refl 288
law 9516
subst 9515 283 8753 8979 9517
subst 9489 9490 9103 9514 9518
refl 444
law 9520
subst 9488 288 9103 9519 9521
subst 9438 9470 9439 9487 9522
subst 9438 9439 9104 9469 9523
refl 446
law 9525
subst 9437 444 9104 9524 9526
subst 9101 9430 9105 9435 9527
subst 9101 9105 9033 9429 9528
refl 447
law 9530
subst 9100 446 9033 9529 9531
subst 8583 9034 8596 9099 9532
subst 8583 8596 451 9029 9533
gen 9534
gen 9535
gen 9536
gen 9537
mp 456 8578 9538
intro 9539
imp 423 7301
all 9541
imp 9542 89
all 9543
imp 9544 89
imp 204 9545
all 9546
spec 9546 1 1185
spec 92 1 1185
mp 92 9548 9549
intro 9550
imp 287 7301
all 9552
imp 9553 89
all 9554
imp 9555 89
imp 379 9556
imp 9546 9557
all 9558
imp 2542 434
all 9560
imp 9561 89
all 9562
imp 9563 89
imp 97 9564
ind 9546
* 6 112
s 9567
* 9568 1
* 303 0
s 9570
= 9569 9571
imp 9572 89
all 9573
imp 9574 89
imp 2542 9575
all 9576
spec 9562 0 1185
mp 2542 2599 1185
mp 97 9579 2650
mp 180 2587 9580
intro 9581
dne 9582
intro 9583
gen 9584
mp 9577 9578 9585
intro 9586
intro 9587
mp 9565 9566 9588
spec 6522 5 6523
mp 102 9590 6525
mp 379 9591 1185
mp 204 1185 9592
* 6087 17
s 9594
= 7309 9595
imp 9596 89
all 9597
imp 9598 89
imp 920 9599
all 9600
imp 9601 89
all 9602
imp 9603 89
* 384 5
= 9605 7518
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
= 113 112
imp 9612 89
all 9613
imp 9614 89
* 514 5
= 9616 7529
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 879 9623
imp 7457 9624
imp 6085 9625
imp 2603 9626
imp 5722 6135
imp 229 9628
all 9629
* 685 5
s 7554
= 9631 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 379 9639
imp 6209 9640
imp 9630 9641
imp 6131 9642
all 9643
= 216 519
imp 9645 89
all 9646
imp 9647 89
= 59 690
imp 9649 89
all 9650
imp 9651 89
imp 363 9652
imp 229 9653
all 9654
* 718 5
* 1261 1
s 9657
= 9656 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 379 9665
imp 375 9666
imp 9655 9667
imp 9648 9668
all 9669
all 9670
spec 400 112 1185
spec 9671 17 9672
spec 9644 17 9673
spec 9627 5 9674
mp 359 9675 1185
mp 371 9676 1185
spec 92 17 1185
mp 9615 9677 9678
mp 740 9679 1185
* 7659 17
s 9681
= 7685 9682
imp 9683 89
all 9684
imp 9685 89
imp 3627 9686
all 9687
imp 9688 89
all 9689
imp 9690 89
* 6328 1
* 6356 17
s 9693
= 9692 9694
imp 9695 89
all 9696
imp 9697 89
imp 1044 9698
all 9699
imp 9700 89
all 9701
imp 9702 89
* 127 9682
+ 9704 17
* 7659 9705
s 9706
= 7685 9707
imp 9708 89
all 9709
imp 9710 89
imp 3627 9711
all 9712
* 17 7518
+ 9714 1
spec 9701 9715 1185
* 718 1
= 9717 5
imp 9718 89
all 9719
imp 9720 89
s 7761
* 7358 9722
* 112 9722
+ 9724 5
* 6087 9725
s 9726
= 1 9707
* 7659 1
s 9729
* 127 9730
+ 9731 1
* 7659 9732
s 9733
* 7661 9730
= 9734 9735
* 6356 1
s 9737
* 5 9738
+ 9739 1
* 6356 9740
s 9741
* 6356 5
s 9743
* 9744 9738
= 9742 9745
all 9746
spec 411 6087 1185
spec 9747 112 9748
spec 9736 5 9749
refl 9727
law 9751
subst 9728 9727 9723 9750 9752
* 7661 9682
= 7685 9754
imp 9755 89
all 9756
imp 9757 89
* 6356 364
s 9759
= 9717 9760
imp 9761 89
all 9762
imp 9763 89
* 9760 5
= 9717 9765
imp 9766 89
all 9767
imp 9768 89
imp 9764 9769
= 7611 17
imp 9771 89
all 9772
imp 9773 89
= 7611 69
imp 9775 89
all 9776
imp 9777 89
imp 9774 9778
all 9779
* 193 512
s 9781
spec 249 9782 1185
spec 9780 7358 9783
spec 9770 9722 9784
= 9692 9760
imp 9786 89
all 9787
imp 9788 89
imp 1068 9789
spec 9790 1 1185
spec 209 127 7250
mp 3627 3629 1185
mp 3514 9792 9793
mp 973 9794 1185
mp 1239 9791 9795
mp 7689 9785 9796
mp 9758 1185 9797
intro 9798
* 6356 112
s 9800
* 9760 9801
= 9692 9802
imp 9803 89
all 9804
imp 9805 89
subst 842 1 127 1185 2008
* 925 690
s 9808
* 9809 1
= 9810 5
imp 9811 89
all 9812
imp 9813 89
* 9722 7358
= 1 9754
* 7661 1
* 1 7661
= 9817 9818
spec 66 7358 1185
spec 9819 9722 9820
refl 9723
law 9822
subst 9816 9723 9815 9821 9823
* 5427 1
= 9825 9682
imp 9826 89
all 9827
imp 9828 89
= 9810 9801
imp 9830 89
all 9831
imp 9832 89
* 9801 5
= 9810 9834
imp 9835 89
all 9836
imp 9837 89
imp 9833 9838
* 1562 723
s 9840
* 9841 1
= 9842 17
imp 9843 89
all 9844
imp 9845 89
= 9842 69
imp 9847 89
all 9848
imp 9849 89
imp 9846 9850
all 9851
spec 249 5398 1185
spec 9852 9722 9853
spec 9839 7358 9854
* 5398 17
= 9856 9722
spec 9827 17 1185
mp 9857 9858 1185
intro 9859
mp 9829 9855 9860
subst 9814 9815 9723 9824 9861
subst 9806 127 1 9807 9862
mp 9758 1185 9863
intro 9864
mp 973 9799 9865
intro 9866
dne 9867
subst 9721 9723 9727 9753 9868
intro 9869
gen 9870
mp 9713 9716 9871
intro 9872
mp 9703 1185 9873
intro 9874
gen 9875
mp 9608 1185 9876
intro 9877
dne 9878
mp 9691 1185 9879
intro 9880
gen 9881
mp 9611 9680 9882
intro 9883
dne 9884
mp 9604 1185 9885
intro 9886
gen 9887
mp 9544 9593 9888
intro 9889
dne 9890
intro 9891
intro 9892
gen 9893
mp 9559 9589 9894
mp 9547 9551 9895
intro 9896
intro 9897
gen 9898
gen 9899
mp 443 9540 9900
intro 9901
s 148
* 17 9903
+ 9904 5
* 112 9905
s 9906
= 9907 1
* 17 17
* 5 9909
* 1 9910
* 1 17
+ 9912 8608
+ 9911 9913
+ 51 9914
s 348
* 9916 9903
= 1 9917
= 9917 1
+ 51 8608
+ 51 9912
* 9920 9921
+ 51 8586
+ 51 8584
* 9923 9924
= 9925 1
+ 9911 8608
+ 9921 9927
* 5 8589
+ 9929 8586
+ 9924 9930
= 9931 1
+ 9912 9927
+ 51 9933
+ 8584 9930
+ 51 9935
= 9936 216
+ 9929 1
+ 8584 9938
+ 8584 1
+ 9929 9940
= 9939 9941
+ 8609 8
+ 8609 1
+ 5 9944
= 9943 9945
all 9946
spec 34 9912 1185
spec 9947 9911 9948
spec 9942 8608 9949
refl 9934
law 9951
subst 9937 9933 9914 9950 9952
+ 9924 1
+ 51 9940
= 9954 9955
+ 8109 1
= 9957 9445
all 9958
spec 23 51 1185
spec 9959 9912 9960
spec 9956 9927 9961
subst 9932 9934 9915 9953 9962
* 51 9921
* 8608 9921
+ 9964 9965
* 51 9924
* 8586 9924
+ 9967 9968
= 9969 1
+ 9921 9965
+ 9924 9968
= 9972 9954
= 9968 1
+ 8608 9911
+ 8586 1
+ 1 8586
= 9976 9977
spec 15 8608 1185
spec 9978 9911 9979
* 8608 9912
+ 8906 9981
* 8586 51
* 8586 8584
+ 9983 9984
= 9985 1
+ 8608 9981
+ 8586 9984
= 9988 9976
= 9984 1
* 1 9909
* 5 9991
* 5 8588
* 17 9993
= 9994 1
* 64 9909
spec 8915 9909 8916
* 59 9909
* 69 8588
* 1 8588
= 9999 10000
= 70 9912
spec 66 5 1185
spec 10002 1 10003
refl 9998
law 10005
subst 10001 59 64 10004 10006
= 1 9999
* 148 1
* 112 59
= 10009 10010
all 10011
spec 86 5 1185
spec 10012 1 10013
spec 84 9909 10014
subst 10008 9998 9992 10015 10006
subst 9995 9998 9996 10007 10016
subst 9995 9996 9911 9997 10017
* 17 9912
* 5 10019
* 112 8584
* 17 10021
= 10022 70
= 10021 1
* 9912 17
* 8584 1
* 5 238
= 10026 10027
spec 85 17 8452
spec 10028 17 10029
* 70 17
* 148 112
= 10032 9102
= 238 9102
spec 66 17 1185
spec 10034 1 10035
refl 10031
law 10037
subst 10033 70 9912 10036 10038
= 1 10032
spec 8845 1 8846
spec 10011 17 10041
subst 10040 10031 10019 10042 10038
subst 10024 10031 10025 10039 10043
subst 10024 10025 9991 10030 10044
refl 10020
law 10046
subst 10023 10019 9991 10045 10047
* 17 238
= 8933 10049
spec 10012 17 10013
spec 10050 9912 10051
subst 9990 10020 9992 10048 10052
subst 9990 9992 9911 10018 10053
refl 9987
law 10055
subst 9989 9981 9911 10054 10056
+ 1 9984
= 9985 10058
spec 53 8608 1185
refl 9982
law 10061
subst 10059 8906 8608 10060 10062
subst 9986 9987 9975 10057 10063
* 8586 216
+ 9983 8933
= 10065 10066
* 8611 8
* 8611 5
+ 10069 8839
= 10068 10070
all 10071
spec 74 8608 1185
spec 10072 51 10073
spec 10067 9912 10074
subst 9974 9982 9975 10064 10075
subst 9974 9975 9927 9980 10076
refl 9971
law 10078
subst 9973 9965 9927 10077 10079
+ 1 9968
= 9969 10081
= 9967 1
* 51 51
* 51 9912
+ 10084 10085
* 51 8584
+ 10084 10087
= 10088 1
+ 51 10085
+ 51 10087
= 10091 216
spec 56 9912 1185
refl 10090
law 10094
subst 10092 10085 9912 10093 10095
+ 1 10087
= 10088 10097
spec 56 51 1185
refl 10086
law 10100
subst 10098 10084 51 10099 10101
subst 10089 10090 9921 10096 10102
* 51 216
+ 10084 55
= 10104 10105
spec 9414 51 9415
spec 10106 9912 10107
subst 10083 10086 9921 10103 10108
refl 9966
law 10110
subst 10082 9964 9921 10109 10111
subst 9970 9971 9928 10080 10112
* 9923 1
+ 55 8933
= 10114 10115
spec 8113 8608 8114
spec 10116 9921 10117
subst 9926 9966 9928 10113 10118
subst 9926 9928 9915 9963 10119
* 9920 402
* 9923 9903
= 10122 10114
= 9903 1
+ 9912 51
+ 1 8584
= 9940 10126
spec 15 9912 1185
spec 10127 51 10128
s 9912
+ 8584 51
= 1 10131
= 10131 1
+ 9912 0
s 10134
+ 8584 0
s 10136
= 10137 193
add0 9912
law 10139
refl 10135
law 10141
subst 10138 10134 9912 10140 10142
addS 9912 0
law 10144
subst 10133 10135 10130 10143 10145
refl 10125
law 10147
subst 10132 10125 10130 10146 10148
= 9903 193
refl 402
law 10151
subst 10150 70 9912 10036 10152
subst 10124 10130 10125 10149 10153
subst 10124 10125 9921 10129 10154
refl 10121
law 10156
subst 10123 402 9921 10155 10157
* 1 9903
= 9917 10159
= 9916 1
+ 8608 51
spec 9978 51 9979
s 8608
+ 8586 51
= 1 10165
= 10165 1
+ 8608 0
s 10168
+ 8586 0
s 10170
= 10171 193
add0 8608
law 10173
refl 10169
law 10175
subst 10172 10168 8608 10174 10176
addS 8608 0
law 10178
subst 10167 10169 10164 10177 10179
refl 10162
law 10181
subst 10166 10162 10164 10180 10182
= 9916 193
spec 10034 5 10035
refl 407
law 10186
subst 10184 69 8608 10185 10187
subst 10161 10164 10162 10183 10188
subst 10161 10162 9920 10163 10189
refl 408
law 10191
subst 10160 407 9920 10190 10192
subst 9919 10121 9922 10158 10193
subst 9919 9922 9915 10120 10194
subst 9918 408 9915 10195 10192
+ 9914 51
+ 8584 8586
+ 9929 10198
+ 10199 51
= 10200 1
+ 51 9913
+ 9911 10202
+ 9929 216
+ 51 9938
= 10204 10205
* 17 8614
+ 10207 8
+ 10207 1
+ 5 10209
= 10208 10210
all 10211
spec 34 9911 1185
spec 10212 51 10213
spec 10206 9913 10214
+ 9913 51
+ 9911 10216
+ 10198 51
+ 9929 10218
= 10219 9938
= 10218 1
+ 9912 9920
+ 8584 216
= 10223 9955
spec 9947 51 9948
spec 10224 8608 10225
+ 9912 10162
+ 8584 10165
= 10228 9940
refl 10227
law 10230
subst 10229 10162 9920 10163 10231
+ 10198 1
+ 8584 9976
= 10233 10234
+ 8609 5
+ 10236 1
= 10237 9943
all 10238
spec 23 9912 1185
spec 10239 8608 10240
spec 10235 51 10241
subst 10221 10227 10222 10232 10242
subst 10221 10222 10202 10226 10243
refl 10217
law 10245
subst 10220 10216 10202 10244 10246
+ 10199 1
+ 9929 10233
= 10248 10249
+ 10207 5
+ 10251 1
= 10252 10208
all 10253
spec 23 9911 1185
spec 10254 9913 10255
spec 10250 51 10256
subst 10201 10217 10203 10247 10257
subst 10201 10203 9915 10215 10258
s 9914
= 1 10200
+ 9914 0
s 10262
+ 10199 0
s 10264
= 10265 193
add0 9914
law 10267
refl 10263
law 10269
subst 10266 10262 9914 10268 10270
addS 9914 0
law 10272
subst 10201 10263 10260 10271 10273
refl 10197
law 10275
subst 10261 10197 10260 10274 10276
= 9907 193
= 9906 1
* 1 8608
+ 10280 5
+ 1 10281
* 17 10282
* 5 8586
+ 10284 17
+ 5 10285
* 112 10286
= 10287 1
* 17 10281
+ 70 10289
* 112 10285
+ 148 10291
= 10292 1
+ 9912 10289
+ 8584 10291
= 10295 9940
= 10291 1
* 17 10280
+ 10298 69
* 112 10284
+ 10300 348
= 10301 1
+ 9911 69
+ 9929 348
= 10304 9938
refl 10303
law 10306
subst 10305 69 8608 10185 10307
+ 1 348
= 10301 10309
= 10300 1
* 17 8608
* 1 10312
* 5 9302
= 10314 59
= 9302 1
* 8608 17
spec 10050 17 10051
* 69 17
= 9308 9102
refl 10319
law 10321
subst 10320 69 8608 10185 10322
= 1 9308
* 348 1
* 112 70
= 10325 10326
spec 8845 5 8846
spec 10327 17 10328
subst 10324 10319 10312 10329 10322
subst 10316 10319 10317 10323 10330
subst 10316 10317 9910 10318 10331
refl 10313
law 10333
subst 10315 10312 9910 10332 10334
* 9912 8608
spec 10028 8608 10029
* 70 8608
* 148 8586
= 10339 8587
refl 10338
law 10341
subst 10340 70 9912 10036 10342
= 1 10339
spec 10011 8608 10041
subst 10344 10338 10298 10345 10342
subst 10311 10338 10336 10343 10346
subst 10311 10336 10313 10337 10347
subst 10311 10313 9911 10335 10348
refl 10299
law 10350
subst 10310 10298 9911 10349 10351
subst 10302 10303 9927 10308 10352
+ 10284 1
* 112 10354
+ 10300 238
= 10355 10356
spec 8812 10280 8813
spec 10357 5 10358
subst 10297 10299 9927 10353 10359
refl 10294
law 10361
subst 10296 10289 9927 10360 10362
+ 1 10291
= 10292 10364
refl 10290
law 10366
subst 10365 70 9912 10036 10367
subst 10293 10294 9933 10363 10368
spec 8812 1 8813
spec 7957 10281 10370
subst 10288 10290 9933 10369 10371
subst 10288 9933 9914 9950 10372
= 9906 238
= 9905 1
+ 10281 1
+ 10285 5
= 10377 1
+ 10280 13
+ 10284 8
+ 5 10354
= 10380 10381
* 17 8611
+ 10383 8
+ 10383 1
+ 5 10385
= 10384 10386
all 10387
spec 34 10280 1185
spec 10388 1 10389
spec 10382 5 10390
+ 10280 8
+ 10284 18
= 10393 10354
refl 10392
law 10395
subst 10394 8 13 8158 10396
+ 10285 1
+ 10284 25
= 10398 10399
+ 10383 5
+ 10401 1
= 10402 10384
all 10403
spec 23 10280 1185
spec 10404 5 10405
spec 10400 1 10406
subst 10378 10392 10379 10397 10407
subst 10378 10379 10282 10391 10408
= 9905 13
= 9904 1
* 5 9921
* 17 9924
= 10413 1
+ 5 10280
spec 7276 10280 7277
* 5 9912
+ 7941 10417
* 17 8584
+ 7944 10419
= 10420 1
+ 5 10417
+ 17 10419
= 10423 25
= 10419 1
* 64 17
spec 8915 17 8916
* 59 17
* 69 112
= 10429 9102
refl 10428
law 10431
subst 10430 59 64 10004 10432
= 1 10429
spec 84 17 10014
subst 10434 10428 10417 10435 10432
subst 10425 10428 10426 10433 10436
subst 10425 10426 10280 10427 10437
refl 10422
law 10439
subst 10424 10417 10280 10438 10440
+ 1 10419
= 10420 10442
refl 10418
law 10444
subst 10443 7941 5 7967 10445
subst 10421 10422 10415 10441 10446
spec 7974 9912 7975
subst 10414 10418 10415 10447 10448
subst 10414 10415 10281 10416 10449
= 9904 70
refl 403
law 10452
subst 10451 402 9921 10155 10453
subst 10411 10412 10281 10450 10454
refl 404
law 10456
subst 10410 403 10281 10455 10457
subst 10375 10376 10282 10409 10458
refl 405
law 10460
subst 10374 404 10282 10459 10461
subst 10279 10283 9914 10373 10462
refl 406
law 10464
subst 10278 405 9914 10463 10465
subst 9908 10260 10197 10277 10466
subst 9908 10197 9915 10259 10467
subst 9908 9915 408 10196 10468
gen 10469
gen 10470
gen 10471
mp 412 9902 10472
intro 10473
* 957 5
* 5398 1
s 10476
= 10475 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
= 58 364
imp 10485 89
all 10486
spec 6084 193 1185
spec 220 1 1185
mp 220 10488 10489
imp 635 186
imp 1125 10491
spec 2596 17 2597
spec 10492 112 10493
+ 193 5
= 10495 17
spec 421 5 1185
+ 6 17
= 10498 1
+ 51 13
+ 168 5
= 1 10501
= 10501 1
+ 51 17
+ 10504 5
= 10505 1
+ 51 18
= 10507 216
refl 9445
law 10509
subst 10508 8 13 8158 10510
+ 10504 1
+ 51 25
= 10512 10513
spec 9959 5 9960
spec 10514 1 10515
subst 10506 9445 10500 10511 10516
= 10501 13
= 168 1
+ 5 51
spec 7276 51 7277
+ 17 51
= 1 10522
= 10522 1
+ 5 0
s 10525
+ 17 0
s 10527
= 10528 193
add0 5
law 10530
refl 10526
law 10532
subst 10529 10525 5 10531 10533
addS 5 0
law 10535
subst 10524 10526 6 10534 10536
refl 10520
law 10538
subst 10523 10520 6 10537 10539
subst 10519 10520 8109 10521 10540
refl 7
law 10542
subst 10518 6 8109 10541 10543
subst 10503 9957 10500 10517 10544
subst 10502 7 10500 10545 10543
+ 216 5
spec 9959 1 9960
spec 9958 5 10548
= 10498 42
= 6 1
+ 1 51
spec 15 1 1185
spec 14 51 10553
= 1 10520
= 10520 1
+ 1 0
s 10557
= 10526 193
add0 1
law 10560
refl 10558
law 10562
subst 10559 10557 1 10561 10563
addS 1 0
law 10565
subst 10556 10558 193 10564 10566
refl 10552
law 10568
subst 10555 10552 193 10567 10569
subst 10551 10552 216 10554 10570
refl 10495
law 10572
subst 10550 193 216 10571 10573
subst 10499 10547 10500 10549 10574
subst 10499 10500 7 10546 10575
subst 10499 7 17 1185 10576
mp 10496 10497 10577
intro 10578
mp 423 10494 10579
mp 862 10580 1185
mp 879 10490 10581
* 6231 5
s 9825
= 10583 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
* 957 1
* 956 956
* 956 10593
s 10594
= 10592 10595
imp 10596 89
all 10597
= 216 956
imp 10599 89
all 10600
imp 10601 89
spec 346 380 1185
= 216 568
imp 10604 89
all 10605
imp 10606 89
imp 229 10607
imp 7465 10608
spec 236 168 1185
spec 10609 364 10610
mp 7461 10611 7496
mp 6131 10612 1185
mp 10602 10603 10613
* 4871 5
s 9810
= 10615 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
* 561 6230
* 2900 10624
+ 10625 5
* 6231 10626
= 10627 10584
imp 10628 89
all 10629
imp 10630 89
* 283 5
* 283 956
* 10632 10633
+ 10634 1
spec 10621 10635 1185
* 957 10635
* 5398 10634
s 10638
= 10637 10639
spec 10629 10634 1185
= 10627 1
* 957 10634
+ 10643 10592
* 6231 10625
+ 10645 10583
= 10646 1
+ 10643 10595
* 6230 6230
* 6230 10649
s 10650
+ 10645 10651
= 10652 1
* 513 10634
s 10654
+ 10643 10655
* 758 10625
s 10657
+ 10645 10658
= 10659 1
+ 957 513
* 10661 10634
s 10662
+ 6231 758
* 10664 10625
s 10665
* 1 10625
s 10667
= 10666 10668
= 1 5427
= 5427 1
+ 283 168
* 10672 512
s 10673
+ 561 283
* 10675 519
s 10676
= 10677 1
+ 956 513
s 10679
= 1 10664
+ 6231 1
+ 6230 1
s 10683
= 10682 10684
spec 11 956 1185
spec 10685 513 10686
refl 10661
law 10688
subst 10681 10661 10680 10687 10689
= 10677 193
* 10675 1
+ 571 288
= 10692 10693
+ 563 5
* 10695 1
+ 6738 59
= 10696 10697
all 10698
spec 80 283 1185
spec 10699 168 10700
spec 10694 512 10701
refl 10674
law 10703
subst 10691 10673 10679 10702 10704
subst 10678 10680 10661 10690 10705
* 1 519
s 10707
= 5427 10708
+ 283 17
s 10710
= 1 10675
addS 283 17
law 10713
refl 10672
law 10715
subst 10712 10672 10711 10714 10716
= 563 193
+ 561 112
= 1 10719
refl 10710
law 10721
subst 10720 10710 127 1185 10722
refl 561
law 10724
subst 10718 127 10710 10723 10725
subst 8121 10711 10672 10717 10726
refl 5398
law 10728
subst 10709 561 10672 10727 10729
subst 10671 10674 10661 10706 10730
subst 10670 5398 10661 10731 10729
refl 10663
law 10733
subst 10669 10661 5398 10732 10734
+ 10643 10654
s 10736
+ 10645 10657
s 10738
= 10739 193
= 1 10665
* 10664 1
* 6231 1
* 758 1
+ 10743 10744
= 10742 10745
+ 4871 5
* 10747 1
* 4871 1
+ 10749 59
= 10748 10750
all 10751
spec 80 957 1185
spec 10752 513 10753
spec 10746 10634 10754
refl 10662
law 10756
subst 10741 10662 10736 10755 10757
refl 10737
law 10759
subst 10740 10736 10662 10758 10760
addS 10643 10654
law 10762
subst 10660 10737 10663 10761 10763
subst 10660 10663 10639 10735 10764
+ 10645 193
= 10652 10766
= 1 10657
= 10657 1
* 168 10632
* 512 10633
* 10770 10771
* 519 10624
* 1 10773
= 10774 10650
* 283 2900
= 1 10776
= 10776 1
* 168 5
* 283 10779
* 283 17
* 561 10781
= 10782 571
refl 10780
law 10784
subst 10783 10779 512 1185 10785
+ 10284 8584
+ 8608 10787
+ 5 10788
= 1 10782
= 10782 1
+ 5 8608
* 8753 10792
* 8090 8591
= 10794 1
+ 10792 10787
+ 8591 1
+ 17 9976
= 10797 10798
spec 7847 8608 7848
spec 10799 10787 10800
* 51 10792
* 112 10792
+ 10802 10803
* 51 8591
* 127 8591
+ 10805 10806
= 10807 1
+ 10792 10803
+ 8591 10806
= 10810 10797
= 10806 1
+ 8584 10284
+ 1 8609
= 9944 10814
spec 15 8584 1185
spec 10815 10284 10816
* 112 8608
+ 148 10818
* 127 8586
+ 146 10820
= 10821 1
+ 8584 10818
+ 8609 10820
= 10824 9944
= 10820 1
* 5 348
* 17 8579
= 10828 70
refl 10827
law 10830
subst 10829 348 8586 9007 10831
* 8584 17
* 8609 1
* 17 8455
= 10834 10835
spec 10012 112 10013
spec 10836 17 10837
* 148 17
* 146 112
= 10840 9102
refl 10839
law 10842
subst 10841 148 8584 9343 10843
= 1 10840
* 146 1
* 127 70
= 10846 10847
spec 9318 5 9319
spec 10848 17 10849
subst 10845 10839 10818 10850 10843
subst 10826 10839 10833 10844 10851
subst 10826 10833 10827 10838 10852
subst 10826 10827 10284 10832 10853
refl 10823
law 10855
subst 10825 10818 10284 10854 10856
+ 1 10820
= 10821 10858
refl 10819
law 10860
subst 10859 148 8584 9343 10861
subst 10822 10823 10813 10857 10862
* 127 25
+ 146 8455
= 10864 10865
* 364 8
+ 8457 8106
= 10867 10868
all 10869
spec 74 112 1185
spec 10870 5 10871
spec 10866 8608 10872
subst 10812 10819 10813 10863 10873
subst 10812 10813 10787 10817 10874
refl 10809
law 10876
subst 10811 10803 10787 10875 10877
+ 1 10806
= 10807 10879
= 10805 1
* 51 8608
+ 8417 10882
+ 2559 9389
= 10884 1
+ 5 10882
+ 17 9389
= 10887 25
spec 56 8608 1185
refl 10886
law 10890
subst 10888 10882 8608 10889 10891
+ 1 9389
= 10884 10893
refl 10883
law 10895
subst 10894 8417 5 9403 10896
subst 10885 10886 10792 10892 10897
spec 9410 8608 9416
subst 10881 10883 10792 10898 10899
refl 10804
law 10901
subst 10880 10802 10792 10900 10902
subst 10808 10809 10796 10878 10903
spec 9511 10792 9512
subst 10795 10804 10796 10904 10905
subst 10795 10796 10789 10801 10906
* 8753 10779
* 8090 10781
= 10909 9509
= 10781 1
* 10504 5
* 8753 17
= 10913 1
+ 8417 69
+ 2559 348
= 10916 1
+ 5 69
+ 17 348
= 10919 25
refl 10918
law 10921
subst 10920 69 8608 10185 10922
= 10916 10309
refl 10915
law 10925
subst 10924 8417 5 9403 10926
subst 10917 10918 10792 10923 10927
= 9490 9493
spec 8113 17 8114
spec 10929 5 10930
subst 10914 10915 10792 10928 10931
= 10781 9912
= 283 1
spec 5836 51 5837
= 1 8961
= 8961 1
= 8966 193
add0 17
law 10939
refl 10528
law 10941
subst 10938 10527 17 10940 10942
addS 17 0
law 10944
subst 10937 10528 168 10943 10945
refl 10522
law 10947
subst 10936 10522 168 10946 10948
subst 10934 10522 10504 10935 10949
refl 10779
law 10951
subst 10933 168 10504 10950 10952
subst 10911 10912 10792 10932 10953
refl 10908
law 10955
subst 10910 10779 10792 10954 10956
* 1 10781
= 10782 10958
subst 10959 283 8753 8979 10785
subst 10791 10908 10793 10957 10960
subst 10791 10793 10789 10907 10961
subst 10790 10780 10789 10962 10785
+ 5 8584
* 10504 10964
+ 17 8609
* 8753 10966
= 10967 1
+ 8608 10284
+ 10964 10969
+ 8586 10383
+ 10966 10971
= 10972 1
+ 8584 10969
+ 5 10974
+ 8609 10971
+ 17 10976
= 10977 25
= 10976 1
+ 8608 10813
+ 8609 10383
+ 8586 10981
= 10982 9976
refl 10980
law 10984
subst 10983 10813 10787 10817 10985
+ 8609 9976
+ 8586 9944
= 10987 10988
+ 8724 8
+ 8724 1
+ 5 10991
= 10990 10992
all 10993
spec 34 8584 1185
spec 10994 8608 10995
spec 10989 10284 10996
subst 10979 10980 10788 10986 10997
refl 10975
law 10999
subst 10978 10974 10788 10998 11000
+ 10966 1
+ 17 9944
= 11002 11003
spec 7847 8584 7848
spec 11004 10969 11005
subst 10973 10975 10789 11001 11006
* 51 10964
* 17 10964
+ 11008 11009
* 51 10966
* 112 10966
+ 11011 11012
= 11013 1
+ 10964 11009
+ 10966 11012
= 11016 11002
= 11012 1
+ 69 10419
* 112 8609
+ 348 11020
= 11021 1
+ 8608 10419
+ 8586 11020
= 11024 9976
= 11020 1
* 8608 112
spec 10050 112 10051
* 348 127
= 11029 8447
refl 10429
law 11031
subst 11030 69 8608 10185 11032
= 1 11029
spec 10327 112 10328
subst 11034 10429 10419 11035 11032
subst 11026 10429 11027 11033 11036
subst 11026 11027 10284 11028 11037
refl 11023
law 11039
subst 11025 10419 10284 11038 11040
+ 1 11020
= 11021 11042
refl 11019
law 11044
subst 11043 69 8608 10185 11045
subst 11022 11023 10969 11041 11046
* 112 25
+ 348 238
= 11048 11049
spec 8812 5 8813
spec 11050 8584 11051
subst 11018 11019 10969 11047 11052
refl 11015
law 11054
subst 11017 11009 10969 11053 11055
+ 1 11012
= 11013 11057
= 11011 1
+ 8417 10087
* 51 8609
+ 2559 11061
= 11062 1
+ 5 10087
+ 17 11061
= 11065 25
spec 56 8584 1185
refl 11064
law 11068
subst 11066 10087 8584 11067 11069
+ 1 11061
= 11062 11071
refl 11060
law 11073
subst 11072 8417 5 9403 11074
subst 11063 11064 10964 11070 11075
spec 9410 8584 9416
subst 11059 11060 10964 11076 11077
refl 11010
law 11079
subst 11058 11008 10964 11078 11080
subst 11014 11015 10970 11056 11081
spec 10929 10964 10930
subst 10968 11010 10970 11082 11083
subst 10968 10970 10789 11007 11084
* 10504 10632
* 8753 2900
= 11087 9490
= 2900 1
* 8753 5
* 8090 17
= 11091 1
+ 8417 148
+ 2559 146
= 11094 1
+ 5 148
+ 17 146
= 11097 25
refl 11096
law 11099
subst 11098 148 8584 9343 11100
+ 1 146
= 11094 11102
refl 11093
law 11104
subst 11103 8417 5 9403 11105
subst 11095 11096 10964 11101 11106
spec 9511 5 9512
subst 11092 11093 10964 11107 11108
= 2900 9912
refl 10632
law 11111
subst 11110 283 8753 8979 11112
subst 11089 11090 10964 11109 11113
refl 11086
law 11115
subst 11088 10632 10964 11114 11116
* 1 2900
= 10776 11118
refl 10770
law 11120
subst 11119 168 10504 10950 11121
subst 10778 11086 10965 11117 11122
subst 10778 10965 10789 11085 11123
subst 10778 10789 10780 10963 11124
subst 10778 10780 956 10786 11125
subst 10777 10770 956 11126 11121
* 6230 1
= 11128 10650
= 1 10773
= 10773 1
* 512 283
* 11132 956
* 519 561
* 11134 6230
* 1 6230
= 11135 11136
* 519 1
= 11138 10707
spec 66 512 1185
spec 11139 283 11140
refl 11133
law 11142
subst 11137 11132 956 11141 11143
= 1 11135
* 11134 1
* 519 571
= 11146 11147
* 690 5
* 11149 1
* 690 59
= 11150 11151
all 11152
spec 86 512 1185
spec 11153 283 11154
spec 11148 956 11155
subst 11145 11133 10771 11156 11143
subst 11131 11133 10593 11144 11157
refl 10771
law 11159
subst 11130 10771 10593 11158 11160
refl 10594
law 11162
subst 11129 10593 10771 11161 11163
subst 10775 956 10770 11127 11164
* 2900 1
* 758 11166
* 10776 11138
= 11167 11168
* 3743 59
* 690 1
* 568 11171
= 11170 11172
all 11173
* 6734 59
* 1424 70
= 11175 11176
all 11177
all 11178
spec 354 168 1185
spec 11179 512 11180
spec 11174 10632 11181
spec 11169 10633 11182
subst 10769 10772 10594 11165 11183
refl 10654
law 11185
subst 10768 10654 10594 11184 11186
refl 10648
law 11188
subst 10767 10594 10654 11187 11189
subst 10653 10656 10639 10765 11190
+ 10645 1
= 10646 11192
refl 10644
law 11194
subst 11193 10592 10595 1185 11195
subst 10647 10648 10639 11191 11196
+ 10625 1
* 6231 11198
+ 10645 10743
= 11199 11200
* 4871 8
+ 10615 10749
= 11202 11203
all 11204
spec 74 957 1185
spec 11205 10634 11206
spec 11201 1 11207
subst 10642 10644 10639 11197 11208
mp 10640 10641 11209
intro 11210
mp 10631 10636 11211
intro 11212
mp 10623 1185 11213
intro 11214
gen 11215
mp 10598 10614 11216
intro 11217
dne 11218
mp 10591 1185 11219
intro 11220
gen 11221
mp 10487 10582 11222
intro 11223
dne 11224
mp 10484 1185 11225
intro 11226
gen 11227
mp 378 1185 11228
intro 11229
dne 11230
intro 11231
intro 11232
intro 11233
intro 11234
gen 11235
gen 11236
gen 11237
gen 11238
mp 401 10474 11239
intro 11240
* 8579 69
= 11242 1
* 112 83
* 112 69
* 127 11245
= 11246 1
* 112 8914
* 146 148
= 1 11249
spec 10848 70 10849
refl 350
law 11252
subst 11250 350 11248 11251 11253
= 11246 8455
= 11245 1
* 17 148
= 1 11257
= 11257 1
= 11257 70
refl 8914
law 11261
subst 11260 70 9912 10036 11262
subst 11259 10417 10280 10438 11263
subst 11258 8914 10280 11264 11262
* 17 64
= 10818 1
* 1 69
= 10827 59
refl 11268
law 11270
subst 11269 69 8608 10185 11271
* 9912 5
spec 10028 5 10029
* 70 5
= 10839 9912
refl 11275
law 11277
subst 11276 70 9912 10036 11278
= 1 10839
spec 10011 5 10041
subst 11280 11275 11266 11281 11278
subst 11267 11275 11273 11279 11282
subst 11267 11273 11268 11274 11283
subst 11267 11268 10280 11272 11284
= 11245 238
refl 83
law 11287
subst 11286 59 64 10004 11288
subst 11256 11266 10280 11285 11289
subst 11256 10280 8914 11265 11290
refl 11244
law 11292
subst 11255 83 8914 11291 11293
subst 11247 11248 350 11254 11294
spec 9317 59 9320
subst 11243 11244 350 11295 11296
gen 11297
gen 11298
gen 11299
gen 11300
mp 355 11241 11301
intro 11302
spec 337 1 1185
mp 229 11304 1185
* 168 1
* 17 9909
s 11307
= 11306 11308
imp 11309 89
all 11310
imp 11311 89
s 59
* 6 11313
= 11314 341
spec 11310 11313 1185
s 64
* 193 11317
* 1 1
* 1 11319
s 11320
= 11318 11321
subst 839 5 193 1185 2463
s 6
* 6 5
s 11325
* 11324 11326
= 11327 1
+ 11319 11320
+ 11319 11329
+ 11319 11330
+ 1 11331
+ 1 11332
+ 1 11333
+ 51 11334
+ 51 11335
* 193 193
* 193 11337
s 11338
* 6 6
* 6 11340
s 11341
= 1 11342
= 11342 1
+ 11335 51
+ 339 340
+ 339 11346
+ 339 11347
+ 5 11348
+ 5 11349
+ 5 11350
+ 51 11351
+ 11352 51
= 11353 1
+ 11334 51
+ 51 11355
+ 11351 51
+ 51 11357
= 11358 216
= 11357 1
+ 51 11333
+ 1 11361
spec 9446 11333 9448
+ 11333 51
+ 1 11364
+ 11350 51
+ 5 11366
= 11367 8
= 11366 1
+ 51 11332
+ 1 11370
spec 9446 11332 9448
+ 11332 51
+ 1 11373
+ 11349 51
+ 5 11375
= 11376 8
= 11375 1
+ 51 11331
+ 1 11379
spec 9446 11331 9448
+ 11331 51
+ 1 11382
+ 11348 51
+ 5 11384
= 11385 8
= 11384 1
+ 51 11330
+ 11319 11388
+ 339 216
+ 339 1
+ 51 11391
= 11390 11392
+ 9909 8
+ 9909 1
+ 5 11395
= 11394 11396
all 11397
spec 34 11319 1185
spec 11398 51 11399
spec 11393 11330 11400
+ 11330 51
+ 11319 11402
+ 11347 51
+ 339 11404
= 11405 11391
= 11404 1
+ 51 11329
+ 11319 11408
spec 11393 11329 11400
+ 11329 51
+ 11319 11411
+ 11346 51
+ 339 11413
= 11414 11391
= 11413 1
+ 51 11320
+ 11319 11417
spec 11393 11320 11400
+ 11320 51
+ 11319 11420
+ 340 51
+ 339 11422
= 11423 11391
+ 340 1
+ 1 340
= 11425 11426
spec 15 11320 1185
spec 11427 51 11428
refl 11421
law 11430
subst 11424 11420 11417 11429 11431
+ 11346 1
+ 339 11425
= 11433 11434
+ 9909 5
+ 11436 1
= 11437 11394
all 11438
spec 23 11319 1185
spec 11439 11320 11440
spec 11435 51 11441
subst 11416 11421 11418 11432 11442
subst 11416 11418 11408 11419 11443
refl 11412
law 11445
subst 11415 11411 11408 11444 11446
+ 11347 1
+ 339 11433
= 11448 11449
spec 11439 11329 11440
spec 11450 51 11451
subst 11407 11412 11409 11447 11452
subst 11407 11409 11388 11410 11453
refl 11403
law 11455
subst 11406 11402 11388 11454 11456
+ 11348 1
+ 339 11448
= 11458 11459
spec 11439 11330 11440
spec 11460 51 11461
subst 11387 11403 11389 11457 11462
subst 11387 11389 11379 11401 11463
refl 11383
law 11465
subst 11386 11382 11379 11464 11466
+ 11349 1
+ 5 11458
= 11468 11469
spec 22 11331 7890
spec 11470 51 11471
subst 11378 11383 11380 11467 11472
subst 11378 11380 11370 11381 11473
refl 11374
law 11475
subst 11377 11373 11370 11474 11476
+ 11350 1
+ 5 11468
= 11478 11479
spec 22 11332 7890
spec 11480 51 11481
subst 11369 11374 11371 11477 11482
subst 11369 11371 11361 11372 11483
refl 11365
law 11485
subst 11368 11364 11361 11484 11486
+ 11351 1
+ 5 11478
= 11488 11489
spec 22 11333 7890
spec 11490 51 11491
subst 11360 11365 11362 11487 11492
subst 11360 11362 11335 11363 11493
refl 11356
law 11495
subst 11359 11355 11335 11494 11496
+ 11352 1
+ 51 11488
= 11498 11499
spec 9959 11334 9960
spec 11500 51 11501
subst 11354 11356 11336 11497 11502
s 11335
= 1 11353
+ 11335 0
s 11506
+ 11352 0
s 11508
= 11509 193
add0 11335
law 11511
refl 11507
law 11513
subst 11510 11506 11335 11512 11514
addS 11335 0
law 11516
subst 11354 11507 11504 11515 11517
refl 11345
law 11519
subst 11505 11345 11504 11518 11520
= 11342 193
= 11341 1
+ 1 11319
+ 1 11524
+ 51 11525
* 216 11526
+ 5 339
+ 5 11528
+ 51 11529
* 8109 11530
= 11531 1
+ 1 11330
+ 11526 11533
+ 5 11347
+ 11530 11535
= 11536 1
+ 11525 11533
+ 51 11538
+ 11529 11535
+ 51 11540
= 11541 216
= 11540 1
+ 11524 11533
+ 1 11544
+ 11528 11535
+ 5 11546
= 11547 8
= 11546 1
+ 11319 11533
+ 1 11550
+ 339 11535
+ 5 11552
= 11553 8
+ 339 8
+ 5 11391
= 11555 11556
spec 11398 1 11399
spec 11557 11330 11558
refl 11551
law 11560
subst 11554 11550 11332 11559 11561
+ 11528 1
= 11563 11556
spec 22 11319 7890
spec 11564 11533 11565
subst 11549 11551 11333 11562 11566
refl 11545
law 11568
subst 11548 11544 11333 11567 11569
+ 11529 1
+ 5 11563
= 11571 11572
spec 22 11524 7890
spec 11573 11533 11574
subst 11543 11545 11334 11570 11575
refl 11539
law 11577
subst 11542 11538 11334 11576 11578
+ 11530 1
+ 51 11571
= 11580 11581
spec 9959 11525 9960
spec 11582 11533 11583
subst 11537 11539 11335 11579 11584
* 51 11526
* 1 11526
+ 11586 11587
* 51 11530
* 5 11530
+ 11589 11590
= 11591 1
+ 11526 11587
+ 11530 11590
= 11594 11580
= 11590 1
* 1 11525
+ 52 11597
* 5 11529
+ 7941 11599
= 11600 1
+ 1 11597
+ 5 11599
= 11603 8
= 11599 1
* 1 11524
+ 11319 11606
* 5 11528
+ 339 11608
= 11609 11391
* 5 8
+ 339 59
= 11611 11612
spec 73 1 7995
spec 11613 11319 11614
refl 11607
law 11616
subst 11610 11606 11329 11615 11617
spec 11613 11524 11614
subst 11605 11607 11330 11618 11619
refl 11602
law 11621
subst 11604 11597 11330 11620 11622
+ 1 11599
= 11600 11624
refl 11598
law 11626
subst 11625 52 1 8003 11627
subst 11601 11602 11533 11623 11628
spec 8010 11525 8011
subst 11596 11598 11533 11629 11630
refl 11593
law 11632
subst 11595 11587 11533 11631 11633
+ 1 11590
= 11591 11635
= 11589 1
* 51 11525
+ 10084 11638
* 51 11529
+ 10084 11640
= 11641 1
+ 51 11638
+ 51 11640
= 11644 216
= 11640 1
* 51 11524
+ 55 11647
* 51 11528
+ 8417 11649
= 11650 1
+ 1 11647
+ 5 11649
= 11653 8
= 11649 1
* 51 11319
+ 55 11656
* 51 339
+ 8417 11658
= 11659 1
+ 1 11656
+ 5 11658
= 11662 8
spec 56 11319 1185
refl 11661
law 11665
subst 11663 11656 11319 11664 11666
+ 1 11658
= 11659 11668
refl 11657
law 11670
subst 11669 55 1 8514 11671
subst 11660 11661 11524 11667 11672
spec 9414 1 9415
spec 9413 11319 11674
subst 11655 11657 11524 11673 11675
refl 11652
law 11677
subst 11654 11647 11524 11676 11678
+ 1 11649
= 11650 11680
refl 11648
law 11682
subst 11681 55 1 8514 11683
subst 11651 11652 11525 11679 11684
spec 9413 11524 11674
subst 11646 11648 11525 11685 11686
refl 11643
law 11688
subst 11645 11638 11525 11687 11689
+ 1 11640
= 11641 11691
refl 11639
law 11693
subst 11692 10084 51 10099 11694
subst 11642 11643 11526 11690 11695
spec 10106 11525 10107
subst 11637 11639 11526 11696 11697
refl 11588
law 11699
subst 11636 11586 11526 11698 11700
subst 11592 11593 11534 11634 11701
spec 8113 1 8114
spec 8112 11526 11703
subst 11532 11588 11534 11702 11704
subst 11532 11534 11335 11585 11705
* 216 11337
* 8109 11340
= 11708 8110
= 11340 1
* 216 216
* 8109 8109
= 11712 1
+ 216 11524
spec 9958 11524 10548
* 1 216
+ 10104 11716
* 51 8109
* 5 8109
+ 11718 11719
= 11720 1
+ 216 11716
+ 8109 11719
= 11723 9957
= 11719 1
+ 52 11319
+ 7941 339
+ 1 339
= 11727 11728
refl 11726
law 11730
subst 11729 52 1 8003 11731
spec 8010 1 8011
subst 11725 11726 11524 11732 11733
refl 11722
law 11735
subst 11724 11716 11524 11734 11736
+ 1 11719
= 11720 11738
= 11718 1
+ 10084 8417
= 11741 1
+ 51 55
+ 51 8417
= 11744 216
refl 11743
law 11746
subst 11745 55 1 8514 11747
+ 1 8417
= 11741 11749
refl 10105
law 11751
subst 11750 10084 51 10099 11752
subst 11742 11743 216 11748 11753
spec 10106 1 10107
subst 11740 10105 216 11754 11755
refl 11717
law 11757
subst 11739 10104 216 11756 11758
subst 11721 11722 11714 11737 11759
spec 8112 216 11703
subst 11713 11717 11714 11760 11761
subst 11713 11714 11526 11715 11762
* 216 193
* 8109 6
= 11765 8110
refl 11764
law 11767
subst 11766 193 216 10571 11768
* 1 6
= 11340 11770
refl 11337
law 11772
subst 11771 193 216 10571 11773
subst 11710 11764 11711 11769 11774
subst 11710 11711 11526 11763 11775
refl 11707
law 11777
subst 11709 11337 11526 11776 11778
* 1 11340
= 11341 11780
refl 11338
law 11782
subst 11781 193 216 10571 11783
subst 11523 11707 11527 11779 11784
subst 11523 11527 11335 11706 11785
refl 11339
law 11787
subst 11522 11338 11335 11786 11788
subst 11344 11504 11345 11521 11789
subst 11344 11345 11336 11503 11790
subst 11343 11339 11336 11791 11788
+ 51 216
+ 51 11524
* 11793 11794
+ 51 8109
+ 51 11528
* 11796 11797
= 11798 1
+ 1 11533
+ 51 11800
+ 11794 11801
+ 5 11535
+ 51 11803
+ 11797 11804
= 11805 1
+ 11524 11801
+ 51 11807
+ 11528 11804
+ 51 11809
= 11810 216
= 11809 1
+ 11319 11801
+ 1 11813
+ 339 11804
+ 5 11815
= 11816 8
= 11815 1
+ 11319 11800
+ 51 11819
+ 339 11803
+ 51 11821
= 11822 216
= 11821 1
spec 11557 11533 11558
subst 11824 11551 11333 11562 11825
refl 11820
law 11827
subst 11823 11819 11333 11826 11828
spec 11393 11800 11400
subst 11818 11820 11361 11829 11830
refl 11814
law 11832
subst 11817 11813 11361 11831 11833
spec 11564 11801 11565
subst 11812 11814 11362 11834 11835
subst 11812 11362 11335 11363 11836
refl 11808
law 11838
subst 11811 11807 11335 11837 11839
+ 11797 1
+ 51 11563
= 11841 11842
spec 9959 11524 9960
spec 11843 11801 11844
subst 11806 11808 11336 11840 11845
* 51 11794
* 216 11794
+ 11847 11848
* 51 11797
* 8109 11797
+ 11850 11851
= 11852 1
+ 11794 11848
+ 11797 11851
= 11855 11841
= 11851 1
+ 1 11329
+ 11794 11858
+ 5 11346
+ 11797 11860
= 11861 1
+ 11524 11858
+ 51 11863
+ 11528 11860
+ 51 11865
= 11866 216
= 11865 1
+ 11319 11858
+ 1 11869
+ 339 11860
+ 5 11871
= 11872 8
spec 11557 11329 11558
refl 11870
law 11875
subst 11873 11869 11533 11874 11876
spec 11564 11858 11565
subst 11868 11870 11800 11877 11878
refl 11864
law 11880
subst 11867 11863 11800 11879 11881
spec 11843 11858 11844
subst 11862 11864 11801 11882 11883
* 1 11794
+ 11847 11885
* 5 11797
+ 11850 11887
= 11888 1
+ 11794 11885
+ 11797 11887
= 11891 11841
= 11887 1
+ 52 11606
+ 7941 11608
= 11895 1
+ 1 11606
+ 5 11608
= 11898 8
refl 11897
law 11900
subst 11899 11606 11329 11615 11901
+ 1 11608
= 11895 11903
refl 11894
law 11905
subst 11904 52 1 8003 11906
subst 11896 11897 11858 11902 11907
spec 8010 11524 8011
subst 11893 11894 11858 11908 11909
refl 11890
law 11911
subst 11892 11885 11858 11910 11912
+ 1 11887
= 11888 11914
= 11850 1
+ 10084 11647
+ 10084 11649
= 11918 1
+ 51 11647
+ 51 11649
= 11921 216
refl 11920
law 11923
subst 11922 11647 11524 11676 11924
= 11918 11680
refl 11917
law 11927
subst 11926 10084 51 10099 11928
subst 11919 11920 11794 11925 11929
spec 10106 11524 10107
subst 11916 11917 11794 11930 11931
refl 11886
law 11933
subst 11915 11847 11794 11932 11934
subst 11889 11890 11859 11913 11935
spec 8112 11794 11703
subst 11857 11886 11859 11936 11937
subst 11857 11859 11801 11884 11938
refl 11854
law 11940
subst 11856 11848 11801 11939 11941
+ 1 11851
= 11852 11943
refl 11849
law 11945
subst 11944 11847 11794 11932 11946
subst 11853 11854 11802 11942 11947
* 11796 1
+ 55 8110
= 11949 11950
spec 8113 216 8114
spec 11951 11794 11952
subst 11799 11849 11802 11948 11953
subst 11799 11802 11336 11846 11954
* 193 1
s 11956
* 11793 11957
* 11796 11326
= 11959 11949
= 11326 1
+ 11524 51
+ 11528 51
= 11963 1
+ 51 11319
+ 1 11965
spec 9446 11319 9448
+ 11319 51
+ 1 11968
+ 339 51
+ 5 11970
= 11971 8
= 11391 11728
spec 15 11319 1185
spec 11973 51 11974
refl 11969
law 11976
subst 11972 11968 11965 11975 11977
spec 11564 51 11565
subst 11964 11969 11966 11978 11979
subst 11964 11966 11794 11967 11980
s 11524
= 1 11963
+ 11524 0
s 11984
+ 11528 0
s 11986
= 11987 193
add0 11524
law 11989
refl 11985
law 11991
subst 11988 11984 11524 11990 11992
addS 11524 0
law 11994
subst 11964 11985 11982 11993 11995
refl 11962
law 11997
subst 11983 11962 11982 11996 11998
= 11326 193
= 11325 1
* 216 1
* 8109 5
= 12003 1
+ 55 11319
+ 8417 339
= 12006 11728
refl 12005
law 12008
subst 12007 55 1 8514 12009
spec 8112 1 11703
subst 12004 12005 11524 12010 12011
= 11325 64
refl 11956
law 12014
subst 12013 193 216 10571 12015
subst 12001 12002 11524 12012 12016
refl 11957
law 12018
subst 12000 11956 11524 12017 12019
subst 11961 11982 11962 11999 12020
subst 11961 11962 11794 11981 12021
refl 11958
law 12023
subst 11960 11957 11794 12022 12024
* 1 11326
= 11327 12026
s 193
= 11324 1
+ 216 51
+ 8109 51
= 12031 1
+ 51 10552
+ 51 10520
= 12034 216
refl 12033
law 12036
subst 12035 10552 216 10554 12037
spec 9958 51 10548
subst 12032 12033 11793 12038 12039
s 216
= 1 12031
+ 216 0
s 12043
+ 8109 0
s 12045
= 12046 193
add0 216
law 12048
refl 12044
law 12050
subst 12047 12043 216 12049 12051
addS 216 0
law 12053
subst 12032 12044 12041 12052 12054
refl 12030
law 12056
subst 12042 12030 12041 12055 12057
= 11324 193
refl 12028
law 12060
subst 12059 193 216 10571 12061
subst 12029 12041 12030 12058 12062
subst 12029 12030 11793 12040 12063
* 12028 11957
refl 12065
law 12066
subst 12027 12028 11793 12064 12067
subst 11328 11958 11795 12025 12068
subst 11328 11795 11336 11955 12069
subst 11328 11336 11339 11792 12070
subst 11322 193 5 11323 12071
mp 11315 11316 12072
intro 12073
mp 11312 1185 12074
intro 12075
gen 12076
mp 196 11305 12077
intro 12078
dne 12079
intro 12080
gen 12081
mp 347 11303 12082
intro 12083
spec 198 1 1185
imp 229 2633
spec 189 0 1185
spec 12086 1 12087
mp 229 12088 1185
subst 842 1 0 1185 2008
mp 2632 12089 12090
intro 12091
mp 192 12085 12092
intro 12093
gen 12094
mp 338 12084 12095
intro 12096
imp 316 89
all 12098
= 6543 17
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 616 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
* 193 5
spec 300 12110 1185
spec 12109 17 12111
imp 624 89
all 12113
imp 12114 89
spec 12113 1 1185
imp 6550 624
* 381 1
+ 12118 5
= 12119 512
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 1142 12124
imp 12125 89
imp 12126 1151
all 12127
= 309 519
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 307 12133
imp 12134 89
= 519 318
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 307 12140
imp 12141 89
imp 12135 12142
all 12143
all 12144
spec 329 112 1185
spec 12145 17 12146
spec 12128 5 12147
spec 12117 1 12148
mp 316 12149 1185
mp 325 12116 12150
intro 12151
mp 12115 1185 12152
intro 12153
gen 12154
mp 12099 12112 12155
intro 12156
dne 12157
gen 12158
gen 12159
gen 12160
mp 336 12097 12161
intro 12162
mp 315 1185 6677
intro 12164
dne 12165
mp 307 1185 12166
mp 313 1185 1185
intro 12168
intro 12169
mp 315 1185 12170
intro 12171
dne 12172
spec 464 1 1185
= 1 6690
subst 12175 309 127 1185 6700
subst 4121 309 318 6701 12176
mp 319 12174 12177
intro 12178
mp 466 1185 12179
intro 12180
gen 12181
mp 312 12173 12182
intro 12183
dne 12184
mp 322 12167 12185
intro 12186
intro 12187
gen 12188
gen 12189
gen 12190
gen 12191
mp 330 12163 12192
intro 12193
= 289 168
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 287 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 299 12204
all 12205
+ 11306 5
= 12207 0
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 4725 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
ind 299
+ 58 0
= 12219 0
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 220 12224
imp 12225 89
spec 12215 0 1185
mp 220 1185 10489
* 193 0
+ 12229 0
= 12230 0
spec 12221 0 1185
* 6 0
+ 12233 0
= 12234 1
mul0 193
law 12236
add0 12229
law 12238
subst 12235 12229 0 12237 12239
mp 12231 12232 12240
intro 12241
mp 12223 12228 12242
intro 12243
mp 12226 12227 12244
intro 12245
mp 12217 12218 12246
+ 571 5
= 12248 283
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 920 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
mp 293 1185 1185
intro 12259
intro 12260
mp 295 1185 12261
intro 12262
dne 12263
+ 6738 5
= 12265 561
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 3627 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
= 6 283
imp 12276 89
s 168
+ 12278 1
= 12279 561
imp 12280 89
all 12281
imp 12282 89
+ 571 168
= 12284 283
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 12283 12289
imp 12290 89
spec 12273 6 1185
imp 10519 89
s 283
+ 12294 1
= 12295 5
imp 12296 89
all 12297
imp 12298 89
imp 12293 12299
imp 1203 12300
spec 210 6 1185
spec 12301 283 12302
mp 2702 12303 1185
mp 12277 12304 1185
mp 12283 1185 12305
+ 288 6
= 12307 168
spec 12286 1 1185
+ 568 168
= 12310 1
s 289
s 6722
= 12313 193
refl 12312
law 12315
subst 12314 289 17 1185 12316
addS 288 5
law 12318
subst 12311 12312 168 12317 12319
mp 12308 12309 12320
intro 12321
mp 12288 12306 12322
intro 12323
mp 12291 12292 12324
intro 12325
mp 12275 1185 12326
intro 12327
+ 571 0
= 12329 283
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
imp 7465 12334
imp 12335 89
spec 12273 0 1185
spec 220 112 1185
mp 7465 1185 12338
* 283 193
+ 12340 0
= 12341 168
spec 12331 193 1185
+ 7152 0
= 12344 1
+ 288 283
= 6996 1
+ 64 1
+ 64 168
= 12348 12349
= 1 561
= 1 168
refl 6
law 12353
subst 12352 6 283 1185 12354
refl 283
law 12356
subst 12351 283 6 12355 12357
+ 58 6
refl 12359
law 12360
subst 12350 6 283 12358 12361
subst 12347 12307 168 12320 12362
mulS 283 1
law 12364
add0 12340
law 12366
subst 12345 12340 12346 12365 12367
subst 12345 12346 168 12363 12368
mp 12342 12343 12369
intro 12370
mp 12333 12339 12371
intro 12372
mp 12336 12337 12373
intro 12374
mp 12275 1185 12375
intro 12376
mp 12277 12328 12377
intro 12378
dne 12379
mp 12275 1185 12380
intro 12381
gen 12382
mp 292 12264 12383
intro 12384
dne 12385
intro 12386
mp 295 1185 6885
intro 12388
dne 12389
mp 287 12387 12390
mp 12258 1185 12391
intro 12392
gen 12393
mp 298 1185 12394
intro 12395
dne 12396
intro 12397
gen 12398
mp 12206 12247 12399
gen 12400
mp 301 12194 12401
intro 12402
= 8 283
imp 12404 89
all 12405
imp 12406 89
imp 12407 268
imp 229 12408
all 12409
imp 12410 272
imp 12411 89
imp 12412 89
imp 229 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 280 12418
all 12419
imp 2666 268
imp 229 12421
all 12422
imp 12423 200
imp 12424 89
imp 12425 89
imp 229 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
ind 280
= 59 168
imp 12433 89
all 12434
imp 12435 89
imp 2666 12436
imp 229 12437
all 12438
imp 102 89
imp 12439 12440
imp 12441 89
imp 12442 89
imp 220 12443
imp 12444 89
spec 12429 193 1185
= 216 0
imp 12447 89
all 12448
imp 12449 89
spec 181 0 1185
imp 108 229
imp 225 12452
all 12453
spec 125 51 1185
spec 12454 1 12455
spec 12453 0 12456
mp 229 12457 1185
mp 2666 12458 1185
mp 12450 12451 12459
intro 12460
dne 12461
intro 12462
intro 12463
gen 12464
mp 12439 1185 12465
mp 102 12466 6525
intro 12467
mp 12442 12228 12468
intro 12469
mp 12445 12446 12470
intro 12471
mp 12431 12432 12472
= 8 561
imp 12474 89
all 12475
imp 12476 89
imp 12477 268
imp 229 12478
all 12479
imp 635 89
imp 12480 12481
imp 12482 89
imp 12483 89
imp 229 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
* 5 168
= 216 12490
imp 12491 89
all 12492
imp 12493 89
* 17 283
= 59 12495
imp 12496 89
all 12497
imp 12498 89
imp 12407 12499
imp 229 12500
all 12501
= 113 12490
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12502 12507
imp 12508 89
imp 12509 89
imp 12494 12510
imp 12511 89
spec 12487 11770 1185
= 216 168
imp 12514 89
all 12515
imp 12516 89
spec 236 1 1185
spec 235 6 12518
mp 229 12519 1185
spec 220 5 1185
mp 12517 12520 12521
mp 12494 1185 12522
imp 12352 89
= 70 112
imp 12525 89
all 12526
imp 12527 89
= 70 148
imp 12529 89
all 12530
imp 12531 89
imp 12528 12532
spec 249 1 1185
spec 248 5 12534
spec 12533 168 12535
imp 363 416
imp 229 12537
spec 12538 1 1185
mp 229 12539 1185
spec 251 17 3628
spec 209 168 7250
mp 12407 12542 1185
mp 12524 12543 1185
mp 287 12541 12544
mp 264 12540 12545
mp 268 12536 12546
mp 12499 1185 12547
intro 12548
= 64 12490
spec 12497 5 1185
= 9912 12495
subst 842 1 168 1185 2008
* 1 283
= 288 12554
spec 66 168 1185
spec 12555 5 12556
subst 12552 168 1 12553 12557
mp 12550 12551 12558
intro 12559
mp 12499 1185 12560
intro 12561
mp 12524 12549 12562
intro 12563
dne 12564
intro 12565
intro 12566
gen 12567
mp 12502 1185 12568
= 8 12490
imp 12570 89
all 12571
imp 12572 89
spec 5828 1 5829
spec 7405 11770 12574
mp 121 12575 1185
spec 259 1 1185
spec 258 6 12577
mp 12517 12578 12521
mp 12573 12576 12579
mp 12506 12569 12580
intro 12581
mp 12509 12523 12582
intro 12583
mp 12512 12513 12584
intro 12585
intro 12586
mp 121 1185 1185
intro 12588
intro 12589
mp 273 1185 12590
intro 12591
dne 12592
mp 121 12587 12593
intro 12594
mp 271 1185 1185
intro 12596
intro 12597
mp 273 1185 12598
intro 12599
dne 12600
mp 271 12595 12601
intro 12602
mp 274 1185 1185
intro 12604
intro 12605
mp 276 1185 12606
intro 12607
dne 12608
mp 274 12603 12609
intro 12610
mp 276 1185 5983
intro 12612
dne 12613
mp 229 12611 12614
intro 12615
mp 277 12616 1185
mp 12489 1185 12617
intro 12618
gen 12619
mp 279 1185 12620
intro 12621
dne 12622
intro 12623
gen 12624
mp 12420 12473 12625
gen 12626
mp 282 12403 12627
intro 12628
+ 7944 1
= 12630 69
imp 12631 89
all 12632
imp 12633 89
= 25 7944
imp 12635 89
all 12636
imp 12637 89
= 113 8798
imp 12639 89
all 12640
imp 12641 89
+ 8798 1
= 12643 5
imp 12644 89
all 12645
imp 12646 89
imp 12647 121
imp 12642 12648
spec 7406 7941 7407
spec 12649 59 12650
= 5 7941
spec 7257 7941 7258
= 1 7944
refl 7941
law 12655
subst 12654 7941 5 7967 12656
mp 12652 12653 12657
mp 12638 12651 12658
= 12643 148
imp 12660 89
all 12661
imp 12662 89
imp 229 12663
imp 9615 12664
= 147 8809
imp 12666 89
all 12667
imp 12668 89
imp 108 12669
imp 7457 12670
all 12671
= 3519 112
imp 12673 89
all 12674
imp 12675 89
* 364 17
+ 12677 1
= 12678 148
imp 12679 89
all 12680
imp 12681 89
imp 108 12682
imp 12676 12683
all 12684
all 12685
spec 157 5 1185
spec 12686 5 12687
spec 12672 51 12688
spec 12665 1 12689
mp 1195 12690 1410
mp 229 12691 1185
mp 12634 12659 12692
intro 12693
gen 12694
gen 12695
mp 260 12629 12696
intro 12697
+ 10522 1
= 12699 10520
imp 12700 89
all 12701
imp 12702 89
= 8676 18
imp 12704 89
all 12705
imp 12706 89
imp 12707 7403
all 12708
spec 166 5 1185
spec 12709 1 12710
spec 164 51 12711
= 169 10520
imp 12713 89
all 12714
imp 12715 89
= 12699 168
imp 12717 89
all 12718
imp 12719 89
+ 8961 1
= 12721 283
imp 12722 89
all 12723
imp 12724 89
= 12721 5
imp 12726 89
all 12727
imp 12728 89
imp 1203 12729
imp 12725 12730
+ 8122 1
= 12732 17
imp 12733 89
all 12734
imp 12735 89
= 12732 5
imp 12737 89
all 12738
imp 12739 89
imp 108 12740
imp 12736 12741
all 12742
spec 125 10520 1185
spec 12743 6 12744
spec 12731 10552 12745
= 10520 6
imp 10524 12729
spec 110 10520 1185
spec 12748 6 12749
subst 12352 6 8109 10541 12354
subst 10524 8109 6 12751 10521
mp 12747 12750 12752
mp 12720 12746 12753
= 7 10520
imp 12755 89
all 12756
imp 12757 89
= 665 168
imp 12759 89
all 12760
imp 12761 89
imp 186 1203
imp 12762 12763
spec 1216 193 1217
spec 12764 10552 12765
mp 173 12766 1185
= 193 10552
imp 10551 186
spec 110 193 1185
spec 12769 10552 12770
subst 10555 10552 216 10554 10569
subst 10551 216 10552 12772 10571
mp 12768 12771 12773
mp 12758 12767 12774
mp 12716 12754 12775
mp 12703 12712 12776
intro 12777
gen 12778
gen 12779
mp 253 12698 12780
intro 12781
= 8455 348
imp 12783 89
all 12784
imp 12785 89
* 112 64
= 12787 69
spec 12784 64 1185
* 127 8608
= 12790 1
* 238 5
* 8809 17
= 12793 9912
refl 12792
law 12795
subst 12794 238 17 1185 12796
= 1 12793
spec 9318 1 9319
spec 8844 5 12799
subst 12798 12792 12787 12800 12796
subst 12791 12792 69 12797 12801
mp 12788 12789 12802
intro 12803
mp 12786 1185 12804
intro 12805
gen 12806
mp 241 1185 12807
intro 12808
dne 12809
intro 12810
gen 12811
gen 12812
gen 12813
mp 250 12782 12814
intro 12815
+ 10084 1
= 12817 69
imp 12818 89
all 12819
imp 12820 89
= 216 10084
imp 12822 89
all 12823
imp 12824 89
= 12817 5
imp 12826 89
all 12827
imp 12828 89
imp 12829 229
imp 12825 12830
spec 12454 10084 12455
spec 12831 59 12832
= 51 10084
= 51 1
imp 12835 229
spec 110 51 1185
spec 12836 10084 12837
= 1 10084
refl 10084
law 12840
subst 12839 10084 51 10099 12841
mp 12834 12838 12842
mp 12825 12833 12843
= 12817 148
imp 12845 89
all 12846
imp 12847 89
imp 229 12848
imp 493 12849
= 7476 8809
imp 12851 89
all 12852
imp 12853 89
imp 108 12854
imp 359 12855
all 12856
spec 7491 5 7492
spec 12857 51 12858
spec 12850 1 12859
mp 225 12860 1185
mp 229 12861 1185
mp 12821 12844 12862
intro 12863
intro 12864
gen 12865
gen 12866
mp 237 12816 12867
intro 12868
imp 97 220
spec 175 0 1185
spec 12870 1 12871
mp 97 12872 2650
gen 12873
mp 221 12869 12874
intro 12875
spec 1216 1 1217
spec 2595 5 12877
spec 1862 1 1863
mp 108 12879 1185
mp 187 12880 1185
mp 186 12878 12881
mp 204 12882 1185
mp 1190 1191 12883
intro 12884
dne 12885
intro 12886
intro 12887
gen 12888
gen 12889
mp 215 12876 12890
intro 12891
mp 192 12085 1185
spec 1540 1 1185
+ 561 5
= 12895 1
= 1 133
refl 135
law 12898
subst 12897 135 17 1185 12899
subst 891 17 135 12900 2668
= 12895 128
+ 51 5835
+ 112 193
+ 127 6
= 1 12905
= 12905 1
+ 112 216
+ 127 8109
= 12909 1
+ 51 113
+ 51 5645
= 12912 216
spec 8347 1 8348
refl 12911
law 12915
subst 12913 113 5835 12914 12916
+ 127 216
+ 51 128
= 12918 12919
spec 8359 51 8360
spec 12920 1 12921
subst 12910 12911 12903 12917 12922
= 12905 128
refl 12904
law 12925
subst 12924 193 216 10571 12926
subst 12907 12908 12903 12923 12927
subst 12906 12904 12903 12928 12926
+ 8753 1
+ 8090 5
= 12931 1
+ 8090 1
= 12933 12919
spec 9959 112 9960
spec 12934 1 12935
subst 12932 12911 12903 12917 12936
= 12895 13
refl 665
law 12939
subst 12938 283 8753 8979 12940
subst 12896 12930 12903 12937 12941
subst 12896 12903 12904 12929 12942
subst 12902 193 5 11323 12943
subst 12896 135 17 12901 12944
mp 1101 12894 12945
intro 12946
mp 1542 1185 12947
intro 12948
gen 12949
mp 196 12893 12950
intro 12951
dne 12952
mp 1104 1185 12953
intro 12954
= 112 113
= 1 8965
refl 10527
law 12958
subst 12957 10527 17 10940 12959
subst 12956 0 1 12090 12960
subst 2411 25 5 1185 12961
mp 37 1185 12962
intro 12963
dne 12964
mp 1104 1185 12965
intro 12966
mp 192 12955 12967
intro 12968
dne 12969
mp 1104 1185 12970
intro 12971
gen 12972
mp 107 1185 12973
intro 12974
dne 12975
intro 12976
intro 12977
gen 12978
gen 12979
mp 211 12892 12980
intro 12981
imp 186 89
= 8 168
imp 12984 89
all 12985
imp 12986 89
imp 12983 12987
all 12988
imp 206 12989
all 12990
imp 97 89
imp 12992 2666
all 12993
ind 206
mp 97 1185 2650
intro 12996
dne 12997
intro 12998
gen 12999
mp 12994 12995 13000
= 25 283
imp 13002 89
all 13003
imp 13004 89
spec 175 1 1185
spec 174 17 13006
imp 12481 363
spec 13008 1 1185
imp 635 2420
spec 175 17 1185
spec 13010 1 13011
mp 121 13012 1185
subst 1213 193 5 11323 13013
mp 1104 1185 13014
intro 13015
mp 272 13009 13016
mp 264 13007 13017
subst 12477 193 5 11323 13018
mp 13005 1185 13019
intro 13020
gen 13021
mp 196 12893 13022
intro 13023
dne 13024
mp 12987 1185 13025
intro 13026
spec 97 6 1185
subst 12407 0 1 12090 13028
mp 12987 1185 13029
intro 13030
mp 192 13027 13031
intro 13032
dne 13033
intro 13034
gen 13035
intro 13036
gen 13037
mp 12991 13001 13038
mp 207 12982 13039
intro 13040
= 193 0
imp 13042 89
= 6 193
imp 13044 89
all 13045
imp 13046 89
imp 13043 13047
imp 198 13048
all 13049
= 0 0
imp 13051 89
= 0 193
imp 13053 89
all 13054
imp 13055 89
imp 13052 13056
ind 198
mp 13051 1185 2642
intro 13059
dne 13060
intro 13061
mp 13057 13058 13062
= 193 193
spec 13045 1 1185
refl 193
law 13066
mp 13064 13065 13067
intro 13068
intro 13069
intro 13070
gen 13071
mp 13050 13063 13072
mp 199 13041 13073
intro 13074
mp 186 12878 1185
spec 110 1 1185
spec 109 5 13077
subst 839 5 1 1185 2463
mp 842 13078 13079
mp 204 13076 13080
mp 1190 1191 13081
intro 13082
intro 13083
gen 13084
gen 13085
mp 190 13075 13086
intro 13087
nz 1
law 13089
+ 5 193
= 13091 10525
+ 1 6
= 13093 10557
= 6 0
imp 13094 13095
+ 1 168
= 13097 13
= 168 5
imp 13098 13099
all 13100
spec 46 193 1185
spec 13101 0 13102
spec 13096 5 13103
+ 17 6
= 13105 1
= 1 10527
refl 10525
law 13108
subst 13107 10525 5 10531 13109
subst 10503 5 10525 13110 1185
+ 17 8109
= 13112 1
+ 17 216
= 13114 10513
spec 8200 51 8201
spec 13115 1 13116
subst 13113 9445 10500 10511 13117
= 13105 25
refl 13091
law 13120
subst 13119 193 216 10571 13121
subst 13106 9444 10500 13118 13122
subst 13106 10500 7 10546 13123
subst 13106 7 10525 13111 13124
mp 13092 13104 13125
mp 13042 13090 13126
mp 89 1185 13127
intro 13128
gen 13129
mp 179 1185 13130
intro 13131
dne 13132
intro 13133
gen 13134
mp 182 13088 13135
intro 13136
spec 12760 1 1185
+ 283 5
= 13139 193
= 1 135
refl 25
law 13142
subst 13141 25 5 1185 13143
subst 839 5 25 13144 2463
= 13139 1
+ 51 42
s 25
s 135
= 1 13149
= 13149 1
+ 42 51
+ 5 112
+ 13153 51
= 13154 1
+ 1 10504
spec 9446 17 9448
+ 1 10522
+ 5 8961
= 13159 8
refl 13158
law 13161
subst 13160 10522 10504 10935 13162
+ 13153 1
= 13164 8198
spec 22 17 7890
spec 13165 51 13166
subst 13155 13158 13156 13163 13167
subst 13155 13156 13147 13157 13168
s 42
= 1 13154
+ 42 0
s 13172
+ 13153 0
s 13174
= 13175 193
add0 42
law 13177
refl 13173
law 13179
subst 13176 13172 42 13178 13180
addS 42 0
law 13182
subst 13155 13173 13170 13181 13183
refl 13152
law 13185
subst 13171 13152 13170 13184 13186
= 13149 193
spec 5836 1 5837
refl 13148
law 13190
subst 13188 25 42 13189 13191
subst 13151 13170 13152 13187 13192
subst 13151 13152 13147 13169 13193
subst 13150 13148 13147 13194 13191
+ 8753 5
= 13196 1
+ 51 135
= 13198 216
refl 10513
law 13200
subst 13199 25 42 13189 13201
= 12930 12911
spec 9959 17 9960
spec 13203 1 13204
subst 13197 10513 13147 13202 13205
= 13139 13
refl 169
law 13208
subst 13207 168 10504 10950 13209
subst 13146 10512 13147 13206 13210
subst 13146 13147 13148 13195 13211
subst 13140 25 5 13145 13212
mp 170 13138 13213
intro 13214
mp 12762 1185 13215
intro 13216
gen 13217
mp 107 1185 13218
intro 13219
dne 13220
intro 13221
gen 13222
gen 13223
mp 176 13137 13224
intro 13225
spec 130 1 1185
+ 113 5
= 13228 18
= 8676 113
= 5645 112
imp 13230 13231
= 5522 8
= 5521 5
imp 13233 13234
all 13235
spec 40 113 1185
spec 13236 17 13237
spec 13232 5 13238
+ 5645 17
= 13240 1
+ 1 13153
+ 133 5
= 1 13243
= 13243 1
+ 17 127
+ 13246 5
= 13247 1
+ 5 5835
spec 32 112 8216
+ 17 5645
= 13251 25
refl 8198
law 13253
subst 13252 113 5835 12914 13254
+ 13246 1
+ 17 128
= 13256 13257
spec 7847 112 7848
spec 13258 1 13259
subst 13248 8198 13249 13255 13260
subst 13248 13249 13242 13250 13261
= 13243 13
spec 8347 5 8348
refl 159
law 13265
subst 13263 135 13153 13264 13266
subst 13245 13164 13242 13262 13267
subst 13244 159 13242 13268 13266
+ 5835 5
+ 5 127
+ 13271 17
= 13272 1
+ 1 135
+ 5 133
= 13275 8
refl 13274
law 13277
subst 13276 135 13153 13264 13278
+ 13271 1
= 13280 8368
spec 22 112 7890
spec 13281 5 13282
subst 13273 13274 13242 13279 13283
= 13240 42
refl 13228
law 13286
subst 13285 113 5835 12914 13287
subst 13241 13270 13242 13284 13288
subst 13241 13242 159 13269 13289
subst 13241 159 18 1185 13290
mp 13229 13239 13291
mp 114 13227 13292
intro 13293
mp 132 1185 13294
intro 13295
gen 13296
mp 162 1185 13297
intro 13298
dne 13299
intro 13300
gen 13301
gen 13302
gen 13303
mp 167 13226 13304
intro 13305
* 364 112
+ 13307 1
= 13308 146
imp 13309 89
all 13310
imp 13311 89
* 512 127
+ 13313 1
= 13314 13307
imp 13315 89
all 13316
imp 13317 89
+ 8584 8455
+ 13307 13319
= 13320 146
spec 13316 13319 1185
+ 8609 64
+ 13313 13323
= 13324 9102
= 1 7731
refl 475
law 13327
subst 13326 475 127 1185 13328
subst 773 127 475 13329 6693
* 7731 5
+ 8609 13331
+ 13313 13332
* 7731 1
= 13333 13334
= 1 5645
refl 113
law 13337
subst 13336 113 17 1185 13338
subst 891 17 113 13339 2668
= 13333 1
+ 8584 8724
+ 7771 13342
+ 64 13343
* 475 113
* 7731 5645
= 1 13346
= 13346 1
+ 5 364
* 13349 5835
+ 17 512
* 13351 13271
= 13352 1
+ 64 8584
+ 7771 8724
+ 13354 13355
+ 8608 8609
* 127 512
+ 7790 13358
+ 13357 13359
= 13360 1
+ 8584 13355
+ 64 13362
+ 8609 13359
+ 8608 13364
= 13365 8627
+ 8609 7817
+ 7790 9944
= 13367 13368
spec 10994 7771 10995
spec 13369 8724 13370
refl 13363
law 13372
subst 13366 13362 13343 13371 13373
+ 13357 1
+ 8608 9944
= 13375 13376
spec 8744 8584 8745
spec 13377 13355 13378
subst 13361 13363 13344 13374 13379
* 5 5835
* 364 5835
+ 13381 13382
* 17 13271
* 512 13271
+ 13384 13385
= 13386 1
+ 13354 13382
+ 13357 13385
= 13389 13375
= 13385 1
+ 8106 13307
+ 8428 13313
= 13393 1
+ 7771 13307
+ 7790 13313
= 13396 7817
spec 8435 112 8436
refl 13395
law 13399
subst 13397 13307 8724 13398 13400
+ 1 13313
= 13393 13402
refl 13392
law 13404
subst 13403 8106 7771 8437 13405
subst 13394 13395 13355 13401 13406
* 512 8
+ 8428 8434
= 13408 13409
* 519 8
* 519 5
+ 13412 11138
= 13411 13413
all 13414
spec 74 364 1185
spec 13415 1 13416
spec 13410 112 13417
subst 13391 13392 13355 13407 13418
refl 13388
law 13420
subst 13390 13382 13355 13419 13421
+ 1 13385
= 13386 13423
= 13384 1
+ 59 8584
+ 69 8609
= 13427 10814
refl 13426
law 13429
subst 13428 59 64 10004 13430
spec 7958 1 7959
spec 72 112 13432
subst 13425 13426 13354 13431 13433
refl 13383
law 13435
subst 13424 13381 13354 13434 13436
subst 13387 13388 13356 13422 13437
* 13351 1
+ 70 8434
= 13439 13440
* 135 1
+ 238 59
= 13442 13443
all 13444
spec 80 5 1185
spec 13445 364 13446
spec 13441 5835 13447
subst 13353 13383 13356 13438 13448
subst 13353 13356 13344 13380 13449
* 13349 113
* 13351 5645
= 13452 13439
refl 13451
law 13454
subst 13453 113 5835 12914 13455
* 1 5645
= 13346 13457
spec 8052 5 8053
refl 13345
law 13460
subst 13458 475 13349 13459 13461
subst 13348 13451 13350 13456 13462
subst 13348 13350 13344 13450 13463
subst 13347 13345 13344 13464 13461
+ 7771 8584
+ 64 13466
+ 8724 13467
+ 7790 8609
+ 8608 13469
+ 13358 13470
= 13471 1
+ 8724 13466
+ 64 13473
+ 13358 13469
+ 8608 13475
= 13476 8627
= 13475 1
+ 8724 8584
+ 7771 13479
+ 13358 8609
+ 7790 13481
= 13482 7817
+ 13358 1
+ 1 13358
= 13484 13485
spec 15 8724 1185
spec 13486 8584 13487
refl 13480
law 13489
subst 13483 13479 13342 13488 13490
+ 13358 7817
+ 7790 13484
= 13492 13493
* 364 519
+ 13495 8
+ 13495 1
+ 5 13497
= 13496 13498
all 13499
spec 34 8724 1185
spec 13500 7771 13501
spec 13494 8584 13502
subst 13478 13480 13343 13491 13503
refl 13474
law 13505
subst 13477 13473 13343 13504 13506
+ 13358 8627
+ 8608 13484
= 13508 13509
spec 13500 64 13501
spec 13510 13466 13511
subst 13472 13474 13344 13507 13512
* 475 1
+ 8584 13514
+ 8724 13515
+ 13358 13332
= 13517 13484
= 13332 1
+ 64 7771
+ 8584 13520
+ 8608 7790
+ 8609 13522
= 13523 1
+ 8584 7771
+ 64 13525
+ 8609 7790
+ 8608 13527
= 13528 8627
spec 10815 7771 10816
refl 13526
law 13531
subst 13529 13525 13466 13530 13532
+ 8609 8627
= 13534 13376
spec 10994 64 10995
spec 13535 7771 13536
subst 13524 13526 13467 13533 13537
= 13332 9944
= 13331 1
* 13349 1
* 13351 5
= 13542 1
+ 59 8106
+ 69 8428
= 13545 1
+ 64 8106
+ 8608 8428
= 13548 8627
refl 13547
law 13550
subst 13549 8106 7771 8437 13551
= 13545 8441
refl 13544
law 13554
subst 13553 59 64 10004 13555
subst 13546 13547 13520 13552 13556
spec 13441 1 13447
subst 13543 13544 13520 13557 13558
= 13331 64
refl 13514
law 13561
subst 13560 475 13349 13459 13562
subst 13540 13541 13520 13559 13563
refl 13515
law 13565
subst 13539 13514 13520 13564 13566
subst 13519 13521 13467 13538 13567
refl 13516
law 13569
subst 13518 13515 13467 13568 13570
+ 1 13332
= 13333 13572
+ 13307 13515
refl 13574
law 13575
subst 13573 13307 8724 13398 13576
subst 13341 13516 13468 13571 13577
subst 13341 13468 13344 13513 13578
subst 13341 13344 13345 13465 13579
subst 13335 113 17 13340 13580
subst 13325 475 127 13330 13581
mp 13321 13322 13582
intro 13583
mp 13318 1185 13584
intro 13585
gen 13586
mp 116 1185 13587
intro 13588
dne 13589
mp 13312 1185 13590
intro 13591
gen 13592
mp 131 1185 13593
intro 13594
dne 13595
intro 13596
intro 13597
gen 13598
gen 13599
gen 13600
gen 13601
mp 158 13306 13602
intro 13603
+ 364 112
+ 13605 1
= 13606 133
imp 13607 89
all 13608
imp 13609 89
+ 512 127
+ 13611 1
= 13612 13605
imp 13613 89
all 13614
imp 13615 89
+ 13605 8
= 13617 133
spec 13614 8 1185
+ 13611 18
= 13620 5835
+ 7731 1
= 13620 13622
= 13620 1
+ 112 364
+ 5 13625
+ 1 13626
+ 475 113
+ 7731 5645
= 1 13629
= 13629 1
+ 13349 5835
+ 13351 13271
= 13633 1
+ 1 13625
+ 5 13635
spec 32 13625 8216
+ 364 5835
+ 5 13638
+ 512 13271
+ 17 13640
= 13641 25
= 13640 1
+ 1 13605
+ 5 13611
= 13645 8
spec 8052 112 8053
refl 13644
law 13648
subst 13646 13605 13625 13647 13649
+ 512 8
+ 5 3054
= 13651 13652
+ 519 8
+ 5 3059
= 13654 13655
all 13656
spec 34 364 1185
spec 13657 1 13658
spec 13653 112 13659
subst 13643 13644 13635 13650 13660
refl 13639
law 13662
subst 13642 13638 13635 13661 13663
+ 13351 1
+ 17 3054
= 13665 13666
spec 7847 364 7848
spec 13667 5835 13668
subst 13634 13639 13636 13664 13669
subst 13634 13636 13627 13637 13670
+ 13349 113
+ 13351 5645
= 13673 13665
refl 13672
law 13675
subst 13674 113 5835 12914 13676
+ 1 5645
= 13629 13678
refl 13628
law 13680
subst 13679 475 13349 13459 13681
subst 13631 13672 13632 13677 13682
subst 13631 13632 13627 13671 13683
subst 13630 13628 13627 13684 13681
+ 13625 13
+ 127 512
+ 13687 7899
= 13688 1
+ 1 13349
+ 112 13690
+ 5 13351
+ 127 13692
= 13693 1
+ 112 13349
+ 1 13695
+ 127 13351
+ 5 13697
= 13698 8
+ 127 25
= 13700 13257
spec 8359 5 8360
spec 13701 364 13702
refl 13696
law 13704
subst 13699 13695 13626 13703 13705
spec 8369 13349 8370
subst 13694 13696 13627 13706 13707
+ 364 13
+ 112 13709
+ 512 7899
+ 127 13711
= 13712 128
= 13711 1
+ 1 475
+ 5 7731
= 13716 8
refl 13715
law 13718
subst 13717 475 13349 13459 13719
spec 13653 5 13659
subst 13714 13715 13690 13720 13721
refl 13710
law 13723
subst 13713 13709 13690 13722 13724
+ 13687 1
+ 127 3054
= 13726 13727
+ 475 1
= 13729 8356
all 13730
spec 23 112 1185
spec 13731 364 13732
spec 13728 13 13733
subst 13689 13710 13691 13725 13734
subst 13689 13691 13627 13708 13735
+ 13625 8
+ 13687 18
= 13738 13726
refl 13737
law 13740
subst 13739 8 13 8158 13741
+ 1 18
= 13620 13743
refl 13617
law 13745
subst 13744 13605 13625 13647 13746
subst 13624 13737 13686 13742 13747
subst 13624 13686 13627 13736 13748
subst 13624 13627 13628 13685 13749
subst 13623 113 17 13340 13750
subst 13621 475 127 13330 13751
mp 13618 13619 13752
intro 13753
mp 13616 1185 13754
intro 13755
gen 13756
mp 116 1185 13757
intro 13758
dne 13759
mp 13610 1185 13760
intro 13761
gen 13762
mp 131 1185 13763
intro 13764
dne 13765
intro 13766
intro 13767
gen 13768
gen 13769
gen 13770
gen 13771
mp 145 13604 13772
intro 13773
= 8367 17
spec 12674 8 1185
+ 364 18
= 13777 1
= 13777 13
= 1 5521
subst 13780 5645 112 1185 5652
subst 971 112 5645 13781 2697
+ 1 13271
+ 5521 5
= 1 13784
= 13784 1
+ 5832 5
= 13787 1
+ 5 6724
spec 32 127 8216
+ 17 475
= 13791 25
spec 8123 1 8124
refl 8368
law 13794
subst 13792 128 6724 13793 13795
+ 5832 1
+ 17 3519
= 13797 13798
spec 7847 127 7848
spec 13799 1 13800
subst 13788 8368 13789 13796 13801
subst 13788 13789 13783 13790 13802
= 13784 13
spec 8123 5 8124
refl 8676
law 13806
subst 13804 5645 13271 13805 13807
subst 13786 13280 13783 13803 13808
subst 13785 8676 13783 13809 13807
+ 127 13
+ 364 7899
= 13812 1
+ 5 5521
= 13814 8
refl 13678
law 13816
subst 13815 5645 13271 13805 13817
all 13653
spec 34 127 1185
spec 13819 1 13820
spec 8358 5 13821
subst 13813 13678 13783 13818 13822
= 13777 3519
refl 8367
law 13825
subst 13824 8 13 8158 13826
subst 13778 13811 13783 13823 13827
subst 13778 13783 8676 13810 13828
subst 13779 5645 112 13782 13829
subst 13778 113 17 13340 13830
mp 13775 13776 13831
intro 13832
mp 12676 1185 13833
intro 13834
gen 13835
mp 116 1185 13836
intro 13837
dne 13838
mp 7403 1185 13839
intro 13840
gen 13841
mp 116 1185 13842
intro 13843
dne 13844
intro 13845
intro 13846
gen 13847
gen 13848
gen 13849
mp 126 13774 13850
intro 13851
= 10525 1
spec 106 0 1185
= 10527 1
subst 13855 5 1 1185 10531
mp 13853 13854 13856
intro 13857
intro 13858
gen 13859
gen 13860
mp 111 13852 13861
intro 13862
= 10552 193
spec 100 51 1185
= 1 6
subst 13866 193 216 10571 13067
subst 10556 216 193 13867 10554
mp 13864 13865 13868
intro 13869
gen 13870
mp 103 13863 13871
intro 13872
spec 95 1 1185
spec 3 1 1185
mp 3 13874 13875
intro 13876
gen 13877
mp 98 13873 13878
intro 13879
= 10557 1
spec 90 0 1185
mp 13881 13882 10561
intro 13883
gen 13884
mp 93 13880 13885
intro 13886
* 69 193
* 5 193
* 17 13889
= 13888 13890
imp 84 13891
all 13892
* 59 0
* 1 0
* 5 13895
= 13894 13896
ind 84
* 69 0
= 13899 1
* 5 0
* 17 0
= 13902 70
= 1 13901
mul0 1
law 13905
refl 13895
law 13907
subst 13904 13895 0 13906 13908
refl 13901
law 13910
subst 13903 0 13895 13909 13911
= 1 13902
mul0 5
law 13914
subst 13913 13901 0 13915 13911
subst 2632 13901 13896 13912 13916
mul0 59
law 13918
subst 13900 0 13896 13917 13919
mp 13897 13898 13920
* 348 6
= 13922 1
+ 82 69
* 348 5
+ 13925 348
= 13926 1
+ 83 69
+ 11245 348
= 13929 1
+ 59 5
* 17 13931
+ 69 17
* 112 13933
= 13934 238
* 17 6
= 1 13936
mulS 5 1
law 13938
refl 13889
law 13940
subst 13937 13889 13931 13939 13941
refl 13932
law 13943
subst 13935 13931 13889 13942 13944
= 1 13934
+ 69 1
* 112 13947
+ 11245 238
= 13948 13949
spec 8812 59 8813
spec 13950 5 13951
subst 13946 13932 13928 13952 13944
subst 13930 13932 13890 13945 13953
= 13926 10309
refl 13924
law 13956
subst 13955 82 83 1185 13957
subst 13927 13928 13890 13954 13958
mulS 69 1
law 13960
subst 13923 13924 13890 13959 13961
intro 13962
gen 13963
mp 13893 13921 13964
gen 13965
gen 13966
mp 87 13887 13967
intro 13968
+ 112 17
* 13970 5
= 13971 1
* 1 18
* 5 13970
= 13974 1
+ 9912 64
+ 8584 8608
= 13977 1
+ 70 64
+ 148 8608
+ 148 1
= 13980 13981
spec 66 1 1185
spec 65 5 13983
refl 13979
law 13985
subst 13982 64 59 13984 13986
+ 1 8608
= 13977 13988
spec 65 17 13983
refl 13976
law 13991
subst 13989 9912 70 13990 13992
subst 13978 13979 77 13987 13993
* 5 113
+ 8584 59
= 13995 13996
spec 73 17 7995
spec 13997 5 13998
subst 13975 13976 77 13994 13999
* 13970 1
* 1 13970
= 14001 14002
spec 66 18 1185
spec 14003 1 14004
subst 13972 13973 77 14000 14005
gen 14006
gen 14007
gen 14008
mp 81 13969 14009
intro 14010
* 17 13091
* 17 193
+ 69 14013
= 14012 14014
imp 72 14015
all 14016
* 5 10557
+ 59 13901
= 14018 14019
ind 72
* 17 10525
= 14022 1
= 69 1
+ 59 0
+ 69 0
= 14026 13947
refl 14025
law 14028
subst 14027 0 13901 13916 14029
= 1 14026
add0 59
law 14032
subst 14031 14025 59 14033 14029
subst 14024 14025 14019 14030 14034
= 14022 70
refl 14018
law 14037
subst 14036 10557 1 10561 14038
subst 14023 59 14019 14035 14039
mp 14020 14021 14040
* 112 13105
= 14042 1
* 17 9
s 18
* 112 14045
= 14046 1
+ 68 17
* 112 18
+ 14049 112
= 14050 1
+ 71 17
+ 348 148
+ 14053 112
= 14054 1
+ 70 17
+ 69 14056
+ 148 112
+ 348 14058
+ 348 1
= 14059 14060
* 112 6
= 1 14062
mulS 17 1
law 14064
refl 14013
law 14066
subst 14063 14013 14056 14065 14067
refl 14057
law 14069
subst 14061 14056 14013 14068 14070
+ 14053 1
+ 348 13981
= 14072 14073
+ 8579 5
+ 14075 1
+ 8579 8
= 14076 14077
all 14078
spec 23 69 1185
spec 14079 70 14080
spec 14074 17 14081
subst 14055 14057 14014 14071 14082
= 14050 5835
refl 14048
law 14085
subst 14084 68 71 1185 14086
subst 14051 14052 14014 14083 14087
mulS 17 8
law 14089
subst 14047 14048 14014 14088 14090
= 14042 238
addS 5 1
law 14093
refl 14012
law 14095
subst 14092 13091 9 14094 14096
subst 14043 14044 14014 14091 14097
intro 14098
gen 14099
mp 14017 14041 14100
gen 14101
gen 14102
mp 75 14011 14103
intro 14104
= 13889 12110
imp 65 14106
all 14107
= 13895 48
ind 65
= 13901 1
* 0 5
= 1 14112
spec 49 1 1185
refl 48
law 14115
subst 14113 48 0 14114 14116
subst 14111 0 48 14117 13906
mp 14109 14110 14118
= 13936 1
= 13933 1
+ 64 5
* 6 17
= 1 14123
spec 62 1 1185
spec 61 5 14125
refl 12110
law 14127
subst 14124 12110 14122 14126 14128
= 13933 42
refl 13931
law 14131
subst 14130 59 64 1185 14132
subst 14121 14122 12110 14129 14133
subst 14120 13931 12110 14134 13939
intro 14135
gen 14136
mp 14108 14119 14137
gen 14138
mp 67 14105 14139
intro 14140
* 6 193
+ 13889 193
= 14142 14143
imp 61 14144
all 14145
+ 13895 0
= 12229 14147
ind 61
= 12233 1
+ 13901 0
= 1 14151
add0 13895
law 14153
refl 14147
law 14155
subst 14152 14147 13895 14154 14156
subst 2632 13895 14147 14157 13909
subst 14150 0 14147 14158 12237
mp 14148 14149 14159
* 168 6
= 14161 1
+ 10779 168
= 14163 1
+ 60 6
+ 69 5
+ 14166 168
= 14167 1
+ 60 5
s 14169
+ 14166 17
s 14171
= 14172 1
+ 13931 1
s 14174
+ 13933 5
s 14176
= 14177 1
+ 13931 193
+ 13933 6
= 14180 13093
refl 14179
law 14182
subst 14181 13931 13889 13942 14183
= 1 14180
addS 13931 1
law 14186
subst 14185 14179 14175 14187 14183
subst 14178 14179 14143 14184 14188
= 14172 193
+ 14166 1
+ 13947 5
= 14191 14192
+ 445 1
+ 14060 5
= 14194 14195
all 14196
spec 29 59 1185
spec 14197 1 14198
spec 14193 5 14199
refl 14170
law 14201
subst 14190 14169 14174 14200 14202
subst 14173 14175 14143 14189 14203
addS 60 5
law 14205
subst 14168 14170 14143 14204 14206
= 14163 13097
subst 14208 58 60 1185 12361
subst 14164 14165 14143 14207 14209
mulS 6 1
law 14211
subst 14162 12359 14143 14210 14212
intro 14213
gen 14214
mp 14146 14160 14215
gen 14216
mp 63 14141 14217
intro 14218
* 51 193
= 14220 193
imp 56 14221
all 14222
* 51 0
= 14224 0
ind 56
mul0 51
law 14227
mp 14225 14226 14228
* 51 6
= 14230 1
+ 55 51
+ 8417 51
= 14233 1
+ 55 0
s 14235
+ 8417 0
s 14237
= 14238 1
s 55
s 8417
= 14241 193
refl 14240
law 14243
subst 14242 55 1 1185 14244
= 14238 193
add0 55
law 14247
refl 14236
law 14249
subst 14246 14235 55 14248 14250
subst 14239 14240 193 14245 14251
addS 55 0
law 14253
subst 14234 14236 193 14252 14254
mulS 51 1
law 14256
subst 14231 14232 193 14255 14257
intro 14258
gen 14259
mp 14223 14229 14260
mp 57 14219 14261
intro 14262
= 7941 1
+ 13895 1
+ 13901 5
= 14266 1
= 14266 13
refl 14265
law 14269
subst 14268 13895 0 13906 14270
subst 14267 2 1 13875 14271
mulS 1 0
law 14273
subst 14264 14265 1 14272 14274
gen 14275
mp 54 14263 14276
intro 14277
* 0 193
= 14279 0
imp 49 14280
all 14281
* 0 0
= 14283 0
ind 49
mul0 0
law 14286
mp 14284 14285 14287
* 0 6
= 14289 1
+ 48 0
+ 14112 0
= 14292 1
add0 48
law 14294
subst 14293 48 0 1185 14295
mulS 0 1
law 14297
subst 14290 14291 0 14296 14298
intro 14299
gen 14300
mp 14282 14288 14301
mp 50 14278 14302
intro 14303
= 113 25
imp 14305 2063
= 128 8
imp 14307 2087
all 14308
spec 40 17 1185
spec 14309 5 14310
spec 14306 1 14311
= 135 1
= 13153 1
spec 14 5 10553
subst 14314 13 8 14315 1185
subst 14313 42 8 14316 13189
mp 36 14312 14317
intro 14318
gen 14319
gen 14320
gen 14321
mp 47 14304 14322
intro 14323
+ 17 193
= 14325 13091
imp 14326 37
imp 38 14327
all 14328
= 10525 10557
imp 14330 104
ind 38
subst 13855 10557 1 10561 1185
subst 1859 10525 1 14333 13110
intro 14334
mp 14331 14332 14335
= 13148 9
inj 25 8
law 14338
+ 112 6
= 14340 1
subst 14341 13091 9 14094 1185
= 1 14340
addS 17 1
law 14344
refl 14325
law 14346
subst 14343 14325 13148 14345 14347
subst 13151 14325 9 14342 14348
mp 14337 14339 14349
mp 36 1185 14350
intro 14351
intro 14352
gen 14353
mp 14329 14336 14354
gen 14355
gen 14356
mp 41 14324 14357
intro 14358
+ 112 18
= 14360 1
+ 13970 5
= 14362 1
+ 7899 1
+ 17 112
+ 14365 1
= 14366 8654
spec 7847 17 7848
spec 14367 1 14368
= 14362 13
spec 5836 5 5837
refl 19
law 14372
subst 14370 18 7899 14371 14373
subst 14363 14364 31 14369 14374
= 1 14362
+ 13970 1
= 14377 8653
spec 8678 5 8679
spec 14378 1 14379
subst 14376 19 20 14380 14373
subst 14361 19 31 14375 14381
gen 14382
gen 14383
gen 14384
mp 35 14359 14385
intro 14386
+ 17 13
+ 135 17
= 1 14389
spec 8678 1 8679
spec 7846 5 14391
refl 26
law 14393
subst 14390 26 14388 14392 14394
= 14360 113
refl 20
law 14397
subst 14396 8 13 8158 14398
subst 14361 14388 26 14395 14399
subst 14363 20 26 14400 14380
gen 14401
gen 14402
gen 14403
mp 30 14387 14404
intro 14405
+ 18 193
+ 17 13091
= 14407 14408
imp 21 14409
all 14410
+ 8 0
+ 5 10557
= 14412 14413
ind 21
+ 18 0
= 14416 1
= 18 25
= 1 10525
refl 10557
law 14420
subst 14419 10557 1 10561 14421
refl 8
law 14423
subst 14418 1 10557 14422 14424
add0 8
law 14426
subst 14417 8 14413 14425 14427
mp 14414 14415 14428
+ 13970 6
= 14430 1
s 19
s 14362
= 14433 1
s 20
s 14360
= 14436 1
+ 17 9
+ 112 14045
= 14439 113
= 1 13105
subst 14441 13091 9 14094 13121
refl 14438
law 14443
subst 14440 9 13091 14442 14444
= 1 14439
addS 17 8
law 14447
subst 14446 14438 14435 14448 14444
subst 14437 14438 14408 14445 14449
= 14433 193
refl 14432
law 14452
subst 14451 19 20 1185 14453
subst 14434 14435 14408 14450 14454
addS 18 1
law 14456
subst 14431 14432 14408 14455 14457
intro 14458
gen 14459
mp 14411 14429 14460
gen 14461
gen 14462
mp 24 14406 14463
intro 14464
= 13091 10495
imp 14 14466
all 14467
= 10557 2
ind 14
+ 0 5
= 1 14471
refl 2
law 14473
subst 14472 2 1 13875 14474
subst 13853 1 2 14475 10561
mp 14469 14470 14476
= 14045 1
s 13
= 1 10498
spec 11 1 1185
spec 10 5 14481
subst 14480 10495 14479 14482 10573
= 14045 193
refl 9
law 14485
subst 14484 8 13 1185 14486
subst 14478 14479 10495 14483 14487
subst 13106 9 10495 14488 14094
intro 14489
gen 14490
mp 14468 14477 14491
gen 14492
mp 16 14465 14493
intro 14494
+ 6 193
s 13091
= 14496 14497
imp 10 14498
all 14499
+ 193 0
= 14501 10558
ind 10
+ 6 0
= 14504 1
subst 13044 1 10557 14422 13067
add0 193
law 14507
subst 14505 193 10558 14506 14508
mp 14502 14503 14509
+ 168 6
= 14511 1
s 7
s 10501
= 14514 1
s 9
s 14045
= 14517 193
refl 14516
law 14519
subst 14518 9 13091 14442 14520
= 14514 193
refl 14513
law 14523
subst 14522 7 9 1185 14524
subst 14515 14516 14497 14521 14525
addS 6 1
law 14527
subst 14512 14513 14497 14526 14528
intro 14529
gen 14530
mp 14500 14510 14531
gen 14532
mp 12 14495 14533
intro 14534
+ 0 193
= 14536 193
imp 3 14537
all 14538
+ 0 0
= 14540 0
ind 3
add0 0
law 14543
mp 14541 14542 14544
+ 0 6
= 14546 1
s 2
s 14471
= 14549 193
refl 14548
law 14551
subst 14550 2 1 1185 14552
addS 0 1
law 14554
subst 14547 14548 193 14553 14555
intro 14556
gen 14557
mp 14539 14545 14558
mp 4 14535 14559"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (n3 = n4)))))))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (n3 = n4)))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + n3))))))))))))) :=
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
