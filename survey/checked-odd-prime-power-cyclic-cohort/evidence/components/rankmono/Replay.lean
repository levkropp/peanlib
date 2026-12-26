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
all 188"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
= 169 0
imp 357 89
all 358
imp 359 89
v n7
= 59 361
imp 362 89
all 363
imp 364 89
= 59 112
imp 366 89
all 367
imp 368 89
= 1 51
imp 369 370
imp 365 371
all 372
s 6
+ 374 1
s 168
* 376 112
s 377
= 375 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 6
= 127 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 373 391
imp 373 89
= 7 378
imp 394 89
all 395
imp 396 89
+ 383 5
= 127 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 397 403
imp 404 89
imp 393 405
imp 406 89
imp 392 407
imp 408 89
imp 292 409
imp 360 410
all 411
all 412
+ 246 1
= 414 343
imp 415 89
all 416
imp 417 89
+ 348 112
= 17 419
imp 420 89
all 421
imp 422 89
imp 423 89
imp 418 424
imp 425 89
imp 426 89
imp 413 427
imp 428 89
imp 429 89
imp 356 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 191
all 439
all 440
= 341 6
imp 442 89
all 443
imp 444 89
all 445
= 264 17
imp 447 89
all 448
imp 449 89
imp 450 89
imp 263 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
imp 301 292
all 459
all 460
all 461
all 462
imp 292 89
all 464
imp 465 89
all 466
all 467
all 468
v n6
s 470
= 169 471
imp 472 89
all 473
imp 474 89
v n8
= 59 476
imp 477 89
all 478
imp 479 89
imp 480 371
all 481
imp 482 391
imp 482 89
imp 484 405
imp 485 89
imp 483 486
imp 487 89
imp 292 488
imp 475 489
all 490
all 491
s 223
* 493 5
s 494
= 414 495
imp 496 89
all 497
imp 498 89
* 1 495
+ 500 112
= 17 501
imp 502 89
all 503
imp 504 89
imp 505 89
imp 499 506
imp 507 89
imp 508 89
imp 492 509
imp 510 89
imp 511 89
imp 356 512
imp 513 89
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
= 169 361
imp 521 89
all 522
imp 523 89
v n9
= 59 525
imp 526 89
all 527
imp 528 89
imp 529 371
all 530
imp 531 391
imp 531 89
imp 533 405
imp 534 89
imp 532 535
imp 536 89
imp 292 537
imp 524 538
all 539
all 540
* 226 5
s 542
= 414 543
imp 544 89
all 545
imp 546 89
* 1 543
+ 548 112
= 17 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
imp 556 89
imp 541 557
imp 558 89
imp 559 89
imp 356 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
= 59 225
imp 569 89
all 570
imp 571 89
= 59 127
imp 573 89
all 574
imp 575 89
imp 576 370
imp 572 577
all 578
imp 579 194
imp 579 89
imp 581 104
imp 582 89
imp 580 583
imp 584 89
imp 585 89
imp 568 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 520 591
all 592
all 593
all 594
= 224 543
imp 596 89
all 597
imp 598 89
+ 548 127
= 17 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 599 605
imp 606 89
imp 607 89
imp 541 608
imp 609 89
imp 610 89
imp 356 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 568 104
imp 619 620
all 621
all 622
all 623
all 624
= 59 470
imp 626 89
all 627
imp 628 89
imp 629 371
all 630
imp 631 391
imp 631 89
imp 633 405
imp 634 89
imp 632 635
imp 636 89
imp 292 637
imp 360 638
all 639
all 640
imp 356 89
imp 641 642
imp 643 89
imp 644 89
imp 356 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
all 653
= 341 17
imp 655 89
all 656
imp 657 89
= 341 5
imp 659 89
all 660
imp 661 89
= 341 69
imp 663 89
all 664
imp 665 89
imp 662 666
imp 658 667
all 668
all 669
* 112 1
= 671 17
imp 672 89
all 673
imp 674 89
= 671 69
imp 676 89
all 677
imp 678 89
imp 675 679
all 680
all 681
all 682
imp 173 108
all 684
all 685
= 25 69
imp 687 89
all 688
imp 689 89
imp 662 690
all 691
all 692
= 8 112
imp 694 89
all 695
imp 696 89
= 59 17
imp 698 89
all 699
imp 700 89
imp 697 701
imp 662 702
all 703
imp 121 89
imp 704 705
imp 706 89
imp 707 89
imp 662 708
imp 709 89
imp 710 89
all 711
imp 712 89
all 713
all 714
imp 662 197
all 716
* 5 5
* 5 718
s 719
= 58 720
imp 721 89
all 722
imp 723 89
imp 662 724
all 725
* 112 17
* 727 59
* 148 70
= 728 729
all 730
all 731
all 732
all 733
= 341 127
imp 735 89
all 736
imp 737 89
= 8 127
imp 739 89
all 740
imp 741 89
imp 742 572
imp 662 743
all 744
= 25 112
imp 746 89
all 747
imp 748 89
* 168 225
s 750
* 751 5
* 246 225
s 753
* 754 1
s 755
= 752 756
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 219 763
imp 749 764
imp 745 765
imp 738 766
all 767
all 768
all 769
all 770
s 70
* 5 772
+ 773 1
* 17 774
s 775
s 69
* 777 772
= 776 778
all 779
all 780
all 781
imp 204 369
imp 662 783
all 784
= 7 112
imp 786 89
all 787
imp 788 89
* 6 127
s 790
* 791 1
* 308 17
s 793
= 792 794
imp 795 89
all 796
imp 797 89
imp 789 798
all 799
imp 800 89
all 801
imp 802 89
imp 785 803
imp 658 804
all 805
all 806
s 251
+ 727 5
* 808 809
+ 17 810
* 1 809
+ 812 17
* 813 246
+ 814 5
= 811 815
all 816
all 817
all 818
all 819
* 308 1
= 821 5
imp 822 89
all 823
imp 824 89
+ 225 5
= 826 314
imp 827 89
all 828
imp 829 89
imp 830 89
imp 312 831
imp 832 89
imp 825 833
imp 321 834
all 835
all 836
all 837
all 838
all 839
= 341 112
imp 841 89
all 842
imp 843 89
imp 697 576
imp 662 845
all 846
= 5 314
imp 848 89
all 849
imp 850 89
imp 851 89
imp 312 852
imp 853 89
= 169 225
imp 855 89
all 856
imp 857 89
* 168 470
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 361 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
= 112 866
imp 874 89
all 875
imp 876 89
imp 877 89
imp 864 878
imp 879 89
imp 873 880
imp 858 881
all 882
all 883
imp 884 89
imp 854 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 697 890
imp 847 891
imp 844 892
all 893
all 894
all 895
all 896
imp 292 742
all 898
all 899
all 900
all 901
= 128 5
imp 903 89
all 904
imp 905 89
* 168 127
s 907
= 7 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 5
= 112 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
imp 873 921
imp 858 922
all 923
all 924
imp 925 89
all 926
imp 927 89
imp 906 928
imp 704 929
imp 662 930
all 931
all 932
all 933
all 934
s 231
= 414 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 112
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 169 470
imp 950 89
all 951
imp 952 89
* 168 361
s 954
= 7 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 5
= 476 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 292
imp 953 969
all 970
all 971
imp 972 89
imp 949 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
all 981
all 982
all 983
all 984
* 168 476
s 986
= 7 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 5
= 525 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
imp 1000 873
imp 858 1001
all 1002
all 1003
= 169 112
imp 1005 89
all 1006
imp 1007 89
= 225 914
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 912 1013
imp 1014 89
imp 1015 873
imp 1008 1016
imp 1004 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
imp 953 489
all 1026
all 1027
imp 949 89
imp 1028 1029
imp 1030 89
imp 1031 89
imp 356 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 576 371
all 1041
imp 1042 89
imp 1043 520
imp 1040 1044
all 1045
all 1046
all 1047
s 246
+ 1049 1
= 1050 495
imp 1051 89
all 1052
imp 1053 89
+ 500 246
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
imp 1062 89
imp 492 1063
imp 1064 89
imp 1065 89
imp 356 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1042 1074
imp 1040 1075
all 1076
all 1077
all 1078
imp 1040 89
all 1080
imp 1081 89
all 1082
all 1083
s 361
= 169 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 538
all 1090
all 1091
s 226
* 1093 5
s 1094
= 414 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 112
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
imp 1092 1109
imp 1110 89
imp 1111 89
imp 356 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
= 1 6
imp 579 1121
= 1 5
imp 581 1123
imp 1124 89
imp 1122 1125
imp 1126 89
imp 1120 1127
imp 619 1128
all 1129
all 1130
all 1131
all 1132
+ 476 470
= 169 1134
imp 1135 89
all 1136
imp 1137 89
v n10
= 59 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 371
all 1144
imp 1145 391
imp 1145 89
imp 1147 405
imp 1148 89
imp 1146 1149
imp 1150 89
imp 292 1151
imp 1138 1152
all 1153
all 1154
+ 470 127
s 1156
* 1157 5
s 1158
= 414 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 112
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 356 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
+ 112 17
= 8 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 121 1190
imp 1191 89
imp 1184 1192
all 1193
all 1194
imp 1040 1195
all 1196
all 1197
all 1198
= 169 476
imp 1200 89
all 1201
imp 1202 89
imp 1203 1152
all 1204
all 1205
* 471 5
s 1207
= 224 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 127
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 89
imp 1206 1222
imp 1223 89
imp 1224 89
imp 356 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 524 1152
all 1234
all 1235
imp 1236 557
imp 1237 89
imp 1238 89
imp 356 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 108
imp 1233 1248
imp 132 1249
all 1250
all 1251
all 1252
all 1253
all 1254
hyp
intro 1256
= 25 135
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 117 1262
+ 525 225
= 169 1264
imp 1265 89
all 1266
imp 1267 89
v n11
= 59 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 371
all 1274
imp 1275 391
imp 1275 89
imp 1277 405
imp 1278 89
imp 1276 1279
imp 1280 89
imp 292 1281
imp 1268 1282
all 1283
all 1284
+ 361 112
s 1286
* 1287 5
s 1288
= 224 1289
imp 1290 89
all 1291
imp 1292 89
* 1 1289
+ 1294 127
= 17 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
imp 1302 89
imp 1285 1303
imp 1304 89
imp 1305 89
imp 356 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
+ 1139 470
= 169 1315
imp 1316 89
all 1317
imp 1318 89
v n12
= 59 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 371
all 1325
imp 1326 391
imp 1326 89
imp 1328 405
imp 1329 89
imp 1327 1330
imp 1331 89
imp 292 1332
imp 1319 1333
all 1334
all 1335
+ 476 127
s 1337
* 1338 5
s 1339
= 414 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 112
= 17 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
imp 1353 89
imp 1336 1354
imp 1355 89
imp 1356 89
imp 356 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
= 8 133
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 906 1370
imp 1371 89
imp 1365 1372
+ 1269 470
= 169 1374
imp 1375 89
all 1376
imp 1377 89
v n13
= 59 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 371
all 1384
imp 1385 391
imp 1385 89
imp 1387 405
imp 1388 89
imp 1386 1389
imp 1390 89
imp 292 1391
imp 1378 1392
all 1393
all 1394
+ 525 127
s 1396
* 1397 5
s 1398
= 414 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 112
= 17 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 89
imp 1395 1413
imp 1414 89
imp 1415 89
imp 356 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
+ 225 1
= 1425 5
imp 1426 89
all 1427
imp 1428 89
+ 225 17
= 8 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1429 1435
imp 1436 89
imp 1424 1437
all 1438
= 169 525
imp 1440 89
all 1441
imp 1442 89
imp 1443 1282
all 1444
all 1445
+ 226 1
* 1085 5
s 1448
= 1447 1449
imp 1450 89
all 1451
imp 1452 89
* 1 1449
+ 1454 225
= 17 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1453 1460
imp 1461 89
imp 1462 89
imp 1446 1463
imp 1464 89
imp 1465 89
imp 356 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
= 169 1139
imp 1475 89
all 1476
imp 1477 89
imp 1478 1333
all 1479
all 1480
s 476
* 1482 5
s 1483
= 414 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 112
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1481 1498
imp 1499 89
imp 1500 89
imp 356 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
+ 1320 470
= 169 1510
imp 1511 89
all 1512
imp 1513 89
v n14
= 59 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 371
all 1520
imp 1521 391
imp 1521 89
imp 1523 405
imp 1524 89
imp 1522 1525
imp 1526 89
imp 292 1527
imp 1514 1528
all 1529
all 1530
+ 1139 127
s 1532
* 1533 5
s 1534
= 414 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 112
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1531 1549
imp 1550 89
imp 1551 89
imp 356 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 1192
all 1561
all 1562
imp 1509 1563
imp 953 1392
all 1565
all 1566
imp 1567 1029
imp 1568 89
imp 1569 89
imp 356 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
v n15
= 59 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 371
all 1584
imp 1585 391
imp 1585 89
imp 1587 405
imp 1588 89
imp 1586 1589
imp 1590 89
imp 292 1591
imp 1138 1592
all 1593
all 1594
imp 1595 1173
imp 1596 89
imp 1597 89
imp 356 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 1192
all 1607
all 1608
imp 1578 1609
all 1610
spec 1198 225 1256
spec 1611 127 1612
spec 1564 17 1613
mp 1474 1614 1256
spec 1439 1 1615
spec 1373 5 1616
imp 858 1333
all 1618
all 1619
* 246 5
s 1621
= 1447 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 225
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 89
imp 1620 1636
imp 1637 89
imp 1638 89
imp 356 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
= 1 826
refl 128
law 1649
subst 1648 128 112 1256 1650
subst 1647 112 128 1651 1256
mp 1314 1617 1652
mp 117 1256 1256
intro 1654
intro 1655
mp 1263 1653 1656
intro 1657
dne 1658
mp 117 1256 1659
intro 1660
gen 1661
mp 131 1256 1662
intro 1663
dne 1664
intro 1665
intro 1666
intro 1667
gen 1668
gen 1669
gen 1670
gen 1671
gen 1672
mp 1255 1257 1673
intro 1674
+ 476 471
= 169 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 1152
all 1681
all 1682
+ 470 223
s 1684
* 1685 5
s 1686
= 414 1687
imp 1688 89
all 1689
imp 1690 89
* 1 1687
+ 1692 112
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1691 1698
imp 1699 89
imp 1700 89
imp 1683 1701
imp 1702 89
imp 1703 89
imp 356 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
+ 112 168
= 8 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 121 1718
imp 1719 89
imp 1712 1720
all 1721
imp 1194 1722
all 1723
+ 361 0
= 169 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 538
all 1730
all 1731
+ 225 0
s 1733
* 1734 5
s 1735
= 414 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 112
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1732 1750
imp 1751 89
imp 1752 89
imp 356 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
+ 17 0
= 8 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 108 1767
imp 1768 89
imp 1761 1769
all 1770
ind 1194
= 17 1
imp 1773 121
spec 110 5 1256
spec 1774 1 1775
= 1447 1208
imp 1777 89
all 1778
imp 1779 89
+ 1213 225
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1780 1786
imp 1787 89
imp 1788 89
imp 1206 1789
imp 1790 89
imp 1791 89
imp 356 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 414 1208
imp 1801 89
all 1802
imp 1803 89
+ 1213 112
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1804 1810
imp 1811 89
imp 1812 89
imp 1206 1813
imp 1814 89
imp 1815 89
imp 356 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 1773
imp 1800 1825
= 224 1449
imp 1827 89
all 1828
imp 1829 89
+ 1454 127
= 17 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1837 89
imp 1838 89
imp 1446 1839
imp 1840 89
imp 1841 89
imp 356 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
= 414 1449
imp 1851 89
all 1852
imp 1853 89
+ 1454 112
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1854 1860
imp 1861 89
imp 1862 89
imp 1446 1863
imp 1864 89
imp 1865 89
imp 356 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 104
imp 1850 1875
all 1876
imp 524 1333
all 1878
all 1879
imp 1880 608
imp 1881 89
imp 1882 89
imp 356 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1880 557
imp 1892 89
imp 1893 89
imp 356 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 104
imp 1891 1903
all 1904
all 1905
spec 624 112 1256
spec 1906 17 1907
spec 1877 5 1908
spec 1826 1 1909
mp 619 1910 1256
imp 858 1152
all 1912
all 1913
= 224 1622
imp 1915 89
all 1916
imp 1917 89
+ 1627 127
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 1926 89
imp 1914 1927
imp 1928 89
imp 1929 89
imp 356 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
add0 17
law 1939
subst 1938 1762 17 1940 1256
mp 568 1911 1941
mp 104 1776 1942
mp 108 1256 1943
+ 5 0
= 1 1945
spec 110 1 1256
spec 109 1945 1947
= 1 1762
add0 5
law 1950
refl 1945
law 1952
subst 1949 1945 5 1951 1953
= 1 17
refl 5
law 1956
subst 1955 5 1 1942 1957
subst 104 5 1945 1954 1958
mp 1946 1948 1959
mp 1766 1944 1960
intro 1961
intro 1962
gen 1963
mp 1771 1772 1964
+ 525 361
= 169 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 1282
all 1971
all 1972
+ 361 225
s 1974
* 1975 5
s 1976
= 414 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 112
= 17 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
imp 1990 89
imp 1973 1991
imp 1992 89
imp 1993 89
imp 356 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 953 1333
all 2005
all 2006
imp 2007 1029
imp 2008 89
imp 2009 89
imp 356 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
spec 1083 127 1256
spec 2021 135 2022
= 128 17
imp 2024 89
all 2025
imp 2026 89
+ 127 246
= 25 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2027 2033
imp 2034 89
+ 127 112
= 8 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 906 2041
imp 2042 89
= 59 1156
imp 2044 89
all 2045
imp 2046 89
imp 2047 370
imp 365 2048
all 2049
imp 2050 89
+ 225 223
= 8 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 1429 2057
imp 2058 89
imp 2050 194
imp 2051 104
imp 2061 89
imp 2060 2062
s 1966
= 169 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 1282
all 2069
all 2070
s 1975
* 2072 5
s 2073
= 224 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 127
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
imp 2087 89
imp 2071 2088
imp 2089 89
imp 2090 89
imp 356 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
+ 1139 476
= 169 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 1333
all 2105
all 2106
s 1134
* 2108 5
s 2109
= 224 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 127
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
imp 2123 89
imp 2107 2124
imp 2125 89
imp 2126 89
imp 356 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
s 2100
= 169 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 1333
all 2141
all 2142
s 2108
* 2144 5
s 2145
= 414 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 112
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 2143 2160
imp 2161 89
imp 2162 89
imp 356 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
= 59 1974
imp 2172 89
all 2173
imp 2174 89
imp 2175 370
imp 480 2176
all 2177
imp 2178 1121
imp 2178 89
imp 2180 1123
imp 2181 89
imp 2179 2182
imp 2183 89
imp 2171 2184
imp 2135 2185
+ 1269 525
= 169 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 1392
all 2192
all 2193
* 2064 5
s 2195
= 224 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 127
= 17 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 89
imp 2194 2210
imp 2211 89
imp 2212 89
imp 356 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
s 2187
= 169 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 1392
all 2227
all 2228
s 2064
* 2230 5
s 2231
= 414 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 112
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2229 2246
imp 2247 89
imp 2248 89
imp 356 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 59 1134
imp 2258 89
all 2259
imp 2260 89
imp 2261 370
imp 529 2262
all 2263
imp 2264 1121
imp 2264 89
imp 2266 1123
imp 2267 89
imp 2265 2268
imp 2269 89
imp 2257 2270
imp 2221 2271
all 2272
imp 524 1528
all 2274
all 2275
imp 2276 608
imp 2277 89
imp 2278 89
imp 356 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 1089 1528
all 2288
all 2289
imp 2290 1109
imp 2291 89
imp 2292 89
imp 356 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 1143 577
all 2302
imp 2303 1121
imp 2303 89
imp 2305 1123
imp 2306 89
imp 2304 2307
imp 2308 89
imp 2301 2309
imp 2287 2310
all 2311
all 2312
spec 1132 225 1256
spec 2313 133 2314
spec 2273 1 2315
spec 2186 5 2316
mp 2002 2317 1256
+ 127 168
s 133
+ 225 246
= 2321 1
+ 17 127
+ 51 2323
+ 225 112
s 2325
= 1 2326
= 2326 1
+ 2323 51
+ 112 225
+ 2330 51
= 2331 1
+ 51 127
+ 17 2333
+ 112 341
+ 51 113
= 2335 2336
+ 127 8
+ 5 128
= 2338 2339
all 2340
spec 34 17 1256
spec 2341 51 2342
spec 2337 127 2343
+ 127 51
+ 17 2345
+ 225 51
+ 112 2347
= 2348 113
+ 1 225
= 1425 2350
spec 15 127 1256
spec 2351 51 2352
refl 2346
law 2354
subst 2349 2345 2333 2353 2355
+ 2330 1
+ 112 1425
= 2357 2358
+ 127 5
+ 2360 1
= 2361 2338
all 2362
spec 23 17 1256
spec 2363 127 2364
spec 2359 51 2365
subst 2332 2346 2334 2356 2366
subst 2332 2334 2324 2344 2367
s 2323
= 1 2331
+ 2323 0
s 2371
+ 2330 0
s 2373
= 2374 193
add0 2323
law 2376
refl 2372
law 2378
subst 2375 2371 2323 2377 2379
addS 2323 0
law 2381
subst 2332 2372 2369 2380 2382
refl 2329
law 2384
subst 2370 2329 2369 2383 2385
= 2326 193
spec 2351 17 2352
refl 2320
law 2389
subst 2387 133 2323 2388 2390
subst 2328 2369 2329 2386 2391
subst 2328 2329 2324 2368 2392
subst 2327 2320 2324 2393 2390
+ 51 17
+ 127 2395
+ 51 112
+ 225 2397
= 2398 1
+ 51 133
+ 51 2325
= 2401 341
refl 2400
law 2403
subst 2402 133 2323 2388 2404
+ 225 341
+ 51 1425
= 2406 2407
+ 470 8
+ 470 1
+ 5 2410
= 2409 2411
all 2412
spec 34 127 1256
spec 2413 51 2414
spec 2408 17 2415
subst 2399 2400 2324 2405 2416
= 2321 1425
= 246 1
+ 17 51
+ 1 112
= 113 2421
spec 15 17 1256
spec 2422 51 2423
+ 112 51
= 1 2425
= 2425 1
s 1762
+ 112 0
s 2429
= 2430 193
refl 2428
law 2432
subst 2431 1762 17 1940 2433
addS 17 0
law 2435
subst 2427 2428 168 2434 2436
refl 2420
law 2438
subst 2426 2420 168 2437 2439
subst 2419 2420 2395 2424 2440
refl 2319
law 2442
subst 2418 168 2395 2441 2443
subst 2322 2396 2324 2417 2444
subst 2322 2324 2320 2394 2445
subst 1647 2319 2320 2446 1256
mp 2099 2318 2447
mp 2061 1256 1256
intro 2449
intro 2450
mp 2063 2448 2451
intro 2452
dne 2453
mp 2051 2454 1256
subst 1955 5 1 2455 1957
= 8 2028
imp 2457 89
all 2458
imp 2459 89
mp 906 1256 1256
+ 2036 1
= 2462 2028
imp 2463 89
all 2464
imp 2465 89
+ 225 127
= 25 2467
imp 2468 89
all 2469
imp 2470 89
+ 2467 1
= 2472 5
imp 2473 89
all 2474
imp 2475 89
imp 2476 108
imp 2471 2477
spec 125 1 1256
spec 124 1185 2479
spec 2478 1713 2480
mp 2040 2481 1256
= 113 246
imp 2483 89
all 2484
imp 2485 89
= 128 127
imp 2487 89
all 2488
imp 2489 89
= 1425 225
imp 2491 89
all 2492
imp 2493 89
= 2472 826
imp 2495 89
all 2496
imp 2497 89
imp 906 2498
imp 2494 2499
= 2410 470
imp 2501 89
all 2502
imp 2503 89
+ 470 17
+ 2505 1
+ 470 5
= 2506 2507
imp 2508 89
all 2509
imp 2510 89
imp 108 2511
imp 2504 2512
all 2513
+ 361 1
= 2515 112
imp 2516 89
all 2517
imp 2518 89
+ 361 17
+ 2520 1
= 2521 135
imp 2522 89
all 2523
imp 2524 89
imp 108 2525
imp 2519 2526
all 2527
all 2528
spec 144 112 1256
spec 2529 112 2530
spec 2514 17 2531
spec 2500 168 2532
spec 92 112 1256
mp 2490 2533 2534
spec 102 17 1256
mp 2486 2535 2536
mp 2466 2482 2537
mp 2460 2461 2538
intro 2539
subst 2059 1 5 2456 2540
mp 2035 1256 2541
intro 2542
mp 2060 1256 1256
intro 2544
intro 2545
mp 2063 2448 2546
intro 2547
dne 2548
mp 2050 2549 1256
subst 1955 5 193 2550 1957
= 7 2028
imp 2552 89
all 2553
imp 2554 89
= 128 6
imp 2556 89
all 2557
imp 2558 89
= 1425 17
imp 2560 89
all 2561
imp 2562 89
imp 108 1429
imp 2563 2564
= 2410 17
imp 2566 89
all 2567
imp 2568 89
= 2410 5
imp 2570 89
all 2571
imp 2572 89
imp 108 2573
imp 2569 2574
all 2575
spec 125 112 1256
spec 2576 1 2577
spec 2565 193 2578
mp 906 2579 1256
spec 102 1 1256
mp 102 2580 2581
mp 2559 1256 2582
= 7 6
imp 2584 89
all 2585
imp 2586 89
= 169 168
imp 2588 89
all 2589
imp 2590 89
imp 186 186
imp 2591 2592
= 414 17
imp 2594 89
all 2595
imp 2596 89
= 414 5
imp 2598 89
all 2599
imp 2600 89
imp 108 2601
imp 2597 2602
all 2603
spec 125 193 1256
spec 2604 193 2605
spec 2593 1713 2606
= 193 193
= 6 1
imp 2609 186
spec 110 193 1256
spec 2610 193 2611
refl 193
law 2613
mp 2608 2612 2614
mp 2587 2607 2615
s 2036
+ 2617 1
= 2618 2028
imp 2619 89
all 2620
imp 2621 89
= 7 2617
imp 2623 89
all 2624
imp 2625 89
s 2467
= 169 2627
imp 2628 89
all 2629
imp 2630 89
+ 2627 1
= 2632 5
imp 2633 89
all 2634
imp 2635 89
imp 2636 186
imp 2631 2637
s 1185
spec 2604 2639 2605
spec 2638 1713 2640
spec 175 1 1256
spec 174 1185 2642
mp 2040 2643 1256
mp 2626 2641 2644
= 2639 1713
= 2617 1
imp 2647 2636
spec 110 2639 1256
spec 2648 1713 2649
+ 17 112
+ 51 2651
= 1 2028
= 2028 1
+ 112 2395
+ 127 2397
= 2656 1
+ 51 1185
+ 51 2036
= 2659 341
+ 1 127
= 128 2661
spec 15 112 1256
spec 2662 17 2663
refl 2658
law 2665
subst 2660 1185 2651 2664 2666
+ 127 341
+ 51 128
= 2668 2669
+ 225 8
+ 5 1425
= 2671 2672
all 2673
spec 34 112 1256
spec 2674 51 2675
spec 2670 17 2676
subst 2657 2658 2652 2667 2677
= 2028 128
refl 1713
law 2680
subst 2679 168 2395 2441 2681
subst 2654 2655 2652 2678 2682
subst 2653 1713 2652 2683 2681
+ 2651 51
+ 112 127
+ 2686 51
= 2687 1
+ 17 2397
spec 2337 112 2343
+ 17 2425
+ 112 2345
= 2692 113
spec 2662 51 2663
refl 2691
law 2695
subst 2693 2425 2397 2694 2696
+ 2686 1
+ 112 128
= 2698 2699
spec 2363 112 2364
spec 2700 51 2701
subst 2688 2691 2689 2697 2702
subst 2688 2689 2652 2690 2703
s 2651
= 1 2687
+ 2651 0
s 2707
+ 2686 0
s 2709
= 2710 193
add0 2651
law 2712
refl 2708
law 2714
subst 2711 2707 2651 2713 2715
addS 2651 0
law 2717
subst 2688 2708 2705 2716 2718
refl 2685
law 2720
subst 2706 2685 2705 2719 2721
= 2617 193
refl 2639
law 2724
subst 2723 1185 2651 2664 2725
subst 2647 2705 2685 2722 2726
subst 2647 2685 2652 2704 2727
subst 2647 2652 1713 2684 2728
mp 2646 2650 2729
mp 2622 2645 2730
mp 2555 2616 2731
mp 2555 2583 2732
intro 2733
subst 2059 193 5 2551 2734
mp 2035 1256 2735
intro 2736
mp 2051 2543 2737
intro 2738
dne 2739
intro 2740
mp 2040 1256 1256
intro 2742
intro 2743
mp 2042 1256 2744
intro 2745
dne 2746
mp 2040 2741 2747
intro 2748
intro 2461
intro 2750
mp 2042 1256 2751
intro 2752
dne 2753
mp 906 2749 2754
intro 2755
= 414 2110
imp 2757 89
all 2758
imp 2759 89
+ 2115 112
= 17 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2760 2766
imp 2767 89
imp 2768 89
imp 2107 2769
imp 2770 89
imp 2771 89
imp 356 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
= 8 2467
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 1429 2785
imp 2786 89
imp 2780 2787
spec 2788 1 1256
mp 2002 2789 1256
mp 2043 2756 2790
mp 2035 1256 2791
intro 2792
gen 2793
mp 2004 2023 2794
intro 2795
dne 2796
intro 2797
gen 2798
intro 2799
gen 2800
mp 1724 1965 2801
intro 2802
gen 2803
gen 2804
gen 2805
mp 1199 1675 2806
intro 2807
+ 493 1
= 2809 1095
imp 2810 89
all 2811
imp 2812 89
+ 1100 223
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2813 2819
imp 2820 89
imp 2821 89
imp 1092 2822
imp 2823 89
imp 2824 89
imp 356 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
= 169 1482
imp 2834 89
all 2835
imp 2836 89
imp 2837 1152
all 2838
all 2839
s 471
* 2841 5
s 2842
= 224 2843
imp 2844 89
all 2845
imp 2846 89
* 1 2843
+ 2848 127
= 17 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2847 2854
imp 2855 89
imp 2856 89
imp 2840 2857
imp 2858 89
imp 2859 89
imp 356 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
= 414 2843
imp 2869 89
all 2870
imp 2871 89
+ 2848 112
= 17 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2872 2878
imp 2879 89
imp 2880 89
imp 2840 2881
imp 2882 89
imp 2883 89
imp 356 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 104
imp 2868 2893
s 525
= 169 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 1282
all 2900
all 2901
s 1085
* 2903 5
s 2904
= 224 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 127
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
imp 2918 89
imp 2902 2919
imp 2920 89
imp 2921 89
imp 356 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
= 414 2905
imp 2931 89
all 2932
imp 2933 89
+ 2910 112
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2934 2940
imp 2941 89
imp 2942 89
imp 2902 2943
imp 2944 89
imp 2945 89
imp 356 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 104
imp 2930 2955
all 2956
spec 1906 168 1907
spec 2957 1 2958
spec 2894 6 2959
mp 1120 2960 1256
imp 572 370
imp 629 2962
all 2963
= 1050 2843
imp 2965 89
all 2966
imp 2967 89
+ 2848 246
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 89
imp 2840 2977
imp 2978 89
imp 2979 89
imp 356 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2964 2988
imp 1824 2989
imp 953 1282
all 2991
all 2992
imp 2993 1029
imp 2994 89
imp 2995 89
imp 356 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 475 1282
all 3005
all 3006
imp 3007 1063
imp 3008 89
imp 3009 89
imp 356 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 373 3018
imp 3004 3019
all 3020
spec 1078 112 1256
spec 3021 17 3022
spec 2990 5 3023
mp 619 3024 1256
mp 579 3025 1256
mp 2833 2961 3026
intro 3027
mp 1122 1256 3028
= 224 1095
imp 3030 89
all 3031
imp 3032 89
+ 1100 127
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 89
imp 1092 3042
imp 3043 89
imp 3044 89
imp 356 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
spec 2894 5 2959
mp 1120 3054 1256
imp 2964 89
imp 3056 2892
imp 1824 3057
imp 3007 509
imp 3059 89
imp 3060 89
imp 356 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 393 3069
imp 3004 3070
all 3071
spec 1047 112 1256
spec 3072 17 3073
spec 3058 5 3074
mp 619 3075 1256
mp 581 3076 1256
mp 3053 3055 3077
intro 3078
mp 1124 3029 3079
intro 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
gen 3086
mp 1133 2808 3087
intro 3088
imp 520 89
all 3090
imp 3091 89
imp 1082 3092
all 3093
imp 438 89
all 3095
imp 3096 89
ind 1082
spec 3095 0 1256
spec 653 1 1256
mp 653 3099 3100
intro 3101
mp 3097 3098 3102
imp 1120 89
all 3104
imp 3105 89
spec 3104 1 1256
imp 581 1120
imp 568 3108
imp 953 1152
all 3110
all 3111
imp 3112 1029
imp 3113 89
imp 3114 89
imp 356 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 475 1152
all 3124
all 3125
imp 3126 509
imp 3127 89
imp 3128 89
imp 356 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 633 3137
imp 3123 3138
all 3139
spec 1047 17 1256
spec 3140 5 3141
spec 3109 1 3142
mp 1040 3143 1256
mp 1043 3144 1256
mp 520 3107 3145
intro 3146
mp 3106 1256 3147
intro 3148
spec 3104 193 1256
= 1050 1095
imp 3151 89
all 3152
imp 3153 89
+ 1100 246
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 89
imp 1092 3163
imp 3164 89
imp 3165 89
imp 356 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 579 3174
imp 568 3175
imp 3126 1063
imp 3177 89
imp 3178 89
imp 356 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 631 3187
imp 3123 3188
all 3189
spec 1078 17 1256
spec 3190 5 3191
spec 3176 1 3192
mp 1040 3193 1256
mp 1042 3194 1256
mp 1074 3150 3195
intro 3196
mp 3106 1256 3197
intro 3198
mp 1043 3149 3199
intro 3200
dne 3201
mp 3106 1256 3202
intro 3203
gen 3204
mp 1081 1256 3205
intro 3206
dne 3207
intro 3208
gen 3209
mp 3094 3103 3210
gen 3211
mp 1084 3089 3212
intro 3213
+ 1093 1
= 3215 2843
imp 3216 89
all 3217
imp 3218 89
+ 2848 226
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3219 3225
imp 3226 89
imp 3227 89
imp 2840 3228
imp 3229 89
imp 3230 89
imp 356 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
= 7 751
imp 3240 89
all 3241
imp 3242 89
* 1 751
+ 3244 5
= 470 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 292
imp 2837 3253
all 3254
all 3255
imp 3256 89
imp 3227 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 873 292
imp 2899 3265
all 3266
all 3267
imp 3268 89
imp 2942 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
= 525 961
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 959 3282
imp 3283 89
imp 3284 292
imp 953 3285
all 3286
all 3287
imp 3288 89
imp 949 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
all 3297
all 3298
spec 984 5 1256
spec 3299 1 3300
spec 982 246 3301
spec 3277 168 3302
+ 2841 1
= 3304 2905
imp 3305 89
all 3306
imp 3307 89
+ 2910 471
= 17 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3308 3314
imp 3315 89
imp 3316 89
imp 2902 3317
imp 3318 89
imp 3319 89
imp 356 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
s 1139
= 169 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 1333
all 3334
all 3335
+ 2903 1
s 1482
* 3338 5
s 3339
= 3337 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 1085
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 89
imp 3336 3354
imp 3355 89
imp 3356 89
imp 356 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 365 370
imp 480 3366
all 3367
imp 3368 3227
imp 3368 89
= 1447 2843
imp 3371 89
all 3372
imp 3373 89
+ 2848 225
= 17 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 3370 3382
imp 3383 89
imp 3369 3384
imp 3385 89
= 112 349
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 347 3391
imp 3392 89
= 225 285
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 283 3398
imp 3399 89
= 225 384
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 382 3405
imp 3406 89
imp 1275 3407
= 225 398
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 397 3413
imp 3414 89
imp 1277 3415
imp 3416 89
imp 3408 3417
imp 3418 89
imp 3400 3419
imp 2899 3420
all 3421
all 3422
= 112 3309
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3308 3428
imp 3429 89
imp 3430 89
imp 3423 3431
imp 3432 89
imp 3433 89
imp 3393 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
spec 3363 5 1256
spec 3437 1 1256
* 51 112
s 3442
= 341 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 0
= 127 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
= 341 471
imp 3457 89
all 3458
imp 3459 89
= 341 1085
imp 3461 89
all 3462
imp 3463 89
* 51 127
s 3465
= 7 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 5
= 225 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
* 51 17
s 3480
= 7 3481
imp 3482 89
all 3483
imp 3484 89
* 1 3481
+ 3486 5
= 112 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3485 3492
imp 3493 89
imp 3479 3494
imp 3464 3495
spec 3255 0 1256
spec 3496 0 3497
spec 445 225 1256
mp 3460 3498 3499
mp 3456 3500 1256
mp 356 1256 3501
= 5 361
imp 3503 89
* 376 225
s 3505
= 375 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 6
= 470 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
+ 376 1
= 3520 1482
imp 3521 89
all 3522
imp 3523 89
= 1050 2895
imp 3525 89
all 3526
imp 3527 89
* 1049 470
s 3529
= 7 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 5
= 361 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
* 1049 127
s 3544
= 7 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 5
= 225 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
imp 3543 3558
imp 3528 3559
imp 968 3252
imp 3333 3561
all 3562
spec 3563 6 1256
spec 3560 193 3564
= 1050 6
imp 3566 89
all 3567
imp 3568 89
imp 2601 3569
spec 175 6 1256
spec 3570 361 3571
mp 1203 3572 1256
mp 3524 3565 3573
imp 1145 3519
= 7 3506
imp 3576 89
all 3577
imp 3578 89
+ 3511 5
= 470 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 1147 3587
imp 3588 89
imp 3575 3589
= 414 525
imp 3591 89
all 3592
imp 3593 89
* 246 470
s 3595
= 7 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 5
= 361 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
imp 1273 577
all 3610
= 375 3530
imp 3612 89
all 3613
imp 3614 89
+ 3535 6
= 361 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 3611 3623
imp 3611 89
imp 3625 3543
imp 3626 89
imp 3624 3627
imp 3628 89
imp 3609 3629
imp 3594 3630
* 376 361
s 3632
= 375 3633
imp 3634 89
all 3635
imp 3636 89
* 1 3633
+ 3638 6
= 476 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3637 3644
imp 3645 89
imp 1326 3646
= 7 3633
imp 3648 89
all 3649
imp 3650 89
+ 3638 5
= 476 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3651 3657
imp 3658 89
imp 1328 3659
imp 3660 89
imp 3647 3661
imp 3662 89
imp 968 3663
imp 1478 3664
all 3665
spec 3666 5 1256
spec 3631 1 3667
mp 1203 3668 1256
all 3563
s 1269
= 169 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 1001
all 3676
all 3677
= 414 2895
imp 3679 89
all 3680
imp 3681 89
imp 333 3609
imp 3682 3683
imp 3678 3684
s 1320
= 169 3686
imp 3687 89
all 3688
imp 3689 89
* 168 525
s 3691
= 7 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 5
= 1139 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
imp 3705 968
imp 3690 3706
all 3707
all 3708
imp 3252 968
imp 3333 3710
imp 3709 3711
all 3712
* 168 1139
s 3714
= 7 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 5
= 1269 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
imp 3728 1000
imp 858 3729
all 3730
all 3731
imp 873 1000
imp 1008 3733
imp 3732 3734
all 3735
all 3736
* 168 1269
s 3738
= 7 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 5
= 1320 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
= 1139 866
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 864 3757
imp 3758 89
imp 3752 3759
imp 858 3760
all 3761
all 3762
= 476 914
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 912 3768
imp 3769 89
imp 3770 3705
imp 1008 3771
imp 3763 3772
all 3773
all 3774
all 3775
* 168 1320
s 3777
= 7 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 5
= 1379 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
imp 3791 873
imp 858 3792
all 3793
all 3794
imp 1015 3728
imp 1008 3796
imp 3795 3797
all 3798
all 3799
all 3800
all 3801
= 1515 993
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 991 3807
imp 3808 89
imp 3809 873
imp 858 3810
all 3811
all 3812
= 1320 866
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 864 3818
imp 3819 89
imp 1015 3820
imp 1008 3821
imp 3813 3822
all 3823
all 3824
all 3825
all 3826
all 3827
spec 1024 225 1256
spec 3828 127 3829
spec 3802 112 3830
spec 3776 17 3831
spec 3737 1085 3832
spec 3713 5 3833
spec 3685 1 3834
mp 3670 3835 1256
mp 2837 3836 1256
mp 292 3837 1256
mp 3252 3669 3838
mp 3575 1256 1256
intro 3840
intro 3841
mp 3590 3839 3842
intro 3843
dne 3844
mp 1145 3845 1256
mp 3519 3574 3846
intro 3847
mp 1146 1256 3848
spec 3560 1 3564
mp 3524 3850 3573
mp 3588 1256 1256
intro 3852
intro 3853
mp 3590 3839 3854
intro 3855
dne 3856
mp 1147 3857 1256
mp 3587 3851 3858
intro 3859
mp 1148 3849 3860
intro 3861
intro 3862
= 25 476
imp 3864 89
all 3865
imp 3866 89
imp 1773 89
imp 3868 2601
imp 121 3869
spec 210 5 1256
spec 3870 361 3871
= 414 6
imp 3873 89
all 3874
imp 3875 89
imp 3876 121
spec 685 5 1256
spec 3877 361 3878
mp 2837 3879 1256
mp 3867 3872 3880
mp 3504 3881 1256
mp 1203 3863 3882
mp 1151 1256 3883
intro 3884
imp 701 370
imp 1273 3886
all 3887
* 374 127
s 3889
= 3520 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 168
= 225 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
imp 3888 3903
imp 3888 89
= 169 3890
imp 3906 89
all 3907
imp 3908 89
+ 3895 17
= 225 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3909 3915
imp 3916 89
imp 3905 3917
imp 3918 89
imp 3904 3919
imp 3920 89
subst 1955 5 361 1256 1957
imp 1143 370
imp 1273 3923
all 3924
s 2895
* 3926 127
s 3927
= 375 3928
imp 3929 89
all 3930
imp 3931 89
* 1 3928
+ 3933 6
= 225 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3932 3939
imp 3940 89
imp 3925 3941
imp 3925 89
= 7 3928
imp 3944 89
all 3945
imp 3946 89
+ 3933 5
= 225 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3943 3955
imp 3956 89
imp 3942 3957
imp 3958 89
* 1482 112
s 3960
= 7 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 5
= 127 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
+ 1085 1
= 3975 3961
imp 3976 89
all 3977
imp 3978 89
+ 3966 361
= 127 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3979 3985
imp 3986 89
+ 1482 1
* 2895 127
s 3989
= 3988 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 476
= 225 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
= 7 3990
imp 4004 89
all 4005
imp 4006 89
+ 3995 5
= 225 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
= 361 1
imp 4015 4016
imp 4003 4017
* 3329 225
s 4019
= 169 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 17
= 470 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
= 7 4020
imp 4034 89
all 4035
imp 4036 89
+ 4025 5
= 470 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4037 4043
imp 4044 89
imp 4045 104
imp 4033 4046
all 4047
= 169 3596
imp 4049 89
all 4050
imp 4051 89
+ 3601 17
= 361 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 3609 104
imp 4060 4061
all 4062
all 4063
= 476 314
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 312 4069
imp 4070 89
= 476 326
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 325 4076
imp 4077 89
imp 4078 104
imp 4071 4079
all 4080
all 4081
all 4082
spec 339 112 1256
spec 4083 17 4084
spec 4064 361 4085
spec 4048 470 4086
spec 4018 1 4087
* 1482 225
s 4089
= 3975 4090
imp 4091 89
all 4092
imp 4093 89
* 1 4090
+ 4095 361
= 470 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4094 4101
imp 4102 89
= 3988 1482
imp 4104 89
all 4105
imp 4106 89
+ 2895 1
= 4108 2895
imp 4109 89
all 4110
imp 4111 89
* 2895 470
s 4113
= 7 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 5
= 361 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
imp 4127 4015
imp 4112 4128
spec 3563 361 1256
spec 4129 470 4130
spec 92 1085 1256
mp 4107 4131 4132
mp 4103 4133 1256
mp 3987 4088 4134
= 169 791
imp 4136 89
all 4137
imp 4138 89
* 1 791
+ 4140 17
= 225 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
subst 4148 5 361 1256 1256
mp 3974 4135 4149
subst 3959 470 1 4150 1256
subst 3921 361 5 3922 4151
mp 1151 1256 4152
intro 4153
mp 3504 3885 4154
intro 4155
dne 4156
intro 4157
intro 4158
gen 4159
gen 4160
mp 2840 1256 4161
mp 3227 4162 1256
intro 4163
mp 3230 3502 4164
intro 4165
mp 3233 3441 4166
intro 4167
mp 3439 3440 4168
intro 4169
intro 4170
mp 3369 1256 1257
mp 3368 1256 1256
intro 4173
dne 4174
intro 4175
mp 3383 4172 4176
intro 4177
mp 3386 4171 4178
intro 4179
mp 3256 1256 1256
intro 4181
intro 4182
mp 3258 1256 4183
intro 4184
dne 4185
mp 3256 4180 4186
intro 4187
mp 3227 1256 1256
intro 4189
intro 4190
mp 3258 1256 4191
intro 4192
dne 4193
mp 3227 4188 4194
intro 4195
mp 3259 4196 1256
mp 3365 1256 4197
intro 4198
gen 4199
mp 3261 1256 4200
intro 4201
dne 4202
mp 3328 1256 4203
intro 4204
gen 4205
mp 3264 3303 4206
intro 4207
dne 4208
intro 4209
mp 949 1256 1256
intro 4211
intro 4212
mp 1030 1256 4213
intro 4214
dne 4215
mp 949 4210 4216
intro 4217
mp 1028 1256 1256
intro 4219
intro 4220
mp 1030 1256 4221
intro 4222
dne 4223
mp 1028 4218 4224
intro 4225
mp 1031 1256 1256
intro 4227
intro 4228
mp 1033 1256 4229
intro 4230
dne 4231
mp 1031 4226 4232
intro 4233
mp 356 1256 1256
intro 4235
intro 4236
mp 1033 1256 4237
intro 4238
dne 4239
mp 356 4234 4240
intro 4241
mp 1034 4242 1256
mp 3239 1256 4243
intro 4244
gen 4245
mp 1036 1256 4246
intro 4247
dne 4248
mp 2833 1256 4249
intro 4250
gen 4251
mp 1039 1256 4252
intro 4253
dne 4254
intro 4255
intro 4256
gen 4257
gen 4258
gen 4259
mp 1079 3214 4260
intro 4261
imp 3382 89
imp 2840 4263
imp 4264 89
imp 4265 89
imp 356 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 3382 3257
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
spec 3277 17 3302
+ 471 1
= 4283 2905
imp 4284 89
all 4285
imp 4286 89
+ 2910 470
= 17 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
imp 4295 89
imp 2902 4296
imp 4297 89
imp 4298 89
imp 356 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
= 3975 3340
imp 4308 89
all 4309
imp 4310 89
+ 3345 361
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 4319 89
imp 3336 4320
imp 4321 89
imp 4322 89
imp 356 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
= 112 4288
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4287 4336
imp 4337 89
imp 4338 89
imp 3423 4339
imp 4340 89
imp 4341 89
imp 3393 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
spec 4329 5 1256
spec 4345 1 1256
mp 3382 4162 1256
intro 4350
mp 4265 3502 4351
intro 4352
mp 4268 4349 4353
intro 4354
mp 4347 4348 4355
intro 4356
intro 4357
mp 3369 1256 4176
mp 3383 4359 1257
intro 4360
mp 3386 4358 4361
intro 4362
mp 4275 1256 4183
intro 4364
dne 4365
mp 3256 4363 4366
intro 4367
mp 3382 1256 1256
intro 4369
intro 4370
mp 4275 1256 4371
intro 4372
dne 4373
mp 3382 4368 4374
intro 4375
mp 4276 4376 1256
mp 4331 1256 4377
intro 4378
gen 4379
mp 4278 1256 4380
intro 4381
dne 4382
mp 4307 1256 4383
intro 4384
gen 4385
mp 4281 4282 4386
intro 4387
dne 4388
intro 4389
mp 949 4390 4216
intro 4391
mp 1028 4392 4224
intro 4393
mp 1031 4394 4232
intro 4395
mp 356 4396 4240
intro 4397
mp 1034 4398 1256
mp 4274 1256 4399
intro 4400
gen 4401
mp 1036 1256 4402
intro 4403
dne 4404
mp 3053 1256 4405
intro 4406
gen 4407
mp 1039 1256 4408
intro 4409
dne 4410
intro 4411
intro 4412
gen 4413
gen 4414
gen 4415
mp 1048 4262 4416
intro 4417
* 246 361
s 4419
= 7 4420
imp 4421 89
all 4422
imp 4423 89
* 1 4420
+ 4425 5
= 476 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4424 4431
imp 4432 89
imp 4433 89
all 4434
imp 1000 89
all 4436
imp 4437 89
= 1139 285
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 283 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
all 4448
spec 468 470 1256
spec 4449 225 4450
spec 4438 5 4451
= 169 4420
imp 4453 89
all 4454
imp 4455 89
+ 4425 17
= 476 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
* 223 476
s 4465
= 7 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 5
= 525 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
= 169 754
imp 4480 89
all 4481
imp 4482 89
* 1 754
+ 4484 17
= 470 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
= 7 754
imp 4493 89
all 4494
imp 4495 89
+ 4484 5
= 470 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4496 4502
imp 4503 89
* 223 470
s 4505
= 169 4506
imp 4507 89
all 4508
imp 4509 89
* 1 4506
+ 4511 17
= 361 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4510 4517
imp 4518 89
= 7 4506
imp 4520 89
all 4521
imp 4522 89
+ 4511 5
= 361 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4523 4529
imp 4530 89
imp 4531 104
imp 4519 4532
* 226 361
s 4534
= 169 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 17
= 476 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
= 7 4535
imp 4549 89
all 4550
imp 4551 89
+ 4540 5
= 476 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4552 4558
imp 4559 89
imp 4560 104
imp 4548 4561
all 4562
* 246 476
s 4564
= 169 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 17
= 525 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
= 7 4565
imp 4579 89
all 4580
imp 4581 89
+ 4570 5
= 525 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4582 4588
imp 4589 89
imp 4590 104
imp 4578 4591
all 4592
all 4593
= 1139 314
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 312 4599
imp 4600 89
= 1139 326
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 325 4606
imp 4607 89
imp 4608 104
imp 4601 4609
all 4610
all 4611
all 4612
spec 339 225 1256
spec 4613 127 4614
spec 4594 17 4615
spec 4563 1 4616
spec 4533 5 4617
= 414 127
imp 4619 89
all 4620
imp 4621 89
= 224 225
imp 4623 89
all 4624
imp 4625 89
imp 4479 4531
imp 4626 4627
imp 953 3706
all 4629
spec 4630 17 1256
spec 4628 1 4631
mp 4622 4632 1256
mp 4433 4633 1256
mp 4504 4618 4634
mp 4492 4635 1256
subst 4479 1 5 4636 1256
mp 4464 1256 4637
intro 4638
gen 4639
mp 4435 4452 4640
intro 4641
dne 4642
intro 4643
intro 4644
intro 4645
gen 4646
gen 4647
gen 4648
gen 4649
gen 4650
gen 4651
gen 4652
mp 1025 4418 4653
intro 4654
imp 742 701
imp 662 4656
all 4657
+ 1430 1
= 4659 5
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 4666 89
imp 662 4667
imp 4668 89
imp 4669 89
all 4670
+ 470 112
+ 4672 1
= 4673 5
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 704 4678
imp 4679 89
imp 4680 89
imp 662 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
spec 714 113 1256
spec 4686 5 4687
imp 1000 292
imp 524 4689
all 4690
all 4691
imp 4692 89
imp 607 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 968 921
imp 953 4702
all 4703
all 4704
imp 4705 89
all 4706
= 8 225
imp 4708 89
all 4709
imp 4710 89
imp 4711 701
imp 662 4712
all 4713
imp 1000 921
imp 524 4715
all 4716
all 4717
imp 4718 89
all 4719
imp 4720 89
imp 2573 4721
imp 4714 4722
imp 662 4723
= 2515 5
imp 4725 89
all 4726
imp 4727 89
imp 3705 921
imp 858 4729
all 4730
all 4731
imp 4732 89
all 4733
imp 4734 89
imp 4728 4735
imp 704 4736
imp 662 4737
all 4738
+ 476 1
= 4740 5
imp 4741 89
all 4742
imp 4743 89
= 1269 866
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 864 4749
imp 4750 89
imp 4751 921
imp 858 4752
all 4753
all 4754
imp 4755 89
all 4756
imp 4757 89
imp 4744 4758
imp 704 4759
imp 662 4760
all 4761
all 4762
spec 934 127 1256
spec 4763 112 4764
spec 4739 17 4765
spec 4724 1 4766
mp 662 4767 1256
mp 4658 4768 1256
= 1425 1430
imp 4770 89
all 4771
imp 4772 89
= 2410 4672
imp 4774 89
all 4775
imp 4776 89
imp 4677 2573
imp 4777 4778
= 2515 17
imp 4780 89
all 4781
imp 4782 89
imp 108 4728
imp 4783 4784
all 4785
spec 125 127 1256
spec 4786 2360 4787
spec 4779 1 4788
= 2360 2360
spec 4771 5 1256
refl 2360
law 4792
mp 4790 4791 4793
intro 4794
mp 4773 4789 4795
mp 4663 4796 1256
mp 1429 4769 4797
imp 3705 292
imp 1203 4799
all 4800
all 4801
imp 4802 89
imp 1788 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
* 226 112
s 4812
= 224 4813
imp 4814 89
all 4815
imp 4816 89
* 1 4813
+ 4818 127
= 5 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4817 4824
imp 4825 89
= 127 3245
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 3243 4831
imp 4832 89
= 112 3245
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 3243 4838
imp 4839 89
imp 4833 4840
imp 524 4841
all 4842
all 4843
imp 4844 89
imp 4826 4845
imp 4846 89
imp 4847 89
all 4848
imp 4711 369
imp 662 4850
all 4851
= 8 470
imp 4853 89
all 4854
imp 4855 89
imp 4856 576
imp 662 4857
all 4858
* 471 127
s 4860
= 169 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 17
= 5 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
= 225 866
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 864 4879
imp 4880 89
imp 4881 880
imp 1203 4882
all 4883
all 4884
imp 4885 89
imp 4874 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 697 4891
imp 4859 4892
imp 844 4893
imp 697 572
imp 662 4895
all 4896
= 5 4485
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4483 4902
imp 4903 89
= 470 961
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 959 4909
imp 4910 89
= 112 961
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 959 4916
imp 4917 89
imp 4911 4918
imp 858 4919
all 4920
all 4921
imp 4922 89
imp 4904 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 742 4928
imp 4897 4929
imp 738 4930
all 4931
spec 896 1 1256
spec 895 5 4933
spec 4932 112 4934
spec 4894 17 4935
mp 658 4936 1256
mp 4852 4937 1256
= 4673 17
imp 4939 89
all 4940
imp 4941 89
= 113 4672
imp 4943 89
all 4944
imp 4945 89
+ 361 127
= 128 4947
imp 4948 89
all 4949
imp 4950 89
+ 4947 1
= 4952 5
imp 4953 89
all 4954
imp 4955 89
imp 4956 906
imp 4951 4957
all 2565
spec 125 17 1256
spec 4959 1430 4960
spec 4958 5 4961
+ 17 225
= 4963 1430
spec 4944 225 1256
spec 2422 225 2423
mp 4964 4965 4966
intro 4967
mp 4946 4962 4968
mp 4942 4969 1256
mp 117 4938 4970
= 4283 1449
imp 4972 89
all 4973
imp 4974 89
+ 1454 470
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4975 4981
imp 4982 89
imp 3728 292
imp 1443 4984
all 4985
all 4986
imp 4987 89
imp 4983 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
spec 4994 1 1256
imp 1000 4840
imp 524 4998
all 4999
all 5000
imp 5001 89
imp 4826 5002
imp 5003 89
spec 4806 17 1256
mp 4826 1256 1256
= 414 476
imp 5007 89
all 5008
imp 5009 89
= 225 3602
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 3600 5015
imp 5016 89
= 127 3602
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 3600 5022
imp 5023 89
imp 5017 5024
imp 5010 5025
= 225 961
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 959 5031
imp 5032 89
imp 4911 5033
imp 1443 5034
all 5035
spec 5036 5 1256
spec 5026 1 5037
mp 524 5038 1256
* 246 525
s 5040
= 7 5041
imp 5042 89
all 5043
imp 5044 89
* 1 5041
+ 5046 5
= 1139 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5045 5052
imp 5053 89
imp 5054 5017
imp 5010 5055
imp 3728 4911
imp 1443 5057
all 5058
spec 5059 5 1256
spec 5056 1 5060
mp 524 5061 1256
mp 1000 5062 1256
mp 4833 5039 5063
intro 5064
intro 5065
gen 5066
gen 5067
mp 5001 5006 5068
intro 5069
mp 5004 5005 5070
intro 5071
mp 4808 4997 5072
intro 5073
intro 5074
mp 4844 1256 1256
intro 5076
intro 5077
mp 4846 1256 5078
intro 5079
dne 5080
mp 4844 5075 5081
intro 5082
intro 5006
intro 5084
mp 4846 1256 5085
intro 5086
dne 5087
mp 4826 5083 5088
intro 5089
mp 4847 5090 1256
mp 4996 1256 5091
intro 5092
gen 5093
mp 4849 4971 5094
intro 5095
dne 5096
mp 4811 1256 5097
intro 5098
gen 5099
mp 4707 4798 5100
intro 5101
dne 5102
intro 5103
mp 4663 1256 1256
intro 5105
intro 5106
mp 4665 1256 5107
intro 5108
dne 5109
mp 4663 5104 5110
intro 5111
mp 4658 1256 1256
intro 5113
intro 5114
mp 4665 1256 5115
intro 5116
dne 5117
mp 4658 5112 5118
intro 5119
mp 4666 1256 1256
intro 5121
intro 5122
mp 4668 1256 5123
intro 5124
dne 5125
mp 4666 5120 5126
intro 5127
mp 662 1256 1256
intro 5129
intro 5130
mp 4668 1256 5131
intro 5132
dne 5133
mp 662 5128 5134
intro 5135
mp 4669 5136 1256
mp 4701 1256 5137
intro 5138
gen 5139
mp 4671 4688 5140
intro 5141
dne 5142
gen 5143
gen 5144
gen 5145
gen 5146
mp 985 4655 5147
intro 5148
= 169 127
imp 5150 89
all 5151
imp 5152 89
imp 968 4840
imp 5153 5154
all 5155
all 5156
imp 5157 89
all 5158
imp 5159 89
imp 697 5160
all 5161
= 25 17
imp 5163 89
all 5164
imp 5165 89
spec 5161 5 1256
spec 92 5 1256
mp 5166 5167 5168
intro 5169
= 169 223
imp 5171 89
all 5172
imp 5173 89
imp 5174 5154
all 5175
all 5176
imp 5177 89
all 5178
imp 5179 89
imp 789 5180
imp 5161 5181
all 5182
= 2 17
imp 5184 89
all 5185
imp 5186 89
imp 360 922
all 5188
all 5189
imp 5190 89
all 5191
imp 5192 89
imp 5187 5193
ind 5161
= 0 285
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 283 5200
imp 5201 89
imp 3252 5202
imp 360 5203
all 5204
all 5205
spec 5191 0 1256
= 169 17
imp 5208 89
all 5209
imp 5210 89
spec 181 5 1256
= 414 0
imp 5213 89
all 5214
imp 5215 89
imp 97 2601
imp 5216 5217
= 224 17
imp 5219 89
all 5220
imp 5221 89
= 224 5
imp 5223 89
all 5224
imp 5225 89
imp 108 5226
imp 5222 5227
all 5228
spec 125 6 1256
spec 5229 0 5230
spec 5218 5 5231
mp 360 5232 1256
spec 97 5 1256
mp 5187 5233 5234
mp 5211 5212 5235
intro 5236
dne 5237
intro 5238
intro 5239
gen 5240
gen 5241
mp 5206 5207 5242
intro 5243
intro 5244
mp 5194 5195 5245
mp 697 1256 1256
= 169 226
imp 5248 89
all 5249
imp 5250 89
imp 1000 880
imp 5251 5252
all 5253
all 5254
imp 5255 89
all 5256
imp 5257 89
imp 3609 89
all 5259
imp 968 89
all 5261
imp 5262 89
= 525 285
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 283 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
all 5273
spec 468 225 1256
spec 5274 127 5275
spec 5263 5 5276
imp 3705 4918
imp 475 5278
all 5279
all 5280
imp 5281 89
all 5282
imp 5283 89
* 223 225
s 5285
= 169 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 17
= 5 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
imp 5033 4918
imp 953 5300
all 5301
all 5302
imp 5303 89
imp 5299 5304
imp 5305 89
imp 5306 89
all 5307
= 341 225
imp 5309 89
all 5310
imp 5311 89
imp 4711 629
imp 662 5313
all 5314
* 226 470
s 5316
= 169 5317
imp 5318 89
all 5319
imp 5320 89
* 1 5317
+ 5322 17
= 5 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5321 5328
imp 5329 89
= 470 993
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 991 5335
imp 5336 89
= 112 993
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 991 5342
imp 5343 89
imp 5337 5344
imp 524 5345
all 5346
all 5347
imp 5348 89
imp 5330 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 4711 5354
imp 5315 5355
imp 5312 5356
= 341 470
imp 5358 89
all 5359
imp 5360 89
imp 697 365
imp 662 5362
all 5363
= 5 4457
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 4456 5369
imp 5370 89
= 361 3698
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 3696 5376
imp 5377 89
= 112 3698
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 3696 5383
imp 5384 89
imp 5378 5385
imp 858 5386
all 5387
all 5388
imp 5389 89
imp 5371 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 4856 5395
imp 5364 5396
imp 5361 5397
all 5398
= 476 866
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 864 5404
imp 5405 89
imp 5406 880
imp 858 5407
all 5408
all 5409
imp 5410 89
imp 854 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 697 5416
imp 847 5417
imp 844 5418
all 5419
all 5420
spec 896 5 1256
spec 5421 112 5422
spec 5399 17 5423
spec 5357 1 5424
mp 738 5425 1256
= 8 361
imp 5427 89
all 5428
imp 5429 89
imp 5430 629
imp 662 5431
spec 5432 1 1256
mp 662 5433 1256
= 128 470
imp 5435 89
all 5436
imp 5437 89
= 25 225
imp 5439 89
all 5440
imp 5441 89
imp 1429 108
imp 5442 5443
spec 124 112 2479
spec 5444 225 5445
mp 742 5446 1256
mp 5438 5447 1256
mp 4856 5434 5448
intro 5449
intro 5450
gen 5451
mp 745 5426 5452
= 2515 127
imp 5454 89
all 5455
imp 5456 89
imp 4744 108
imp 3867 5458
spec 124 470 2479
spec 5459 112 5460
* 223 361
s 5462
= 7 5463
imp 5464 89
all 5465
imp 5466 89
* 1 5463
+ 5468 5
= 476 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5467 5474
imp 5475 89
= 8 476
imp 5477 89
all 5478
imp 5479 89
imp 5476 5480
= 8 525
imp 5482 89
all 5483
imp 5484 89
imp 1000 5485
all 5486
= 8 1139
imp 5488 89
all 5489
imp 5490 89
imp 4445 5491
all 5492
all 5493
spec 901 470 1256
spec 5494 225 5495
spec 5487 17 5496
spec 5481 1 5497
mp 3609 5498 1256
mp 5430 5461 5499
mp 5457 5500 1256
mp 742 5453 5501
imp 3728 5344
imp 1089 5503
all 5504
all 5505
imp 5506 89
all 5507
imp 5508 89
spec 5507 1 1256
= 5 225
imp 5511 89
= 414 361
imp 5513 89
all 5514
imp 5515 89
= 470 4583
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 4582 5521
imp 5522 89
= 127 4583
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 4582 5528
imp 5529 89
imp 5523 5530
imp 5516 5531
= 225 3698
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 3696 5537
imp 5538 89
imp 5378 5539
imp 1203 5540
all 5541
spec 5542 5 1256
spec 5532 1 5543
mp 953 5544 1256
* 246 1139
s 5546
= 7 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 5
= 1269 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
imp 5560 5523
imp 5516 5561
imp 3752 5378
imp 1203 5563
all 5564
spec 5565 5 1256
spec 5562 1 5566
mp 953 5567 1256
mp 3705 5568 1256
mp 5033 5545 5569
intro 5570
= 25 470
imp 5572 89
all 5573
imp 5574 89
spec 3870 225 3871
spec 3877 225 3878
mp 475 5577 1256
mp 5575 5576 5578
mp 5512 5579 1256
mp 953 5571 5580
mp 4918 1256 5581
intro 5582
* 6 476
s 5584
= 169 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 17
= 127 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
subst 1955 5 225 1256 1957
* 471 525
s 5600
= 7 5601
imp 5602 89
all 5603
imp 5604 89
* 1 5601
+ 5606 5
= 1139 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5605 5612
imp 5613 89
* 1085 476
s 5615
= 7 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 5
= 127 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
= 224 5601
imp 5630 89
all 5631
imp 5632 89
+ 5606 127
= 1139 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5633 5639
imp 5640 89
* 1085 1139
s 5642
= 1447 5643
imp 5644 89
all 5645
imp 5646 89
* 1 5643
+ 5648 225
= 1269 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5647 5654
imp 5655 89
= 7 5643
imp 5657 89
all 5658
imp 5659 89
+ 5648 5
= 1269 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
= 127 1
imp 5668 5669
imp 5656 5670
* 1482 1269
s 5672
= 169 5673
imp 5674 89
all 5675
imp 5676 89
* 1 5673
+ 5678 17
= 1320 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5677 5684
imp 5685 89
= 7 5673
imp 5687 89
all 5688
imp 5689 89
+ 5678 5
= 1320 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
imp 5698 104
imp 5686 5699
all 5700
* 246 1320
s 5702
= 169 5703
imp 5704 89
all 5705
imp 5706 89
* 1 5703
+ 5708 17
= 1379 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5707 5714
imp 5715 89
= 7 5703
imp 5717 89
all 5718
imp 5719 89
+ 5708 5
= 1379 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5720 5726
imp 5727 89
imp 5728 104
imp 5716 5729
all 5730
all 5731
= 1515 314
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 312 5737
imp 5738 89
= 1515 326
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 325 5744
imp 5745 89
imp 5746 104
imp 5739 5747
all 5748
all 5749
all 5750
spec 339 525 1256
spec 5751 476 5752
spec 5732 225 5753
spec 5701 112 5754
spec 5671 1 5755
mp 5641 5756 1256
mp 5614 5757 1256
subst 5629 112 1 5758 1256
intro 5759
* 6 1139
s 5761
= 169 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 17
= 1269 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
= 1 470
refl 225
law 5777
subst 5776 225 5 5599 5778
subst 5775 5 225 5779 1256
mp 5614 5760 5780
subst 5598 225 5 5599 5781
mp 4918 1256 5782
intro 5783
mp 5512 5583 5784
intro 5785
dne 5786
intro 5787
intro 5788
gen 5789
gen 5790
mp 5281 5510 5791
intro 5792
intro 5793
mp 5303 1256 1256
intro 5795
intro 5796
mp 5305 1256 5797
intro 5798
dne 5799
mp 5303 5794 5800
intro 5801
mp 5299 1256 1256
intro 5803
intro 5804
mp 5305 1256 5805
intro 5806
dne 5807
mp 5299 5802 5808
intro 5809
mp 5306 5810 1256
mp 5509 1256 5811
intro 5812
gen 5813
mp 5308 5502 5814
intro 5815
dne 5816
mp 5284 1256 5817
intro 5818
gen 5819
mp 5260 5277 5820
intro 5821
dne 5822
mp 5258 1256 5823
intro 5824
gen 5825
mp 5159 5247 5826
intro 5827
dne 5828
intro 5829
= 25 168
imp 5831 89
all 5832
imp 5833 89
imp 186 108
imp 5834 5835
spec 124 193 2479
spec 5836 17 5837
mp 102 5838 2581
mp 789 5839 1256
mp 697 5830 5840
intro 5841
intro 5842
gen 5843
mp 5183 5246 5844
mp 5162 5170 5845
intro 5846
intro 5847
intro 5848
gen 5849
gen 5850
gen 5851
gen 5852
mp 935 5149 5853
intro 5854
mp 289 1256 1256
intro 5856
intro 5857
mp 291 1256 5858
intro 5859
dne 5860
+ 5 284
= 5862 127
spec 5440 284 1256
* 5 308
+ 17 5865
= 5866 1
= 1 225
refl 127
law 5869
subst 5868 127 285 1256 5870
= 25 42
spec 15 5 1256
spec 5872 284 5873
subst 5867 285 127 5871 5874
mp 5863 5864 5875
intro 5876
mp 5442 1256 5877
intro 5878
gen 5879
mp 288 5861 5880
intro 5881
dne 5882
intro 5883
gen 5884
gen 5885
gen 5886
gen 5887
mp 902 5855 5888
intro 5889
= 7 127
imp 5891 89
all 5892
imp 5893 89
* 6 225
s 5895
* 5896 1
* 5286 17
s 5898
= 5897 5899
imp 5900 89
all 5901
imp 5902 89
imp 5894 5903
all 5904
imp 5905 89
all 5906
imp 204 572
imp 662 5908
all 5909
* 6 470
s 5911
* 5912 1
* 3596 17
s 5914
= 5913 5915
imp 5916 89
all 5917
imp 5918 89
imp 789 5919
all 5920
imp 5921 89
all 5922
imp 5923 89
imp 5910 5924
imp 738 5925
spec 806 17 1256
spec 5926 5 5927
mp 844 5928 1256
mp 847 5929 1256
= 414 5286
imp 5931 89
all 5932
imp 5933 89
+ 5291 112
= 5 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5934 5940
imp 5941 89
imp 968 4918
imp 953 5943
all 5944
all 5945
imp 5946 89
imp 5942 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
* 308 5
s 5953
* 307 225
+ 5955 17
* 5954 5956
+ 225 5957
= 5958 314
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 312 5963
imp 5964 89
* 5317 112
s 5966
* 5316 361
+ 5968 127
* 5967 5969
+ 361 5970
= 5971 866
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 864 5976
imp 5977 89
imp 873 5978
imp 858 5979
all 5980
all 5981
imp 5982 89
imp 5965 5983
imp 5984 89
s 293
* 278 127
+ 5987 5
* 5986 5988
+ 127 5989
spec 5950 5990 1256
= 25 307
imp 5992 89
all 5993
imp 5994 89
imp 121 3876
spec 175 5 1256
spec 5996 278 5997
= 128 307
imp 5999 89
all 6000
imp 6001 89
= 25 127
imp 6003 89
all 6004
imp 6005 89
= 113 225
imp 6007 89
all 6008
imp 6009 89
imp 1429 121
imp 6010 6011
imp 108 906
imp 2027 6013
all 6014
spec 125 5 1256
spec 6015 112 6016
spec 6012 278 6017
mp 6006 6018 1256
+ 3465 1
= 6020 307
imp 6021 89
all 6022
imp 6023 89
= 128 3465
imp 6025 89
all 6026
imp 6027 89
* 51 225
= 1425 6029
imp 6030 89
all 6031
imp 6032 89
+ 6029 1
= 6034 5
imp 6035 89
all 6036
imp 6037 89
imp 6038 1429
imp 6033 6039
spec 2576 3442 2577
spec 6040 278 6041
= 112 3442
imp 5669 1429
spec 110 112 1256
spec 6044 3442 6045
= 1 3465
spec 56 112 1256
refl 3442
law 6049
subst 6047 3442 112 6048 6050
mp 6043 6046 6051
mp 6028 6042 6052
= 341 246
imp 6054 89
all 6055
imp 6056 89
= 341 223
imp 6058 89
all 6059
imp 6060 89
= 6034 231
imp 6062 89
all 6063
imp 6064 89
imp 1429 6065
imp 6061 6066
= 341 226
imp 6068 89
all 6069
imp 6070 89
+ 3480 1
= 6072 542
imp 6073 89
all 6074
imp 6075 89
imp 108 6076
imp 6071 6077
all 6078
= 6072 148
imp 6080 89
all 6081
imp 6082 89
imp 108 6083
imp 844 6084
all 6085
all 6086
spec 157 51 1256
spec 6087 168 6088
spec 6079 112 6089
spec 6067 112 6090
spec 445 17 1256
mp 6057 6091 6092
mp 2490 6093 2534
mp 6024 6053 6094
mp 6002 6019 6095
mp 5995 5998 6096
mp 312 1256 6097
* 1 5988
+ 6099 127
* 6100 279
+ 6101 5
= 5990 6102
spec 5960 6100 1256
s 821
* 6105 5956
+ 225 6106
* 1 5956
+ 6108 225
* 6109 308
+ 6110 17
= 6107 6111
* 5286 1
s 6113
* 5285 470
+ 6115 5
* 6114 6116
+ 470 6117
* 1 6116
+ 6119 470
* 6120 5286
+ 6121 5
= 6118 6122
all 6123
* 5317 1
s 6125
* 5316 17
+ 6127 5
* 6126 6128
+ 17 6129
* 1 6128
+ 6131 17
* 6132 5317
+ 6133 5
= 6130 6134
all 6135
all 6136
spec 819 278 1256
spec 6137 127 6138
spec 6124 5 6139
spec 6112 1 6140
mp 6103 6104 6141
intro 6142
mp 5962 6098 6143
intro 6144
mp 5965 1256 6145
* 860 1
= 6147 5970
imp 6148 89
all 6149
imp 6150 89
* 4420 1
= 6152 5
imp 6153 89
all 6154
imp 6155 89
+ 476 5
= 6157 4457
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 4456 6162
imp 6163 89
imp 6156 6164
imp 4464 6165
+ 6115 112
* 5899 6167
= 169 4466
imp 6169 89
all 6170
imp 6171 89
+ 4471 17
= 525 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
* 4466 1
= 6181 5
imp 6182 89
all 6183
imp 6184 89
+ 525 5
= 6186 6173
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6172 6191
imp 6192 89
imp 6185 6193
imp 6180 6194
all 6195
= 169 5041
imp 6197 89
all 6198
imp 6199 89
+ 5046 17
= 1139 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6207 89
* 5041 1
= 6209 5
imp 6210 89
all 6211
imp 6212 89
+ 1139 5
= 6214 6201
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6200 6219
imp 6220 89
imp 6213 6221
imp 6208 6222
all 6223
all 6224
= 1269 314
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 312 6230
imp 6231 89
+ 1269 5
= 6233 314
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 312 6238
imp 6239 89
imp 825 6240
imp 6232 6241
all 6242
all 6243
all 6244
spec 839 470 1256
spec 6245 225 6246
spec 6225 5 6247
spec 6196 1 6248
spec 6166 6168 6249
mp 873 6250 1256
= 6147 5967
imp 6252 89
all 6253
imp 6254 89
* 471 361
s 6256
* 6257 127
s 6258
= 6152 6259
imp 6260 89
all 6261
imp 6262 89
* 6259 5
= 6152 6264
imp 6265 89
all 6266
imp 6267 89
imp 6263 6268
= 6181 17
imp 6270 89
all 6271
imp 6272 89
= 6181 69
imp 6274 89
all 6275
imp 6276 89
imp 6273 6277
all 6278
spec 682 5896 1256
spec 6279 5899 6280
spec 6269 6167 6281
= 7 470
imp 6283 89
all 6284
imp 6285 89
* 6 361
s 6287
* 6288 1
= 6289 6259
imp 6290 89
all 6291
imp 6292 89
imp 6286 6293
spec 6294 5 1256
mp 858 6295 1256
mp 6255 6282 6296
mp 6151 6251 6297
intro 6298
intro 6299
gen 6300
gen 6301
mp 5982 6146 6302
intro 6303
mp 5985 5991 6304
intro 6305
mp 5952 1256 6306
intro 6307
gen 6308
mp 5907 5930 6309
intro 6310
dne 6311
intro 6312
intro 6313
intro 6314
gen 6315
gen 6316
gen 6317
gen 6318
mp 897 5890 6319
intro 6320
mp 312 1256 1256
intro 6322
intro 6323
mp 320 1256 6324
intro 6325
dne 6326
mp 312 1256 6327
mp 318 1256 1256
intro 6329
intro 6330
mp 320 1256 6331
intro 6332
dne 6333
= 2505 5935
imp 6335 89
all 6336
imp 6337 89
= 6113 17
imp 6339 89
all 6340
+ 5322 127
= 1286 6342
imp 6343 89
all 6344
imp 6345 89
* 8 5286
+ 6347 112
= 2505 6348
spec 6344 8 1256
* 18 5317
+ 6351 127
= 2421 6352
* 5 5286
+ 6354 112
= 1 361
refl 470
law 6357
subst 6356 470 6355 1256 6358
* 17 5317
+ 6360 127
+ 6361 1
= 6362 6352
= 1 112
* 5317 5
= 1 6365
refl 6113
law 6367
subst 6366 6113 17 1256 6368
refl 17
law 6370
subst 6364 17 6113 6369 6371
+ 6361 6365
= 6373 1
* 127 225
* 1 6375
* 1 225
* 5 6375
* 5 225
+ 6379 112
+ 6378 6380
+ 5 6381
+ 6377 6382
+ 6376 6383
+ 1 6384
= 1 6352
= 6352 1
+ 6378 6379
+ 5 6388
+ 6377 6389
+ 6376 6390
+ 1 6391
+ 6392 112
* 225 470
* 5 6394
* 5 470
* 17 6394
* 17 470
+ 6397 6398
+ 17 6399
+ 6396 6400
+ 6395 6401
+ 5 6402
+ 6403 127
= 6404 1
+ 6391 112
+ 1 6406
+ 6402 127
+ 5 6408
= 6409 8
= 6408 1
+ 6390 112
+ 6376 6412
+ 6401 127
+ 6395 6414
+ 6395 1
= 6415 6416
= 6414 1
+ 6389 112
+ 6377 6419
+ 6400 127
+ 6396 6421
+ 6396 1
= 6422 6423
= 6421 1
+ 6388 112
+ 5 6426
+ 6399 127
+ 17 6428
= 6429 25
+ 6399 1
+ 6398 1
+ 6397 6432
= 6431 6433
* 470 361
* 112 6435
+ 6436 5
+ 6437 1
+ 6436 8
= 6438 6439
all 6440
spec 23 6378 1256
spec 6441 6379 6442
spec 6434 112 6443
refl 6427
law 6445
subst 6430 6426 6381 6444 6446
+ 6400 1
+ 17 6431
= 6448 6449
+ 112 8
= 159 6451
all 6452
spec 23 5 1256
spec 6453 6388 6454
spec 6450 112 6455
subst 6425 6427 6382 6447 6456
refl 6420
law 6458
subst 6424 6419 6382 6457 6459
+ 6401 1
+ 6396 6448
= 6461 6462
* 17 361
+ 6464 5
+ 6465 1
+ 6464 8
= 6466 6467
all 6468
spec 23 6377 1256
spec 6469 6389 6470
spec 6463 112 6471
subst 6418 6420 6383 6460 6472
refl 6413
law 6474
subst 6417 6412 6383 6473 6475
+ 6402 1
+ 6395 6461
= 6477 6478
* 17 6435
+ 6480 5
+ 6481 1
+ 6480 8
= 6482 6483
all 6484
spec 23 6376 1256
spec 6485 6390 6486
spec 6479 112 6487
subst 6411 6413 6384 6476 6488
refl 6407
law 6490
subst 6410 6406 6384 6489 6491
+ 6403 1
+ 5 6477
= 6493 6494
spec 23 1 1256
spec 22 6391 6496
spec 6495 112 6497
subst 6405 6407 6385 6492 6498
= 6352 2661
= 6351 1
+ 6375 225
+ 51 6502
* 13 6503
+ 5 17
+ 6394 470
+ 51 6506
* 6505 6507
= 6508 1
+ 6376 6377
+ 1 6510
+ 6511 6389
+ 6395 6396
+ 5 6513
+ 6514 6400
= 6515 1
+ 6510 6389
+ 1 6517
+ 6513 6400
+ 5 6519
= 6520 8
+ 6513 1
+ 6395 6423
= 6522 6523
spec 6485 6377 6486
spec 6524 6389 6525
refl 6518
law 6527
subst 6521 6517 6391 6526 6528
+ 6514 1
+ 5 6522
= 6530 6531
spec 22 6510 6496
spec 6532 6389 6533
subst 6516 6518 6392 6529 6534
* 1 6503
* 5 6503
+ 6536 6537
* 5 6507
* 17 6507
+ 6539 6540
= 6541 1
+ 6511 6537
+ 6514 6540
= 6544 6530
= 6540 1
* 5 51
* 5 6502
+ 6547 6548
* 17 51
* 17 6506
+ 6550 6551
= 6552 1
+ 5 6548
+ 17 6551
= 6555 25
+ 6394 1
* 17 6557
+ 6397 70
= 6558 6559
* 112 8
+ 148 671
= 6561 6562
all 6563
spec 74 5 1256
spec 6564 6375 6565
spec 6560 225 6566
refl 6554
law 6568
subst 6556 6548 6388 6567 6569
+ 1 6551
= 6552 6571
spec 53 5 1256
refl 6549
law 6574
subst 6572 6547 5 6573 6575
subst 6553 6554 6389 6570 6576
* 17 341
+ 6550 70
= 6578 6579
spec 6564 51 6565
spec 6580 6502 6581
subst 6546 6549 6389 6577 6582
refl 6543
law 6584
subst 6545 6537 6389 6583 6585
+ 1 6540
= 6541 6587
= 6539 1
* 1 6502
+ 52 6590
* 5 6506
+ 6547 6592
= 6593 1
+ 1 6590
+ 5 6592
= 6596 8
* 5 6557
+ 6395 59
= 6598 6599
spec 74 1 1256
spec 73 6375 6601
spec 6600 225 6602
refl 6595
law 6604
subst 6597 6590 6510 6603 6605
+ 1 6592
= 6593 6607
spec 53 1 1256
refl 6591
law 6610
subst 6608 52 1 6609 6611
subst 6594 6595 6511 6606 6612
* 5 341
+ 6547 59
= 6614 6615
spec 73 51 6601
spec 6616 6502 6617
subst 6589 6591 6511 6613 6618
refl 6538
law 6620
subst 6588 6536 6511 6619 6621
subst 6542 6543 6512 6586 6622
* 6505 1
+ 59 70
= 6624 6625
spec 80 1 1256
spec 79 5 6627
spec 6626 6503 6628
subst 6509 6538 6512 6623 6629
subst 6509 6512 6392 6535 6630
* 13 5286
* 6505 5317
= 6633 6624
= 5317 1
+ 6502 51
+ 6506 51
= 6637 1
+ 51 225
+ 6375 6639
+ 6394 341
+ 51 6557
= 6641 6642
+ 6435 8
+ 6435 1
+ 5 6645
= 6644 6646
all 6647
spec 34 6375 1256
spec 6648 51 6649
spec 6643 225 6650
+ 6375 2347
+ 470 51
+ 6394 6653
= 6654 6557
+ 1 470
= 2410 6656
spec 15 225 1256
spec 6657 51 6658
refl 6652
law 6660
subst 6655 2347 6639 6659 6661
+ 6506 1
+ 6394 2410
= 6663 6664
+ 6435 5
+ 6666 1
= 6667 6644
all 6668
spec 23 6375 1256
spec 6669 225 6670
spec 6665 51 6671
subst 6638 6652 6640 6662 6672
subst 6638 6640 6503 6651 6673
s 6502
= 1 6637
+ 6502 0
s 6677
+ 6506 0
s 6679
= 6680 193
add0 6502
law 6682
refl 6678
law 6684
subst 6681 6677 6502 6683 6685
addS 6502 0
law 6687
subst 6638 6678 6675 6686 6688
refl 6636
law 6690
subst 6676 6636 6675 6689 6691
= 5317 193
= 5316 1
* 2333 225
* 6639 470
= 6696 1
+ 225 6375
spec 6657 6375 6658
+ 6029 6375
* 51 470
+ 6701 6394
+ 1 6394
= 6702 6703
spec 56 225 1256
refl 6700
law 6706
subst 6704 6029 225 6705 6707
* 6639 1
* 225 1
+ 55 6710
= 6709 6711
+ 51 5
* 6713 1
+ 55 59
= 6714 6715
all 6716
spec 80 51 1256
spec 6717 127 6718
spec 6712 225 6719
subst 6697 6700 6698 6708 6720
subst 6697 6698 6502 6699 6721
* 1 470
= 5316 6723
= 226 1
= 1 2347
= 2347 1
+ 127 0
s 6728
= 1734 193
add0 127
law 6731
refl 6729
law 6733
subst 6730 6728 127 6732 6734
addS 127 0
law 6736
subst 6727 6729 223 6735 6737
refl 2345
law 6739
subst 6726 2345 223 6738 6740
subst 6725 2345 2333 2353 6741
refl 5285
law 6743
subst 6724 223 2333 6742 6744
subst 6694 6695 6502 6722 6745
refl 5286
law 6747
subst 6693 5285 6502 6746 6748
subst 6635 6675 6636 6692 6749
subst 6635 6636 6503 6674 6750
refl 6632
law 6752
subst 6634 5286 6503 6751 6753
= 6351 5322
spec 5872 1 5873
refl 6347
law 6757
subst 6755 8 13 6756 6758
subst 6501 6632 6504 6754 6759
subst 6501 6504 6392 6631 6760
refl 6348
law 6762
subst 6500 6347 6392 6761 6763
subst 6387 6393 6385 6499 6764
subst 6386 6348 6385 6765 6763
+ 6382 6511
+ 6398 127
+ 6397 6768
+ 17 6769
+ 6770 6514
= 6771 1
+ 6377 6381
+ 6376 6773
+ 1 6774
+ 5 6775
+ 6396 6769
+ 6395 6777
+ 5 6778
+ 17 6779
= 6780 1
+ 5 6774
+ 1 6782
+ 17 6778
+ 5 6784
= 6785 8
= 6784 1
+ 5 6773
+ 6376 6788
+ 17 6777
+ 6395 6790
= 6791 6416
+ 17 6423
+ 6396 25
= 6793 6794
+ 5 113
= 6451 6796
all 6797
spec 34 5 1256
spec 6798 6377 6799
spec 6795 6381 6800
refl 6789
law 6802
subst 6792 6788 6383 6801 6803
+ 17 6416
+ 6395 25
= 6805 6806
spec 6798 6376 6799
spec 6807 6773 6808
subst 6787 6789 6384 6804 6809
refl 6783
law 6811
subst 6786 6782 6384 6810 6812
spec 6798 1 6799
spec 32 6774 6814
subst 6781 6783 6385 6813 6815
+ 6381 6511
+ 5 6817
+ 6769 6514
+ 17 6819
= 6820 25
= 6819 1
+ 6377 6380
+ 6376 6823
+ 1 6824
+ 6378 6825
+ 6396 6768
+ 6395 6827
+ 5 6828
+ 6397 6829
= 6830 1
+ 6378 6824
+ 1 6832
+ 6397 6828
+ 5 6834
= 6835 8
= 6834 1
+ 6378 6823
+ 6376 6838
+ 6397 6827
+ 6395 6840
= 6841 6416
+ 6397 6423
+ 6397 1
+ 6396 6844
= 6843 6845
+ 6436 1
+ 5 6847
= 6439 6848
all 6849
spec 34 6378 1256
spec 6850 6377 6851
spec 6846 6380 6852
refl 6839
law 6854
subst 6842 6838 6773 6853 6855
+ 6397 6416
+ 6395 6844
= 6857 6858
spec 6850 6376 6851
spec 6859 6823 6860
subst 6837 6839 6774 6856 6861
refl 6833
law 6863
subst 6836 6832 6774 6862 6864
+ 6397 8
+ 5 6844
= 6866 6867
spec 6850 1 6851
spec 6868 6824 6869
subst 6831 6833 6775 6865 6870
+ 6380 6511
+ 6378 6872
+ 6768 6514
+ 6397 6874
= 6875 6844
= 6874 1
+ 6377 112
+ 6376 6878
+ 1 6879
+ 6379 6880
+ 6396 127
+ 6395 6882
+ 5 6883
+ 6398 6884
= 6885 1
+ 6379 6879
+ 1 6887
+ 6398 6883
+ 5 6889
= 6890 8
= 6889 1
+ 6379 6878
+ 6376 6893
+ 6398 6882
+ 6395 6895
= 6896 6416
+ 6398 6423
+ 6396 6432
= 6898 6899
* 112 361
+ 6901 8
+ 6901 1
+ 5 6903
= 6902 6904
all 6905
spec 34 6379 1256
spec 6906 6377 6907
spec 6900 112 6908
refl 6894
law 6910
subst 6897 6893 6823 6909 6911
+ 6398 6416
+ 6395 6432
= 6913 6914
spec 6906 6376 6907
spec 6915 6878 6916
subst 6892 6894 6824 6912 6917
refl 6888
law 6919
subst 6891 6887 6824 6918 6920
+ 6398 8
+ 5 6432
= 6922 6923
spec 6906 1 6907
spec 6924 6879 6925
subst 6886 6888 6825 6921 6926
+ 112 6511
+ 6379 6928
+ 127 6514
+ 6398 6930
= 6931 6432
= 6930 1
+ 112 6510
+ 1 6934
+ 127 6513
+ 5 6936
= 6937 8
= 6936 1
+ 112 6377
+ 6376 6940
+ 127 6396
+ 6395 6942
= 6943 6416
spec 2662 6377 2663
refl 6941
law 6946
subst 6944 6940 6878 6945 6947
+ 127 6416
+ 6395 128
= 6949 6950
spec 2674 6376 2675
spec 6951 6377 6952
subst 6939 6941 6879 6948 6953
refl 6935
law 6955
subst 6938 6934 6879 6954 6956
spec 2674 1 2675
spec 2340 6510 6958
subst 6933 6935 6880 6957 6959
refl 6929
law 6961
subst 6932 6928 6880 6960 6962
+ 6768 1
+ 6398 128
= 6964 6965
+ 6901 5
+ 6967 1
= 6968 6902
all 6969
spec 23 6379 1256
spec 6970 112 6971
spec 6966 6511 6972
subst 6877 6929 6881 6963 6973
subst 6877 6881 6825 6927 6974
refl 6873
law 6976
subst 6876 6872 6825 6975 6977
+ 6769 1
+ 6397 6964
= 6979 6980
spec 6441 6380 6442
spec 6981 6511 6982
subst 6822 6873 6826 6978 6983
subst 6822 6826 6775 6871 6984
refl 6818
law 6986
subst 6821 6817 6775 6985 6987
+ 6770 1
+ 17 6979
= 6989 6990
spec 6453 6381 6454
spec 6991 6511 6992
subst 6772 6818 6776 6988 6993
subst 6772 6776 6385 6816 6994
+ 6382 6113
+ 6770 6365
= 6997 6989
= 6365 1
* 6503 1
* 6507 5
= 7001 1
* 6502 1
+ 55 7003
* 6506 5
+ 342 7005
= 7006 1
+ 1 7003
+ 5 7005
= 7009 8
= 7005 1
* 6375 1
+ 7012 6710
* 6394 5
* 470 5
+ 7014 7015
= 7016 1
+ 6376 6710
+ 6395 7015
= 7019 6416
* 470 1
= 7021 6723
spec 66 225 1256
spec 7022 1 7023
refl 7018
law 7025
subst 7020 6710 6377 7024 7026
+ 1 7015
= 7016 7028
= 7014 1
* 127 6377
* 225 6396
= 7032 1
* 1 127
* 7034 225
* 6379 1
* 5 6710
= 7036 7037
spec 86 1 1256
spec 85 127 7039
spec 7038 225 7040
* 127 1
* 7042 225
* 225 5
* 7044 470
= 7045 6723
= 6710 6377
spec 66 127 1256
spec 7047 1 7048
refl 7043
law 7050
subst 7046 7042 7034 7049 7051
= 1 7045
* 7044 1
* 225 59
= 7054 7055
* 7015 1
* 470 59
= 7057 7058
all 7059
spec 86 127 1256
spec 7060 1 7061
spec 7056 225 7062
subst 7053 7043 7031 7063 7051
subst 7033 7043 7035 7052 7064
subst 7033 7035 6376 7041 7065
* 127 6710
* 225 7015
= 7068 6710
refl 7067
law 7070
subst 7069 6710 6377 7024 7071
* 6394 1
* 225 7021
= 7073 7074
spec 7060 225 7061
spec 7075 1 7076
subst 7030 7067 7031 7072 7077
subst 7030 7031 6376 7066 7078
refl 7013
law 7080
subst 7029 7012 6376 7079 7081
subst 7017 7018 6510 7027 7082
* 6506 1
+ 7073 7021
= 7084 7085
* 6666 1
* 6435 1
+ 7088 59
= 7087 7089
all 7090
spec 80 6375 1256
spec 7091 225 7092
spec 7086 1 7093
subst 7011 7013 6510 7083 7094
refl 7008
law 7096
subst 7010 7003 6510 7095 7097
+ 1 7005
= 7006 7099
spec 56 1 1256
refl 7004
law 7102
subst 7100 55 1 7101 7103
subst 7007 7008 6511 7098 7104
* 6507 1
+ 55 7084
= 7106 7107
spec 6717 6502 6718
spec 7108 1 7109
subst 7002 7004 6511 7105 7110
= 6365 64
subst 7112 5286 6503 6751 6368
subst 6999 7000 6511 7111 7113
refl 6996
law 7115
subst 6998 6113 6511 7114 7116
+ 1 6365
= 6373 7118
= 6361 1
= 6361 2661
= 6360 1
= 6360 70
refl 6354
law 7124
subst 7123 5286 6503 6751 7125
subst 7122 6537 6389 6583 7126
refl 6355
law 7128
subst 7121 6354 6389 7127 7129
subst 7120 6419 6382 6457 7130
+ 6355 6113
refl 7132
law 7133
subst 7119 6355 6382 7131 7134
subst 6374 6996 6767 7117 7135
subst 6374 6767 6385 6995 7136
subst 6374 6385 6348 6766 7137
subst 6363 6113 17 6372 7138
subst 6353 6355 470 6359 7139
mp 6349 6350 7140
intro 7141
mp 6346 1256 7142
intro 7143
gen 7144
mp 6341 1256 7145
intro 7146
dne 7147
mp 6338 1256 7148
intro 7149
gen 7150
mp 317 6334 7151
intro 7152
dne 7153
mp 830 6328 7154
intro 7155
intro 7156
intro 7157
gen 7158
gen 7159
gen 7160
gen 7161
gen 7162
mp 840 6321 7163
intro 7164
* 127 112
+ 7166 17
* 936 7167
+ 112 7168
= 7169 1
* 5 112
* 1 7171
* 17 112
* 1 7173
* 112 112
* 17 7175
* 1 7176
+ 17 7173
+ 5 7178
+ 7177 7179
+ 7174 7180
+ 7172 7181
+ 64 7182
* 5 7167
+ 7184 112
* 7185 223
+ 7186 17
= 1 7187
= 7187 1
+ 7177 7178
+ 7174 7190
+ 7172 7191
+ 64 7192
+ 7193 5
* 5 17
* 17 127
* 5 7196
* 112 127
* 5 7198
* 127 127
* 112 7200
* 5 7201
+ 112 7198
+ 7202 7203
+ 7199 7204
+ 7197 7205
+ 7195 7206
+ 7207 17
= 7208 1
+ 7192 5
+ 64 7210
+ 7206 17
+ 7195 7212
+ 7195 1
= 7213 7214
= 7212 1
+ 7191 5
+ 7172 7217
+ 7205 17
+ 7197 7219
+ 7197 1
= 7220 7221
= 7219 1
+ 7190 5
+ 7174 7224
+ 7204 17
+ 7199 7226
+ 7199 1
= 7227 7228
= 7226 1
+ 7178 5
+ 7177 7231
+ 7203 17
+ 7202 7233
+ 7202 1
= 7234 7235
= 7233 1
+ 5 7173
+ 17 7238
+ 112 25
+ 17 113
= 7240 7241
spec 2341 5 2342
spec 7242 7173 7243
+ 7173 5
+ 17 7245
+ 7198 17
+ 112 7247
= 7248 113
+ 7198 1
+ 1 7198
= 7250 7251
spec 15 7173 1256
spec 7252 5 7253
refl 7246
law 7255
subst 7249 7245 7238 7254 7256
+ 7203 1
+ 112 7250
= 7258 7259
spec 2363 7173 2364
spec 7260 5 7261
subst 7237 7246 7239 7257 7262
subst 7237 7239 7179 7244 7263
refl 7232
law 7265
subst 7236 7231 7179 7264 7266
+ 7204 1
+ 7202 7258
= 7268 7269
* 225 225
* 127 7271
* 17 7272
+ 7273 5
+ 7274 1
+ 7273 8
= 7275 7276
all 7277
spec 23 7177 1256
spec 7278 7178 7279
spec 7270 5 7280
subst 7230 7232 7180 7267 7281
refl 7225
law 7283
subst 7229 7224 7180 7282 7284
+ 7205 1
+ 7199 7268
= 7286 7287
* 17 6375
+ 7289 5
+ 7290 1
+ 7289 8
= 7291 7292
all 7293
spec 23 7174 1256
spec 7294 7190 7295
spec 7288 5 7296
subst 7223 7225 7181 7285 7297
refl 7218
law 7299
subst 7222 7217 7181 7298 7300
+ 7206 1
+ 7197 7286
= 7302 7303
* 112 225
* 17 7305
+ 7306 5
+ 7307 1
+ 7306 8
= 7308 7309
all 7310
spec 23 7172 1256
spec 7311 7191 7312
spec 7304 5 7313
subst 7216 7218 7182 7301 7314
refl 7211
law 7316
subst 7215 7210 7182 7315 7317
+ 7207 1
+ 7195 7302
= 7319 7320
+ 7245 1
+ 7173 8
= 7322 7323
all 7324
spec 23 64 1256
spec 7325 7192 7326
spec 7321 5 7327
subst 7209 7211 7183 7318 7328
= 7187 42
= 7186 1
+ 7174 17
+ 64 7332
* 7333 2397
+ 7199 112
+ 7195 7335
* 7336 2333
= 7337 1
+ 64 7172
+ 7339 7191
+ 7195 7197
+ 7341 1
+ 7195 7221
= 7342 7343
spec 7325 7172 7326
spec 7344 7191 7345
* 64 2397
* 7332 2397
+ 7347 7348
* 7195 2333
* 7335 2333
+ 7350 7351
= 7352 1
+ 7339 7348
+ 7341 7351
= 7355 7342
= 7351 1
+ 7174 7177
+ 7358 7178
+ 7199 7202
+ 7360 1
+ 7199 7235
= 7361 7362
spec 7294 7177 7295
spec 7363 7178 7364
* 7174 2397
* 17 2397
+ 7366 7367
* 7199 2333
* 112 2333
+ 7369 7370
= 7371 1
+ 7358 7367
+ 7360 7370
= 7374 7361
= 7370 1
+ 6550 7173
* 112 51
+ 7378 7198
= 7379 7251
spec 53 17 1256
refl 7377
law 7382
subst 7380 6550 17 7381 7383
* 112 341
+ 7378 671
= 7385 7386
* 127 8
* 127 5
+ 7389 7042
= 7388 7390
all 7391
spec 74 17 1256
spec 7392 51 7393
spec 7387 112 7394
subst 7376 7377 7178 7384 7395
refl 7373
law 7397
subst 7375 7367 7178 7396 7398
+ 1 7370
= 7371 7400
= 7369 1
* 7174 51
* 7174 112
+ 7403 7404
* 7199 51
* 7199 127
+ 7406 7407
= 7408 1
+ 7174 7404
+ 7199 7407
= 7411 7228
= 7407 1
* 7173 112
* 1 7414
* 7198 127
* 5 7416
= 7417 59
* 7198 1
* 112 7042
= 7419 7420
* 7389 1
* 127 59
= 7422 7423
all 7424
spec 86 17 1256
spec 7425 112 7426
spec 7421 112 7427
refl 7415
law 7429
subst 7418 7414 7176 7428 7430
* 7199 1
* 5 7419
= 7432 7433
spec 85 7173 7039
spec 7434 112 7435
subst 7413 7415 7177 7431 7436
refl 7410
law 7438
subst 7412 7404 7177 7437 7439
+ 1 7407
= 7408 7441
spec 53 7174 1256
refl 7405
law 7444
subst 7442 7403 7174 7443 7445
subst 7409 7410 7358 7440 7446
* 7199 341
+ 7406 7432
= 7448 7449
* 7289 8
* 7289 5
* 7289 1
+ 7452 7453
= 7451 7454
all 7455
spec 74 7174 1256
spec 7456 51 7457
spec 7450 112 7458
subst 7402 7405 7358 7447 7459
refl 7368
law 7461
subst 7401 7366 7358 7460 7462
subst 7372 7373 7359 7399 7463
* 7335 1
+ 7432 671
= 7465 7466
* 7290 1
+ 7453 59
= 7468 7469
all 7470
spec 80 7174 1256
spec 7471 17 7472
spec 7467 2397 7473
subst 7357 7368 7359 7464 7474
subst 7357 7359 7191 7365 7475
refl 7354
law 7477
subst 7356 7348 7191 7476 7478
+ 1 7351
= 7352 7480
= 7350 1
* 64 51
* 64 112
+ 7483 7484
* 7195 51
* 7195 127
+ 7486 7487
= 7488 1
+ 64 7484
+ 7195 7487
= 7491 7214
* 7195 1
* 5 70
= 7493 7494
spec 85 5 7039
spec 7495 112 7496
refl 7490
law 7498
subst 7492 7484 7172 7497 7499
+ 1 7487
= 7488 7501
spec 53 64 1256
refl 7485
law 7504
subst 7502 7483 64 7503 7505
subst 7489 7490 7339 7500 7506
* 7195 341
+ 7486 7493
= 7508 7509
* 7173 8
* 7173 5
* 7173 1
+ 7512 7513
= 7511 7514
all 7515
spec 74 64 1256
spec 7516 51 7517
spec 7510 112 7518
subst 7482 7485 7339 7507 7519
refl 7349
law 7521
subst 7481 7347 7339 7520 7522
subst 7353 7354 7340 7479 7523
* 7336 1
+ 7493 7465
= 7525 7526
* 7245 1
+ 7513 59
= 7528 7529
all 7530
spec 80 64 1256
spec 7531 7332 7532
spec 7527 2397 7533
subst 7338 7349 7340 7524 7534
subst 7338 7340 7193 7346 7535
* 7333 246
* 7336 223
= 7538 7525
= 223 1
= 1 2345
= 2345 1
= 6729 193
add0 112
law 7544
refl 2430
law 7546
subst 7543 2429 112 7545 7547
addS 112 0
law 7549
subst 7542 2430 246 7548 7550
refl 2425
law 7552
subst 7541 2425 246 7551 7553
subst 7540 2425 2397 2694 7554
refl 7537
law 7556
subst 7539 246 2397 7555 7557
* 1 223
= 7186 7559
= 7185 1
+ 64 7174
+ 7562 17
+ 7195 7199
+ 7564 1
+ 7195 7228
= 7565 7566
spec 7325 7174 7326
spec 7567 17 7568
= 7185 2421
= 7184 1
* 1 7238
* 5 25
+ 7195 59
= 7573 7574
spec 73 5 6601
spec 7575 7173 7576
= 7184 59
= 7167 1
= 7167 42
= 7042 7034
spec 66 112 1256
spec 7581 17 7582
refl 809
law 7584
subst 7580 727 7173 7583 7585
subst 7579 7245 7238 7254 7586
refl 812
law 7588
subst 7578 809 7238 7587 7589
subst 7571 7572 7562 7577 7590
refl 813
law 7592
subst 7570 812 7562 7591 7593
subst 7561 7563 7333 7569 7594
refl 814
law 7596
subst 7560 813 7333 7595 7597
subst 7331 7537 7334 7558 7598
subst 7331 7334 7193 7536 7599
refl 815
law 7601
subst 7330 814 7193 7600 7602
subst 7189 7194 7183 7329 7603
subst 7188 815 7183 7604 7602
+ 7177 7238
+ 7174 7606
+ 7172 7607
+ 64 7608
+ 17 7609
+ 17 7198
+ 7202 7611
+ 7199 7612
+ 7197 7613
+ 7195 7614
+ 112 7615
= 7616 1
+ 17 7608
+ 64 7618
+ 112 7614
+ 7195 7620
= 7621 7214
= 7620 1
+ 17 7607
+ 7172 7624
+ 112 7613
+ 7197 7626
= 7627 7221
= 7626 1
+ 17 7606
+ 7174 7630
+ 112 7612
+ 7199 7632
= 7633 7228
= 7632 1
+ 7177 7239
+ 112 7611
+ 7202 7637
= 7638 7235
refl 7636
law 7640
subst 7639 7239 7179 7244 7641
+ 112 7235
+ 7202 113
= 7643 7644
spec 2341 7177 2342
spec 7645 7238 7646
subst 7635 7636 7180 7642 7647
refl 7631
law 7649
subst 7634 7630 7180 7648 7650
+ 112 7228
+ 7199 113
= 7652 7653
spec 2341 7174 2342
spec 7654 7606 7655
subst 7629 7631 7181 7651 7656
refl 7625
law 7658
subst 7628 7624 7181 7657 7659
+ 112 7221
+ 7197 113
= 7661 7662
spec 2341 7172 2342
spec 7663 7607 7664
subst 7623 7625 7182 7660 7665
refl 7619
law 7667
subst 7622 7618 7182 7666 7668
+ 112 7214
+ 7195 113
= 7670 7671
spec 2341 64 2342
spec 7672 7608 7673
subst 7617 7619 7183 7669 7674
= 7169 113
= 7168 1
* 1 112
+ 1 7678
+ 51 7679
* 7680 7238
* 5 127
+ 5 7682
+ 51 7683
* 7684 7611
= 7685 1
+ 7172 7358
+ 64 7687
+ 7238 7688
+ 7197 7360
+ 7195 7690
+ 7611 7691
= 7692 1
+ 7177 7173
+ 7174 7694
+ 7172 7695
+ 64 7696
+ 5 7697
+ 7202 7198
+ 7199 7699
+ 7197 7700
+ 7195 7701
+ 17 7702
= 7703 1
+ 5 7696
+ 64 7705
+ 17 7701
+ 7195 7707
= 7708 7214
= 7707 1
+ 5 7695
+ 7172 7711
+ 17 7700
+ 7197 7713
= 7714 7221
= 7713 1
+ 5 7694
+ 7174 7717
+ 17 7699
+ 7199 7719
= 7720 7228
+ 17 7235
+ 7202 25
= 7722 7723
spec 6798 7177 6799
spec 7724 7173 7725
refl 7718
law 7727
subst 7721 7717 7606 7726 7728
+ 17 7228
+ 7199 25
= 7730 7731
spec 6798 7174 6799
spec 7732 7694 7733
subst 7716 7718 7607 7729 7734
refl 7712
law 7736
subst 7715 7711 7607 7735 7737
+ 17 7221
+ 7197 25
= 7739 7740
spec 6798 7172 6799
spec 7741 7695 7742
subst 7710 7712 7608 7738 7743
refl 7706
law 7745
subst 7709 7705 7608 7744 7746
+ 17 7214
+ 7195 25
= 7748 7749
spec 6798 64 6799
spec 7750 7696 7751
subst 7704 7706 7609 7747 7752
+ 7173 7688
+ 5 7754
+ 7198 7691
+ 17 7756
= 7757 25
= 7756 1
+ 7173 7687
+ 64 7760
+ 7198 7690
+ 7195 7762
= 7763 7214
= 7762 1
+ 7173 7358
+ 7172 7766
+ 7198 7360
+ 7197 7768
= 7769 7221
= 7768 1
+ 7173 7177
+ 7174 7772
+ 7198 7202
+ 7199 7774
= 7775 7228
spec 7252 7177 7253
refl 7773
law 7778
subst 7776 7772 7694 7777 7779
+ 7198 7228
+ 7199 7250
= 7781 7782
+ 6375 8
+ 6375 1
+ 5 7785
= 7784 7786
all 7787
spec 34 7173 1256
spec 7788 7174 7789
spec 7783 7177 7790
subst 7771 7773 7695 7780 7791
refl 7767
law 7793
subst 7770 7766 7695 7792 7794
+ 7198 7221
+ 7197 7250
= 7796 7797
spec 7788 7172 7789
spec 7798 7358 7799
subst 7765 7767 7696 7795 7800
refl 7761
law 7802
subst 7764 7760 7696 7801 7803
+ 7198 7214
+ 7195 7250
= 7805 7806
spec 7788 64 7789
spec 7807 7687 7808
subst 7759 7761 7697 7804 7809
refl 7755
law 7811
subst 7758 7754 7697 7810 7812
+ 7611 1
+ 17 7250
= 7814 7815
spec 6453 7173 6454
spec 7816 7688 7817
subst 7693 7755 7698 7813 7818
subst 7693 7698 7609 7753 7819
* 51 7238
* 7679 7238
+ 7821 7822
* 51 7611
* 7683 7611
+ 7824 7825
= 7826 1
+ 7238 7822
+ 7611 7825
= 7829 7814
= 7825 1
+ 7172 7177
+ 7562 7832
+ 7197 7202
+ 7564 7834
= 7835 1
+ 7174 7832
+ 64 7837
+ 7199 7834
+ 7195 7839
= 7840 7214
+ 7199 7221
+ 7197 7228
= 7842 7843
+ 7289 1
+ 5 7845
= 7292 7846
all 7847
spec 34 7174 1256
spec 7848 7172 7849
spec 7844 7177 7850
refl 7838
law 7852
subst 7841 7837 7687 7851 7853
spec 7567 7832 7568
subst 7836 7838 7688 7854 7855
* 7678 7238
+ 7572 7857
* 5 7611
* 7682 7611
+ 7859 7860
= 7861 1
+ 7562 7857
+ 7564 7860
= 7864 7565
= 7860 1
* 7678 5
* 7678 7173
+ 7867 7868
* 7682 17
* 7682 7198
+ 7870 7871
= 7872 1
+ 7172 7868
+ 7197 7871
= 7875 7221
= 7871 1
* 112 7173
* 1 7878
* 127 7198
* 5 7880
= 7881 59
= 7880 1
* 727 112
* 7166 127
= 7885 7034
refl 7884
law 7887
subst 7886 727 7173 7583 7888
= 1 7885
* 7166 1
* 127 671
= 7891 7892
all 7056
spec 86 112 1256
spec 7894 17 7895
spec 7893 112 7896
subst 7890 7884 7878 7897 7888
subst 7883 7884 7414 7889 7898
subst 7883 7414 7176 7428 7899
refl 7879
law 7901
subst 7882 7878 7176 7900 7902
* 7682 1
* 5 7042
= 7904 7905
spec 85 112 7039
spec 7906 7173 7907
subst 7877 7879 7177 7903 7908
refl 7874
law 7910
subst 7876 7868 7177 7909 7911
+ 1 7871
= 7872 7913
= 7870 1
* 1 148
* 5 146
= 7917 59
spec 7581 5 7582
refl 7916
law 7920
subst 7918 148 7171 7919 7921
spec 7906 5 7907
subst 7915 7916 7172 7922 7923
refl 7869
law 7925
subst 7914 7867 7172 7924 7926
subst 7873 7874 7832 7912 7927
* 7682 25
+ 7870 7904
= 7929 7930
* 17 225
* 7932 8
* 7932 5
* 7932 1
+ 7934 7935
= 7933 7936
all 7937
spec 74 7678 1256
spec 7938 5 7939
spec 7931 7173 7940
subst 7866 7869 7832 7928 7941
refl 7863
law 7943
subst 7865 7857 7832 7942 7944
+ 1 7860
= 7861 7946
refl 7858
law 7948
subst 7947 7572 7562 7577 7949
subst 7862 7863 7833 7945 7950
* 7683 1
+ 59 7904
= 7952 7953
spec 79 7678 6627
spec 7954 7238 7955
subst 7831 7858 7833 7951 7956
subst 7831 7833 7688 7856 7957
refl 7828
law 7959
subst 7830 7822 7688 7958 7960
+ 1 7825
= 7826 7962
= 7824 1
* 51 7173
+ 342 7965
* 51 7198
+ 3480 7967
= 7968 1
+ 5 7965
+ 17 7967
= 7971 25
spec 56 7173 1256
refl 7970
law 7974
subst 7972 7965 7173 7973 7975
+ 1 7967
= 7968 7977
spec 56 5 1256
refl 7966
law 7980
subst 7978 342 5 7979 7981
subst 7969 7970 7238 7976 7982
* 51 25
+ 3480 55
= 7984 7985
* 51 8
+ 342 55
= 7987 7988
all 7989
spec 74 51 1256
spec 7990 5 7991
spec 7986 7173 7992
subst 7964 7966 7238 7983 7993
refl 7823
law 7995
subst 7963 7821 7238 7994 7996
subst 7827 7828 7689 7961 7997
* 7684 1
+ 55 7952
= 7999 8000
spec 6717 7679 6718
spec 8001 7238 8002
subst 7686 7823 7689 7998 8003
subst 7686 7689 7609 7820 8004
* 7680 809
* 7684 7167
= 8007 7999
refl 8006
law 8009
subst 8008 809 7238 7587 8010
* 1 7167
= 7168 8012
= 936 1
+ 7679 51
+ 7683 51
= 8016 1
+ 51 7678
+ 1 8018
+ 5 341
+ 51 8
= 8020 8021
spec 34 1 1256
spec 33 51 8023
spec 8022 7678 8024
+ 7678 51
+ 1 8026
+ 7682 51
+ 5 8028
= 8029 8
+ 7682 1
+ 1 7682
= 8031 8032
spec 15 7678 1256
spec 8033 51 8034
refl 8027
law 8036
subst 8030 8026 8018 8035 8037
+ 7683 1
+ 5 8031
= 8039 8040
spec 22 7678 6496
spec 8041 51 8042
subst 8017 8027 8019 8038 8043
subst 8017 8019 7680 8025 8044
s 7679
= 1 8016
+ 7679 0
s 8048
+ 7683 0
s 8050
= 8051 193
add0 7679
law 8053
refl 8049
law 8055
subst 8052 8048 7679 8054 8056
addS 7679 0
law 8058
subst 8017 8049 8046 8057 8059
refl 8015
law 8061
subst 8047 8015 8046 8060 8062
= 936 193
= 231 1
* 2397 1
* 2333 5
= 8067 1
+ 55 671
+ 342 7389
= 8070 1
+ 1 671
+ 5 7389
= 8073 8
spec 7581 1 7582
refl 8072
law 8076
subst 8074 671 7678 8075 8077
+ 1 7389
= 8070 8079
refl 8069
law 8081
subst 8080 55 1 7101 8082
subst 8071 8072 7679 8078 8083
* 2333 1
+ 55 7042
= 8085 8086
spec 6717 112 6718
spec 8087 1 8088
subst 8068 8069 7679 8084 8089
= 231 64
refl 251
law 8092
subst 8091 246 2397 7555 8093
subst 8065 8066 7679 8090 8094
refl 808
law 8096
subst 8064 251 7679 8095 8097
subst 8014 8046 8015 8063 8098
subst 8014 8015 7680 8045 8099
refl 810
law 8101
subst 8013 808 7680 8100 8102
subst 7677 8006 7681 8011 8103
subst 7677 7681 7609 8005 8104
refl 811
law 8106
subst 7676 810 7609 8105 8107
subst 7170 7610 7183 7675 8108
subst 7170 7183 815 7605 8109
gen 8110
gen 8111
gen 8112
gen 8113
mp 820 7165 8114
intro 8115
imp 789 5903
all 8117
imp 8118 89
all 8119
imp 8120 89
imp 204 8121
all 8122
spec 8122 1 1256
spec 92 1 1256
mp 92 8124 8125
intro 8126
imp 263 5903
all 8128
imp 8129 89
all 8130
imp 8131 89
imp 219 8132
imp 8122 8133
all 8134
= 7 0
imp 8136 89
all 8137
imp 8138 89
imp 8139 798
all 8140
imp 8141 89
all 8142
imp 8143 89
imp 97 8144
ind 8122
* 6 112
s 8147
* 8148 1
* 279 0
s 8150
= 8149 8151
imp 8152 89
all 8153
imp 8154 89
imp 8139 8155
all 8156
spec 8142 0 1256
spec 181 1 1256
imp 97 186
imp 360 8160
spec 2604 0 2605
spec 8161 1 8162
mp 8139 8163 1256
spec 97 1 1256
mp 97 8164 8165
mp 180 8159 8166
intro 8167
dne 8168
intro 8169
gen 8170
mp 8157 8158 8171
intro 8172
intro 8173
mp 8145 8146 8174
spec 5836 5 5837
mp 102 8176 2581
mp 219 8177 1256
mp 204 1256 8178
= 7 223
imp 8180 89
all 8181
imp 8182 89
* 5317 17
s 8184
= 5913 8185
imp 8186 89
all 8187
imp 8188 89
imp 8183 8189
all 8190
imp 8191 89
all 8192
imp 8193 89
* 754 5
= 8195 6114
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
= 113 112
imp 8202 89
all 8203
imp 8204 89
* 860 5
= 8206 6126
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 5894 8213
imp 2490 8214
imp 5315 8215
imp 5312 8216
imp 4856 365
imp 662 8218
all 8219
* 955 5
s 6152
= 8221 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 219 8229
imp 5442 8230
imp 8220 8231
imp 5361 8232
all 8233
= 341 361
imp 8235 89
all 8236
imp 8237 89
imp 742 480
imp 662 8239
all 8240
* 987 5
* 4565 1
s 8243
= 8242 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 219 8251
imp 749 8252
imp 8241 8253
imp 8238 8254
all 8255
all 8256
spec 770 112 1256
spec 8257 17 8258
spec 8234 17 8259
spec 8217 5 8260
mp 738 8261 1256
mp 745 8262 1256
spec 92 17 1256
mp 8205 8263 8264
mp 1008 8265 1256
= 7 226
imp 8267 89
all 8268
imp 8269 89
* 6257 17
s 8271
= 6289 8272
imp 8273 89
all 8274
imp 8275 89
imp 8270 8276
all 8277
imp 8278 89
all 8279
imp 8280 89
= 7 471
imp 8282 89
all 8283
imp 8284 89
* 5585 1
* 5616 17
s 8287
= 8286 8288
imp 8289 89
all 8290
imp 8291 89
imp 8285 8292
all 8293
imp 8294 89
all 8295
imp 8296 89
* 127 8272
+ 8298 17
* 6257 8299
s 8300
= 6289 8301
imp 8302 89
all 8303
imp 8304 89
imp 8270 8305
all 8306
* 17 6114
+ 8308 1
spec 8295 8309 1256
* 987 1
= 8311 5
imp 8312 89
all 8313
imp 8314 89
s 6365
* 5967 8316
* 112 8316
+ 8318 5
* 5317 8319
s 8320
= 1 8301
* 6257 1
s 8323
* 127 8324
+ 8325 1
* 6257 8326
s 8327
* 6259 8324
= 8328 8329
* 5616 1
s 8331
* 5 8332
+ 8333 1
* 5616 8334
s 8335
* 5616 5
s 8337
* 8338 8332
= 8336 8339
all 8340
spec 781 5317 1256
spec 8341 112 8342
spec 8330 5 8343
refl 8321
law 8345
subst 8322 8321 8317 8344 8346
= 1 127
imp 8348 89
* 6259 8272
= 6289 8350
imp 8351 89
all 8352
imp 8353 89
* 5616 225
s 8355
= 8311 8356
imp 8357 89
all 8358
imp 8359 89
* 8356 5
= 8311 8361
imp 8362 89
all 8363
imp 8364 89
imp 8360 8365
= 6209 17
imp 8367 89
all 8368
imp 8369 89
= 6209 69
imp 8371 89
all 8372
imp 8373 89
imp 8370 8374
all 8375
* 193 470
s 8377
spec 682 8378 1256
spec 8376 5967 8379
spec 8366 8316 8380
= 7 225
imp 8382 89
all 8383
imp 8384 89
= 8286 8356
imp 8386 89
all 8387
imp 8388 89
imp 6286 8389
spec 8390 1 1256
spec 210 1 1256
spec 209 127 8392
spec 685 1 1256
spec 684 127 8394
mp 8270 8395 1256
mp 4711 8393 8396
mp 8349 8397 1256
mp 8385 8391 8398
mp 6293 8381 8399
mp 8354 1256 8400
intro 8401
* 5616 112
s 8403
* 8356 8404
= 8286 8405
imp 8406 89
all 8407
imp 8408 89
refl 1
law 8410
subst 1123 1 127 1256 8411
* 471 476
s 8413
* 8414 1
= 8415 5
imp 8416 89
all 8417
imp 8418 89
* 8316 5967
= 1 8350
* 6259 1
* 1 6259
= 8422 8423
spec 66 5967 1256
spec 8424 8316 8425
refl 8317
law 8427
subst 8421 8317 8420 8426 8428
* 4535 1
= 8430 8272
imp 8431 89
all 8432
imp 8433 89
= 8415 8404
imp 8435 89
all 8436
imp 8437 89
* 8404 5
= 8415 8439
imp 8440 89
all 8441
imp 8442 89
imp 8438 8443
* 1085 525
s 8445
* 8446 1
= 8447 17
imp 8448 89
all 8449
imp 8450 89
= 8447 69
imp 8452 89
all 8453
imp 8454 89
imp 8451 8455
all 8456
spec 682 4506 1256
spec 8457 8316 8458
spec 8444 5967 8459
* 4506 17
= 8461 8316
spec 8432 17 1256
mp 8462 8463 1256
intro 8464
mp 8434 8460 8465
subst 8419 8420 8317 8429 8466
subst 8409 127 1 8412 8467
mp 8354 1256 8468
intro 8469
mp 8349 8402 8470
intro 8471
dne 8472
subst 8315 8317 8321 8347 8473
intro 8474
gen 8475
mp 8307 8310 8476
intro 8477
mp 8297 1256 8478
intro 8479
gen 8480
mp 8198 1256 8481
intro 8482
dne 8483
mp 8281 1256 8484
intro 8485
gen 8486
mp 8201 8266 8487
intro 8488
dne 8489
mp 8194 1256 8490
intro 8491
gen 8492
mp 8120 8179 8493
intro 8494
dne 8495
intro 8496
intro 8497
gen 8498
mp 8135 8175 8499
mp 8123 8127 8500
intro 8501
intro 8502
gen 8503
gen 8504
mp 807 8116 8505
intro 8506
s 148
* 17 8508
+ 8509 5
* 112 8510
s 8511
= 8512 1
* 17 17
* 5 8514
* 1 8515
* 1 17
+ 8517 7195
+ 8516 8518
+ 51 8519
s 727
* 8521 8508
= 1 8522
= 8522 1
+ 51 7195
+ 51 8517
* 8525 8526
+ 51 7173
+ 51 7171
* 8528 8529
= 8530 1
+ 8516 7195
+ 8526 8532
* 5 7176
+ 8534 7173
+ 8529 8535
= 8536 1
+ 8517 8532
+ 51 8538
+ 7171 8535
+ 51 8540
= 8541 341
+ 8534 1
+ 7171 8543
+ 7171 1
+ 8534 8545
= 8544 8546
+ 7196 8
+ 7196 1
+ 5 8549
= 8548 8550
all 8551
spec 34 8517 1256
spec 8552 8516 8553
spec 8547 7195 8554
refl 8539
law 8556
subst 8542 8538 8519 8555 8557
+ 8529 1
+ 51 8545
= 8559 8560
+ 6713 1
= 8562 8021
all 8563
spec 23 51 1256
spec 8564 8517 8565
spec 8561 8532 8566
subst 8537 8539 8520 8558 8567
* 51 8526
* 7195 8526
+ 8569 8570
* 51 8529
* 7173 8529
+ 8572 8573
= 8574 1
+ 8526 8570
+ 8529 8573
= 8577 8559
= 8573 1
+ 7195 8516
+ 7173 1
+ 1 7173
= 8581 8582
spec 15 7195 1256
spec 8583 8516 8584
* 7195 8517
+ 7486 8586
* 7173 51
* 7173 7171
+ 8588 8589
= 8590 1
+ 7195 8586
+ 7173 8589
= 8593 8581
= 8589 1
* 1 8514
* 5 8596
* 5 7175
* 17 8598
= 8599 1
* 64 8514
spec 7495 8514 7496
* 59 8514
* 69 7175
* 1 7175
= 8604 8605
= 70 8517
spec 66 5 1256
spec 8607 1 8608
refl 8603
law 8610
subst 8606 59 64 8609 8611
= 1 8604
* 148 1
* 112 59
= 8614 8615
all 8616
spec 86 5 1256
spec 8617 1 8618
spec 84 8514 8619
subst 8613 8603 8597 8620 8611
subst 8600 8603 8601 8612 8621
subst 8600 8601 8516 8602 8622
* 17 8517
* 5 8624
* 112 7171
* 17 8626
= 8627 70
= 8626 1
* 8517 17
* 7171 1
* 5 671
= 8631 8632
spec 85 17 7039
spec 8633 17 8634
* 70 17
* 148 112
= 8637 7678
= 671 7678
spec 66 17 1256
spec 8639 1 8640
refl 8636
law 8642
subst 8638 70 8517 8641 8643
= 1 8637
spec 7425 1 7426
spec 8616 17 8646
subst 8645 8636 8624 8647 8643
subst 8629 8636 8630 8644 8648
subst 8629 8630 8596 8635 8649
refl 8625
law 8651
subst 8628 8624 8596 8650 8652
* 17 671
= 7513 8654
spec 8617 17 8618
spec 8655 8517 8656
subst 8595 8625 8597 8653 8657
subst 8595 8597 8516 8623 8658
refl 8592
law 8660
subst 8594 8586 8516 8659 8661
+ 1 8589
= 8590 8663
spec 53 7195 1256
refl 8587
law 8666
subst 8664 7486 7195 8665 8667
subst 8591 8592 8580 8662 8668
* 7173 341
+ 8588 7513
= 8670 8671
* 7198 8
* 7198 5
+ 8674 7419
= 8673 8675
all 8676
spec 74 7195 1256
spec 8677 51 8678
spec 8672 8517 8679
subst 8579 8587 8580 8669 8680
subst 8579 8580 8532 8585 8681
refl 8576
law 8683
subst 8578 8570 8532 8682 8684
+ 1 8573
= 8574 8686
= 8572 1
* 51 51
* 51 8517
+ 8689 8690
* 51 7171
+ 8689 8692
= 8693 1
+ 51 8690
+ 51 8692
= 8696 341
spec 56 8517 1256
refl 8695
law 8699
subst 8697 8690 8517 8698 8700
+ 1 8692
= 8693 8702
spec 56 51 1256
refl 8691
law 8705
subst 8703 8689 51 8704 8706
subst 8694 8695 8526 8701 8707
* 51 341
+ 8689 55
= 8709 8710
spec 7990 51 7991
spec 8711 8517 8712
subst 8688 8691 8526 8708 8713
refl 8571
law 8715
subst 8687 8569 8526 8714 8716
subst 8575 8576 8533 8685 8717
* 8528 1
+ 55 7513
= 8719 8720
spec 6717 7195 6718
spec 8721 8526 8722
subst 8531 8571 8533 8718 8723
subst 8531 8533 8520 8568 8724
* 8525 772
* 8528 8508
= 8727 8719
= 8508 1
+ 8517 51
+ 1 7171
= 8545 8731
spec 15 8517 1256
spec 8732 51 8733
s 8517
+ 7171 51
= 1 8736
= 8736 1
+ 8517 0
s 8739
+ 7171 0
s 8741
= 8742 193
add0 8517
law 8744
refl 8740
law 8746
subst 8743 8739 8517 8745 8747
addS 8517 0
law 8749
subst 8738 8740 8735 8748 8750
refl 8730
law 8752
subst 8737 8730 8735 8751 8753
= 8508 193
refl 772
law 8756
subst 8755 70 8517 8641 8757
subst 8729 8735 8730 8754 8758
subst 8729 8730 8526 8734 8759
refl 8726
law 8761
subst 8728 772 8526 8760 8762
* 1 8508
= 8522 8764
= 8521 1
+ 7195 51
spec 8583 51 8584
s 7195
+ 7173 51
= 1 8770
= 8770 1
+ 7195 0
s 8773
+ 7173 0
s 8775
= 8776 193
add0 7195
law 8778
refl 8774
law 8780
subst 8777 8773 7195 8779 8781
addS 7195 0
law 8783
subst 8772 8774 8769 8782 8784
refl 8767
law 8786
subst 8771 8767 8769 8785 8787
= 8521 193
spec 8639 5 8640
refl 777
law 8791
subst 8789 69 7195 8790 8792
subst 8766 8769 8767 8788 8793
subst 8766 8767 8525 8768 8794
refl 778
law 8796
subst 8765 777 8525 8795 8797
subst 8524 8726 8527 8763 8798
subst 8524 8527 8520 8725 8799
subst 8523 778 8520 8800 8797
+ 8519 51
+ 7171 7173
+ 8534 8803
+ 8804 51
= 8805 1
+ 51 8518
+ 8516 8807
+ 8534 341
+ 51 8543
= 8809 8810
* 17 7201
+ 8812 8
+ 8812 1
+ 5 8814
= 8813 8815
all 8816
spec 34 8516 1256
spec 8817 51 8818
spec 8811 8518 8819
+ 8518 51
+ 8516 8821
+ 8803 51
+ 8534 8823
= 8824 8543
= 8823 1
+ 8517 8525
+ 7171 341
= 8828 8560
spec 8552 51 8553
spec 8829 7195 8830
+ 8517 8767
+ 7171 8770
= 8833 8545
refl 8832
law 8835
subst 8834 8767 8525 8768 8836
+ 8803 1
+ 7171 8581
= 8838 8839
+ 7196 5
+ 8841 1
= 8842 8548
all 8843
spec 23 8517 1256
spec 8844 7195 8845
spec 8840 51 8846
subst 8826 8832 8827 8837 8847
subst 8826 8827 8807 8831 8848
refl 8822
law 8850
subst 8825 8821 8807 8849 8851
+ 8804 1
+ 8534 8838
= 8853 8854
+ 8812 5
+ 8856 1
= 8857 8813
all 8858
spec 23 8516 1256
spec 8859 8518 8860
spec 8855 51 8861
subst 8806 8822 8808 8852 8862
subst 8806 8808 8520 8820 8863
s 8519
= 1 8805
+ 8519 0
s 8867
+ 8804 0
s 8869
= 8870 193
add0 8519
law 8872
refl 8868
law 8874
subst 8871 8867 8519 8873 8875
addS 8519 0
law 8877
subst 8806 8868 8865 8876 8878
refl 8802
law 8880
subst 8866 8802 8865 8879 8881
= 8512 193
= 8511 1
* 1 7195
+ 8885 5
+ 1 8886
* 17 8887
* 5 7173
+ 8889 17
+ 5 8890
* 112 8891
= 8892 1
* 17 8886
+ 70 8894
* 112 8890
+ 148 8896
= 8897 1
+ 8517 8894
+ 7171 8896
= 8900 8545
= 8896 1
* 17 8885
+ 8903 69
* 112 8889
+ 8905 727
= 8906 1
+ 8516 69
+ 8534 727
= 8909 8543
refl 8908
law 8911
subst 8910 69 7195 8790 8912
+ 1 727
= 8906 8914
= 8905 1
* 17 7195
* 1 8917
* 5 7878
= 8919 59
= 7878 1
* 7195 17
spec 8655 17 8656
* 69 17
= 7884 7678
refl 8924
law 8926
subst 8925 69 7195 8790 8927
= 1 7884
* 727 1
* 112 70
= 8930 8931
spec 7425 5 7426
spec 8932 17 8933
subst 8929 8924 8917 8934 8927
subst 8921 8924 8922 8928 8935
subst 8921 8922 8515 8923 8936
refl 8918
law 8938
subst 8920 8917 8515 8937 8939
* 8517 7195
spec 8633 7195 8634
* 70 7195
* 148 7173
= 8944 7174
refl 8943
law 8946
subst 8945 70 8517 8641 8947
= 1 8944
spec 8616 7195 8646
subst 8949 8943 8903 8950 8947
subst 8916 8943 8941 8948 8951
subst 8916 8941 8918 8942 8952
subst 8916 8918 8516 8940 8953
refl 8904
law 8955
subst 8915 8903 8516 8954 8956
subst 8907 8908 8532 8913 8957
+ 8889 1
* 112 8959
+ 8905 671
= 8960 8961
spec 7392 8885 7393
spec 8962 5 8963
subst 8902 8904 8532 8958 8964
refl 8899
law 8966
subst 8901 8894 8532 8965 8967
+ 1 8896
= 8897 8969
refl 8895
law 8971
subst 8970 70 8517 8641 8972
subst 8898 8899 8538 8968 8973
spec 7392 1 7393
spec 6563 8886 8975
subst 8893 8895 8538 8974 8976
subst 8893 8538 8519 8555 8977
= 8511 671
= 8510 1
+ 8886 1
+ 8890 5
= 8982 1
+ 8885 13
+ 8889 8
+ 5 8959
= 8985 8986
* 17 7198
+ 8988 8
+ 8988 1
+ 5 8990
= 8989 8991
all 8992
spec 34 8885 1256
spec 8993 1 8994
spec 8987 5 8995
+ 8885 8
+ 8889 18
= 8998 8959
refl 8997
law 9000
subst 8999 8 13 6756 9001
+ 8890 1
+ 8889 25
= 9003 9004
+ 8988 5
+ 9006 1
= 9007 8989
all 9008
spec 23 8885 1256
spec 9009 5 9010
spec 9005 1 9011
subst 8983 8997 8984 9002 9012
subst 8983 8984 8887 8996 9013
= 8510 13
= 8509 1
* 5 8526
* 17 8529
= 9018 1
+ 5 8885
spec 5872 8885 5873
* 5 8517
+ 6547 9022
* 17 7171
+ 6550 9024
= 9025 1
+ 5 9022
+ 17 9024
= 9028 25
= 9024 1
* 64 17
spec 7495 17 7496
* 59 17
* 69 112
= 9034 7678
refl 9033
law 9036
subst 9035 59 64 8609 9037
= 1 9034
spec 84 17 8619
subst 9039 9033 9022 9040 9037
subst 9030 9033 9031 9038 9041
subst 9030 9031 8885 9032 9042
refl 9027
law 9044
subst 9029 9022 8885 9043 9045
+ 1 9024
= 9025 9047
refl 9023
law 9049
subst 9048 6547 5 6573 9050
subst 9026 9027 9020 9046 9051
spec 6580 8517 6581
subst 9019 9023 9020 9052 9053
subst 9019 9020 8886 9021 9054
= 8509 70
refl 773
law 9057
subst 9056 772 8526 8760 9058
subst 9016 9017 8886 9055 9059
refl 774
law 9061
subst 9015 773 8886 9060 9062
subst 8980 8981 8887 9014 9063
refl 775
law 9065
subst 8979 774 8887 9064 9066
subst 8884 8888 8519 8978 9067
refl 776
law 9069
subst 8883 775 8519 9068 9070
subst 8513 8865 8802 8882 9071
subst 8513 8802 8520 8864 9072
subst 8513 8520 778 8801 9073
gen 9074
gen 9075
gen 9076
mp 782 8507 9077
intro 9078
* 3596 5
* 4506 1
s 9081
= 9080 9082
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
= 58 225
imp 9090 89
all 9091
spec 5314 193 1256
spec 445 1 1256
mp 445 9093 9094
= 113 127
imp 9096 89
all 9097
imp 9098 89
imp 906 186
imp 5153 9100
spec 2604 17 2605
spec 9101 112 9102
+ 193 5
= 9104 17
spec 787 5 1256
+ 6 17
= 9107 1
+ 51 13
+ 168 5
= 1 9110
= 9110 1
+ 2395 5
= 9113 1
+ 51 18
= 9115 341
refl 8021
law 9117
subst 9116 8 13 6756 9118
+ 2395 1
+ 51 25
= 9120 9121
spec 8564 5 8565
spec 9122 1 9123
subst 9114 8021 9109 9119 9124
= 9110 13
= 168 1
+ 5 51
spec 5872 51 5873
= 1 2420
= 2420 1
s 1945
= 2428 193
refl 9132
law 9134
subst 9133 1945 5 1951 9135
addS 5 0
law 9137
subst 9131 9132 6 9136 9138
refl 9128
law 9140
subst 9130 9128 6 9139 9141
subst 9127 9128 6713 9129 9142
refl 7
law 9144
subst 9126 6 6713 9143 9145
subst 9112 8562 9109 9125 9146
subst 9111 7 9109 9147 9145
+ 341 5
spec 8564 1 8565
spec 8563 5 9150
= 9107 42
+ 1 51
spec 15 1 1256
spec 14 51 9154
= 1 9128
= 9128 1
+ 1 0
s 9158
= 9132 193
add0 1
law 9161
refl 9159
law 9163
subst 9160 9158 1 9162 9164
addS 1 0
law 9166
subst 9157 9159 193 9165 9167
refl 9153
law 9169
subst 9156 9153 193 9168 9170
subst 2609 9153 341 9155 9171
refl 9104
law 9173
subst 9152 193 341 9172 9174
subst 9108 9149 9109 9151 9175
subst 9108 9109 7 9148 9176
subst 9108 7 17 1256 9177
mp 9105 9106 9178
intro 9179
mp 789 9103 9180
mp 9099 9181 1256
mp 5894 9095 9182
* 5463 5
s 8430
= 9184 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
* 3596 1
* 3595 3595
* 3595 9194
s 9195
= 9193 9196
imp 9197 89
all 9198
= 341 3595
imp 9200 89
all 9201
imp 9202 89
spec 725 750 1256
= 341 231
imp 9205 89
all 9206
imp 9207 89
imp 662 9208
imp 6061 9209
spec 669 168 1256
spec 9210 225 9211
mp 6057 9212 6092
mp 5361 9213 1256
mp 9203 9204 9214
* 226 476
s 9216
* 9217 5
s 8415
= 9218 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
* 223 17
* 223 5462
* 9227 9228
+ 9229 5
* 5463 9230
= 9231 9185
imp 9232 89
all 9233
imp 9234 89
* 246 3595
* 1621 9236
+ 9237 1
spec 9224 9238 1256
* 3596 9238
* 4506 9237
s 9241
= 9240 9242
spec 9233 9237 1256
= 9231 1
* 3596 9237
+ 9246 9193
* 5463 9229
+ 9248 9184
= 9249 1
+ 9246 9196
* 5462 5462
* 5462 9252
s 9253
+ 9248 9254
= 9255 1
* 859 9237
s 9257
+ 9246 9258
* 4419 9229
s 9260
+ 9248 9261
= 9262 1
+ 3596 859
* 9264 9237
s 9265
+ 5463 4419
* 9267 9229
s 9268
* 1 9229
s 9270
= 9269 9271
= 1 4535
= 4535 1
+ 246 168
* 9275 470
s 9276
+ 223 246
* 9278 361
s 9279
= 9280 1
+ 3595 859
s 9282
= 1 9267
+ 5463 1
+ 5462 1
s 9286
= 9285 9287
spec 11 3595 1256
spec 9288 859 9289
refl 9264
law 9291
subst 9284 9264 9283 9290 9292
= 9280 193
* 9278 1
+ 234 251
= 9295 9296
+ 226 5
* 9298 1
* 226 1
+ 9300 59
= 9299 9301
all 9302
spec 80 246 1256
spec 9303 168 9304
spec 9297 470 9305
refl 9277
law 9307
subst 9294 9276 9282 9306 9308
subst 9281 9283 9264 9293 9309
* 1 361
s 9311
= 4535 9312
+ 246 17
s 9314
= 1 9278
addS 246 17
law 9317
refl 9275
law 9319
subst 9316 9275 9315 9318 9320
= 226 193
+ 223 112
= 1 9323
refl 9314
law 9325
subst 9324 9314 127 1256 9326
refl 223
law 9328
subst 9322 127 9314 9327 9329
subst 6725 9315 9275 9321 9330
refl 4506
law 9332
subst 9313 223 9275 9331 9333
subst 9274 9277 9264 9310 9334
subst 9273 4506 9264 9335 9333
refl 9266
law 9337
subst 9272 9264 4506 9336 9338
+ 9246 9257
s 9340
+ 9248 9260
s 9342
= 9343 193
= 1 9268
* 9267 1
* 5463 1
* 4419 1
+ 9347 9348
= 9346 9349
+ 9217 5
* 9351 1
* 9217 1
+ 9353 59
= 9352 9354
all 9355
spec 80 3596 1256
spec 9356 859 9357
spec 9350 9237 9358
refl 9265
law 9360
subst 9345 9265 9340 9359 9361
refl 9341
law 9363
subst 9344 9340 9265 9362 9364
addS 9246 9257
law 9366
subst 9263 9341 9266 9365 9367
subst 9263 9266 9242 9339 9368
+ 9248 193
= 9255 9370
= 1 9260
= 9260 1
* 168 1621
* 470 9236
* 9374 9375
* 361 9228
* 1 9377
= 9378 9253
* 246 9227
= 1 9380
= 9380 1
* 168 5
* 246 9383
* 246 17
* 223 9385
= 9386 234
refl 9384
law 9388
subst 9387 9383 470 1256 9389
+ 8889 7171
+ 7195 9391
+ 5 9392
= 1 9386
= 9386 1
+ 5 7195
* 2397 9396
* 2333 7178
= 9398 1
+ 9396 9391
+ 7178 1
+ 17 8581
= 9401 9402
spec 6453 7195 6454
spec 9403 9391 9404
* 51 9396
* 112 9396
+ 9406 9407
* 51 7178
* 127 7178
+ 9409 9410
= 9411 1
+ 9396 9407
+ 7178 9410
= 9414 9401
= 9410 1
+ 7171 8889
+ 1 7196
= 8549 9418
spec 15 7171 1256
spec 9419 8889 9420
* 112 7195
+ 148 9422
* 127 7173
+ 146 9424
= 9425 1
+ 7171 9422
+ 7196 9424
= 9428 8549
= 9424 1
* 5 727
* 17 7166
= 9432 70
refl 9431
law 9434
subst 9433 727 7173 7583 9435
* 7171 17
* 7196 1
* 17 7042
= 9438 9439
spec 8617 112 8618
spec 9440 17 9441
* 148 17
* 146 112
= 9444 7678
refl 9443
law 9446
subst 9445 148 7171 7919 9447
= 1 9444
* 146 1
* 127 70
= 9450 9451
spec 7894 5 7895
spec 9452 17 9453
subst 9449 9443 9422 9454 9447
subst 9430 9443 9437 9448 9455
subst 9430 9437 9431 9442 9456
subst 9430 9431 8889 9436 9457
refl 9427
law 9459
subst 9429 9422 8889 9458 9460
+ 1 9424
= 9425 9462
refl 9423
law 9464
subst 9463 148 7171 7919 9465
subst 9426 9427 9417 9461 9466
* 127 25
+ 146 7042
= 9468 9469
* 225 8
+ 7044 6710
= 9471 9472
all 9473
spec 74 112 1256
spec 9474 5 9475
spec 9470 7195 9476
subst 9416 9423 9417 9467 9477
subst 9416 9417 9391 9421 9478
refl 9413
law 9480
subst 9415 9407 9391 9479 9481
+ 1 9410
= 9411 9483
= 9409 1
* 51 7195
+ 342 9486
+ 3480 7965
= 9488 1
+ 5 9486
+ 17 7965
= 9491 25
spec 56 7195 1256
refl 9490
law 9494
subst 9492 9486 7195 9493 9495
+ 1 7965
= 9488 9497
refl 9487
law 9499
subst 9498 342 5 7979 9500
subst 9489 9490 9396 9496 9501
spec 7986 7195 7992
subst 9485 9487 9396 9502 9503
refl 9408
law 9505
subst 9484 9406 9396 9504 9506
subst 9412 9413 9400 9482 9507
spec 8087 9396 8088
subst 9399 9408 9400 9508 9509
subst 9399 9400 9393 9405 9510
* 2397 9383
* 2333 9385
= 9513 8085
= 9385 1
* 2395 5
* 2397 17
= 9517 1
+ 342 69
+ 3480 727
= 9520 1
+ 5 69
+ 17 727
= 9523 25
refl 9522
law 9525
subst 9524 69 7195 8790 9526
= 9520 8914
refl 9519
law 9529
subst 9528 342 5 7979 9530
subst 9521 9522 9396 9527 9531
= 8066 8069
spec 6717 17 6718
spec 9533 5 9534
subst 9518 9519 9396 9532 9535
= 9385 8517
refl 9383
law 9538
subst 9537 168 2395 2441 9539
subst 9515 9516 9396 9536 9540
refl 9512
law 9542
subst 9514 9383 9396 9541 9543
* 1 9385
= 9386 9545
subst 9546 246 2397 7555 9389
subst 9395 9512 9397 9544 9547
subst 9395 9397 9393 9511 9548
subst 9394 9384 9393 9549 9389
+ 5 7171
* 2395 9551
+ 17 7196
* 2397 9553
= 9554 1
+ 7195 8889
+ 9551 9556
+ 7173 8988
+ 9553 9558
= 9559 1
+ 7171 9556
+ 5 9561
+ 7196 9558
+ 17 9563
= 9564 25
= 9563 1
+ 7195 9417
+ 7196 8988
+ 7173 9568
= 9569 8581
refl 9567
law 9571
subst 9570 9417 9391 9421 9572
+ 7196 8581
+ 7173 8549
= 9574 9575
+ 7305 8
+ 7305 1
+ 5 9578
= 9577 9579
all 9580
spec 34 7171 1256
spec 9581 7195 9582
spec 9576 8889 9583
subst 9566 9567 9392 9573 9584
refl 9562
law 9586
subst 9565 9561 9392 9585 9587
+ 9553 1
+ 17 8549
= 9589 9590
spec 6453 7171 6454
spec 9591 9556 9592
subst 9560 9562 9393 9588 9593
* 51 9551
* 17 9551
+ 9595 9596
* 51 9553
* 112 9553
+ 9598 9599
= 9600 1
+ 9551 9596
+ 9553 9599
= 9603 9589
= 9599 1
+ 69 9024
* 112 7196
+ 727 9607
= 9608 1
+ 7195 9024
+ 7173 9607
= 9611 8581
= 9607 1
* 7195 112
spec 8655 112 8656
* 727 127
= 9616 7034
refl 9034
law 9618
subst 9617 69 7195 8790 9619
= 1 9616
spec 8932 112 8933
subst 9621 9034 9024 9622 9619
subst 9613 9034 9614 9620 9623
subst 9613 9614 8889 9615 9624
refl 9610
law 9626
subst 9612 9024 8889 9625 9627
+ 1 9607
= 9608 9629
refl 9606
law 9631
subst 9630 69 7195 8790 9632
subst 9609 9610 9556 9628 9633
* 112 25
+ 727 671
= 9635 9636
spec 7392 5 7393
spec 9637 7171 9638
subst 9605 9606 9556 9634 9639
refl 9602
law 9641
subst 9604 9596 9556 9640 9642
+ 1 9599
= 9600 9644
= 9598 1
+ 342 8692
* 51 7196
+ 3480 9648
= 9649 1
+ 5 8692
+ 17 9648
= 9652 25
spec 56 7171 1256
refl 9651
law 9655
subst 9653 8692 7171 9654 9656
+ 1 9648
= 9649 9658
refl 9647
law 9660
subst 9659 342 5 7979 9661
subst 9650 9651 9551 9657 9662
spec 7986 7171 7992
subst 9646 9647 9551 9663 9664
refl 9597
law 9666
subst 9645 9595 9551 9665 9667
subst 9601 9602 9557 9643 9668
spec 9533 9551 9534
subst 9555 9597 9557 9669 9670
subst 9555 9557 9393 9594 9671
* 2395 1621
* 2397 9227
= 9674 8066
= 9227 1
* 2397 5
* 2333 17
= 9678 1
+ 342 148
+ 3480 146
= 9681 1
+ 5 148
+ 17 146
= 9684 25
refl 9683
law 9686
subst 9685 148 7171 7919 9687
+ 1 146
= 9681 9689
refl 9680
law 9691
subst 9690 342 5 7979 9692
subst 9682 9683 9551 9688 9693
spec 8087 5 8088
subst 9679 9680 9551 9694 9695
= 9227 8517
refl 1621
law 9698
subst 9697 246 2397 7555 9699
subst 9676 9677 9551 9696 9700
refl 9673
law 9702
subst 9675 1621 9551 9701 9703
* 1 9227
= 9380 9705
refl 9374
law 9707
subst 9706 168 2395 2441 9708
subst 9382 9673 9552 9704 9709
subst 9382 9552 9393 9672 9710
subst 9382 9393 9384 9550 9711
subst 9382 9384 3595 9390 9712
subst 9381 9374 3595 9713 9708
* 5462 1
= 9715 9253
= 1 9377
= 9377 1
* 470 246
* 9719 3595
* 361 223
* 9721 5462
* 1 5462
= 9722 9723
* 361 1
= 9725 9311
spec 66 470 1256
spec 9726 246 9727
refl 9720
law 9729
subst 9724 9719 3595 9728 9730
= 1 9722
* 9721 1
* 361 234
= 9733 9734
* 476 5
* 9736 1
* 476 59
= 9737 9738
all 9739
spec 86 470 1256
spec 9740 246 9741
spec 9735 3595 9742
subst 9732 9720 9375 9743 9730
subst 9718 9720 9194 9731 9744
refl 9375
law 9746
subst 9717 9375 9194 9745 9747
refl 9195
law 9749
subst 9716 9194 9375 9748 9750
subst 9379 3595 9374 9714 9751
* 9227 1
* 4419 9753
* 9380 9725
= 9754 9755
* 4465 59
* 476 1
* 231 9758
= 9757 9759
all 9760
* 226 17
* 9762 59
* 542 70
= 9763 9764
all 9765
all 9766
spec 733 168 1256
spec 9767 470 9768
spec 9761 1621 9769
spec 9756 9236 9770
subst 9373 9376 9195 9752 9771
refl 9257
law 9773
subst 9372 9257 9195 9772 9774
refl 9251
law 9776
subst 9371 9195 9257 9775 9777
subst 9256 9259 9242 9369 9778
+ 9248 1
= 9249 9780
refl 9247
law 9782
subst 9781 9193 9196 1256 9783
subst 9250 9251 9242 9779 9784
+ 9229 1
* 5463 9786
+ 9248 9347
= 9787 9788
* 9217 8
+ 9218 9353
= 9790 9791
all 9792
spec 74 3596 1256
spec 9793 9237 9794
spec 9789 1 9795
subst 9245 9247 9242 9785 9796
mp 9243 9244 9797
intro 9798
mp 9235 9239 9799
intro 9800
mp 9226 1256 9801
intro 9802
gen 9803
mp 9199 9215 9804
intro 9805
dne 9806
mp 9192 1256 9807
intro 9808
gen 9809
mp 9092 9183 9810
intro 9811
dne 9812
mp 9089 1256 9813
intro 9814
gen 9815
mp 218 1256 9816
intro 9817
dne 9818
intro 9819
intro 9820
intro 9821
intro 9822
gen 9823
gen 9824
gen 9825
gen 9826
mp 771 9079 9827
intro 9828
* 7166 69
= 9830 1
* 112 83
* 112 69
* 127 9833
= 9834 1
* 112 7494
* 146 148
= 1 9837
spec 9452 70 9453
refl 729
law 9840
subst 9838 729 9836 9839 9841
= 9834 7042
= 9833 1
* 17 148
= 1 9845
= 9845 1
= 9845 70
refl 7494
law 9849
subst 9848 70 8517 8641 9850
subst 9847 9022 8885 9043 9851
subst 9846 7494 8885 9852 9850
* 17 64
= 9422 1
* 1 69
= 9431 59
refl 9856
law 9858
subst 9857 69 7195 8790 9859
* 8517 5
spec 8633 5 8634
* 70 5
= 9443 8517
refl 9863
law 9865
subst 9864 70 8517 8641 9866
= 1 9443
spec 8616 5 8646
subst 9868 9863 9854 9869 9866
subst 9855 9863 9861 9867 9870
subst 9855 9861 9856 9862 9871
subst 9855 9856 8885 9860 9872
= 9833 671
refl 83
law 9875
subst 9874 59 64 8609 9876
subst 9844 9854 8885 9873 9877
subst 9844 8885 7494 9853 9878
refl 9832
law 9880
subst 9843 83 7494 9879 9881
subst 9835 9836 729 9842 9882
spec 7893 59 7896
subst 9831 9832 729 9883 9884
gen 9885
gen 9886
gen 9887
gen 9888
mp 734 9829 9889
intro 9890
spec 716 1 1256
mp 662 9892 1256
* 168 1
* 17 8514
s 9895
= 9894 9896
imp 9897 89
all 9898
imp 9899 89
s 59
* 6 9901
= 9902 720
spec 9898 9901 1256
s 64
* 193 9905
* 1 1
* 1 9907
s 9908
= 9906 9909
subst 1955 5 193 1256 1957
* 6 5
s 9912
* 374 9913
= 9914 1
+ 9907 9908
+ 9907 9916
+ 9907 9917
+ 1 9918
+ 1 9919
+ 1 9920
+ 51 9921
+ 51 9922
* 193 193
* 193 9924
s 9925
* 6 6
* 6 9927
s 9928
= 1 9929
= 9929 1
+ 9922 51
+ 718 719
+ 718 9933
+ 718 9934
+ 5 9935
+ 5 9936
+ 5 9937
+ 51 9938
+ 9939 51
= 9940 1
+ 9921 51
+ 51 9942
+ 9938 51
+ 51 9944
= 9945 341
= 9944 1
+ 51 9920
+ 1 9948
spec 8022 9920 8024
+ 9920 51
+ 1 9951
+ 9937 51
+ 5 9953
= 9954 8
= 9953 1
+ 51 9919
+ 1 9957
spec 8022 9919 8024
+ 9919 51
+ 1 9960
+ 9936 51
+ 5 9962
= 9963 8
= 9962 1
+ 51 9918
+ 1 9966
spec 8022 9918 8024
+ 9918 51
+ 1 9969
+ 9935 51
+ 5 9971
= 9972 8
= 9971 1
+ 51 9917
+ 9907 9975
+ 718 341
+ 718 1
+ 51 9978
= 9977 9979
+ 8514 8
+ 8514 1
+ 5 9982
= 9981 9983
all 9984
spec 34 9907 1256
spec 9985 51 9986
spec 9980 9917 9987
+ 9917 51
+ 9907 9989
+ 9934 51
+ 718 9991
= 9992 9978
= 9991 1
+ 51 9916
+ 9907 9995
spec 9980 9916 9987
+ 9916 51
+ 9907 9998
+ 9933 51
+ 718 10000
= 10001 9978
= 10000 1
+ 51 9908
+ 9907 10004
spec 9980 9908 9987
+ 9908 51
+ 9907 10007
+ 719 51
+ 718 10009
= 10010 9978
+ 719 1
+ 1 719
= 10012 10013
spec 15 9908 1256
spec 10014 51 10015
refl 10008
law 10017
subst 10011 10007 10004 10016 10018
+ 9933 1
+ 718 10012
= 10020 10021
+ 8514 5
+ 10023 1
= 10024 9981
all 10025
spec 23 9907 1256
spec 10026 9908 10027
spec 10022 51 10028
subst 10003 10008 10005 10019 10029
subst 10003 10005 9995 10006 10030
refl 9999
law 10032
subst 10002 9998 9995 10031 10033
+ 9934 1
+ 718 10020
= 10035 10036
spec 10026 9916 10027
spec 10037 51 10038
subst 9994 9999 9996 10034 10039
subst 9994 9996 9975 9997 10040
refl 9990
law 10042
subst 9993 9989 9975 10041 10043
+ 9935 1
+ 718 10035
= 10045 10046
spec 10026 9917 10027
spec 10047 51 10048
subst 9974 9990 9976 10044 10049
subst 9974 9976 9966 9988 10050
refl 9970
law 10052
subst 9973 9969 9966 10051 10053
+ 9936 1
+ 5 10045
= 10055 10056
spec 22 9918 6496
spec 10057 51 10058
subst 9965 9970 9967 10054 10059
subst 9965 9967 9957 9968 10060
refl 9961
law 10062
subst 9964 9960 9957 10061 10063
+ 9937 1
+ 5 10055
= 10065 10066
spec 22 9919 6496
spec 10067 51 10068
subst 9956 9961 9958 10064 10069
subst 9956 9958 9948 9959 10070
refl 9952
law 10072
subst 9955 9951 9948 10071 10073
+ 9938 1
+ 5 10065
= 10075 10076
spec 22 9920 6496
spec 10077 51 10078
subst 9947 9952 9949 10074 10079
subst 9947 9949 9922 9950 10080
refl 9943
law 10082
subst 9946 9942 9922 10081 10083
+ 9939 1
+ 51 10075
= 10085 10086
spec 8564 9921 8565
spec 10087 51 10088
subst 9941 9943 9923 10084 10089
s 9922
= 1 9940
+ 9922 0
s 10093
+ 9939 0
s 10095
= 10096 193
add0 9922
law 10098
refl 10094
law 10100
subst 10097 10093 9922 10099 10101
addS 9922 0
law 10103
subst 9941 10094 10091 10102 10104
refl 9932
law 10106
subst 10092 9932 10091 10105 10107
= 9929 193
= 9928 1
+ 1 9907
+ 1 10111
+ 51 10112
* 341 10113
+ 5 718
+ 5 10115
+ 51 10116
* 6713 10117
= 10118 1
+ 1 9917
+ 10113 10120
+ 5 9934
+ 10117 10122
= 10123 1
+ 10112 10120
+ 51 10125
+ 10116 10122
+ 51 10127
= 10128 341
= 10127 1
+ 10111 10120
+ 1 10131
+ 10115 10122
+ 5 10133
= 10134 8
= 10133 1
+ 9907 10120
+ 1 10137
+ 718 10122
+ 5 10139
= 10140 8
+ 718 8
+ 5 9978
= 10142 10143
spec 9985 1 9986
spec 10144 9917 10145
refl 10138
law 10147
subst 10141 10137 9919 10146 10148
+ 10115 1
= 10150 10143
spec 22 9907 6496
spec 10151 10120 10152
subst 10136 10138 9920 10149 10153
refl 10132
law 10155
subst 10135 10131 9920 10154 10156
+ 10116 1
+ 5 10150
= 10158 10159
spec 22 10111 6496
spec 10160 10120 10161
subst 10130 10132 9921 10157 10162
refl 10126
law 10164
subst 10129 10125 9921 10163 10165
+ 10117 1
+ 51 10158
= 10167 10168
spec 8564 10112 8565
spec 10169 10120 10170
subst 10124 10126 9922 10166 10171
* 51 10113
* 1 10113
+ 10173 10174
* 51 10117
* 5 10117
+ 10176 10177
= 10178 1
+ 10113 10174
+ 10117 10177
= 10181 10167
= 10177 1
* 1 10112
+ 52 10184
* 5 10116
+ 6547 10186
= 10187 1
+ 1 10184
+ 5 10186
= 10190 8
= 10186 1
* 1 10111
+ 9907 10193
* 5 10115
+ 718 10195
= 10196 9978
* 5 8
+ 718 59
= 10198 10199
spec 73 1 6601
spec 10200 9907 10201
refl 10194
law 10203
subst 10197 10193 9916 10202 10204
spec 10200 10111 10201
subst 10192 10194 9917 10205 10206
refl 10189
law 10208
subst 10191 10184 9917 10207 10209
+ 1 10186
= 10187 10211
refl 10185
law 10213
subst 10212 52 1 6609 10214
subst 10188 10189 10120 10210 10215
spec 6616 10112 6617
subst 10183 10185 10120 10216 10217
refl 10180
law 10219
subst 10182 10174 10120 10218 10220
+ 1 10177
= 10178 10222
= 10176 1
* 51 10112
+ 8689 10225
* 51 10116
+ 8689 10227
= 10228 1
+ 51 10225
+ 51 10227
= 10231 341
= 10227 1
* 51 10111
+ 55 10234
* 51 10115
+ 342 10236
= 10237 1
+ 1 10234
+ 5 10236
= 10240 8
= 10236 1
* 51 9907
+ 55 10243
* 51 718
+ 342 10245
= 10246 1
+ 1 10243
+ 5 10245
= 10249 8
spec 56 9907 1256
refl 10248
law 10252
subst 10250 10243 9907 10251 10253
+ 1 10245
= 10246 10255
refl 10244
law 10257
subst 10256 55 1 7101 10258
subst 10247 10248 10111 10254 10259
spec 7990 1 7991
spec 7989 9907 10261
subst 10242 10244 10111 10260 10262
refl 10239
law 10264
subst 10241 10234 10111 10263 10265
+ 1 10236
= 10237 10267
refl 10235
law 10269
subst 10268 55 1 7101 10270
subst 10238 10239 10112 10266 10271
spec 7989 10111 10261
subst 10233 10235 10112 10272 10273
refl 10230
law 10275
subst 10232 10225 10112 10274 10276
+ 1 10227
= 10228 10278
refl 10226
law 10280
subst 10279 8689 51 8704 10281
subst 10229 10230 10113 10277 10282
spec 8711 10112 8712
subst 10224 10226 10113 10283 10284
refl 10175
law 10286
subst 10223 10173 10113 10285 10287
subst 10179 10180 10121 10221 10288
spec 6717 1 6718
spec 6716 10113 10290
subst 10119 10175 10121 10289 10291
subst 10119 10121 9922 10172 10292
* 341 9924
* 6713 9927
= 10295 6714
= 9927 1
* 341 341
* 6713 6713
= 10299 1
+ 341 10111
spec 8563 10111 9150
* 1 341
+ 8709 10303
* 51 6713
* 5 6713
+ 10305 10306
= 10307 1
+ 341 10303
+ 6713 10306
= 10310 8562
= 10306 1
+ 52 9907
+ 6547 718
+ 1 718
= 10314 10315
refl 10313
law 10317
subst 10316 52 1 6609 10318
spec 6616 1 6617
subst 10312 10313 10111 10319 10320
refl 10309
law 10322
subst 10311 10303 10111 10321 10323
+ 1 10306
= 10307 10325
= 10305 1
+ 8689 342
= 10328 1
+ 51 55
+ 51 342
= 10331 341
refl 10330
law 10333
subst 10332 55 1 7101 10334
+ 1 342
= 10328 10336
refl 8710
law 10338
subst 10337 8689 51 8704 10339
subst 10329 10330 341 10335 10340
spec 8711 1 8712
subst 10327 8710 341 10341 10342
refl 10304
law 10344
subst 10326 8709 341 10343 10345
subst 10308 10309 10301 10324 10346
spec 6716 341 10290
subst 10300 10304 10301 10347 10348
subst 10300 10301 10113 10302 10349
* 341 193
* 6713 6
= 10352 6714
refl 10351
law 10354
subst 10353 193 341 9172 10355
* 1 6
= 9927 10357
refl 9924
law 10359
subst 10358 193 341 9172 10360
subst 10297 10351 10298 10356 10361
subst 10297 10298 10113 10350 10362
refl 10294
law 10364
subst 10296 9924 10113 10363 10365
* 1 9927
= 9928 10367
refl 9925
law 10369
subst 10368 193 341 9172 10370
subst 10110 10294 10114 10366 10371
subst 10110 10114 9922 10293 10372
refl 9926
law 10374
subst 10109 9925 9922 10373 10375
subst 9931 10091 9932 10108 10376
subst 9931 9932 9923 10090 10377
subst 9930 9926 9923 10378 10375
+ 51 341
+ 51 10111
* 10380 10381
+ 51 6713
+ 51 10115
* 10383 10384
= 10385 1
+ 1 10120
+ 51 10387
+ 10381 10388
+ 5 10122
+ 51 10390
+ 10384 10391
= 10392 1
+ 10111 10388
+ 51 10394
+ 10115 10391
+ 51 10396
= 10397 341
= 10396 1
+ 9907 10388
+ 1 10400
+ 718 10391
+ 5 10402
= 10403 8
= 10402 1
+ 9907 10387
+ 51 10406
+ 718 10390
+ 51 10408
= 10409 341
= 10408 1
spec 10144 10120 10145
subst 10411 10138 9920 10149 10412
refl 10407
law 10414
subst 10410 10406 9920 10413 10415
spec 9980 10387 9987
subst 10405 10407 9948 10416 10417
refl 10401
law 10419
subst 10404 10400 9948 10418 10420
spec 10151 10388 10152
subst 10399 10401 9949 10421 10422
subst 10399 9949 9922 9950 10423
refl 10395
law 10425
subst 10398 10394 9922 10424 10426
+ 10384 1
+ 51 10150
= 10428 10429
spec 8564 10111 8565
spec 10430 10388 10431
subst 10393 10395 9923 10427 10432
* 51 10381
* 341 10381
+ 10434 10435
* 51 10384
* 6713 10384
+ 10437 10438
= 10439 1
+ 10381 10435
+ 10384 10438
= 10442 10428
= 10438 1
+ 1 9916
+ 10381 10445
+ 5 9933
+ 10384 10447
= 10448 1
+ 10111 10445
+ 51 10450
+ 10115 10447
+ 51 10452
= 10453 341
= 10452 1
+ 9907 10445
+ 1 10456
+ 718 10447
+ 5 10458
= 10459 8
spec 10144 9916 10145
refl 10457
law 10462
subst 10460 10456 10120 10461 10463
spec 10151 10445 10152
subst 10455 10457 10387 10464 10465
refl 10451
law 10467
subst 10454 10450 10387 10466 10468
spec 10430 10445 10431
subst 10449 10451 10388 10469 10470
* 1 10381
+ 10434 10472
* 5 10384
+ 10437 10474
= 10475 1
+ 10381 10472
+ 10384 10474
= 10478 10428
= 10474 1
+ 52 10193
+ 6547 10195
= 10482 1
+ 1 10193
+ 5 10195
= 10485 8
refl 10484
law 10487
subst 10486 10193 9916 10202 10488
+ 1 10195
= 10482 10490
refl 10481
law 10492
subst 10491 52 1 6609 10493
subst 10483 10484 10445 10489 10494
spec 6616 10111 6617
subst 10480 10481 10445 10495 10496
refl 10477
law 10498
subst 10479 10472 10445 10497 10499
+ 1 10474
= 10475 10501
= 10437 1
+ 8689 10234
+ 8689 10236
= 10505 1
+ 51 10234
+ 51 10236
= 10508 341
refl 10507
law 10510
subst 10509 10234 10111 10263 10511
= 10505 10267
refl 10504
law 10514
subst 10513 8689 51 8704 10515
subst 10506 10507 10381 10512 10516
spec 8711 10111 8712
subst 10503 10504 10381 10517 10518
refl 10473
law 10520
subst 10502 10434 10381 10519 10521
subst 10476 10477 10446 10500 10522
spec 6716 10381 10290
subst 10444 10473 10446 10523 10524
subst 10444 10446 10388 10471 10525
refl 10441
law 10527
subst 10443 10435 10388 10526 10528
+ 1 10438
= 10439 10530
refl 10436
law 10532
subst 10531 10434 10381 10519 10533
subst 10440 10441 10389 10529 10534
* 10383 1
+ 55 6714
= 10536 10537
spec 6717 341 6718
spec 10538 10381 10539
subst 10386 10436 10389 10535 10540
subst 10386 10389 9923 10433 10541
* 193 1
s 10543
* 10380 10544
* 10383 9913
= 10546 10536
= 9913 1
+ 10111 51
+ 10115 51
= 10550 1
+ 51 9907
+ 1 10552
spec 8022 9907 8024
+ 9907 51
+ 1 10555
+ 718 51
+ 5 10557
= 10558 8
= 9978 10315
spec 15 9907 1256
spec 10560 51 10561
refl 10556
law 10563
subst 10559 10555 10552 10562 10564
spec 10151 51 10152
subst 10551 10556 10553 10565 10566
subst 10551 10553 10381 10554 10567
s 10111
= 1 10550
+ 10111 0
s 10571
+ 10115 0
s 10573
= 10574 193
add0 10111
law 10576
refl 10572
law 10578
subst 10575 10571 10111 10577 10579
addS 10111 0
law 10581
subst 10551 10572 10569 10580 10582
refl 10549
law 10584
subst 10570 10549 10569 10583 10585
= 9913 193
= 9912 1
* 341 1
* 6713 5
= 10590 1
+ 55 9907
+ 342 718
= 10593 10315
refl 10592
law 10595
subst 10594 55 1 7101 10596
spec 6716 1 10290
subst 10591 10592 10111 10597 10598
= 9912 64
refl 10543
law 10601
subst 10600 193 341 9172 10602
subst 10588 10589 10111 10599 10603
refl 10544
law 10605
subst 10587 10543 10111 10604 10606
subst 10548 10569 10549 10586 10607
subst 10548 10549 10381 10568 10608
refl 10545
law 10610
subst 10547 10544 10381 10609 10611
* 1 9913
= 9914 10613
s 193
= 374 1
+ 341 51
+ 6713 51
= 10618 1
+ 51 9153
+ 51 9128
= 10621 341
refl 10620
law 10623
subst 10622 9153 341 9155 10624
spec 8563 51 9150
subst 10619 10620 10380 10625 10626
s 341
= 1 10618
+ 341 0
s 10630
+ 6713 0
s 10632
= 10633 193
add0 341
law 10635
refl 10631
law 10637
subst 10634 10630 341 10636 10638
addS 341 0
law 10640
subst 10619 10631 10628 10639 10641
refl 10617
law 10643
subst 10629 10617 10628 10642 10644
= 374 193
refl 10615
law 10647
subst 10646 193 341 9172 10648
subst 10616 10628 10617 10645 10649
subst 10616 10617 10380 10627 10650
* 10615 10544
refl 10652
law 10653
subst 10614 10615 10380 10651 10654
subst 9915 10545 10382 10612 10655
subst 9915 10382 9923 10542 10656
subst 9915 9923 9926 10379 10657
subst 9910 193 5 9911 10658
mp 9903 9904 10659
intro 10660
mp 9900 1256 10661
intro 10662
gen 10663
mp 196 9893 10664
intro 10665
dne 10666
intro 10667
gen 10668
mp 726 9891 10669
intro 10670
spec 198 1 1256
= 0 1
imp 10673 89
imp 662 10674
spec 189 0 1256
spec 10675 1 10676
mp 662 10677 1256
subst 1123 1 0 1256 8411
mp 10673 10678 10679
intro 10680
mp 192 10672 10681
intro 10682
gen 10683
mp 717 10671 10684
intro 10685
= 8 246
imp 10687 89
all 10688
imp 10689 89
imp 10690 701
imp 662 10691
all 10692
imp 10693 705
imp 10694 89
imp 10695 89
imp 662 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 713 10701
all 10702
= 8 0
imp 10704 89
all 10705
imp 10706 89
imp 10707 701
imp 662 10708
all 10709
imp 10710 200
imp 10711 89
imp 10712 89
imp 662 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
ind 713
= 59 168
imp 10720 89
all 10721
imp 10722 89
imp 10707 10723
imp 662 10724
all 10725
imp 102 89
imp 10726 10727
imp 10728 89
imp 10729 89
imp 445 10730
imp 10731 89
spec 10716 193 1256
mp 445 1256 9094
= 341 0
imp 10735 89
all 10736
imp 10737 89
spec 181 0 1256
imp 108 662
imp 658 10740
all 10741
spec 125 51 1256
spec 10742 1 10743
spec 10741 0 10744
mp 662 10745 1256
mp 10707 10746 1256
mp 10738 10739 10747
intro 10748
dne 10749
intro 10750
intro 10751
gen 10752
mp 10726 1256 10753
mp 102 10754 2581
intro 10755
mp 10729 10734 10756
intro 10757
mp 10732 10733 10758
intro 10759
mp 10718 10719 10760
= 8 223
imp 10762 89
all 10763
imp 10764 89
imp 10765 701
imp 662 10766
all 10767
imp 906 89
imp 10768 10769
imp 10770 89
imp 10771 89
imp 662 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
* 5 168
= 341 10778
imp 10779 89
all 10780
imp 10781 89
* 17 246
= 59 10783
imp 10784 89
all 10785
imp 10786 89
imp 10690 10787
imp 662 10788
all 10789
= 113 10778
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10790 10795
imp 10796 89
imp 10797 89
imp 10782 10798
imp 10799 89
spec 10775 10357 1256
= 341 168
imp 10802 89
all 10803
imp 10804 89
spec 669 1 1256
spec 668 6 10806
mp 662 10807 1256
spec 445 5 1256
mp 10805 10808 10809
mp 10782 1256 10810
= 1 168
imp 10812 89
= 70 112
imp 10814 89
all 10815
imp 10816 89
= 70 148
imp 10818 89
all 10819
imp 10820 89
imp 10817 10821
spec 682 1 1256
spec 681 5 10823
spec 10822 168 10824
imp 742 369
imp 662 10826
spec 10827 1 1256
mp 662 10828 1256
spec 684 17 8394
spec 209 168 8392
mp 10690 10831 1256
mp 10813 10832 1256
mp 263 10830 10833
mp 697 10829 10834
mp 701 10825 10835
mp 10787 1256 10836
intro 10837
= 64 10778
spec 10785 5 1256
= 8517 10783
subst 1123 1 168 1256 8411
* 1 246
= 251 10843
spec 66 168 1256
spec 10844 5 10845
subst 10841 168 1 10842 10846
mp 10839 10840 10847
intro 10848
mp 10787 1256 10849
intro 10850
mp 10813 10838 10851
intro 10852
dne 10853
intro 10854
intro 10855
gen 10856
mp 10790 1256 10857
= 8 10778
imp 10859 89
all 10860
imp 10861 89
spec 4959 1 4960
spec 6014 10357 10863
mp 121 10864 1256
spec 692 1 1256
spec 691 6 10866
mp 10805 10867 10809
mp 10862 10865 10868
mp 10794 10858 10869
intro 10870
mp 10797 10811 10871
intro 10872
mp 10800 10801 10873
intro 10874
intro 10875
mp 121 1256 1256
intro 10877
intro 10878
mp 706 1256 10879
intro 10880
dne 10881
mp 121 10876 10882
intro 10883
mp 704 1256 1256
intro 10885
intro 10886
mp 706 1256 10887
intro 10888
dne 10889
mp 704 10884 10890
intro 10891
mp 707 1256 1256
intro 10893
intro 10894
mp 709 1256 10895
intro 10896
dne 10897
mp 707 10892 10898
intro 10899
mp 709 1256 5131
intro 10901
dne 10902
mp 662 10900 10903
intro 10904
mp 710 10905 1256
mp 10777 1256 10906
intro 10907
gen 10908
mp 712 1256 10909
intro 10910
dne 10911
intro 10912
gen 10913
mp 10703 10761 10914
gen 10915
mp 715 10686 10916
intro 10917
+ 6550 1
= 10919 69
imp 10920 89
all 10921
imp 10922 89
= 25 6550
imp 10924 89
all 10925
imp 10926 89
= 113 7378
imp 10928 89
all 10929
imp 10930 89
+ 7378 1
= 10932 5
imp 10933 89
all 10934
imp 10935 89
imp 10936 121
imp 10931 10937
spec 6015 6547 6016
spec 10938 59 10939
= 5 6547
spec 1774 6547 1775
= 1 6550
refl 6547
law 10944
subst 10943 6547 5 6573 10945
mp 10941 10942 10946
mp 10927 10940 10947
= 10932 148
imp 10949 89
all 10950
imp 10951 89
imp 662 10952
imp 8205 10953
= 147 7389
imp 10955 89
all 10956
imp 10957 89
imp 108 10958
imp 2490 10959
all 10960
= 1425 112
imp 10962 89
all 10963
imp 10964 89
* 225 17
+ 10966 1
= 10967 148
imp 10968 89
all 10969
imp 10970 89
imp 108 10971
imp 10965 10972
all 10973
all 10974
spec 157 5 1256
spec 10975 5 10976
spec 10961 51 10977
spec 10954 1 10978
mp 5166 10979 5168
mp 662 10980 1256
mp 10923 10948 10981
intro 10982
gen 10983
gen 10984
mp 693 10918 10985
intro 10986
+ 2420 1
= 10988 9128
imp 10989 89
all 10990
imp 10991 89
= 2361 18
imp 10993 89
all 10994
imp 10995 89
imp 10996 2027
all 10997
spec 166 5 1256
spec 10998 1 10999
spec 164 51 11000
= 169 9128
imp 11002 89
all 11003
imp 11004 89
= 10988 168
imp 11006 89
all 11007
imp 11008 89
+ 2425 1
= 11010 246
imp 11011 89
all 11012
imp 11013 89
= 11010 5
imp 11015 89
all 11016
imp 11017 89
imp 2601 11018
imp 11014 11019
+ 2345 1
= 11021 17
imp 11022 89
all 11023
imp 11024 89
= 11021 5
imp 11026 89
all 11027
imp 11028 89
imp 108 11029
imp 11025 11030
all 11031
spec 125 9128 1256
spec 11032 6 11033
spec 11020 9153 11034
= 9128 6
imp 9131 11018
spec 110 9128 1256
spec 11037 6 11038
refl 6
law 11040
subst 10812 6 6713 9143 11041
subst 9131 6713 6 11042 9129
mp 11036 11039 11043
mp 11009 11035 11044
= 7 9128
imp 11046 89
all 11047
imp 11048 89
= 414 168
imp 11050 89
all 11051
imp 11052 89
imp 186 2601
imp 11053 11054
spec 5229 193 5230
spec 11055 9153 11056
mp 173 11057 1256
= 193 9153
spec 2610 9153 2611
subst 9156 9153 341 9155 9170
subst 2609 341 9153 11061 9172
mp 11059 11060 11062
mp 11049 11058 11063
mp 11005 11045 11064
mp 10992 11001 11065
intro 11066
gen 11067
gen 11068
mp 686 10987 11069
intro 11070
= 7042 727
imp 11072 89
all 11073
imp 11074 89
* 112 64
= 11076 69
spec 11073 64 1256
* 127 7195
= 11079 1
* 671 5
* 7389 17
= 11082 8517
refl 11081
law 11084
subst 11083 671 17 1256 11085
= 1 11082
spec 7894 1 7895
spec 7424 5 11088
subst 11087 11081 11076 11089 11085
subst 11080 11081 69 11086 11090
mp 11077 11078 11091
intro 11092
mp 11075 1256 11093
intro 11094
gen 11095
mp 674 1256 11096
intro 11097
dne 11098
intro 11099
gen 11100
gen 11101
gen 11102
mp 683 11071 11103
intro 11104
+ 8689 1
= 11106 69
imp 11107 89
all 11108
imp 11109 89
= 341 8689
imp 11111 89
all 11112
imp 11113 89
= 11106 5
imp 11115 89
all 11116
imp 11117 89
imp 11118 662
imp 11114 11119
spec 10742 8689 10743
spec 11120 59 11121
= 51 8689
= 51 1
imp 11124 662
spec 110 51 1256
spec 11125 8689 11126
= 1 8689
refl 8689
law 11129
subst 11128 8689 51 8704 11130
mp 11123 11127 11131
mp 11114 11122 11132
= 11106 148
imp 11134 89
all 11135
imp 11136 89
imp 662 11137
imp 844 11138
= 6072 7389
imp 11140 89
all 11141
imp 11142 89
imp 108 11143
imp 738 11144
all 11145
spec 6087 5 6088
spec 11146 51 11147
spec 11139 1 11148
mp 658 11149 1256
mp 662 11150 1256
mp 11110 11133 11151
intro 11152
intro 11153
gen 11154
gen 11155
mp 670 11105 11156
intro 11157
= 0 349
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 347 11163
imp 11164 89
imp 572 371
all 11166
= 0 384
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 382 11172
imp 11173 89
imp 11167 11174
imp 11167 89
= 0 398
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 397 11181
imp 11182 89
imp 11176 11183
imp 11184 89
imp 11175 11185
imp 11186 89
imp 5202 11187
imp 360 11188
all 11189
all 11190
imp 11165 89
imp 11191 11192
imp 11193 89
imp 11194 89
imp 11165 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
spec 651 0 1256
* 51 0
s 11202
= 341 11203
imp 11204 89
all 11205
imp 11206 89
* 1 11203
+ 11208 0
= 0 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11207 11214
imp 11215 89
* 168 0
s 11217
= 7 11218
imp 11219 89
all 11220
imp 11221 89
* 1 11218
+ 11223 5
= 0 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11222 11229
imp 11230 89
* 376 0
s 11232
= 375 11233
imp 11234 89
all 11235
imp 11236 89
* 1 11233
+ 11238 6
= 0 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11237 11244
imp 11245 89
imp 1042 11246
= 7 11233
imp 11248 89
all 11249
imp 11250 89
+ 11238 5
= 0 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11251 11257
imp 11258 89
imp 1043 11259
imp 11260 89
imp 11247 11261
imp 11262 89
imp 11231 11263
imp 360 11264
all 11265
all 11266
imp 11216 89
imp 11267 11268
imp 11269 89
imp 11270 89
imp 11216 11271
imp 11272 89
spec 11198 0 1256
+ 51 0
= 11275 11203
spec 11205 0 1256
= 11275 1
= 1 11203
= 11203 193
mul0 51
law 11281
refl 11203
law 11283
subst 11280 11202 0 11282 11284
subst 11279 11203 51 11285 11284
add0 51
law 11287
subst 11278 51 11203 11286 11288
mp 11276 11277 11289
intro 11290
mp 11207 1256 11291
* 0 11203
+ 11293 0
= 0 11294
spec 11211 0 1256
= 1 11294
= 11294 1
+ 0 0
add0 0
law 11300
= 11294 9158
= 11293 1
* 0 51
spec 49 51 1256
= 11293 48
refl 11293
law 11307
subst 11306 11203 51 11285 11308
subst 11303 11304 0 11305 11309
refl 11294
law 11311
subst 11302 11293 0 11310 11312
subst 11298 11299 0 11301 11313
subst 11297 11294 0 11314 11312
mp 11295 11296 11315
intro 11316
mp 11213 11292 11317
intro 11318
mp 11216 1256 11319
mp 11267 1256 5242
mp 11216 11321 11319
intro 11322
mp 11270 11320 11323
intro 11324
mp 11273 11274 11325
intro 11326
mp 11200 11201 11327
intro 11328
gen 11329
mp 654 11158 11330
intro 11331
imp 1120 104
imp 3053 11333
all 11334
all 11335
imp 623 11336
all 11337
imp 360 489
all 11339
all 11340
= 224 343
imp 11342 89
all 11343
imp 11344 89
+ 348 127
= 17 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 11345 11351
imp 11352 89
imp 11353 89
imp 11341 11354
imp 11355 89
imp 11356 89
imp 356 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11341 427
imp 11366 89
imp 11367 89
imp 356 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 104
imp 11365 11377
all 11378
all 11379
ind 623
imp 360 538
all 11382
all 11383
imp 11384 427
imp 11385 89
imp 11386 89
imp 356 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 191
spec 440 17 1256
spec 11396 1 11397
mp 11376 11398 1256
subst 1123 1 0 11399 8411
spec 11396 5 11397
mp 11365 11401 1256
subst 1773 0 1 11400 11402
intro 11403
intro 11404
gen 11405
gen 11406
mp 11380 11381 11407
= 17 193
imp 2964 11409
imp 3056 1773
imp 11411 89
imp 11410 11412
imp 11413 89
imp 11414 89
imp 1824 11415
imp 11416 89
imp 11417 89
all 11418
imp 629 370
imp 365 11420
all 11421
imp 11422 194
imp 11422 89
imp 11424 104
imp 11425 89
imp 11423 11426
imp 11427 89
imp 11428 89
imp 1874 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 2892 11434
imp 480 577
all 11436
imp 11437 194
imp 11437 89
imp 11439 104
imp 11440 89
imp 11438 11441
imp 11442 89
imp 11443 89
imp 1902 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 3069 11449
all 11450
spec 594 112 1256
spec 11451 17 11452
spec 11435 5 11453
mp 3053 11454 1256
imp 11422 11409
imp 11424 1773
imp 11457 89
imp 11456 11458
imp 11459 89
imp 11460 89
imp 1874 11461
imp 11462 89
imp 11463 89
all 11464
imp 3368 194
imp 3370 104
imp 11467 89
imp 11466 11468
imp 11469 89
imp 11470 89
imp 1509 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 2954 11476
imp 475 1333
all 11478
all 11479
imp 11480 509
imp 11481 89
imp 11482 89
imp 356 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 524 1392
all 11492
all 11493
imp 11494 557
imp 11495 89
imp 11496 89
imp 356 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 529 577
all 11506
imp 11507 194
imp 11507 89
imp 11509 104
imp 11510 89
imp 11508 11511
imp 11512 89
imp 11513 89
imp 11505 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11491 11519
all 11520
spec 594 127 1256
spec 11521 112 11522
spec 11477 5 11523
mp 2868 11524 1256
= 112 17
mp 11457 1256 1256
intro 11527
intro 11528
mp 11459 1256 11529
intro 11530
dne 11531
mp 11424 11532 1256
subst 6364 17 1 11533 6371
= 1447 1484
imp 11535 89
all 11536
imp 11537 89
+ 1489 225
= 17 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 11538 11544
imp 11545 89
imp 11546 89
imp 1481 11547
imp 11548 89
imp 11549 89
imp 356 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 1509 1773
imp 11558 11559
= 169 1269
imp 11561 89
all 11562
imp 11563 89
imp 11564 1392
all 11565
all 11566
* 2895 5
s 11568
= 224 11569
imp 11570 89
all 11571
imp 11572 89
* 1 11569
+ 11574 127
= 17 11575
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 11573 11580
imp 11581 89
imp 11582 89
imp 11567 11583
imp 11584 89
imp 11585 89
imp 356 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
= 414 11569
imp 11595 89
all 11596
imp 11597 89
+ 11574 112
= 17 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11598 11604
imp 11605 89
imp 11606 89
imp 11567 11607
imp 11608 89
imp 11609 89
imp 356 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 11618 104
imp 11594 11619
all 11620
spec 11621 5 1256
spec 11560 1 11622
mp 1850 11623 1256
mp 1874 11624 1256
subst 1773 1 17 11534 11625
= 112 6
imp 11422 11627
= 112 5
imp 11424 11629
imp 11630 89
imp 11628 11631
mp 11630 1256 1256
intro 11633
intro 11634
mp 11632 1256 11635
intro 11636
dne 11637
mp 11424 11638 1256
subst 5669 5 17 11626 11639
mp 11526 1256 11640
intro 11641
mp 11456 1256 1256
intro 11643
intro 11644
mp 11459 1256 11645
intro 11646
dne 11647
mp 11422 11648 1256
subst 6364 17 193 11649 6371
= 168 193
subst 11651 5 1 11625 11041
subst 9127 193 17 11650 11652
mp 11628 1256 1256
intro 11654
intro 11655
mp 11632 1256 11656
intro 11657
dne 11658
mp 11422 11659 1256
subst 5669 6 17 11653 11660
mp 11526 1256 11661
intro 11662
mp 11424 11642 11663
intro 11664
dne 11665
intro 11666
mp 11460 1256 1256
intro 11668
intro 11669
mp 11462 1256 11670
intro 11671
dne 11672
mp 11460 11667 11673
intro 11674
mp 1874 1256 1256
intro 11676
intro 11677
mp 11462 1256 11678
intro 11679
dne 11680
mp 1874 11675 11681
intro 11682
mp 11463 11683 1256
mp 11526 1256 11684
intro 11685
gen 11686
mp 11465 11525 11687
intro 11688
dne 11689
intro 11690
mp 11414 1256 1256
intro 11692
intro 11693
mp 11416 1256 11694
intro 11695
dne 11696
mp 11414 11691 11697
intro 11698
mp 1824 1256 1256
intro 11700
intro 11701
mp 11416 1256 11702
intro 11703
dne 11704
mp 1824 11699 11705
intro 11706
mp 11417 11707 1256
mp 37 1256 11708
intro 11709
gen 11710
mp 11419 11455 11711
intro 11712
dne 11713
intro 11714
intro 11715
gen 11716
gen 11717
intro 11718
gen 11719
mp 11338 11408 11720
gen 11721
mp 625 11332 11722
intro 11723
imp 11419 89
= 112 193
imp 11422 11726
= 112 1
imp 11424 11728
imp 11729 89
imp 11727 11730
imp 11731 89
imp 11732 89
imp 1874 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
s 9762
= 7 11739
imp 11740 89
all 11741
imp 11742 89
* 1 11739
+ 11744 5
= 112 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 11743 11750
imp 11751 89
imp 11752 89
all 11753
imp 3400 89
all 11755
imp 11756 89
all 11757
spec 468 5 1256
spec 11758 1 11759
spec 466 112 11760
= 127 193
imp 3368 11762
imp 3370 5669
imp 11764 89
imp 11763 11765
imp 11766 89
imp 11767 89
imp 1509 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
spec 11771 1 1256
= 127 349
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 347 11779
imp 11780 89
= 470 285
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 283 11786
imp 11787 89
= 470 384
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 382 11793
imp 11794 89
imp 1145 11795
= 470 398
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 397 11801
imp 11802 89
imp 1147 11803
imp 11804 89
imp 11796 11805
imp 11806 89
imp 11788 11807
imp 1203 11808
all 11809
all 11810
= 169 1208
imp 11812 89
all 11813
imp 11814 89
+ 1213 17
= 127 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11815 11821
imp 11822 89
imp 11823 89
imp 11811 11824
imp 11825 89
imp 11826 89
imp 11781 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
spec 1872 17 1256
= 341 3481
imp 11834 89
all 11835
imp 11836 89
+ 3486 0
= 112 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11837 11843
imp 11844 89
* 376 127
s 11846
= 375 11847
imp 11848 89
all 11849
imp 11850 89
* 1 11847
+ 11852 6
= 225 11853
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11851 11858
imp 11859 89
imp 531 11860
= 7 11847
imp 11862 89
all 11863
imp 11864 89
+ 11852 5
= 225 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11865 11871
imp 11872 89
imp 533 11873
imp 11874 89
imp 11861 11875
imp 11876 89
imp 1015 11877
imp 524 11878
all 11879
all 11880
imp 11881 11753
imp 11882 89
imp 11883 89
imp 11845 11884
imp 11885 89
spec 11830 5 1256
mp 11845 1256 1256
= 414 1482
imp 11889 89
all 11890
imp 11891 89
* 1049 225
s 11893
= 375 11894
imp 11895 89
all 11896
imp 11897 89
* 1 11894
+ 11899 6
= 470 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11898 11905
imp 11906 89
imp 2303 11907
= 7 11894
imp 11909 89
all 11910
imp 11911 89
+ 11899 5
= 470 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 11912 11918
imp 11919 89
imp 2305 11920
imp 11921 89
imp 11908 11922
imp 11923 89
imp 4504 11924
imp 11892 11925
* 376 470
s 11927
= 375 11928
imp 11929 89
all 11930
imp 11931 89
* 1 11928
+ 11933 6
= 361 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11932 11939
imp 11940 89
imp 1275 11941
= 7 11928
imp 11943 89
all 11944
imp 11945 89
+ 11933 5
= 361 11947
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
imp 11946 11952
imp 11953 89
imp 1277 11954
imp 11955 89
imp 11942 11956
imp 11957 89
imp 873 11958
imp 2899 11959
all 11960
spec 11961 5 1256
spec 11926 1 11962
= 2515 1085
imp 11964 89
all 11965
imp 11966 89
imp 4744 2601
imp 5010 11968
spec 5229 470 5230
spec 11969 471 11970
mp 524 11971 1256
spec 102 470 1256
mp 11967 11972 11973
mp 1089 11963 11974
mp 1015 11975 1256
intro 11976
intro 11977
gen 11978
gen 11979
mp 11881 1256 11980
mp 11752 11981 1256
intro 11982
mp 11883 11888 11983
intro 11984
mp 11886 11887 11985
intro 11986
mp 11832 11833 11987
intro 11988
mp 1874 1256 11989
* 1093 17
s 11991
= 375 11992
imp 11993 89
all 11994
imp 11995 89
* 1 11992
+ 11997 6
= 112 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11996 12003
imp 12004 89
= 224 11992
imp 12006 89
all 12007
imp 12008 89
+ 11997 127
= 112 12010
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 12009 12015
imp 12016 89
* 2841 112
s 12018
= 1447 12019
imp 12020 89
all 12021
imp 12022 89
* 1 12019
+ 12024 225
= 127 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12023 12030
imp 12031 89
= 7 12019
imp 12033 89
all 12034
imp 12035 89
+ 12024 5
= 127 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 12036 12042
imp 12043 89
imp 12044 5669
imp 12032 12045
* 2903 127
s 12047
= 169 12048
imp 12049 89
all 12050
imp 12051 89
* 1 12048
+ 12053 17
= 225 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12052 12059
imp 12060 89
= 7 12048
imp 12062 89
all 12063
imp 12064 89
+ 12053 5
= 225 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12065 12071
imp 12072 89
imp 12073 104
imp 12061 12074
all 12075
imp 4504 104
imp 4492 12077
all 12078
all 12079
= 361 314
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 312 12085
imp 12086 89
= 361 326
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 325 12092
imp 12093 89
imp 12094 104
imp 12087 12095
all 12096
all 12097
all 12098
spec 339 17 1256
spec 12099 5 12100
spec 12080 223 12101
spec 12076 112 12102
spec 12046 193 12103
mp 12017 12104 1256
imp 11422 12005
= 7 11992
imp 12107 89
all 12108
imp 12109 89
+ 11997 5
= 112 12111
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12110 12116
imp 12117 89
imp 11424 12118
imp 12119 89
imp 12106 12120
= 1447 226
imp 12122 89
all 12123
imp 12124 89
= 4283 471
imp 12126 89
all 12127
imp 12128 89
* 471 112
s 12130
= 7 12131
imp 12132 89
all 12133
imp 12134 89
* 1 12131
+ 12136 5
= 127 12137
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
imp 12135 12142
imp 12143 89
= 375 12019
imp 12145 89
all 12146
imp 12147 89
+ 12024 6
= 127 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 12148 12154
imp 12155 89
imp 3368 12156
imp 3370 12044
imp 12158 89
imp 12157 12159
imp 12160 89
imp 12144 12161
imp 12129 12162
imp 1089 11878
all 12164
spec 12165 127 1256
spec 12163 1 12166
spec 92 223 1256
mp 12125 12167 12168
mp 11752 12169 1256
mp 12106 1256 1256
intro 12171
intro 12172
mp 12121 12170 12173
intro 12174
dne 12175
mp 11422 12176 1256
mp 12005 12105 12177
intro 12178
mp 11727 1256 12179
spec 12046 1 12103
mp 12017 12181 1256
mp 12119 1256 1256
intro 12183
intro 12184
mp 12121 12170 12185
intro 12186
dne 12187
mp 11424 12188 1256
mp 12118 12182 12189
intro 12190
mp 11729 12180 12191
intro 12192
mp 11732 11990 12193
intro 12194
mp 11735 11774 12195
intro 12196
mp 11773 1256 12197
intro 12198
gen 12199
mp 11754 11761 12200
intro 12201
dne 12202
intro 12203
mp 508 1256 1256
intro 12205
intro 12206
mp 510 1256 12207
intro 12208
dne 12209
mp 508 12204 12210
intro 12211
mp 492 1256 1256
intro 12213
intro 12214
mp 510 1256 12215
intro 12216
dne 12217
mp 492 12212 12218
intro 12219
mp 511 1256 1256
intro 12221
intro 12222
mp 513 1256 12223
intro 12224
dne 12225
mp 511 12220 12226
intro 12227
mp 513 1256 4237
intro 12229
dne 12230
mp 356 12228 12231
intro 12232
mp 514 12233 1256
mp 11738 1256 12234
intro 12235
gen 12236
mp 516 1256 12237
intro 12238
dne 12239
mp 11725 1256 12240
intro 12241
gen 12242
mp 519 1256 12243
intro 12244
dne 12245
intro 12246
gen 12247
gen 12248
gen 12249
mp 595 11724 12250
intro 12251
imp 301 89
all 12253
+ 821 5
= 12255 17
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 325 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
* 193 5
spec 457 12266 1256
spec 12265 17 12267
imp 333 89
all 12269
imp 12270 89
spec 12269 1 1256
= 12255 225
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 325 12277
imp 12278 89
imp 12279 333
* 751 1
+ 12281 5
= 12282 470
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 3243 12287
imp 12288 89
imp 12289 3252
all 12290
= 294 361
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 283 12296
imp 12297 89
= 361 285
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 283 12303
imp 12304 89
imp 12298 12305
all 12306
all 12307
spec 462 112 1256
spec 12308 17 12309
spec 12291 5 12310
spec 12280 1 12311
mp 301 12312 1256
mp 292 12272 12313
intro 12314
mp 12271 1256 12315
intro 12316
gen 12317
mp 12254 12268 12318
intro 12319
dne 12320
gen 12321
gen 12322
gen 12323
mp 469 12252 12324
intro 12325
mp 283 1256 1256
intro 12327
intro 12328
mp 300 1256 12329
intro 12330
dne 12331
mp 283 1256 12332
mp 298 1256 1256
intro 12334
intro 12335
mp 300 1256 12336
intro 12337
dne 12338
spec 316 1 1256
= 225 1
+ 5953 17
= 12342 42
= 821 313
spec 66 279 1256
spec 12344 1 12345
refl 294
law 12347
subst 12343 293 284 12346 12348
= 1 12342
subst 12350 294 127 1256 12348
subst 12341 294 285 12349 12351
mp 286 12340 12352
intro 12353
mp 318 1256 12354
intro 12355
gen 12356
mp 297 12339 12357
intro 12358
dne 12359
mp 289 12333 12360
intro 12361
intro 12362
gen 12363
gen 12364
gen 12365
gen 12366
mp 463 12326 12367
intro 12368
= 264 168
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 263 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 456 12379
all 12380
= 7 168
imp 12382 89
all 12383
imp 12384 89
+ 9894 5
= 12386 0
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12385 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
ind 456
+ 58 0
= 12398 0
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 445 12403
imp 12404 89
spec 12394 0 1256
* 193 0
+ 12407 0
= 12408 0
spec 12400 0 1256
* 6 0
+ 12411 0
= 12412 1
mul0 193
law 12414
add0 12407
law 12416
subst 12413 12407 0 12415 12417
mp 12409 12410 12418
intro 12419
mp 12402 10734 12420
intro 12421
mp 12405 12406 12422
intro 12423
mp 12396 12397 12424
+ 234 5
= 12426 246
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 8183 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
mp 450 1256 1256
intro 12437
intro 12438
mp 452 1256 12439
intro 12440
dne 12441
+ 9300 5
= 12443 223
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 8270 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
= 6 246
imp 12454 89
= 3520 223
imp 12456 89
all 12457
imp 12458 89
+ 234 168
= 12460 246
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12459 12465
imp 12466 89
spec 12451 6 1256
imp 9127 89
= 1050 5
imp 12470 89
all 12471
imp 12472 89
imp 12469 12473
imp 2601 12474
spec 210 6 1256
spec 12475 246 12476
mp 5174 12477 1256
mp 12455 12478 1256
mp 12459 1256 12479
+ 251 6
= 12481 168
spec 12462 1 1256
+ 231 168
= 12484 1
s 264
+ 231 17
s 12487
= 12488 193
refl 12486
law 12490
subst 12489 264 17 1256 12491
addS 251 5
law 12493
subst 12485 12486 168 12492 12494
mp 12482 12483 12495
intro 12496
mp 12464 12480 12497
intro 12498
mp 12467 12468 12499
intro 12500
mp 12453 1256 12501
intro 12502
+ 234 0
= 12504 246
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 6061 12509
imp 12510 89
spec 12451 0 1256
spec 445 112 1256
mp 6061 1256 12513
* 246 193
+ 12515 0
= 12516 168
spec 12506 193 1256
* 223 6
+ 12519 0
= 12520 1
+ 251 246
+ 231 223
= 12523 1
+ 64 1
+ 64 168
= 12525 12526
= 1 223
subst 10812 6 246 1256 11041
refl 246
law 12530
subst 12528 246 6 12529 12531
+ 58 6
refl 12533
law 12534
subst 12527 6 246 12532 12535
subst 12524 12481 168 12495 12536
mulS 246 1
law 12538
add0 12515
law 12540
subst 12521 12515 12522 12539 12541
subst 12521 12522 168 12537 12542
mp 12517 12518 12543
intro 12544
mp 12508 12514 12545
intro 12546
mp 12511 12512 12547
intro 12548
mp 12453 1256 12549
intro 12550
mp 12455 12503 12551
intro 12552
dne 12553
mp 12453 1256 12554
intro 12555
gen 12556
mp 449 12442 12557
intro 12558
dne 12559
intro 12560
mp 263 1256 1256
intro 12562
intro 12563
mp 452 1256 12564
intro 12565
dne 12566
mp 263 12561 12567
mp 12436 1256 12568
intro 12569
gen 12570
mp 455 1256 12571
intro 12572
dne 12573
intro 12574
gen 12575
mp 12381 12425 12576
gen 12577
mp 458 12369 12578
intro 12579
imp 97 445
spec 175 0 1256
spec 12581 1 12582
mp 97 12583 8165
gen 12584
mp 446 12580 12585
intro 12586
= 5 0
= 17 0
= 224 3481
imp 12590 89
all 12591
imp 12592 89
+ 3486 127
= 112 12594
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 12593 12599
imp 12600 89
imp 3494 11728
imp 12601 12602
= 169 3443
imp 12604 89
all 12605
imp 12606 89
+ 3448 17
= 127 12608
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 12607 12613
imp 12614 89
= 7 3443
imp 12616 89
all 12617
imp 12618 89
+ 3448 5
= 127 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12619 12625
imp 12626 89
imp 12627 104
imp 12615 12628
all 12629
= 470 314
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 312 12635
imp 12636 89
= 470 326
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 325 12642
imp 12643 89
imp 12644 104
imp 12637 12645
all 12646
all 12647
all 12648
spec 339 5 1256
spec 12649 1 12650
spec 337 0 12651
spec 12630 17 12652
spec 12603 0 12653
mp 426 12654 1256
mp 356 12655 1256
intro 12656
mp 426 1256 1256
intro 12658
intro 12659
mp 428 1256 12660
intro 12661
dne 12662
mp 426 12657 12663
intro 12664
mp 413 1256 1256
intro 12666
intro 12667
mp 428 1256 12668
intro 12669
dne 12670
mp 413 12665 12671
intro 12672
mp 429 1256 1256
intro 12674
intro 12675
mp 431 1256 12676
intro 12677
dne 12678
mp 429 12673 12679
intro 12680
mp 431 1256 4237
intro 12682
dne 12683
mp 356 12681 12684
intro 12685
mp 432 12686 1256
mp 12589 1256 12687
intro 12688
gen 12689
mp 434 1256 12690
intro 12691
dne 12692
mp 12588 1256 12693
intro 12694
gen 12695
mp 437 1256 12696
intro 12697
dne 12698
intro 12699
gen 12700
gen 12701
mp 441 12587 12702
intro 12703
+ 821 17
= 12705 225
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 312 12710
imp 12711 89
+ 6113 112
= 12713 470
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 5934 12718
imp 12719 89
= 7 5286
imp 12721 89
all 12722
imp 12723 89
+ 6113 5
= 12725 470
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12724 12730
imp 12731 89
imp 12732 1773
imp 12720 12733
+ 6125 17
= 12735 361
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 5321 12740
imp 12741 89
= 7 5317
imp 12743 89
all 12744
imp 12745 89
+ 6125 5
= 12747 361
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12746 12752
imp 12753 89
imp 12754 104
imp 12742 12755
all 12756
= 252 476
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 250 12762
imp 12763 89
= 264 476
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 263 12769
imp 12770 89
imp 12771 104
imp 12764 12772
all 12773
all 12774
spec 276 127 1256
spec 12775 278 12776
spec 12757 5 12777
spec 12734 1 12778
+ 5291 5
= 470 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12724 12785
imp 12786 89
imp 12787 12732
+ 6147 5
= 12789 361
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
imp 864 12794
imp 12795 89
imp 873 12796
all 12797
= 476 285
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 283 12803
imp 12804 89
= 294 476
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
imp 283 12810
imp 12811 89
imp 12805 12812
all 12813
all 12814
spec 305 127 1256
spec 12815 112 12816
spec 12798 17 12817
spec 12788 5 12818
mp 321 12819 1256
mp 12712 12779 12820
spec 12788 1 12818
mp 333 12822 1256
mp 12279 12821 12823
intro 12824
intro 12825
gen 12826
gen 12827
gen 12828
gen 12829
gen 12830
mp 340 12704 12831
intro 12832
mp 291 1256 12329
intro 12834
dne 12835
mp 283 1256 12836
spec 12707 1 1256
= 12342 1
subst 12839 285 127 5871 12349
mp 295 12838 12840
intro 12841
mp 12709 1256 12842
intro 12843
gen 12844
mp 288 5861 12845
intro 12846
dne 12847
mp 298 12837 12848
intro 12849
intro 12850
gen 12851
gen 12852
gen 12853
gen 12854
mp 306 12833 12855
intro 12856
imp 236 89
all 12858
= 232 12487
= 2661 2421
= 127 112
imp 12861 12862
= 2350 13
= 225 5
imp 12864 12865
all 12866
spec 46 112 1256
spec 12867 17 12868
spec 12863 231 12869
+ 9762 127
= 12871 1
= 470 1
+ 9300 112
+ 9762 112
= 12874 12875
imp 697 1773
imp 121 12877
spec 214 5 1256
spec 12878 1 12879
= 414 226
imp 12881 89
all 12882
imp 12883 89
= 224 471
imp 12885 89
all 12886
imp 12887 89
+ 542 112
= 12889 470
+ 9300 127
= 12891 470
imp 12892 204
imp 12890 12893
imp 12888 12894
= 1447 1085
imp 12896 89
all 12897
imp 12898 89
+ 1207 127
= 12900 361
* 471 1
+ 12902 225
= 12903 361
imp 12904 204
imp 12901 12905
imp 12899 12906
all 12907
= 4283 1482
imp 12909 89
all 12910
imp 12911 89
+ 1448 225
= 12913 476
* 1085 1
+ 12915 17
= 12916 476
imp 12917 204
imp 12914 12918
imp 12912 12919
all 12920
all 12921
= 224 2895
imp 12923 89
all 12924
imp 12925 89
+ 1483 112
= 12927 525
* 1482 1
+ 12929 17
= 12930 525
imp 12931 204
imp 12928 12932
imp 12926 12933
all 12934
all 12935
all 12936
= 232 1139
= 235 1139
imp 12939 204
imp 12938 12940
imp 230 12941
all 12942
all 12943
all 12944
all 12945
spec 244 225 1256
spec 12946 127 12947
spec 12937 17 12948
spec 12922 112 12949
spec 12908 1 12950
spec 12895 5 12951
mp 12884 12952 1256
mp 236 12953 1256
mp 233 12954 1256
mp 108 12880 12955
= 1447 471
imp 12957 89
all 12958
imp 12959 89
= 12871 470
= 12874 470
imp 12962 697
imp 12961 12963
imp 12960 12964
= 4283 1085
imp 12966 89
all 12967
imp 12968 89
+ 1207 225
= 12970 361
+ 12902 127
= 12972 361
imp 12973 204
imp 12971 12974
imp 12969 12975
all 12976
= 3975 1482
imp 12978 89
all 12979
imp 12980 89
+ 1448 470
= 12982 476
imp 12983 12918
imp 12981 12984
all 12985
all 12986
spec 12937 112 12948
spec 12987 17 12988
spec 12977 5 12989
spec 12965 1 12990
mp 230 12991 1256
mp 233 12992 1256
mp 236 12993 1256
mp 204 12956 12994
subst 1955 5 1 12995 1957
subst 1123 1 5 12996 8411
refl 12487
law 12998
subst 12876 5 1 12997 12999
= 1 12889
refl 235
law 13002
subst 13001 235 225 1256 13003
subst 12873 235 12487 13000 13004
subst 12872 225 12487 13005 1256
mp 12860 12870 13006
mp 11526 1256 13007
intro 13008
gen 13009
mp 12859 1256 13010
intro 13011
dne 13012
mp 37 1256 13013
intro 13014
gen 13015
mp 255 1256 13016
intro 13017
dne 13018
intro 13019
mp 268 1256 1256
intro 13021
intro 13022
mp 270 1256 13023
intro 13024
dne 13025
mp 268 13020 13026
intro 13027
mp 270 1256 12564
intro 13029
dne 13030
mp 263 13028 13031
intro 13032
mp 271 13033 1256
intro 13034
mp 256 1256 1256
intro 13036
intro 13037
mp 258 1256 13038
intro 13039
dne 13040
mp 256 13035 13041
intro 13042
mp 250 1256 1256
intro 13044
intro 13045
mp 258 1256 13046
intro 13047
dne 13048
mp 250 13043 13049
intro 13050
mp 259 13051 1256
intro 13052
intro 13053
gen 13054
gen 13055
gen 13056
gen 13057
mp 277 12857 13058
intro 13059
s 12871
+ 13061 1
= 13062 12871
imp 13063 89
all 13064
imp 13065 89
spec 181 232 1256
+ 12889 1
= 13068 12871
imp 13069 89
all 13070
imp 13071 89
= 13062 12889
imp 13073 89
all 13074
imp 13075 89
+ 12130 225
s 13077
+ 13078 1
* 471 17
+ 13080 127
= 13079 13081
imp 13082 89
all 13083
imp 13084 89
+ 13081 1
= 13086 5
imp 13087 89
all 13088
imp 13089 89
= 13079 5
imp 13091 89
all 13092
imp 13093 89
imp 13090 13094
imp 13085 13095
* 1085 127
+ 13097 470
s 13098
+ 13099 1
= 13100 17
imp 13101 89
all 13102
imp 13103 89
= 13100 5
imp 13105 89
all 13106
imp 13107 89
imp 108 13108
imp 13104 13109
all 13110
s 232
spec 125 13112 1256
spec 13111 235 13113
spec 13096 232 13114
+ 9762 226
+ 13116 1
= 13117 12889
imp 13118 89
all 13119
imp 13120 89
= 13062 13116
imp 13122 89
all 13123
imp 13124 89
+ 12130 471
= 13079 13126
imp 13127 89
all 13128
imp 13129 89
+ 13126 1
= 13131 5
imp 13132 89
all 13133
imp 13134 89
imp 13135 13094
imp 13130 13136
spec 13111 12523 13113
spec 13137 235 13138
+ 9762 223
+ 13140 1
= 13141 13116
imp 13142 89
all 13143
imp 13144 89
= 13062 13140
imp 13146 89
all 13147
imp 13148 89
+ 12130 226
= 13079 13150
imp 13151 89
all 13152
imp 13153 89
+ 13150 1
= 13155 5
imp 13156 89
all 13157
imp 13158 89
imp 13159 13094
imp 13154 13160
+ 231 246
spec 13111 13162 13113
spec 13161 12523 13163
= 13112 13162
= 13061 1
imp 13166 13094
spec 110 13112 1256
spec 13167 13162 13168
= 1 13140
addS 231 112
law 13171
refl 13162
law 13173
subst 13170 13162 13112 13172 13174
mp 13165 13169 13175
mp 13149 13164 13176
+ 9762 1
= 13178 9762
imp 13179 89
all 13180
imp 13181 89
+ 12130 1
= 13183 12130
imp 13184 89
all 13185
imp 13186 89
= 1447 5
imp 13188 89
all 13189
imp 13190 89
+ 12130 5
= 13155 13192
imp 13193 89
all 13194
imp 13195 89
imp 13191 13196
imp 13187 13197
+ 13097 1
= 13199 13097
imp 13200 89
all 13201
imp 13202 89
+ 13097 17
+ 13204 1
+ 13097 5
= 13205 13206
imp 13207 89
all 13208
imp 13209 89
imp 108 13210
imp 13203 13211
all 13212
+ 4089 1
= 13214 112
imp 13215 89
all 13216
imp 13217 89
+ 4089 17
+ 13219 1
= 13220 135
imp 13221 89
all 13222
imp 13223 89
imp 108 13224
imp 13218 13225
all 13226
all 13227
spec 144 231 1256
spec 13228 231 13229
spec 13213 246 13230
spec 13198 223 13231
spec 92 231 1256
mp 13182 13232 13233
mp 230 13234 1256
mp 13145 13177 13235
mp 13125 13139 13236
+ 542 1
= 13238 12889
imp 13239 89
all 13240
imp 13241 89
= 13117 542
imp 13243 89
all 13244
imp 13245 89
= 13131 13080
imp 13247 89
all 13248
imp 13249 89
+ 13080 1
= 13251 5
imp 13252 89
all 13253
imp 13254 89
imp 13255 13135
imp 13250 13256
+ 13097 1085
+ 13258 1
= 13259 17
imp 13260 89
all 13261
imp 13262 89
= 13259 5
imp 13264 89
all 13265
imp 13266 89
imp 108 13267
imp 13263 13268
all 13269
spec 125 12523 1256
spec 13270 234 13271
spec 13257 235 13272
* 226 168
+ 13274 1
= 13275 542
imp 13276 89
all 13277
imp 13278 89
= 13117 13274
imp 13280 89
all 13281
imp 13282 89
* 471 246
= 13131 13284
imp 13285 89
all 13286
imp 13287 89
+ 13284 1
= 13289 5
imp 13290 89
all 13291
imp 13292 89
imp 13293 13135
imp 13288 13294
spec 13270 12519 13271
spec 13295 234 13296
= 12523 12519
= 13116 1
imp 13299 13135
spec 110 12523 1256
spec 13300 12519 13301
= 1 13274
mulS 223 5
law 13304
refl 12519
law 13306
subst 13303 12519 12523 13305 13307
mp 13298 13302 13308
mp 13283 13297 13309
= 13289 1207
imp 13311 89
all 13312
imp 13313 89
imp 2601 13314
imp 12129 13315
= 3975 1085
imp 13317 89
all 13318
imp 13319 89
* 1085 17
+ 13321 1
= 13322 1448
imp 13323 89
all 13324
imp 13325 89
imp 108 13326
imp 13320 13327
all 13328
= 3988 112
imp 13330 89
all 13331
imp 13332 89
* 1482 17
+ 13334 1
= 13335 148
imp 13336 89
all 13337
imp 13338 89
imp 108 13339
imp 13333 13340
all 13341
all 13342
spec 157 223 1256
spec 13343 223 13344
spec 13329 6 13345
spec 13316 1 13346
mp 12125 13347 12168
mp 186 13348 1256
mp 13279 13310 13349
mp 13246 13273 13350
= 235 235
spec 13240 17 1256
mp 13352 13353 13003
intro 13354
mp 13242 13351 13355
mp 13121 13237 13356
mp 13076 13115 13357
= 235 232
= 12889 1
imp 13360 13090
spec 110 235 1256
spec 13361 232 13362
= 1 12871
refl 232
law 13365
subst 13364 232 225 1256 13366
subst 13360 225 232 13367 1256
mp 13359 13363 13368
mp 13072 13358 13369
mp 13066 13067 13370
intro 13371
imp 204 89
spec 221 1 1256
spec 220 5 13374
mp 13373 13375 1256
mp 186 13372 13376
intro 13377
dne 13378
intro 13379
intro 13380
intro 13381
gen 13382
gen 13383
gen 13384
gen 13385
gen 13386
gen 13387
mp 245 13060 13388
intro 13389
imp 1123 89
spec 209 5 8392
imp 705 697
spec 206 5 1256
spec 13393 1 13394
mp 200 13395 1256
mp 204 13392 13396
subst 1123 1 5 1256 8411
mp 104 1776 13398
mp 108 1256 13399
intro 13400
mp 13391 13397 13401
intro 13402
gen 13403
gen 13404
mp 222 13390 13405
intro 13406
spec 5229 1 5230
spec 2603 5 13408
spec 3870 1 3871
mp 108 13410 1256
mp 187 13411 1256
mp 186 13409 13412
mp 204 13413 1256
mp 5211 5212 13414
intro 13415
dne 13416
intro 13417
intro 13418
gen 13419
gen 13420
mp 215 13407 13421
intro 13422
mp 192 10672 1256
= 224 112
imp 13425 89
all 13426
imp 13427 89
spec 13426 1 1256
+ 223 5
= 13430 1
= 1 133
refl 135
law 13433
subst 13432 135 17 1256 13434
subst 6364 17 135 13435 6371
= 13430 128
+ 51 2421
+ 112 193
+ 127 6
= 1 13440
= 13440 1
+ 127 6713
= 13443 1
+ 51 2360
= 13445 341
spec 2662 1 2663
refl 2336
law 13448
subst 13446 113 2421 13447 13449
spec 2670 1 2676
subst 13444 2336 13438 13450 13451
= 13440 128
refl 13439
law 13454
subst 13453 193 341 9172 13455
subst 13442 2335 13438 13452 13456
subst 13441 13439 13438 13457 13455
+ 2397 1
+ 2333 5
= 13460 1
+ 2333 1
= 13462 2669
spec 8564 112 8565
spec 13463 1 13464
subst 13461 2336 13438 13450 13465
= 13430 13
refl 414
law 13468
subst 13467 246 2397 7555 13469
subst 13431 13459 13438 13466 13470
subst 13431 13438 13439 13458 13471
subst 13437 193 5 9911 13472
subst 13431 135 17 13436 13473
mp 2594 13429 13474
intro 13475
mp 13428 1256 13476
intro 13477
gen 13478
mp 196 13424 13479
intro 13480
dne 13481
mp 2597 1256 13482
intro 13483
= 112 113
= 1 2429
refl 1762
law 13487
subst 13486 1762 17 1940 13488
subst 13485 0 1 10679 13489
subst 11728 25 5 1256 13490
mp 37 1256 13491
intro 13492
dne 13493
mp 2597 1256 13494
intro 13495
mp 192 13484 13496
intro 13497
dne 13498
mp 2597 1256 13499
intro 13500
gen 13501
mp 107 1256 13502
intro 13503
dne 13504
intro 13505
intro 13506
gen 13507
gen 13508
mp 211 13423 13509
intro 13510
imp 186 89
= 8 168
imp 13513 89
all 13514
imp 13515 89
imp 13512 13516
all 13517
imp 206 13518
all 13519
imp 97 89
imp 13521 10707
all 13522
ind 206
mp 97 1256 8165
intro 13525
dne 13526
intro 13527
gen 13528
mp 13523 13524 13529
= 25 246
imp 13531 89
all 13532
imp 13533 89
spec 174 17 2642
imp 10769 742
spec 13536 1 1256
= 224 6
imp 13538 89
all 13539
imp 13540 89
imp 906 13541
spec 175 17 1256
spec 13542 1 13543
mp 121 13544 1256
subst 5226 193 5 9911 13545
mp 2597 1256 13546
intro 13547
mp 705 13537 13548
mp 697 13535 13549
subst 10765 193 5 9911 13550
mp 13534 1256 13551
intro 13552
gen 13553
mp 196 13424 13554
intro 13555
dne 13556
mp 13516 1256 13557
intro 13558
spec 97 6 1256
subst 10690 0 1 10679 13560
mp 13516 1256 13561
intro 13562
mp 192 13559 13563
intro 13564
dne 13565
intro 13566
gen 13567
intro 13568
gen 13569
mp 13520 13530 13570
mp 207 13511 13571
intro 13572
= 193 0
imp 13574 89
= 6 193
imp 13576 89
all 13577
imp 13578 89
imp 13575 13579
imp 198 13580
all 13581
= 0 0
imp 13583 89
= 0 193
imp 13585 89
all 13586
imp 13587 89
imp 13584 13588
ind 198
refl 0
law 13591
mp 13583 1256 13592
intro 13593
dne 13594
intro 13595
mp 13589 13590 13596
spec 13577 1 1256
mp 2608 13598 2614
intro 13599
intro 13600
intro 13601
gen 13602
mp 13582 13597 13603
mp 199 13573 13604
intro 13605
mp 186 13409 1256
spec 109 5 1947
subst 1955 5 1 1256 1957
mp 1123 13608 13609
mp 204 13607 13610
mp 5211 5212 13611
intro 13612
intro 13613
gen 13614
gen 13615
mp 190 13606 13616
intro 13617
nz 1
law 13619
+ 5 193
= 13621 1945
+ 1 6
= 13623 9158
= 6 0
imp 13624 13625
+ 1 168
= 13627 13
= 168 5
imp 13628 13629
all 13630
spec 46 193 1256
spec 13631 0 13632
spec 13626 5 13633
+ 17 6
= 13635 1
subst 9112 5 1945 1954 1256
+ 17 6713
= 13638 1
+ 17 341
= 13640 9121
spec 6798 51 6799
spec 13641 1 13642
subst 13639 8021 9109 9119 13643
= 13635 25
refl 13621
law 13646
subst 13645 193 341 9172 13647
subst 13636 8020 9109 13644 13648
subst 13636 9109 7 9148 13649
subst 13636 7 1945 13637 13650
mp 13622 13634 13651
mp 13574 13620 13652
mp 89 1256 13653
intro 13654
gen 13655
mp 179 1256 13656
intro 13657
dne 13658
intro 13659
gen 13660
mp 182 13618 13661
intro 13662
spec 11051 1 1256
+ 246 5
= 13665 193
= 1 135
refl 25
law 13668
subst 13667 25 5 1256 13669
subst 1955 5 25 13670 1957
= 13665 1
+ 51 42
s 25
s 135
= 1 13675
= 13675 1
+ 42 51
+ 5 112
+ 13679 51
= 13680 1
+ 1 2395
spec 8022 17 8024
+ 1 2420
+ 5 2425
= 13685 8
refl 13684
law 13687
subst 13686 2420 2395 2424 13688
+ 13679 1
= 13690 6796
spec 22 17 6496
spec 13691 51 13692
subst 13681 13684 13682 13689 13693
subst 13681 13682 13673 13683 13694
s 42
= 1 13680
+ 42 0
s 13698
+ 13679 0
s 13700
= 13701 193
add0 42
law 13703
refl 13699
law 13705
subst 13702 13698 42 13704 13706
addS 42 0
law 13708
subst 13681 13699 13696 13707 13709
refl 13678
law 13711
subst 13697 13678 13696 13710 13712
= 13675 193
spec 2422 1 2423
refl 13674
law 13716
subst 13714 25 42 13715 13717
subst 13677 13696 13678 13713 13718
subst 13677 13678 13673 13695 13719
subst 13676 13674 13673 13720 13717
+ 2397 5
= 13722 1
+ 51 135
= 13724 341
refl 9121
law 13726
subst 13725 25 42 13715 13727
= 13459 2336
spec 8564 17 8565
spec 13729 1 13730
subst 13723 9121 13673 13728 13731
= 13665 13
refl 169
law 13734
subst 13733 168 2395 2441 13735
subst 13672 9120 13673 13732 13736
subst 13672 13673 13674 13721 13737
subst 13666 25 5 13671 13738
mp 170 13664 13739
intro 13740
mp 11053 1256 13741
intro 13742
gen 13743
mp 107 1256 13744
intro 13745
dne 13746
intro 13747
gen 13748
gen 13749
mp 176 13663 13750
intro 13751
spec 130 1 1256
+ 113 5
= 13754 18
= 2361 113
= 2360 112
imp 13756 13757
= 4659 8
= 1430 5
imp 13759 13760
all 13761
spec 40 113 1256
spec 13762 17 13763
spec 13758 5 13764
+ 2360 17
= 13766 1
+ 1 13679
+ 133 5
= 1 13769
= 13769 1
+ 2323 5
= 13772 1
+ 5 2421
spec 32 112 6814
+ 17 2360
= 13776 25
refl 6796
law 13778
subst 13777 113 2421 13447 13779
+ 2323 1
+ 17 128
= 13781 13782
spec 6453 112 6454
spec 13783 1 13784
subst 13773 6796 13774 13780 13785
subst 13773 13774 13768 13775 13786
= 13769 13
spec 2662 5 2663
refl 159
law 13790
subst 13788 135 13679 13789 13791
subst 13771 13690 13768 13787 13792
subst 13770 159 13768 13793 13791
+ 2421 5
+ 5 127
+ 13796 17
= 13797 1
+ 1 135
+ 5 133
= 13800 8
refl 13799
law 13802
subst 13801 135 13679 13789 13803
+ 13796 1
= 13805 2339
spec 22 112 6496
spec 13806 5 13807
subst 13798 13799 13768 13804 13808
= 13766 42
refl 13754
law 13811
subst 13810 113 2421 13447 13812
subst 13767 13795 13768 13809 13813
subst 13767 13768 159 13794 13814
subst 13767 159 18 1256 13815
mp 13755 13765 13816
mp 114 13753 13817
intro 13818
mp 132 1256 13819
intro 13820
gen 13821
mp 162 1256 13822
intro 13823
dne 13824
intro 13825
gen 13826
gen 13827
gen 13828
mp 167 13752 13829
intro 13830
* 225 112
+ 13832 1
= 13833 146
imp 13834 89
all 13835
imp 13836 89
* 470 127
+ 13838 1
= 13839 13832
imp 13840 89
all 13841
imp 13842 89
+ 7171 7042
+ 13832 13844
= 13845 146
spec 13841 13844 1256
+ 7196 64
+ 13838 13848
= 13849 7678
= 1 2505
refl 826
law 13852
subst 13851 826 127 1256 13853
subst 5868 127 826 13854 5870
* 2505 5
+ 7196 13856
+ 13838 13857
* 2505 1
= 13858 13859
= 1 2360
refl 113
law 13862
subst 13861 113 17 1256 13863
subst 6364 17 113 13864 6371
= 13858 1
+ 7171 7305
+ 6377 13867
+ 64 13868
* 826 113
* 2505 2360
= 1 13871
= 13871 1
+ 5 225
* 13874 2421
+ 17 470
* 13876 13796
= 13877 1
+ 64 7171
+ 6377 7305
+ 13879 13880
+ 7195 7196
* 127 470
+ 6396 13883
+ 13882 13884
= 13885 1
+ 7171 13880
+ 64 13887
+ 7196 13884
+ 7195 13889
= 13890 7214
+ 7196 6423
+ 6396 8549
= 13892 13893
spec 9581 6377 9582
spec 13894 7305 13895
refl 13888
law 13897
subst 13891 13887 13868 13896 13898
+ 13882 1
+ 7195 8549
= 13900 13901
spec 7325 7171 7326
spec 13902 13880 13903
subst 13886 13888 13869 13899 13904
* 5 2421
* 225 2421
+ 13906 13907
* 17 13796
* 470 13796
+ 13909 13910
= 13911 1
+ 13879 13907
+ 13882 13910
= 13914 13900
= 13910 1
+ 6710 13832
+ 7015 13838
= 13918 1
+ 6377 13832
+ 6396 13838
= 13921 6423
spec 7022 112 7023
refl 13920
law 13924
subst 13922 13832 7305 13923 13925
+ 1 13838
= 13918 13927
refl 13917
law 13929
subst 13928 6710 6377 7024 13930
subst 13919 13920 13880 13926 13931
* 470 8
+ 7015 7021
= 13933 13934
* 361 8
* 361 5
+ 13937 9725
= 13936 13938
all 13939
spec 74 225 1256
spec 13940 1 13941
spec 13935 112 13942
subst 13916 13917 13880 13932 13943
refl 13913
law 13945
subst 13915 13907 13880 13944 13946
+ 1 13910
= 13911 13948
= 13909 1
+ 59 7171
+ 69 7196
= 13952 9418
refl 13951
law 13954
subst 13953 59 64 8609 13955
spec 6564 1 6565
spec 72 112 13957
subst 13950 13951 13879 13956 13958
refl 13908
law 13960
subst 13949 13906 13879 13959 13961
subst 13912 13913 13881 13947 13962
* 13876 1
+ 70 7021
= 13964 13965
* 135 1
+ 671 59
= 13967 13968
all 13969
spec 80 5 1256
spec 13970 225 13971
spec 13966 2421 13972
subst 13878 13908 13881 13963 13973
subst 13878 13881 13869 13905 13974
* 13874 113
* 13876 2360
= 13977 13964
refl 13976
law 13979
subst 13978 113 2421 13447 13980
* 1 2360
= 13871 13982
spec 6657 5 6658
refl 13870
law 13985
subst 13983 826 13874 13984 13986
subst 13873 13976 13875 13981 13987
subst 13873 13875 13869 13975 13988
subst 13872 13870 13869 13989 13986
+ 6377 7171
+ 64 13991
+ 7305 13992
+ 6396 7196
+ 7195 13994
+ 13883 13995
= 13996 1
+ 7305 13991
+ 64 13998
+ 13883 13994
+ 7195 14000
= 14001 7214
= 14000 1
+ 7305 7171
+ 6377 14004
+ 13883 7196
+ 6396 14006
= 14007 6423
+ 13883 1
+ 1 13883
= 14009 14010
spec 15 7305 1256
spec 14011 7171 14012
refl 14005
law 14014
subst 14008 14004 13867 14013 14015
+ 13883 6423
+ 6396 14009
= 14017 14018
* 225 361
+ 14020 8
+ 14020 1
+ 5 14022
= 14021 14023
all 14024
spec 34 7305 1256
spec 14025 6377 14026
spec 14019 7171 14027
subst 14003 14005 13868 14016 14028
refl 13999
law 14030
subst 14002 13998 13868 14029 14031
+ 13883 7214
+ 7195 14009
= 14033 14034
spec 14025 64 14026
spec 14035 13991 14036
subst 13997 13999 13869 14032 14037
* 826 1
+ 7171 14039
+ 7305 14040
+ 13883 13857
= 14042 14009
= 13857 1
+ 64 6377
+ 7171 14045
+ 7195 6396
+ 7196 14047
= 14048 1
+ 7171 6377
+ 64 14050
+ 7196 6396
+ 7195 14052
= 14053 7214
spec 9419 6377 9420
refl 14051
law 14056
subst 14054 14050 13991 14055 14057
+ 7196 7214
= 14059 13901
spec 9581 64 9582
spec 14060 6377 14061
subst 14049 14051 13992 14058 14062
= 13857 8549
= 13856 1
* 13874 1
* 13876 5
= 14067 1
+ 59 6710
+ 69 7015
= 14070 1
+ 64 6710
+ 7195 7015
= 14073 7214
refl 14072
law 14075
subst 14074 6710 6377 7024 14076
= 14070 7028
refl 14069
law 14079
subst 14078 59 64 8609 14080
subst 14071 14072 14045 14077 14081
spec 13966 1 13972
subst 14068 14069 14045 14082 14083
= 13856 64
refl 14039
law 14086
subst 14085 826 13874 13984 14087
subst 14065 14066 14045 14084 14088
refl 14040
law 14090
subst 14064 14039 14045 14089 14091
subst 14044 14046 13992 14063 14092
refl 14041
law 14094
subst 14043 14040 13992 14093 14095
+ 1 13857
= 13858 14097
+ 13832 14040
refl 14099
law 14100
subst 14098 13832 7305 13923 14101
subst 13866 14041 13993 14096 14102
subst 13866 13993 13869 14038 14103
subst 13866 13869 13870 13990 14104
subst 13860 113 17 13865 14105
subst 13850 826 127 13855 14106
mp 13846 13847 14107
intro 14108
mp 13843 1256 14109
intro 14110
gen 14111
mp 116 1256 14112
intro 14113
dne 14114
mp 13837 1256 14115
intro 14116
gen 14117
mp 131 1256 14118
intro 14119
dne 14120
intro 14121
intro 14122
gen 14123
gen 14124
gen 14125
gen 14126
mp 158 13831 14127
intro 14128
+ 2325 1
= 14130 133
imp 14131 89
all 14132
imp 14133 89
+ 1156 1
= 14135 2325
imp 14136 89
all 14137
imp 14138 89
+ 2325 8
= 14140 133
spec 14137 8 1256
+ 1156 18
= 14143 2421
= 14143 2506
= 14143 1
+ 5 2330
+ 1 14147
+ 826 113
+ 2505 2360
= 1 14150
= 14150 1
+ 13874 2421
+ 13876 13796
= 14154 1
+ 1 2330
+ 5 14156
spec 32 2330 6814
+ 225 2421
+ 5 14159
+ 470 13796
+ 17 14161
= 14162 25
= 14161 1
+ 1 2325
+ 5 1156
= 14166 8
spec 6657 112 6658
refl 14165
law 14169
subst 14167 2325 2330 14168 14170
+ 361 8
+ 5 2515
= 14172 14173
all 14174
spec 34 225 1256
spec 14175 1 14176
spec 2412 112 14177
subst 14164 14165 14156 14171 14178
refl 14160
law 14180
subst 14163 14159 14156 14179 14181
+ 13876 1
+ 17 2410
= 14183 14184
spec 6453 225 6454
spec 14185 2421 14186
subst 14155 14160 14157 14182 14187
subst 14155 14157 14148 14158 14188
+ 13874 113
+ 13876 2360
= 14191 14183
refl 14190
law 14193
subst 14192 113 2421 13447 14194
+ 1 2360
= 14150 14196
refl 14149
law 14198
subst 14197 826 13874 13984 14199
subst 14152 14190 14153 14195 14200
subst 14152 14153 14148 14189 14201
subst 14151 14149 14148 14202 14199
+ 2330 13
+ 127 470
+ 14205 6505
= 14206 1
+ 1 13874
+ 112 14208
+ 5 13876
+ 127 14210
= 14211 1
+ 112 13874
+ 1 14213
+ 127 13876
+ 5 14215
= 14216 8
+ 127 25
= 14218 13782
spec 2674 5 2675
spec 14219 225 14220
refl 14214
law 14222
subst 14217 14213 14147 14221 14223
spec 2340 13874 6958
subst 14212 14214 14148 14224 14225
+ 225 13
+ 112 14227
+ 470 6505
+ 127 14229
= 14230 128
= 14229 1
+ 1 826
+ 5 2505
= 14234 8
refl 14233
law 14236
subst 14235 826 13874 13984 14237
spec 2412 5 14177
subst 14232 14233 14208 14238 14239
refl 14228
law 14241
subst 14231 14227 14208 14240 14242
+ 14205 1
+ 127 2410
= 14244 14245
+ 826 1
= 14247 2671
all 14248
spec 23 112 1256
spec 14249 225 14250
spec 14246 13 14251
subst 14207 14228 14209 14243 14252
subst 14207 14209 14148 14226 14253
+ 2330 8
+ 14205 18
= 14256 14244
refl 14255
law 14258
subst 14257 8 13 6756 14259
+ 1 18
= 14143 14261
refl 14140
law 14263
subst 14262 2325 2330 14168 14264
subst 14146 14255 14204 14260 14265
subst 14146 14204 14148 14254 14266
subst 14146 14148 14149 14203 14267
subst 14145 113 17 13865 14268
subst 14144 826 127 13855 14269
mp 14141 14142 14270
intro 14271
mp 14139 1256 14272
intro 14273
gen 14274
mp 116 1256 14275
intro 14276
dne 14277
mp 14134 1256 14278
intro 14279
gen 14280
mp 131 1256 14281
intro 14282
dne 14283
intro 14284
intro 14285
gen 14286
gen 14287
gen 14288
gen 14289
mp 145 14129 14290
intro 14291
= 2338 17
spec 10963 8 1256
+ 225 18
= 14295 1
= 14295 13
= 1 1430
subst 14298 2360 112 1256 4793
refl 112
law 14300
subst 8348 112 2360 14299 14301
+ 1 13796
+ 1430 5
= 1 14304
= 14304 1
+ 4963 5
= 14307 1
+ 5 2661
spec 32 127 6814
+ 17 826
= 14311 25
spec 2351 1 2352
refl 2339
law 14314
subst 14312 128 2661 14313 14315
+ 4963 1
+ 17 1425
= 14317 14318
spec 6453 127 6454
spec 14319 1 14320
subst 14308 2339 14309 14316 14321
subst 14308 14309 14303 14310 14322
= 14304 13
spec 2351 5 2352
refl 2361
law 14326
subst 14324 2360 13796 14325 14327
subst 14306 13805 14303 14323 14328
subst 14305 2361 14303 14329 14327
+ 127 13
+ 225 6505
= 14332 1
+ 5 1430
= 14334 8
refl 14196
law 14336
subst 14335 2360 13796 14325 14337
spec 2413 1 2414
spec 2673 5 14339
subst 14333 14196 14303 14338 14340
= 14295 1425
refl 2338
law 14343
subst 14342 8 13 6756 14344
subst 14296 14331 14303 14341 14345
subst 14296 14303 2361 14330 14346
subst 14297 2360 112 14302 14347
subst 14296 113 17 13865 14348
mp 14293 14294 14349
intro 14350
mp 10965 1256 14351
intro 14352
gen 14353
mp 116 1256 14354
intro 14355
dne 14356
mp 2027 1256 14357
intro 14358
gen 14359
mp 116 1256 14360
intro 14361
dne 14362
intro 14363
intro 14364
gen 14365
gen 14366
gen 14367
mp 126 14292 14368
intro 14369
= 1945 1
spec 106 0 1256
= 1762 1
subst 14373 5 1 1256 1951
mp 14371 14372 14374
intro 14375
intro 14376
gen 14377
gen 14378
mp 111 14370 14379
intro 14380
= 9153 193
spec 100 51 1256
subst 1121 193 341 9172 2614
subst 9157 341 193 14384 9155
mp 14382 14383 14385
intro 14386
gen 14387
mp 103 14381 14388
intro 14389
spec 95 1 1256
spec 3 1 1256
mp 3 14391 14392
intro 14393
gen 14394
mp 98 14390 14395
intro 14396
= 9158 1
spec 90 0 1256
mp 14398 14399 9162
intro 14400
gen 14401
mp 93 14397 14402
intro 14403
* 69 193
* 5 193
* 17 14406
= 14405 14407
imp 84 14408
all 14409
* 59 0
* 1 0
* 5 14412
= 14411 14413
ind 84
* 69 0
= 14416 1
* 5 0
* 17 0
= 14419 70
= 1 14418
mul0 1
law 14422
refl 14412
law 14424
subst 14421 14412 0 14423 14425
refl 14418
law 14427
subst 14420 0 14412 14426 14428
= 1 14419
mul0 5
law 14431
subst 14430 14418 0 14432 14428
subst 10673 14418 14413 14429 14433
mul0 59
law 14435
subst 14417 0 14413 14434 14436
mp 14414 14415 14437
* 727 6
= 14439 1
+ 82 69
* 727 5
+ 14442 727
= 14443 1
+ 83 69
+ 9833 727
= 14446 1
+ 59 5
* 17 14448
+ 69 17
* 112 14450
= 14451 671
* 17 6
= 1 14453
mulS 5 1
law 14455
refl 14406
law 14457
subst 14454 14406 14448 14456 14458
refl 14449
law 14460
subst 14452 14448 14406 14459 14461
= 1 14451
+ 69 1
* 112 14464
+ 9833 671
= 14465 14466
spec 7392 59 7393
spec 14467 5 14468
subst 14463 14449 14445 14469 14461
subst 14447 14449 14407 14462 14470
= 14443 8914
refl 14441
law 14473
subst 14472 82 83 1256 14474
subst 14444 14445 14407 14471 14475
mulS 69 1
law 14477
subst 14440 14441 14407 14476 14478
intro 14479
gen 14480
mp 14410 14438 14481
gen 14482
gen 14483
mp 87 14404 14484
intro 14485
* 1185 5
= 14487 1
* 1 18
* 5 1185
= 14490 1
+ 8517 64
+ 7171 7195
= 14493 1
+ 70 64
+ 148 7195
+ 148 1
= 14496 14497
spec 66 1 1256
spec 65 5 14499
refl 14495
law 14501
subst 14498 64 59 14500 14502
+ 1 7195
= 14493 14504
spec 65 17 14499
refl 14492
law 14507
subst 14505 8517 70 14506 14508
subst 14494 14495 77 14503 14509
* 5 113
+ 7171 59
= 14511 14512
spec 73 17 6601
spec 14513 5 14514
subst 14491 14492 77 14510 14515
* 1185 1
* 1 1185
= 14517 14518
spec 66 18 1256
spec 14519 1 14520
subst 14488 14489 77 14516 14521
gen 14522
gen 14523
gen 14524
mp 81 14486 14525
intro 14526
* 17 13621
* 17 193
+ 69 14529
= 14528 14530
imp 72 14531
all 14532
* 5 9158
+ 59 14418
= 14534 14535
ind 72
* 17 1945
= 14538 1
= 69 1
+ 59 0
+ 69 0
= 14542 14464
refl 14541
law 14544
subst 14543 0 14418 14433 14545
= 1 14542
add0 59
law 14548
subst 14547 14541 59 14549 14545
subst 14540 14541 14535 14546 14550
= 14538 70
refl 14534
law 14553
subst 14552 9158 1 9162 14554
subst 14539 59 14535 14551 14555
mp 14536 14537 14556
* 112 13635
= 14558 1
* 17 9
s 18
* 112 14561
= 14562 1
+ 68 17
* 112 18
+ 14565 112
= 14566 1
+ 71 17
+ 727 148
+ 14569 112
= 14570 1
+ 70 17
+ 69 14572
+ 148 112
+ 727 14574
+ 727 1
= 14575 14576
* 112 6
= 1 14578
mulS 17 1
law 14580
refl 14529
law 14582
subst 14579 14529 14572 14581 14583
refl 14573
law 14585
subst 14577 14572 14529 14584 14586
+ 14569 1
+ 727 14497
= 14588 14589
+ 7166 5
+ 14591 1
+ 7166 8
= 14592 14593
all 14594
spec 23 69 1256
spec 14595 70 14596
spec 14590 17 14597
subst 14571 14573 14530 14587 14598
= 14566 2421
refl 14564
law 14601
subst 14600 68 71 1256 14602
subst 14567 14568 14530 14599 14603
mulS 17 8
law 14605
subst 14563 14564 14530 14604 14606
= 14558 671
addS 5 1
law 14609
refl 14528
law 14611
subst 14608 13621 9 14610 14612
subst 14559 14560 14530 14607 14613
intro 14614
gen 14615
mp 14533 14557 14616
gen 14617
gen 14618
mp 75 14527 14619
intro 14620
= 14406 12266
imp 65 14622
all 14623
= 14412 48
ind 65
= 14418 1
* 0 5
= 1 14628
spec 49 1 1256
refl 48
law 14631
subst 14629 48 0 14630 14632
subst 14627 0 48 14633 14423
mp 14625 14626 14634
= 14453 1
= 14450 1
+ 64 5
* 6 17
= 1 14639
spec 62 1 1256
spec 61 5 14641
refl 12266
law 14643
subst 14640 12266 14638 14642 14644
= 14450 42
refl 14448
law 14647
subst 14646 59 64 1256 14648
subst 14637 14638 12266 14645 14649
subst 14636 14448 12266 14650 14456
intro 14651
gen 14652
mp 14624 14635 14653
gen 14654
mp 67 14621 14655
intro 14656
* 6 193
+ 14406 193
= 14658 14659
imp 61 14660
all 14661
+ 14412 0
= 12407 14663
ind 61
= 12411 1
+ 14418 0
= 1 14667
add0 14412
law 14669
refl 14663
law 14671
subst 14668 14663 14412 14670 14672
subst 10673 14412 14663 14673 14426
subst 14666 0 14663 14674 12415
mp 14664 14665 14675
* 168 6
= 14677 1
+ 9383 168
= 14679 1
+ 60 6
+ 69 5
+ 14682 168
= 14683 1
+ 60 5
s 14685
+ 14682 17
s 14687
= 14688 1
+ 14448 1
s 14690
+ 14450 5
s 14692
= 14693 1
+ 14448 193
+ 14450 6
= 14696 13623
refl 14695
law 14698
subst 14697 14448 14406 14459 14699
= 1 14696
addS 14448 1
law 14702
subst 14701 14695 14691 14703 14699
subst 14694 14695 14659 14700 14704
= 14688 193
+ 14682 1
+ 14464 5
= 14707 14708
+ 809 1
+ 14576 5
= 14710 14711
all 14712
spec 29 59 1256
spec 14713 1 14714
spec 14709 5 14715
refl 14686
law 14717
subst 14706 14685 14690 14716 14718
subst 14689 14691 14659 14705 14719
addS 60 5
law 14721
subst 14684 14686 14659 14720 14722
= 14679 13627
subst 14724 58 60 1256 12535
subst 14680 14681 14659 14723 14725
mulS 6 1
law 14727
subst 14678 12533 14659 14726 14728
intro 14729
gen 14730
mp 14662 14676 14731
gen 14732
mp 63 14657 14733
intro 14734
* 51 193
= 14736 193
imp 56 14737
all 14738
= 11202 0
ind 56
mp 14740 14741 11282
* 51 6
= 14743 1
+ 55 51
+ 342 51
= 14746 1
+ 55 0
s 14748
+ 342 0
s 14750
= 14751 1
s 55
= 343 193
refl 14753
law 14755
subst 14754 55 1 1256 14756
= 14751 193
add0 55
law 14759
refl 14749
law 14761
subst 14758 14748 55 14760 14762
subst 14752 14753 193 14757 14763
addS 55 0
law 14765
subst 14747 14749 193 14764 14766
mulS 51 1
law 14768
subst 14744 14745 193 14767 14769
intro 14770
gen 14771
mp 14739 14742 14772
mp 57 14735 14773
intro 14774
= 6547 1
+ 14412 1
+ 14418 5
= 14778 1
= 14778 13
refl 14777
law 14781
subst 14780 14412 0 14423 14782
subst 14779 2 1 14392 14783
mulS 1 0
law 14785
subst 14776 14777 1 14784 14786
gen 14787
mp 54 14775 14788
intro 14789
* 0 193
= 14791 0
imp 49 14792
all 14793
* 0 0
= 14795 0
ind 49
mul0 0
law 14798
mp 14796 14797 14799
* 0 6
= 14801 1
+ 48 0
+ 14628 0
= 14804 1
add0 48
law 14806
subst 14805 48 0 1256 14807
mulS 0 1
law 14809
subst 14802 14803 0 14808 14810
intro 14811
gen 14812
mp 14794 14800 14813
mp 50 14790 14814
intro 14815
= 113 25
imp 14817 11526
= 128 8
= 127 5
imp 14819 14820
all 14821
spec 40 17 1256
spec 14822 5 14823
spec 14818 1 14824
= 135 1
= 13679 1
spec 14 5 9154
subst 14827 13 8 14828 1256
subst 14826 42 8 14829 13715
mp 36 14825 14830
intro 14831
gen 14832
gen 14833
gen 14834
mp 47 14816 14835
intro 14836
+ 17 193
= 14838 13621
imp 14839 37
imp 38 14840
all 14841
= 1945 9158
imp 14843 104
ind 38
subst 14373 9158 1 9162 1256
subst 1773 1945 1 14846 1954
intro 14847
mp 14844 14845 14848
= 13674 9
inj 25 8
law 14851
+ 112 6
= 14853 1
subst 14854 13621 9 14610 1256
= 1 14853
addS 17 1
law 14857
refl 14838
law 14859
subst 14856 14838 13674 14858 14860
subst 13677 14838 9 14855 14861
mp 14850 14852 14862
mp 36 1256 14863
intro 14864
intro 14865
gen 14866
mp 14842 14849 14867
gen 14868
gen 14869
mp 41 14837 14870
intro 14871
+ 112 18
= 14873 1
+ 1185 5
= 14875 1
+ 6505 1
+ 2651 1
= 14878 7241
spec 6453 17 6454
spec 14879 1 14880
= 14875 13
spec 2422 5 2423
refl 19
law 14884
subst 14882 18 6505 14883 14885
subst 14876 14877 31 14881 14886
= 1 14875
+ 1185 1
= 14889 7240
spec 2363 5 2364
spec 14890 1 14891
subst 14888 19 20 14892 14885
subst 14874 19 31 14887 14893
gen 14894
gen 14895
gen 14896
mp 35 14872 14897
intro 14898
+ 17 13
+ 135 17
= 1 14901
spec 2363 1 2364
spec 6452 5 14903
refl 26
law 14905
subst 14902 26 14900 14904 14906
= 14873 113
refl 20
law 14909
subst 14908 8 13 6756 14910
subst 14874 14900 26 14907 14911
subst 14876 20 26 14912 14892
gen 14913
gen 14914
gen 14915
mp 30 14899 14916
intro 14917
+ 18 193
+ 17 13621
= 14919 14920
imp 21 14921
all 14922
+ 8 0
+ 5 9158
= 14924 14925
ind 21
+ 18 0
= 14928 1
= 18 25
refl 9158
law 14931
subst 1946 9158 1 9162 14932
refl 8
law 14934
subst 14930 1 9158 14933 14935
add0 8
law 14937
subst 14929 8 14925 14936 14938
mp 14926 14927 14939
+ 1185 6
= 14941 1
s 19
s 14875
= 14944 1
s 20
s 14873
= 14947 1
+ 17 9
+ 112 14561
= 14950 113
= 1 13635
subst 14952 13621 9 14610 13647
refl 14949
law 14954
subst 14951 9 13621 14953 14955
= 1 14950
addS 17 8
law 14958
subst 14957 14949 14946 14959 14955
subst 14948 14949 14920 14956 14960
= 14944 193
refl 14943
law 14963
subst 14962 19 20 1256 14964
subst 14945 14946 14920 14961 14965
addS 18 1
law 14967
subst 14942 14943 14920 14966 14968
intro 14969
gen 14970
mp 14923 14940 14971
gen 14972
gen 14973
mp 24 14918 14974
intro 14975
= 13621 9104
imp 14 14977
all 14978
= 9158 2
ind 14
+ 0 5
= 1 14982
refl 2
law 14984
subst 14983 2 1 14392 14985
subst 14371 1 2 14986 9162
mp 14980 14981 14987
= 14561 1
s 13
= 1 9107
spec 11 1 1256
spec 10 5 14992
subst 14991 9104 14990 14993 9174
= 14561 193
refl 9
law 14996
subst 14995 8 13 1256 14997
subst 14989 14990 9104 14994 14998
subst 13636 9 9104 14999 14610
intro 15000
gen 15001
mp 14979 14988 15002
gen 15003
mp 16 14976 15004
intro 15005
+ 6 193
s 13621
= 15007 15008
imp 10 15009
all 15010
+ 193 0
= 15012 9159
ind 10
+ 6 0
= 15015 1
subst 13576 1 9158 14933 2614
add0 193
law 15018
subst 15016 193 9159 15017 15019
mp 15013 15014 15020
+ 168 6
= 15022 1
s 7
s 9110
= 15025 1
s 9
s 14561
= 15028 193
refl 15027
law 15030
subst 15029 9 13621 14953 15031
= 15025 193
refl 15024
law 15034
subst 15033 7 9 1256 15035
subst 15026 15027 15008 15032 15036
addS 6 1
law 15038
subst 15023 15024 15008 15037 15039
intro 15040
gen 15041
mp 15011 15021 15042
gen 15043
mp 12 15006 15044
intro 15045
+ 0 193
= 15047 193
imp 3 15048
all 15049
= 11299 0
ind 3
mp 15051 15052 11301
+ 0 6
= 15054 1
s 2
s 14982
= 15057 193
refl 15056
law 15059
subst 15058 2 1 1256 15060
addS 0 1
law 15062
subst 15055 15056 193 15061 15063
intro 15064
gen 15065
mp 15050 15053 15066
mp 4 15046 15067"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
