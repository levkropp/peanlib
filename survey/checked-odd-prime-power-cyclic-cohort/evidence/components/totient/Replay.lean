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
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
* 5 3
v n2
s 13
= 12 14
imp 15 8
all 16
imp 17 8
= 3 1
imp 19 8
= 3 6
imp 20 21
imp 18 22
all 23
imp 24 8
imp 11 25
imp 26 8
+ 1 3
= 28 5
imp 29 8
all 30
imp 31 8
+ 6 3
= 33 14
imp 34 8
all 35
imp 36 8
* 1 5
s 38
= 4 39
imp 40 8
all 41
imp 42 8
* 3 39
+ 44 1
= 13 45
imp 46 8
all 47
imp 48 8
imp 49 8
imp 43 50
imp 51 8
+ 14 3
v n7
= 53 54
imp 55 8
all 56
imp 57 8
v n3
* 14 59
s 60
= 33 61
imp 62 8
all 63
imp 64 8
v n4
* 3 61
+ 67 5
= 66 68
imp 69 8
all 70
imp 71 8
imp 72 8
imp 65 73
imp 74 8
v n6
* 5 76
s 77
+ 78 3
s 14
* 80 59
s 81
= 79 82
imp 83 8
all 84
imp 85 8
* 3 82
+ 87 77
= 66 88
imp 89 8
all 90
imp 91 8
imp 92 8
imp 86 93
imp 94 8
imp 75 95
imp 58 96
all 97
all 98
s 59
+ 100 3
v n5
s 102
* 103 5
s 104
= 101 105
imp 106 8
all 107
imp 108 8
* 3 105
+ 110 59
= 13 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
imp 118 8
imp 99 119
imp 120 8
imp 121 8
imp 52 122
imp 123 8
imp 124 8
all 125
imp 126 8
imp 127 8
all 128
imp 129 8
s 66
* 131 5
+ 13 132
* 131 3
+ 1 134
= 133 135
imp 136 8
all 137
imp 138 8
imp 139 8
all 140
imp 141 8
imp 142 8
imp 130 143
imp 144 8
imp 145 8
all 146
imp 147 8
= 4 59
imp 149 8
all 150
imp 151 8
= 12 66
imp 153 8
all 154
imp 155 8
= 3 59
imp 20 157
imp 156 158
all 159
imp 160 8
imp 152 161
imp 162 8
* 59 3
= 164 102
imp 165 8
all 166
imp 167 8
= 13 0
= 5 0
imp 169 170
= 28 59
imp 172 8
all 173
imp 174 8
= 33 66
imp 176 8
all 177
imp 178 8
* 59 13
+ 180 3
= 181 102
imp 182 8
imp 179 183
imp 184 8
imp 185 8
all 186
imp 187 8
imp 175 188
imp 189 8
imp 171 190
imp 191 8
= 53 76
imp 193 8
all 194
imp 195 8
v n8
* 5 197
s 198
+ 199 3
= 200 82
imp 201 8
all 202
imp 203 8
+ 87 198
= 66 205
imp 206 8
all 207
imp 208 8
imp 209 8
imp 204 210
imp 211 8
imp 75 212
imp 196 213
all 214
all 215
s 132
= 101 217
imp 218 8
all 219
imp 220 8
* 3 217
+ 222 59
= 13 223
imp 224 8
all 225
imp 226 8
imp 227 8
imp 221 228
imp 229 8
imp 230 8
imp 216 231
imp 232 8
imp 233 8
imp 52 234
imp 235 8
imp 236 8
all 237
imp 238 8
imp 239 8
all 240
imp 241 8
s 76
* 243 5
+ 13 244
* 243 3
+ 1 246
= 245 247
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
imp 254 8
imp 242 255
imp 192 256
imp 168 257
imp 163 258
all 259
all 260
all 261
= 33 100
imp 263 8
all 264
imp 265 8
= 53 102
imp 267 8
all 268
imp 269 8
+ 66 246
= 245 271
imp 272 8
all 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
imp 242 279
imp 280 8
imp 281 8
imp 270 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 266 290
imp 32 291
all 292
imp 293 8
imp 262 294
imp 295 8
imp 296 8
imp 148 297
imp 298 8
imp 299 8
imp 37 300
imp 301 8
imp 302 8
imp 32 303
imp 304 8
imp 305 8
all 306
imp 307 8
imp 27 308
all 309
s 3
= 13 311
* 5 54
s 313
+ 314 3
= 315 82
imp 316 8
all 317
imp 318 8
+ 87 313
= 66 320
imp 321 8
all 322
imp 323 8
imp 324 8
imp 319 325
imp 326 8
imp 75 327
imp 196 328
all 329
all 330
imp 331 231
imp 332 8
imp 333 8
imp 52 334
imp 335 8
imp 336 8
all 337
imp 338 8
imp 339 8
all 340
imp 341 8
* 102 5
+ 13 343
* 102 3
+ 1 345
= 344 346
imp 347 8
all 348
imp 349 8
imp 350 8
all 351
imp 352 8
imp 353 8
imp 342 354
imp 355 8
imp 356 8
all 357
imp 358 8
= 164 66
imp 360 8
all 361
imp 362 8
= 181 66
imp 364 8
imp 179 365
imp 366 8
imp 367 8
all 368
imp 369 8
imp 175 370
imp 371 8
imp 171 372
imp 373 8
v n9
* 5 375
s 376
+ 377 3
= 378 82
imp 379 8
all 380
imp 381 8
+ 87 376
= 66 383
imp 384 8
all 385
imp 386 8
imp 387 8
imp 382 388
imp 389 8
imp 75 390
imp 196 391
all 392
all 393
imp 394 231
imp 395 8
imp 396 8
imp 52 397
imp 398 8
imp 399 8
all 400
imp 401 8
imp 402 8
all 403
imp 404 8
* 54 5
+ 13 406
* 54 3
+ 1 408
= 407 409
imp 410 8
all 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
imp 405 417
imp 374 418
imp 363 419
imp 163 420
all 421
all 422
all 423
imp 424 163
imp 359 425
imp 32 426
imp 312 427
all 428
all 429
all 430
imp 431 8
imp 310 432
imp 433 8
* 14 54
s 435
= 33 436
imp 437 8
all 438
imp 439 8
* 3 436
+ 441 5
= 197 442
imp 443 8
all 444
imp 445 8
imp 446 8
imp 440 447
imp 448 8
imp 449 75
imp 196 450
all 451
all 452
imp 453 8
imp 230 454
imp 455 8
imp 456 8
all 457
imp 458 8
imp 459 8
all 460
imp 461 8
all 462
all 463
all 464
all 465
= 12 102
imp 467 8
all 468
imp 469 8
imp 156 19
imp 470 471
all 472
= 28 39
imp 474 8
all 475
imp 476 8
+ 44 0
= 13 478
imp 479 8
all 480
imp 481 8
imp 482 8
imp 477 483
imp 484 8
= 53 197
imp 486 8
all 487
imp 488 8
= 12 375
imp 490 8
all 491
imp 492 8
= 12 59
imp 494 8
all 495
imp 496 8
imp 497 19
imp 493 498
all 499
s 6
+ 501 3
= 502 82
imp 503 8
all 504
imp 505 8
+ 87 6
= 66 507
imp 508 8
all 509
imp 510 8
imp 511 8
imp 506 512
imp 513 8
imp 500 514
imp 500 8
= 33 82
imp 517 8
all 518
imp 519 8
+ 87 5
= 66 521
imp 522 8
all 523
imp 524 8
imp 525 8
imp 520 526
imp 527 8
imp 516 528
imp 529 8
imp 515 530
imp 531 8
imp 75 532
imp 489 533
all 534
all 535
+ 131 3
s 244
= 537 538
imp 539 8
all 540
imp 541 8
* 3 538
+ 543 66
= 13 544
imp 545 8
all 546
imp 547 8
imp 548 8
imp 542 549
imp 550 8
imp 551 8
imp 536 552
imp 553 8
imp 554 8
imp 485 555
imp 556 8
imp 557 8
all 558
imp 559 8
imp 560 8
all 561
imp 562 8
imp 342 353
imp 563 564
imp 473 565
all 566
all 567
all 568
all 569
* 197 5
+ 66 571
* 197 3
+ 1 573
= 572 574
imp 575 8
all 576
imp 577 8
imp 578 8
all 579
imp 580 8
= 53 375
imp 582 8
all 583
imp 584 8
v n10
* 5 586
s 587
+ 588 3
= 589 82
imp 590 8
all 591
imp 592 8
+ 87 587
= 66 594
imp 595 8
all 596
imp 597 8
imp 598 8
imp 593 599
imp 600 8
imp 75 601
imp 585 602
all 603
all 604
+ 103 3
s 54
* 607 5
s 608
= 606 609
imp 610 8
all 611
imp 612 8
* 3 609
+ 614 102
= 13 615
imp 616 8
all 617
imp 618 8
imp 619 8
imp 613 620
imp 621 8
imp 622 8
imp 605 623
imp 624 8
imp 625 8
imp 52 626
imp 627 8
imp 628 8
all 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 489 602
all 635
all 636
imp 637 552
imp 638 8
imp 639 8
imp 52 640
imp 641 8
imp 642 8
all 643
imp 644 8
imp 645 8
all 646
imp 647 8
+ 197 375
= 53 649
imp 650 8
all 651
imp 652 8
imp 653 602
all 654
all 655
+ 76 54
s 657
* 658 5
s 659
= 101 660
imp 661 8
all 662
imp 663 8
* 3 660
+ 665 59
= 13 666
imp 667 8
all 668
imp 669 8
imp 670 8
imp 664 671
imp 672 8
imp 673 8
imp 656 674
imp 675 8
imp 676 8
imp 52 677
imp 678 8
imp 679 8
all 680
imp 681 8
imp 682 8
all 683
imp 684 8
+ 13 571
+ 59 573
= 686 687
imp 688 8
all 689
imp 690 8
imp 691 8
all 692
imp 693 8
imp 685 694
imp 648 695
imp 634 696
imp 581 697
all 698
all 699
all 700
all 701
all 702
all 703
all 704
+ 59 406
= 706 409
imp 707 8
all 708
imp 709 8
imp 710 8
all 711
imp 712 8
imp 489 391
all 714
all 715
imp 716 552
imp 717 8
imp 718 8
imp 52 719
imp 720 8
imp 721 8
all 722
imp 723 8
imp 724 8
all 725
imp 726 8
imp 58 391
all 728
all 729
imp 730 119
imp 731 8
imp 732 8
imp 52 733
imp 734 8
imp 735 8
all 736
imp 737 8
imp 738 8
all 739
imp 740 8
* 76 586
+ 375 742
= 53 743
imp 744 8
all 745
imp 746 8
v n11
* 5 748
s 749
+ 750 3
= 751 82
imp 752 8
all 753
imp 754 8
+ 87 749
= 66 756
imp 757 8
all 758
imp 759 8
imp 760 8
imp 755 761
imp 762 8
imp 75 763
imp 747 764
all 765
all 766
* 66 197
+ 54 768
s 769
* 770 5
s 771
= 101 772
imp 773 8
all 774
imp 775 8
* 3 772
+ 777 59
= 13 778
imp 779 8
all 780
imp 781 8
imp 782 8
imp 776 783
imp 784 8
imp 785 8
imp 767 786
imp 787 8
imp 788 8
imp 52 789
imp 790 8
imp 791 8
all 792
imp 793 8
imp 794 8
all 795
imp 796 8
* 375 5
+ 13 798
* 375 3
+ 66 800
= 799 801
imp 802 8
all 803
imp 804 8
imp 805 8
all 806
imp 807 8
imp 797 808
all 809
all 810
imp 741 811
imp 727 812
imp 713 813
all 814
all 815
all 816
all 817
all 818
all 819
= 12 197
imp 821 8
all 822
imp 823 8
imp 824 19
imp 493 825
all 826
v n12
= 53 828
imp 829 8
all 830
imp 831 8
v n13
= 12 833
imp 834 8
all 835
imp 836 8
imp 837 498
all 838
imp 839 514
imp 839 8
imp 841 528
imp 842 8
imp 840 843
imp 844 8
imp 75 845
imp 832 846
all 847
all 848
s 197
+ 850 3
s 586
* 852 5
s 853
= 851 854
imp 855 8
all 856
imp 857 8
* 3 854
+ 859 197
= 13 860
imp 861 8
all 862
imp 863 8
imp 864 8
imp 858 865
imp 866 8
imp 867 8
imp 849 868
imp 869 8
imp 870 8
imp 485 871
imp 872 8
imp 873 8
all 874
imp 875 8
imp 876 8
all 877
imp 878 8
= 102 0
= 59 66
imp 880 881
= 28 76
imp 883 8
all 884
imp 885 8
= 537 76
imp 887 8
all 888
imp 889 8
* 76 3
+ 891 66
= 892 102
imp 893 8
all 894
imp 895 8
imp 896 8
imp 890 897
imp 898 8
imp 886 899
imp 900 8
imp 882 901
imp 902 8
= 53 586
imp 904 8
all 905
imp 906 8
imp 907 764
all 908
all 909
* 850 5
s 911
= 606 912
imp 913 8
all 914
imp 915 8
* 3 912
+ 917 102
= 13 918
imp 919 8
all 920
imp 921 8
imp 922 8
imp 916 923
imp 924 8
imp 925 8
imp 910 926
imp 927 8
imp 928 8
imp 52 929
imp 930 8
imp 931 8
all 932
imp 933 8
imp 934 8
all 935
imp 936 8
imp 585 764
all 938
all 939
= 537 609
imp 941 8
all 942
imp 943 8
+ 614 66
= 13 945
imp 946 8
all 947
imp 948 8
imp 949 8
imp 944 950
imp 951 8
imp 952 8
imp 940 953
imp 954 8
imp 955 8
imp 52 956
imp 957 8
imp 958 8
all 959
imp 960 8
imp 961 8
all 962
imp 963 8
imp 489 764
all 965
all 966
= 101 538
imp 968 8
all 969
imp 970 8
+ 543 59
= 13 972
imp 973 8
all 974
imp 975 8
imp 976 8
imp 971 977
imp 978 8
imp 979 8
imp 967 980
imp 981 8
imp 982 8
imp 52 983
imp 984 8
imp 985 8
all 986
imp 987 8
imp 988 8
all 989
imp 990 8
+ 59 798
+ 13 800
= 992 993
imp 994 8
all 995
imp 996 8
imp 997 8
all 998
imp 999 8
imp 991 1000
imp 964 1001
imp 937 1002
imp 903 1003
imp 879 1004
imp 827 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
imp 1014 8
imp 820 1015
imp 1016 8
imp 1017 8
imp 705 1018
imp 1019 8
imp 1020 8
imp 570 1021
imp 1022 8
imp 1023 8
imp 466 1024
imp 1025 8
= 4 66
imp 1027 8
all 1028
imp 1029 8
= 3 66
imp 20 1031
imp 470 1032
all 1033
imp 1034 8
imp 1030 1035
imp 1036 8
s 2
+ 1038 3
= 1039 66
imp 1040 8
all 1041
imp 1042 8
imp 58 213
all 1044
all 1045
= 537 105
imp 1047 8
all 1048
imp 1049 8
+ 110 66
= 13 1051
imp 1052 8
all 1053
imp 1054 8
imp 1055 8
imp 1050 1056
imp 1057 8
imp 1058 8
imp 1046 1059
imp 1060 8
imp 1061 8
imp 52 1062
imp 1063 8
imp 1064 8
all 1065
imp 1066 8
imp 1067 8
all 1068
imp 1069 8
= 53 607
imp 1071 8
all 1072
imp 1073 8
imp 1074 213
all 1075
all 1076
s 103
* 1078 5
s 1079
= 101 1080
imp 1081 8
all 1082
imp 1083 8
* 3 1080
+ 1085 59
= 13 1086
imp 1087 8
all 1088
imp 1089 8
imp 1090 8
imp 1084 1091
imp 1092 8
imp 1093 8
imp 1077 1094
imp 1095 8
imp 1096 8
imp 52 1097
imp 1098 8
imp 1099 8
all 1100
imp 1101 8
imp 1102 8
all 1103
imp 1104 8
= 28 13
imp 1106 8
all 1107
imp 1108 8
* 5 852
s 1110
+ 1111 3
= 1112 82
imp 1113 8
all 1114
imp 1115 8
+ 87 1110
= 66 1117
imp 1118 8
all 1119
imp 1120 8
imp 1121 8
imp 1116 1122
imp 1123 8
imp 75 1124
imp 196 1125
all 1126
all 1127
imp 1128 231
imp 1129 8
imp 1130 8
imp 52 1131
imp 1132 8
imp 1133 8
all 1134
imp 1135 8
imp 1136 8
all 1137
imp 1138 8
* 66 5
+ 13 1140
* 66 3
+ 1 1142
= 1141 1143
imp 1144 8
all 1145
imp 1146 8
imp 1147 8
all 1148
imp 1149 8
imp 1150 8
imp 1139 1151
imp 1152 8
imp 1153 8
all 1154
imp 1155 8
= 164 5
imp 1157 8
all 1158
imp 1159 8
imp 1156 1160
imp 1160 1156
imp 1162 8
imp 1161 1163
imp 1164 8
all 1165
imp 1166 8
imp 1109 1167
imp 1168 8
imp 1105 1169
imp 1070 1170
imp 1043 1171
imp 1037 1172
all 1173
all 1174
all 1175
all 1176
imp 418 8
imp 1178 8
all 1179
imp 1180 8
* 13 3
= 1182 5
imp 1183 8
all 1184
imp 1185 8
imp 1181 1186
imp 1186 1181
imp 1188 8
imp 1187 1189
imp 1190 8
all 1191
imp 1192 8
imp 32 1193
imp 1194 8
imp 1195 8
all 1196
imp 1197 8
imp 359 1198
imp 32 1199
all 1200
all 1201
all 1202
imp 196 602
all 1204
all 1205
imp 1206 231
imp 1207 8
imp 1208 8
imp 52 1209
imp 1210 8
imp 1211 8
all 1212
imp 1213 8
imp 1214 8
all 1215
imp 1216 8
= 686 574
imp 1218 8
all 1219
imp 1220 8
imp 1221 8
all 1222
imp 1223 8
imp 1224 8
imp 1217 1225
imp 1226 8
imp 1227 8
all 1228
imp 1229 8
imp 1230 1160
imp 1160 1230
imp 1232 8
imp 1231 1233
imp 1234 8
all 1235
imp 1236 8
imp 1109 1237
imp 1238 8
imp 405 1225
imp 1240 8
imp 1241 8
all 1242
imp 1243 8
imp 1244 1186
imp 1186 1244
imp 1246 8
imp 1245 1247
imp 1248 8
all 1249
imp 1250 8
imp 32 1251
imp 1252 8
= 12 13
imp 1254 8
all 1255
imp 1256 8
imp 1257 19
imp 497 1258
all 1259
* 13 5
= 28 1261
imp 1262 8
all 1263
imp 1264 8
* 586 375
* 5 1266
s 1267
+ 1268 3
= 1269 82
imp 1270 8
all 1271
imp 1272 8
+ 87 1267
= 66 1274
imp 1275 8
all 1276
imp 1277 8
imp 1278 8
imp 1273 1279
imp 1280 8
imp 75 1281
imp 196 1282
all 1283
all 1284
imp 1285 231
imp 1286 8
imp 1287 8
imp 52 1288
imp 1289 8
imp 1290 8
all 1291
imp 1292 8
imp 1293 8
all 1294
imp 1295 8
imp 1296 1225
imp 1297 8
imp 1298 8
all 1299
imp 1300 8
* 180 3
= 1302 5
imp 1303 8
all 1304
imp 1305 8
imp 1301 1306
imp 1306 1301
imp 1308 8
imp 1307 1309
imp 1310 8
all 1311
imp 1312 8
imp 1265 1313
imp 1314 8
imp 1260 1315
imp 1253 1316
imp 1239 1317
all 1318
all 1319
all 1320
all 1321
all 1322
imp 342 417
imp 1324 8
imp 1325 8
all 1326
imp 1327 8
* 197 76
= 53 1329
imp 1330 8
all 1331
imp 1332 8
imp 1333 391
all 1334
all 1335
* 76 66
s 1337
* 1338 5
s 1339
= 101 1340
imp 1341 8
all 1342
imp 1343 8
* 3 1340
+ 1345 59
= 13 1346
imp 1347 8
all 1348
imp 1349 8
imp 1350 8
imp 1344 1351
imp 1352 8
imp 1353 8
imp 1336 1354
imp 1355 8
imp 1356 8
imp 52 1357
imp 1358 8
imp 1359 8
all 1360
imp 1361 8
imp 1362 8
all 1363
imp 1364 8
imp 1365 417
imp 1366 8
imp 1367 8
all 1368
imp 1369 8
imp 1328 1370
imp 1370 1328
imp 1372 8
imp 1371 1373
imp 1374 8
imp 1070 1375
all 1376
all 1377
all 1378
all 1379
all 1380
= 4 5
imp 1382 8
all 1383
imp 1384 8
= 3 5
imp 20 1386
imp 1257 1387
all 1388
imp 1389 8
imp 1385 1390
imp 1391 8
imp 1046 119
imp 1393 8
imp 1394 8
imp 52 1395
imp 1396 8
imp 1397 8
all 1398
imp 1399 8
imp 1400 8
all 1401
imp 1402 8
+ 5 3
= 1404 66
imp 1405 8
all 1406
imp 1407 8
= 59 3
imp 1217 1409
all 1410
imp 1411 8
imp 1408 1412
imp 1413 8
imp 1414 8
all 1415
imp 1416 8
imp 1186 1417
imp 1403 1418
all 1419
all 1420
all 1421
imp 1392 1422
all 1423
= 4 102
imp 1425 8
all 1426
imp 1427 8
= 12 76
imp 1429 8
all 1430
imp 1431 8
= 3 102
imp 20 1433
imp 1432 1434
all 1435
imp 1436 8
imp 1428 1437
imp 1438 8
= 53 850
imp 1440 8
all 1441
imp 1442 8
imp 1443 391
all 1444
all 1445
s 243
* 1447 5
s 1448
= 606 1449
imp 1450 8
all 1451
imp 1452 8
* 3 1449
+ 1454 102
= 13 1455
imp 1456 8
all 1457
imp 1458 8
imp 1459 8
imp 1453 1460
imp 1461 8
imp 1462 8
imp 1446 1463
imp 1464 8
imp 1465 8
imp 52 1466
imp 1467 8
imp 1468 8
all 1469
imp 1470 8
imp 1471 8
all 1472
imp 1473 8
= 3 13
imp 1475 8
imp 1476 1257
imp 497 1477
imp 727 1478
imp 1474 1479
imp 1439 1480
all 1481
all 1482
all 1483
all 1484
all 1485
imp 730 1059
imp 1487 8
imp 1488 8
imp 52 1489
imp 1490 8
imp 1491 8
all 1492
imp 1493 8
imp 1494 8
all 1495
imp 1496 8
= 59 12
= 345 5
imp 1499 8
all 1500
imp 1501 8
imp 1502 8
imp 1503 8
imp 1498 1504
imp 1505 8
imp 1506 8
imp 1497 1507
imp 1508 8
imp 1509 8
all 1510
imp 1511 8
imp 1512 8
all 1513
imp 1514 8
imp 1515 8
all 1516
imp 1517 8
imp 32 1518
all 1519
imp 1392 1520
all 1521
imp 1522 8
imp 1486 1523
imp 1524 8
imp 1525 8
imp 1424 1526
imp 1527 8
imp 1528 8
imp 1381 1529
imp 1530 8
imp 1531 8
imp 1323 1532
imp 1533 8
imp 1534 8
imp 1203 1535
imp 1536 8
* 5 850
s 1538
+ 1539 3
= 1540 82
imp 1541 8
all 1542
imp 1543 8
+ 87 1538
= 66 1545
imp 1546 8
all 1547
imp 1548 8
imp 1549 8
imp 1544 1550
imp 1551 8
imp 75 1552
imp 58 1553
all 1554
all 1555
imp 1556 1059
imp 1557 8
imp 1558 8
imp 52 1559
imp 1560 8
imp 1561 8
all 1562
imp 1563 8
imp 1564 8
all 1565
imp 1566 8
imp 1074 1553
all 1568
all 1569
imp 1570 1094
imp 1571 8
imp 1572 8
imp 52 1573
imp 1574 8
imp 1575 8
all 1576
imp 1577 8
imp 1578 8
all 1579
imp 1580 8
imp 1432 498
all 1582
imp 1583 514
imp 1583 8
imp 1585 528
imp 1586 8
imp 1584 1587
imp 1588 8
imp 75 1589
imp 270 1590
all 1591
all 1592
* 66 76
s 1594
+ 1595 3
* 100 5
s 1597
= 1596 1598
imp 1599 8
all 1600
imp 1601 8
* 3 1598
+ 1603 1594
= 13 1604
imp 1605 8
all 1606
imp 1607 8
imp 1608 8
imp 1602 1609
imp 1610 8
imp 1611 8
imp 1593 1612
imp 1613 8
imp 1614 8
imp 485 1615
imp 1616 8
imp 1617 8
all 1618
imp 1619 8
imp 1620 8
all 1621
imp 1622 8
imp 1581 1623
imp 1567 1624
all 1625
all 1626
all 1627
imp 27 1628
all 1629
* 76 5
+ 13 1631
+ 1 891
= 1632 1633
imp 1634 8
all 1635
imp 1636 8
imp 1637 8
all 1638
imp 1639 8
imp 1640 8
imp 1403 1641
imp 1642 8
imp 1643 8
all 1644
imp 1645 8
imp 192 1226
imp 168 1647
imp 163 1648
all 1649
all 1650
all 1651
= 33 13
imp 1653 8
all 1654
imp 1655 8
imp 242 1641
imp 1657 8
imp 1658 8
all 1659
imp 1660 8
imp 1661 8
imp 1656 1662
imp 32 1663
imp 1652 1664
imp 1646 1665
all 1666
all 1667
all 1668
all 1669
imp 716 980
imp 1671 8
imp 1672 8
imp 52 1673
imp 1674 8
imp 1675 8
all 1676
imp 1677 8
imp 1678 8
all 1679
imp 1680 8
imp 1681 417
imp 1682 8
imp 1683 8
all 1684
imp 1685 8
+ 13 3
= 1687 59
imp 1688 8
all 1689
imp 1690 8
imp 1432 1258
all 1692
imp 242 1693
imp 1691 1694
imp 1686 1695
all 1696
all 1697
all 1698
all 1699
all 1700
= 4 131
imp 1702 8
all 1703
imp 1704 8
= 12 103
imp 1706 8
all 1707
imp 1708 8
= 3 131
imp 20 1710
imp 1709 1711
all 1712
imp 1713 8
imp 1705 1714
imp 1715 8
= 1039 131
imp 1717 8
all 1718
imp 1719 8
* 59 102
= 28 1721
imp 1722 8
all 1723
imp 1724 8
* 1594 3
= 1726 5
imp 1727 8
all 1728
imp 1729 8
imp 359 1730
imp 1730 359
imp 1732 8
imp 1731 1733
imp 1734 8
all 1735
imp 1736 8
imp 1725 1737
imp 1738 8
imp 1739 8
all 1740
imp 1741 8
imp 1581 1742
imp 1567 1743
imp 1720 1744
imp 1716 1745
all 1746
all 1747
all 1748
all 1749
imp 1701 1750
imp 1670 1751
imp 1630 1752
imp 1537 1753
imp 1177 1754
imp 1026 1755
imp 434 1756"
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
s 51
+ 246 1
= 247 6
imp 248 89
all 249
imp 250 89
= 59 183
imp 252 89
all 253
imp 254 89
= 1 51
imp 256 89
= 1 6
imp 257 258
imp 255 259
all 260
imp 261 89
imp 251 262
imp 263 89
+ 51 1
= 265 5
imp 266 89
all 267
imp 268 89
= 7 183
imp 270 89
all 271
imp 272 89
* 51 5
s 274
= 247 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 51
= 17 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
v n7
= 184 289
imp 290 89
all 291
imp 292 89
* 183 127
s 294
= 7 295
imp 296 89
all 297
imp 298 89
* 1 295
+ 300 5
= 142 301
imp 302 89
all 303
imp 304 89
imp 305 89
imp 299 306
imp 307 89
v n6
* 5 309
s 310
+ 311 1
s 183
* 313 127
s 314
= 312 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 310
= 142 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
imp 308 328
imp 293 329
all 330
all 331
s 127
+ 333 1
v n5
s 335
* 336 5
s 337
= 334 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 127
= 17 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
imp 351 89
imp 332 352
imp 353 89
imp 354 89
imp 288 355
imp 356 89
imp 357 89
all 358
imp 359 89
imp 360 89
all 361
imp 362 89
s 142
* 364 5
+ 17 365
* 364 1
+ 51 367
= 366 368
imp 369 89
all 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 375 89
imp 363 376
imp 377 89
imp 378 89
all 379
imp 380 89
= 247 127
imp 382 89
all 383
imp 384 89
= 59 142
imp 386 89
all 387
imp 388 89
= 1 127
imp 257 390
imp 389 391
all 392
imp 393 89
imp 385 394
imp 395 89
* 127 1
= 397 335
imp 398 89
all 399
imp 400 89
= 17 0
= 5 0
imp 402 403
= 265 127
imp 405 89
all 406
imp 407 89
= 7 142
imp 409 89
all 410
imp 411 89
* 127 17
+ 413 1
= 414 335
imp 415 89
imp 412 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 408 421
imp 422 89
imp 404 423
imp 424 89
= 184 309
imp 426 89
all 427
imp 428 89
v n8
* 5 430
s 431
+ 432 1
= 433 315
imp 434 89
all 435
imp 436 89
+ 320 431
= 142 438
imp 439 89
all 440
imp 441 89
imp 442 89
imp 437 443
imp 444 89
imp 308 445
imp 429 446
all 447
all 448
s 365
= 334 450
imp 451 89
all 452
imp 453 89
* 1 450
+ 455 127
= 17 456
imp 457 89
all 458
imp 459 89
imp 460 89
imp 454 461
imp 462 89
imp 463 89
imp 449 464
imp 465 89
imp 466 89
imp 288 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
s 309
* 476 5
+ 17 477
* 476 1
+ 51 479
= 478 480
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 487 89
imp 475 488
imp 425 489
imp 401 490
imp 396 491
all 492
all 493
all 494
= 7 333
imp 496 89
all 497
imp 498 89
= 184 335
imp 500 89
all 501
imp 502 89
+ 142 479
= 478 504
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
imp 511 89
imp 475 512
imp 513 89
imp 514 89
imp 503 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 499 523
imp 269 524
all 525
imp 526 89
imp 495 527
imp 528 89
imp 529 89
imp 381 530
imp 531 89
imp 532 89
imp 273 533
imp 534 89
imp 535 89
imp 269 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 264 541
all 542
= 17 208
* 5 289
s 545
+ 546 1
= 547 315
imp 548 89
all 549
imp 550 89
+ 320 545
= 142 552
imp 553 89
all 554
imp 555 89
imp 556 89
imp 551 557
imp 558 89
imp 308 559
imp 429 560
all 561
all 562
imp 563 464
imp 564 89
imp 565 89
imp 288 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
* 335 5
+ 17 575
* 335 1
+ 51 577
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
imp 574 586
imp 587 89
imp 588 89
all 589
imp 590 89
= 397 142
imp 592 89
all 593
imp 594 89
= 414 142
imp 596 89
imp 412 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 408 602
imp 603 89
imp 404 604
imp 605 89
v n9
* 5 607
s 608
+ 609 1
= 610 315
imp 611 89
all 612
imp 613 89
+ 320 608
= 142 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 614 620
imp 621 89
imp 308 622
imp 429 623
all 624
all 625
imp 626 464
imp 627 89
imp 628 89
imp 288 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 89
all 635
imp 636 89
* 289 5
+ 17 638
* 289 1
+ 51 640
= 639 641
imp 642 89
all 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
imp 637 649
imp 606 650
imp 595 651
imp 396 652
all 653
all 654
all 655
imp 656 396
imp 591 657
imp 269 658
imp 544 659
all 660
all 661
all 662
imp 663 89
imp 543 664
imp 665 89
* 183 289
s 667
= 7 668
imp 669 89
all 670
imp 671 89
* 1 668
+ 673 5
= 430 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 672 679
imp 680 89
imp 681 308
imp 429 682
all 683
all 684
imp 685 89
imp 463 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
all 694
all 695
all 696
all 697
= 59 335
imp 699 89
all 700
imp 701 89
imp 389 256
imp 702 703
all 704
= 265 275
imp 706 89
all 707
imp 708 89
+ 280 0
= 17 710
imp 711 89
all 712
imp 713 89
imp 714 89
imp 709 715
imp 716 89
= 184 430
imp 718 89
all 719
imp 720 89
= 59 607
imp 722 89
all 723
imp 724 89
= 59 127
imp 726 89
all 727
imp 728 89
imp 729 256
imp 725 730
all 731
s 6
+ 733 1
= 734 315
imp 735 89
all 736
imp 737 89
+ 320 6
= 142 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 738 744
imp 745 89
imp 732 746
imp 732 89
= 7 315
imp 749 89
all 750
imp 751 89
+ 320 5
= 142 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 752 758
imp 759 89
imp 748 760
imp 761 89
imp 747 762
imp 763 89
imp 308 764
imp 721 765
all 766
all 767
+ 364 1
s 477
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 142
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
imp 783 89
imp 768 784
imp 785 89
imp 786 89
imp 717 787
imp 788 89
imp 789 89
all 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 574 585
imp 795 796
imp 705 797
all 798
all 799
all 800
all 801
* 430 5
+ 142 803
* 430 1
+ 51 805
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
= 184 607
imp 814 89
all 815
imp 816 89
v n10
* 5 818
s 819
+ 820 1
= 821 315
imp 822 89
all 823
imp 824 89
+ 320 819
= 142 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 825 831
imp 832 89
imp 308 833
imp 817 834
all 835
all 836
+ 336 1
s 289
* 839 5
s 840
= 838 841
imp 842 89
all 843
imp 844 89
* 1 841
+ 846 335
= 17 847
imp 848 89
all 849
imp 850 89
imp 851 89
imp 845 852
imp 853 89
imp 854 89
imp 837 855
imp 856 89
imp 857 89
imp 288 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 721 834
all 867
all 868
imp 869 784
imp 870 89
imp 871 89
imp 288 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
+ 430 607
= 184 881
imp 882 89
all 883
imp 884 89
imp 885 834
all 886
all 887
+ 309 289
s 889
* 890 5
s 891
= 334 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 127
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
imp 905 89
imp 888 906
imp 907 89
imp 908 89
imp 288 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
+ 17 803
+ 127 805
= 918 919
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 917 926
imp 880 927
imp 866 928
imp 813 929
all 930
all 931
all 932
all 933
all 934
all 935
all 936
+ 127 638
= 938 641
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 721 623
all 946
all 947
imp 948 784
imp 949 89
imp 950 89
imp 288 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 293 623
all 960
all 961
imp 962 352
imp 963 89
imp 964 89
imp 288 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
* 309 818
+ 607 974
= 184 975
imp 976 89
all 977
imp 978 89
v n11
* 5 980
s 981
+ 982 1
= 983 315
imp 984 89
all 985
imp 986 89
+ 320 981
= 142 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 308 995
imp 979 996
all 997
all 998
* 142 430
+ 289 1000
s 1001
* 1002 5
s 1003
= 334 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 127
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 999 1018
imp 1019 89
imp 1020 89
imp 288 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 607 5
+ 17 1030
* 607 1
+ 142 1032
= 1031 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1029 1040
all 1041
all 1042
imp 973 1043
imp 959 1044
imp 945 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
= 59 430
imp 1053 89
all 1054
imp 1055 89
imp 1056 256
imp 725 1057
all 1058
v n12
= 184 1060
imp 1061 89
all 1062
imp 1063 89
v n13
= 59 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 730
all 1070
imp 1071 746
imp 1071 89
imp 1073 760
imp 1074 89
imp 1072 1075
imp 1076 89
imp 308 1077
imp 1064 1078
all 1079
all 1080
s 430
+ 1082 1
s 818
* 1084 5
s 1085
= 1083 1086
imp 1087 89
all 1088
imp 1089 89
* 1 1086
+ 1091 430
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
imp 1099 89
imp 1081 1100
imp 1101 89
imp 1102 89
imp 717 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
= 335 0
= 127 142
imp 1112 1113
= 265 309
imp 1115 89
all 1116
imp 1117 89
= 769 309
imp 1119 89
all 1120
imp 1121 89
* 309 1
+ 1123 142
= 1124 335
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1118 1131
imp 1132 89
imp 1114 1133
imp 1134 89
= 184 818
imp 1136 89
all 1137
imp 1138 89
imp 1139 996
all 1140
all 1141
* 1082 5
s 1143
= 838 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 335
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1142 1158
imp 1159 89
imp 1160 89
imp 288 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 817 996
all 1170
all 1171
= 769 841
imp 1173 89
all 1174
imp 1175 89
+ 846 142
= 17 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1176 1182
imp 1183 89
imp 1184 89
imp 1172 1185
imp 1186 89
imp 1187 89
imp 288 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 721 996
all 1197
all 1198
= 334 770
imp 1200 89
all 1201
imp 1202 89
+ 775 127
= 17 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1203 1209
imp 1210 89
imp 1211 89
imp 1199 1212
imp 1213 89
imp 1214 89
imp 288 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
+ 127 1030
+ 17 1032
= 1224 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1223 1232
imp 1196 1233
imp 1169 1234
imp 1135 1235
imp 1111 1236
imp 1059 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
all 1244
all 1245
imp 1246 89
imp 1052 1247
imp 1248 89
imp 1249 89
imp 937 1250
imp 1251 89
imp 1252 89
imp 802 1253
imp 1254 89
imp 1255 89
imp 698 1256
imp 1257 89
= 247 142
imp 1259 89
all 1260
imp 1261 89
= 1 142
imp 257 1263
imp 702 1264
all 1265
imp 1266 89
imp 1262 1267
imp 1268 89
s 246
+ 1270 1
= 1271 142
imp 1272 89
all 1273
imp 1274 89
imp 293 446
all 1276
all 1277
= 769 338
imp 1279 89
all 1280
imp 1281 89
+ 343 142
= 17 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1278 1291
imp 1292 89
imp 1293 89
imp 288 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 184 839
imp 1303 89
all 1304
imp 1305 89
imp 1306 446
all 1307
all 1308
s 336
* 1310 5
s 1311
= 334 1312
imp 1313 89
all 1314
imp 1315 89
* 1 1312
+ 1317 127
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1316 1323
imp 1324 89
imp 1325 89
imp 1309 1326
imp 1327 89
imp 1328 89
imp 288 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
= 265 17
imp 1338 89
all 1339
imp 1340 89
* 5 1084
s 1342
+ 1343 1
= 1344 315
imp 1345 89
all 1346
imp 1347 89
+ 320 1342
= 142 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 308 1356
imp 429 1357
all 1358
all 1359
imp 1360 464
imp 1361 89
imp 1362 89
imp 288 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
* 142 5
+ 17 1372
* 142 1
+ 51 1374
= 1373 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1371 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
= 397 5
imp 1389 89
all 1390
imp 1391 89
imp 1388 1392
imp 1392 1388
imp 1394 89
imp 1393 1395
imp 1396 89
all 1397
imp 1398 89
imp 1341 1399
imp 1400 89
imp 1337 1401
imp 1302 1402
imp 1275 1403
imp 1269 1404
all 1405
all 1406
all 1407
all 1408
imp 650 89
imp 1410 89
all 1411
imp 1412 89
= 70 5
imp 1414 89
all 1415
imp 1416 89
imp 1413 1417
imp 1417 1413
imp 1419 89
imp 1418 1420
imp 1421 89
all 1422
imp 1423 89
imp 269 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 591 1429
imp 269 1430
all 1431
all 1432
all 1433
imp 429 834
all 1435
all 1436
imp 1437 464
imp 1438 89
imp 1439 89
imp 288 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
= 918 806
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1448 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 1392
imp 1392 1461
imp 1463 89
imp 1462 1464
imp 1465 89
all 1466
imp 1467 89
imp 1341 1468
imp 1469 89
imp 637 1456
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 1417
imp 1417 1475
imp 1477 89
imp 1476 1478
imp 1479 89
all 1480
imp 1481 89
imp 269 1482
imp 1483 89
= 59 17
imp 1485 89
all 1486
imp 1487 89
imp 1488 256
imp 729 1489
all 1490
= 265 69
imp 1492 89
all 1493
imp 1494 89
* 818 607
* 5 1496
s 1497
+ 1498 1
= 1499 315
imp 1500 89
all 1501
imp 1502 89
+ 320 1497
= 142 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 308 1511
imp 429 1512
all 1513
all 1514
imp 1515 464
imp 1516 89
imp 1517 89
imp 288 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 1456
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
* 413 1
= 1532 5
imp 1533 89
all 1534
imp 1535 89
imp 1531 1536
imp 1536 1531
imp 1538 89
imp 1537 1539
imp 1540 89
all 1541
imp 1542 89
imp 1495 1543
imp 1544 89
imp 1491 1545
imp 1484 1546
imp 1470 1547
all 1548
all 1549
all 1550
all 1551
all 1552
imp 574 649
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
* 430 309
= 184 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 623
all 1564
all 1565
* 309 142
s 1567
* 1568 5
s 1569
= 334 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 127
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
imp 1583 89
imp 1566 1584
imp 1585 89
imp 1586 89
imp 288 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 649
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1558 1600
imp 1600 1558
imp 1602 89
imp 1601 1603
imp 1604 89
imp 1302 1605
all 1606
all 1607
all 1608
all 1609
all 1610
= 247 5
imp 1612 89
all 1613
imp 1614 89
= 1 5
imp 257 1616
imp 1488 1617
all 1618
imp 1619 89
imp 1615 1620
imp 1621 89
imp 1278 352
imp 1623 89
imp 1624 89
imp 288 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 8 142
imp 1634 89
all 1635
imp 1636 89
= 127 1
imp 1448 1638
all 1639
imp 1640 89
imp 1637 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1417 1646
imp 1633 1647
all 1648
all 1649
all 1650
imp 1622 1651
all 1652
= 247 335
imp 1654 89
all 1655
imp 1656 89
= 59 309
imp 1658 89
all 1659
imp 1660 89
= 1 335
imp 257 1662
imp 1661 1663
all 1664
imp 1665 89
imp 1657 1666
imp 1667 89
= 184 1082
imp 1669 89
all 1670
imp 1671 89
imp 1672 623
all 1673
all 1674
s 476
* 1676 5
s 1677
= 838 1678
imp 1679 89
all 1680
imp 1681 89
* 1 1678
+ 1683 335
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
imp 1691 89
imp 1675 1692
imp 1693 89
imp 1694 89
imp 288 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
= 1 17
imp 1704 89
imp 1705 1488
imp 729 1706
imp 959 1707
imp 1703 1708
imp 1668 1709
all 1710
all 1711
all 1712
all 1713
all 1714
imp 962 1291
imp 1716 89
imp 1717 89
imp 288 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
= 127 59
= 577 5
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1726 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 269 1747
all 1748
imp 1622 1749
all 1750
imp 1751 89
imp 1715 1752
imp 1753 89
imp 1754 89
imp 1653 1755
imp 1756 89
imp 1757 89
imp 1611 1758
imp 1759 89
imp 1760 89
imp 1553 1761
imp 1762 89
imp 1763 89
imp 1434 1764
imp 1765 89
* 5 1082
s 1767
+ 1768 1
= 1769 315
imp 1770 89
all 1771
imp 1772 89
+ 320 1767
= 142 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1773 1779
imp 1780 89
imp 308 1781
imp 293 1782
all 1783
all 1784
imp 1785 1291
imp 1786 89
imp 1787 89
imp 288 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1306 1782
all 1797
all 1798
imp 1799 1326
imp 1800 89
imp 1801 89
imp 288 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1661 730
all 1811
imp 1812 746
imp 1812 89
imp 1814 760
imp 1815 89
imp 1813 1816
imp 1817 89
imp 308 1818
imp 503 1819
all 1820
all 1821
* 142 309
s 1823
+ 1824 1
* 333 5
s 1826
= 1825 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 1823
= 17 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
imp 1840 89
imp 1822 1841
imp 1842 89
imp 1843 89
imp 717 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1810 1852
imp 1796 1853
all 1854
all 1855
all 1856
imp 264 1857
all 1858
* 309 5
+ 17 1860
+ 51 1123
= 1861 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1633 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 425 1457
imp 401 1876
imp 396 1877
all 1878
all 1879
all 1880
= 7 17
imp 1882 89
all 1883
imp 1884 89
imp 475 1870
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 269 1892
imp 1881 1893
imp 1875 1894
all 1895
all 1896
all 1897
all 1898
imp 948 1212
imp 1900 89
imp 1901 89
imp 288 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 649
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 25 127
imp 1916 89
all 1917
imp 1918 89
imp 1661 1489
all 1920
imp 475 1921
imp 1919 1922
imp 1915 1923
all 1924
all 1925
all 1926
all 1927
all 1928
imp 1929 542
imp 1899 1930
imp 1859 1931
imp 1766 1932
imp 1409 1933
imp 1258 1934
imp 666 1935
all 1936
imp 1929 1431
imp 1899 1938
imp 1859 1939
imp 1766 1940
imp 1409 1941
imp 1258 1942
imp 666 1943
all 1944
all 1945
all 1946
imp 188 123
all 1948
all 1949
imp 1929 1895
imp 1899 1951
imp 1859 1952
imp 1766 1953
imp 1409 1954
imp 1258 1955
imp 666 1956
all 1957
all 1958
all 1959
all 1960
= 25 69
imp 1962 89
all 1963
imp 1964 89
imp 269 1965
all 1966
all 1967
imp 207 123
imp 1417 1969
all 1970
all 1971
= 184 0
imp 1973 89
all 1974
imp 1975 89
* 5 335
s 1977
+ 1978 1
= 1979 315
imp 1980 89
all 1981
imp 1982 89
+ 320 1977
= 142 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 308 1991
imp 1976 1992
all 1993
all 1994
imp 288 89
imp 1995 1996
imp 1997 89
imp 1998 89
imp 288 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
all 2007
= 265 6
imp 2009 89
all 2010
imp 2011 89
all 2012
imp 269 1495
imp 1341 2014
all 2015
all 2016
= 397 17
imp 2018 89
all 2019
imp 2020 89
= 397 69
imp 2022 89
all 2023
imp 2024 89
imp 2021 2025
all 2026
all 2027
all 2028
= 8 127
imp 2030 89
all 2031
imp 2032 89
imp 2033 1488
imp 269 2034
all 2035
imp 136 89
imp 2036 2037
imp 2038 89
imp 2039 89
imp 269 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
all 2045
all 2046
* 333 1
+ 2048 5
= 2049 17
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 499 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
all 2059
all 2060
* 295 1
+ 2062 5
= 2063 142
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 299 2068
imp 2069 89
imp 2070 308
all 2071
all 2072
all 2073
all 2074
imp 308 89
all 2076
imp 2077 89
all 2078
all 2079
all 2080
imp 269 212
all 2082
* 5 5
* 5 2084
s 2085
= 58 2086
imp 2087 89
all 2088
imp 2089 89
imp 269 2090
all 2091
* 413 59
* 163 70
= 2093 2094
all 2095
all 2096
all 2097
all 2098
= 265 142
imp 2100 89
all 2101
imp 2102 89
imp 1637 702
imp 269 2104
all 2105
* 183 335
s 2107
* 2108 5
* 333 335
s 2110
* 2111 1
s 2112
= 2109 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 1885 2120
imp 1919 2121
imp 2106 2122
imp 2103 2123
all 2124
all 2125
all 2126
all 2127
s 70
* 5 2129
+ 2130 1
* 17 2131
s 2132
s 69
* 2134 2129
= 2133 2135
all 2136
all 2137
all 2138
imp 219 729
imp 269 2140
all 2141
= 7 127
imp 2143 89
all 2144
imp 2145 89
* 6 142
s 2147
* 2148 1
* 333 142
s 2150
* 2151 17
s 2152
= 2149 2153
imp 2154 89
all 2155
imp 2156 89
imp 2146 2157
all 2158
imp 2159 89
all 2160
imp 2161 89
imp 2142 2162
imp 1341 2163
all 2164
all 2165
s 2048
+ 413 5
* 2167 2168
+ 17 2169
* 1 2168
+ 2171 17
* 2172 333
+ 2173 5
= 2170 2174
all 2175
all 2176
all 2177
all 2178
= 184 2151
imp 2180 89
all 2181
imp 2182 89
* 1 2151
+ 2184 17
= 335 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
* 2151 1
= 2193 5
imp 2194 89
all 2195
imp 2196 89
+ 335 5
= 2198 2185
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2183 2203
imp 2204 89
imp 2197 2205
imp 2192 2206
all 2207
all 2208
all 2209
all 2210
all 2211
imp 2033 389
imp 269 2213
all 2214
= 5 2185
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2183 2220
imp 2221 89
* 183 309
s 2223
= 7 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 5
= 289 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
= 127 2230
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2228 2242
imp 2243 89
imp 2237 2244
imp 503 2245
all 2246
all 2247
imp 2248 89
imp 2222 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2033 2254
imp 2215 2255
imp 408 2256
all 2257
all 2258
all 2259
all 2260
imp 308 1637
all 2262
all 2263
all 2264
all 2265
imp 215 1885
all 2267
all 2268
= 769 336
imp 2270 89
all 2271
imp 2272 89
+ 365 127
= 2274 335
+ 367 17
= 2276 335
imp 2277 219
imp 2275 2278
imp 2273 2279
all 2280
all 2281
all 2282
all 2283
all 2284
all 2285
= 184 333
imp 2287 89
all 2288
imp 2289 89
+ 2048 17
= 2291 142
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
= 2049 142
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 499 2303
imp 2304 89
imp 2305 119
imp 2298 2306
all 2307
all 2308
all 2309
all 2310
imp 308 2070
all 2312
all 2313
all 2314
all 2315
= 7 2151
imp 2317 89
all 2318
imp 2319 89
+ 2184 5
= 335 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2328 119
imp 2192 2329
all 2330
all 2331
all 2332
all 2333
all 2334
= 143 5
imp 2336 89
all 2337
imp 2338 89
* 183 142
s 2340
= 7 2341
imp 2342 89
all 2343
imp 2344 89
* 1 2341
+ 2346 5
= 127 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2345 2352
imp 2353 89
imp 2237 2354
imp 503 2355
all 2356
all 2357
imp 2358 89
all 2359
imp 2360 89
imp 2339 2361
imp 2036 2362
imp 269 2363
all 2364
all 2365
all 2366
all 2367
* 183 430
s 2369
= 7 2370
imp 2371 89
all 2372
imp 2373 89
* 1 2370
+ 2375 5
= 607 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2374 2381
imp 2382 89
imp 2383 2237
imp 503 2384
all 2385
all 2386
= 184 127
imp 2388 89
all 2389
imp 2390 89
= 335 2347
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2345 2396
imp 2397 89
imp 2398 2237
imp 2391 2399
imp 2387 2400
all 2401
all 2402
all 2403
all 2404
all 2405
all 2406
all 2407
= 184 476
imp 2409 89
all 2410
imp 2411 89
imp 2412 560
all 2413
all 2414
* 127 335
s 2416
+ 2417 1
s 364
* 2419 5
s 2420
= 2418 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 2416
= 17 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2425 2432
imp 2433 89
imp 2434 89
imp 2415 2435
imp 2436 89
imp 2437 89
imp 288 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 574 2446
all 2447
all 2448
all 2449
imp 574 89
all 2451
imp 2452 89
all 2453
all 2454
imp 1929 1548
imp 1899 2456
imp 1859 2457
imp 1766 2458
imp 1409 2459
imp 1258 2460
imp 666 2461
all 2462
all 2463
all 2464
all 2465
all 2466
imp 1929 1405
imp 1899 2468
imp 1859 2469
imp 1766 2470
imp 1409 2471
imp 1258 2472
imp 666 2473
all 2474
all 2475
all 2476
all 2477
imp 231 89
all 2479
imp 2480 89
imp 2481 206
all 2482
imp 1488 1488
imp 102 2484
all 2485
imp 2486 89
imp 92 2487
imp 2488 89
imp 2489 89
imp 102 2490
imp 2491 89
all 2492
+ 69 1
= 2494 127
imp 2495 89
imp 2146 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 269 2504
all 2505
all 2506
imp 402 390
+ 397 5
= 2509 142
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2146 2514
imp 2515 89
imp 408 2516
imp 2517 89
imp 2508 2518
imp 2519 89
imp 2498 2520
all 2521
all 2522
all 2523
all 2524
imp 403 1704
+ 70 5
= 2527 127
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 1885 2532
imp 2533 89
imp 1341 2534
imp 2535 89
imp 2526 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
all 2541
all 2542
imp 729 1488
imp 389 2544
all 2545
imp 2546 89
imp 1488 2547
imp 2548 89
imp 2549 89
imp 729 2550
imp 2551 89
imp 389 1488
imp 729 2553
all 2554
imp 2555 89
imp 729 2556
imp 2557 89
imp 2558 89
imp 1488 2559
imp 2560 89
imp 2552 2561
all 2562
all 2563
all 2564
= 397 18
imp 2566 89
all 2567
imp 2568 89
imp 2569 1392
imp 2021 2570
all 2571
all 2572
all 2573
imp 2569 2021
imp 1392 2575
all 2576
all 2577
all 2578
+ 17 163
+ 0 397
= 2580 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 1417
all 2589
all 2590
+ 142 575
+ 127 577
= 2592 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
+ 127 575
+ 17 577
= 2601 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
= 2592 2602
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2609 2616
imp 2600 2617
all 2618
all 2619
all 2620
all 2621
+ 127 1372
+ 17 1374
= 2623 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
+ 127 1374
= 1373 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2631 2639
all 2640
all 2641
all 2642
= 1374 127
imp 2644 89
all 2645
imp 2646 89
imp 2631 2609
imp 2647 2648
all 2649
all 2650
all 2651
all 2652
imp 1417 2588
all 2654
all 2655
imp 702 1488
imp 389 2657
all 2658
imp 2659 89
imp 389 2660
imp 2661 89
imp 2662 89
imp 729 2663
imp 2664 89
imp 729 2657
all 2666
imp 2667 89
imp 389 2668
imp 2669 89
imp 2670 89
imp 1488 2671
imp 2672 89
imp 2665 2673
imp 2600 2674
all 2675
all 2676
all 2677
all 2678
imp 2498 606
all 2680
all 2681
all 2682
all 2683
imp 403 206
imp 1341 2501
imp 2686 89
imp 2685 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
all 2692
all 2693
= 334 335
imp 2695 89
all 2696
imp 2697 89
* 142 127
+ 2699 17
= 2700 335
imp 2701 89
imp 2698 2702
imp 2703 89
= 7 335
imp 2705 89
all 2706
imp 2707 89
+ 1372 1
= 2709 335
imp 2710 89
imp 2708 2711
imp 2712 89
= 127 5
= 17 1
imp 2715 89
imp 2714 2716
imp 2717 89
imp 2713 2718
imp 2704 2719
all 2720
all 2721
all 2722
all 2723
all 2724
all 2725
imp 2520 2498
imp 606 2727
imp 408 2728
all 2729
all 2730
all 2731
all 2732
imp 2520 2495
imp 606 2734
all 2735
all 2736
all 2737
all 2738
+ 142 397
= 2580 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2538 2747
all 2748
all 2749
all 2750
= 127 0
= 5 17
imp 2752 2753
= 184 142
imp 2755 89
all 2756
imp 2757 89
+ 1374 17
= 2759 127
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2103 2766
imp 2767 89
imp 2754 2768
imp 2769 89
imp 702 2553
all 2771
imp 2772 89
imp 729 2773
imp 2774 89
imp 2775 89
imp 389 2776
imp 2777 89
imp 2673 2778
imp 2770 2779
all 2780
all 2781
all 2782
all 2783
imp 2552 89
all 2785
imp 2786 89
imp 1919 2787
all 2788
all 2789
all 2790
all 2787
all 2792
imp 1417 1392
imp 2021 2794
all 2795
all 2796
all 2797
= 1532 163
imp 2799 89
all 2800
imp 2801 89
imp 1417 2802
all 2803
all 2804
all 2805
imp 402 89
imp 2802 1417
imp 2807 2808
all 2809
all 2810
all 2811
imp 702 389
imp 1661 2813
all 2814
imp 2815 89
imp 595 2816
imp 2817 89
imp 2818 89
imp 401 2819
imp 2820 89
* 17 335
= 59 2822
imp 2823 89
all 2824
imp 2825 89
* 17 142
= 59 2827
imp 2828 89
all 2829
imp 2830 89
* 17 127
= 59 2832
imp 2833 89
all 2834
imp 2835 89
imp 2831 2836
imp 2826 2837
imp 2821 2838
all 2839
all 2840
all 2841
all 2842
all 2843
imp 119 1417
all 2845
all 2846
= 55 17
imp 2848 89
all 2849
imp 2850 89
= 59 51
imp 2852 89
all 2853
imp 2854 89
imp 1488 2855
imp 729 2856
all 2857
imp 2858 89
imp 97 2859
imp 2860 89
imp 2861 89
imp 2851 2862
imp 2863 89
imp 1491 2864
all 2865
all 2866
imp 1488 730
all 2868
= 59 413
imp 2870 89
all 2871
imp 2872 89
imp 2873 729
imp 729 2873
imp 2875 89
imp 2874 2876
imp 2877 89
imp 2869 2878
all 2879
all 2880
all 2881
imp 1491 2869
all 2883
all 2884
= 48 5
imp 2886 89
all 2887
imp 2888 89
imp 2889 206
all 2890
imp 1488 119
imp 1417 2892
all 2893
all 2894
imp 2855 256
all 2896
imp 1976 329
all 2898
all 2899
= 334 275
imp 2901 89
all 2902
imp 2903 89
+ 280 127
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2904 2910
imp 2911 89
imp 2912 89
imp 2900 2913
imp 2914 89
imp 2915 89
imp 288 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 256
all 2925
all 2926
= 334 2421
imp 2928 89
all 2929
imp 2930 89
+ 2426 127
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 2939 89
imp 2415 2940
imp 2941 89
imp 2942 89
imp 288 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
* 1 127
= 5 2952
imp 2953 89
imp 1633 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2951 2959
all 2960
all 2961
all 2962
imp 389 1489
all 2964
imp 1491 2965
imp 2021 2966
all 2967
all 2968
all 2969
imp 702 1489
all 2971
imp 574 2972
all 2973
all 2974
imp 1491 2975
all 2976
all 2977
imp 1929 1606
imp 1899 2979
imp 1859 2980
imp 1766 2981
imp 1409 2982
imp 1258 2983
imp 666 2984
all 2985
all 2986
all 2987
all 2988
all 2989
imp 1633 119
imp 1302 2991
all 2992
all 2993
all 2994
all 2995
+ 430 309
= 184 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 623
all 3002
all 3003
* 335 127
s 3005
+ 3006 1
+ 309 142
s 3008
* 3009 5
s 3010
= 3007 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 3005
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 3024 89
imp 3004 3025
imp 3026 89
imp 3027 89
imp 288 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 637 3036
all 3037
all 3038
imp 574 3039
all 3040
all 3041
all 3042
imp 973 1417
imp 959 3044
imp 147 3045
all 3046
all 3047
all 3048
all 3049
all 3050
= 184 51
imp 3052 89
all 3053
imp 3054 89
imp 3055 1992
all 3056
all 3057
* 246 5
s 3059
= 334 3060
imp 3061 89
all 3062
imp 3063 89
* 1 3060
+ 3065 127
= 17 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3064 3071
imp 3072 89
imp 3073 89
imp 3058 3074
imp 3075 89
imp 3076 89
imp 288 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
all 3085
+ 17 397
= 2580 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
all 3094
all 3095
+ 161 575
+ 413 577
= 3097 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 2600 3105
all 3106
all 3107
all 3108
all 3109
+ 2827 575
+ 2832 577
= 3111 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 2600 3119
all 3120
all 3121
all 3122
all 3123
+ 335 1860
+ 142 1123
= 3125 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
+ 127 1860
+ 17 1123
= 3134 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
+ 3005 1860
+ 161 1123
= 3143 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3142 3151
imp 3133 3152
all 3153
all 3154
all 3155
all 3156
all 3157
+ 289 309
= 184 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 446
all 3164
all 3165
+ 335 142
s 3167
* 3168 5
s 3169
= 334 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 127
= 17 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
imp 3183 89
imp 3166 3184
imp 3185 89
imp 3186 89
imp 288 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 1870
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 1890 3200
imp 1875 3201
all 3202
all 3203
all 3204
all 3205
* 289 309
= 184 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 446
all 3212
all 3213
* 335 142
s 3215
* 3216 5
s 3217
= 334 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 127
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
imp 3231 89
imp 3214 3232
imp 3233 89
imp 3234 89
imp 288 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 1870
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
all 3248
imp 591 3249
all 3250
all 3251
all 3252
imp 1929 798
imp 1899 3254
imp 1859 3255
imp 1766 3256
imp 1409 3257
imp 1258 3258
imp 666 3259
all 3260
all 3261
all 3262
all 3263
imp 1929 1924
imp 1899 3265
imp 1859 3266
imp 1766 3267
imp 1409 3268
imp 1258 3269
imp 666 3270
all 3271
all 3272
all 3273
all 3274
all 3275
imp 1929 1858
imp 1899 3277
imp 1859 3278
imp 1766 3279
imp 1409 3280
imp 1258 3281
imp 666 3282
all 3283
= 247 364
imp 3285 89
all 3286
imp 3287 89
= 59 336
imp 3289 89
all 3290
imp 3291 89
= 1 364
imp 257 3293
imp 3292 3294
all 3295
imp 3296 89
imp 3288 3297
imp 3298 89
= 1271 364
imp 3300 89
all 3301
imp 3302 89
= 265 2416
imp 3304 89
all 3305
imp 3306 89
* 1823 1
= 3308 5
imp 3309 89
all 3310
imp 3311 89
imp 591 3312
imp 3312 591
imp 3314 89
imp 3313 3315
imp 3316 89
all 3317
imp 3318 89
imp 3307 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 1810 3324
imp 1796 3325
imp 3303 3326
imp 3299 3327
imp 1929 3328
imp 1899 3329
imp 1859 3330
imp 1766 3331
imp 1409 3332
imp 1258 3333
imp 666 3334
all 3335
all 3336
all 3337
all 3338
= 247 336
imp 3340 89
all 3341
imp 3342 89
= 59 476
imp 3344 89
all 3345
imp 3346 89
= 1 336
imp 257 3348
imp 3347 3349
all 3350
imp 3351 89
imp 3343 3352
imp 3353 89
= 1271 336
imp 3355 89
all 3356
imp 3357 89
s 607
* 5 3359
s 3360
+ 3361 1
= 3362 315
imp 3363 89
all 3364
imp 3365 89
+ 320 3360
= 142 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 308 3374
imp 721 3375
all 3376
all 3377
= 838 770
imp 3379 89
all 3380
imp 3381 89
+ 775 335
= 17 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3382 3388
imp 3389 89
imp 3390 89
imp 3378 3391
imp 3392 89
imp 3393 89
imp 288 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 1672 3375
all 3403
all 3404
= 334 1678
imp 3406 89
all 3407
imp 3408 89
+ 1683 127
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3409 3415
imp 3416 89
imp 3417 89
imp 3405 3418
imp 3419 89
imp 3420 89
imp 288 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
= 265 1823
imp 3430 89
all 3431
imp 3432 89
* 335 289
* 3434 1
= 3435 5
imp 3436 89
all 3437
imp 3438 89
imp 591 3439
imp 3439 591
imp 3441 89
imp 3440 3442
imp 3443 89
all 3444
imp 3445 89
imp 3433 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3429 3451
imp 3402 3452
imp 3358 3453
imp 3354 3454
imp 1929 3455
imp 1899 3456
imp 1859 3457
imp 1766 3458
imp 1409 3459
imp 1258 3460
imp 666 3461
= 247 476
imp 3463 89
all 3464
imp 3465 89
= 59 839
imp 3467 89
all 3468
imp 3469 89
= 1 476
imp 257 3471
imp 3470 3472
all 3473
imp 3474 89
imp 3466 3475
imp 3476 89
= 1271 476
imp 3478 89
all 3479
imp 3480 89
imp 817 1357
all 3482
all 3483
imp 3484 1185
imp 3485 89
imp 3486 89
imp 288 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 184 3359
imp 3496 89
all 3497
imp 3498 89
imp 3499 1357
all 3500
all 3501
s 839
* 3503 5
s 3504
= 334 3505
imp 3506 89
all 3507
imp 3508 89
* 1 3505
+ 3510 127
= 17 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3509 3516
imp 3517 89
imp 3518 89
imp 3502 3519
imp 3520 89
imp 3521 89
imp 288 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
* 127 289
= 265 3531
imp 3532 89
all 3533
imp 3534 89
* 1000 1
= 3536 5
imp 3537 89
all 3538
imp 3539 89
imp 591 3540
imp 3540 591
imp 3542 89
imp 3541 3543
imp 3544 89
all 3545
imp 3546 89
imp 3535 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3530 3552
imp 3495 3553
imp 3481 3554
imp 3477 3555
imp 1929 3556
imp 1899 3557
imp 1859 3558
imp 1766 3559
imp 1409 3560
imp 1258 3561
imp 666 3562
all 3563
= 247 839
imp 3565 89
all 3566
imp 3567 89
= 59 1082
imp 3569 89
all 3570
imp 3571 89
= 1 839
imp 257 3573
imp 3572 3574
all 3575
imp 3576 89
imp 3568 3577
imp 3578 89
= 1271 839
imp 3580 89
all 3581
imp 3582 89
s 980
* 5 3584
s 3585
+ 3586 1
= 3587 315
imp 3588 89
all 3589
imp 3590 89
+ 320 3585
= 142 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 308 3599
imp 293 3600
all 3601
all 3602
imp 3603 1291
imp 3604 89
imp 3605 89
imp 288 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 1306 3600
all 3615
all 3616
imp 3617 1326
imp 3618 89
imp 3619 89
imp 288 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
* 127 430
= 265 3629
imp 3630 89
all 3631
imp 3632 89
* 142 607
* 3634 1
= 3635 5
imp 3636 89
all 3637
imp 3638 89
imp 591 3639
imp 3639 591
imp 3641 89
imp 3640 3642
imp 3643 89
all 3644
imp 3645 89
imp 3633 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3628 3651
imp 3614 3652
imp 3583 3653
imp 3579 3654
imp 1929 3655
imp 1899 3656
imp 1859 3657
imp 1766 3658
imp 1409 3659
imp 1258 3660
imp 666 3661
all 3662
all 3663
hyp
spec 3338 127 3665
spec 3664 17 3666
spec 3564 5 3667
spec 3462 1 3668
mp 666 3669 3665
mp 1258 3670 3665
mp 1409 3671 3665
mp 1766 3672 3665
mp 1859 3673 3665
mp 1899 3674 3665
mp 1929 3675 3665
gen 3676
gen 3677
gen 3678
gen 3679
intro 3680
intro 3681
intro 3682
intro 3683
intro 3684
intro 3685
intro 3686
intro 3687
= 7 336
imp 3689 89
all 3690
imp 3691 89
imp 1139 329
all 3693
all 3694
= 334 1144
imp 3696 89
all 3697
imp 3698 89
+ 1149 127
= 17 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3699 3705
imp 3706 89
imp 3707 89
imp 3695 3708
imp 3709 89
imp 3710 89
imp 288 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
+ 17 840
* 839 1
+ 51 3721
= 3720 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3719 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
= 397 430
imp 3736 89
all 3737
imp 3738 89
= 414 430
imp 3740 89
imp 412 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 408 3746
imp 3747 89
imp 404 3748
imp 3749 89
* 3359 5
+ 17 3751
* 3359 1
+ 51 3753
= 3752 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 475 3762
imp 3750 3763
imp 3739 3764
imp 396 3765
all 3766
all 3767
all 3768
= 7 476
imp 3770 89
all 3771
imp 3772 89
+ 142 3753
= 3752 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 475 3782
imp 3783 89
imp 3784 89
imp 721 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3773 3793
imp 269 3794
all 3795
imp 3796 89
imp 3769 3797
imp 3798 89
imp 3799 89
imp 3735 3800
imp 3801 89
imp 3802 89
imp 3692 3803
imp 3804 89
imp 3805 89
imp 269 3806
imp 3807 89
imp 3808 89
all 3809
spec 1936 127 3665
mp 666 3811 3665
mp 1258 3812 3665
mp 1409 3813 3665
mp 1766 3814 3665
mp 1859 3815 3665
mp 1899 3816 3665
mp 1929 3817 3665
mp 3299 3818 3665
imp 574 1870
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 3439
imp 3439 3824
imp 3826 89
imp 3825 3827
imp 3828 89
all 3829
imp 3830 89
imp 3433 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3763 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 1417
imp 1417 3840
imp 3842 89
imp 3841 3843
imp 3844 89
all 3845
imp 3846 89
imp 269 3847
imp 3848 89
imp 3849 89
all 3850
= 265 335
imp 3852 89
all 3853
imp 3854 89
+ 17 1143
* 1082 1
+ 51 3857
= 3856 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 574 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
+ 17 1085
* 1084 1
+ 51 3873
= 3872 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 637 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 1417
imp 1417 3887
imp 3889 89
imp 3888 3890
imp 3891 89
all 3892
imp 3893 89
imp 269 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3871 3899
imp 269 3900
imp 1929 3901
imp 1899 3902
imp 1859 3903
imp 1766 3904
imp 1409 3905
imp 1258 3906
imp 666 3907
imp 574 3762
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
* 3584 5
+ 17 3914
* 3584 1
+ 51 3916
= 3915 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 637 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 1417
imp 1417 3930
imp 3932 89
imp 3931 3933
imp 3934 89
all 3935
imp 3936 89
imp 269 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3913 3942
imp 269 3943
imp 1929 3944
imp 1899 3945
imp 1859 3946
imp 1766 3947
imp 1409 3948
imp 1258 3949
imp 666 3950
all 3951
spec 1946 364 3665
spec 3952 1 3953
spec 3908 142 3954
mp 666 3955 3665
mp 1258 3956 3665
mp 1409 3957 3665
mp 1766 3958 3665
mp 1859 3959 3665
mp 1899 3960 3665
mp 1929 3961 3665
imp 251 269
spec 1949 51 3665
spec 3963 142 3964
mp 3343 3665 3665
intro 3966
intro 3967
mp 3353 3665 3968
intro 3969
dne 3970
mp 3343 3965 3971
mp 3855 3962 3972
mp 3735 3973 3665
= 265 3434
imp 3975 89
all 3976
imp 3977 89
* 309 430
* 3979 1
= 3980 5
imp 3981 89
all 3982
imp 3983 89
imp 1558 3984
imp 3984 1558
imp 3986 89
imp 3985 3987
imp 3988 89
all 3989
imp 3990 89
imp 3978 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
= 640 5
imp 3997 89
all 3998
imp 3999 89
imp 3840 4000
imp 4000 3840
imp 4002 89
imp 4001 4003
imp 4004 89
all 4005
imp 4006 89
imp 1118 4007
imp 4008 89
imp 817 560
all 4010
all 4011
= 334 841
imp 4013 89
all 4014
imp 4015 89
+ 846 127
= 17 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4016 4022
imp 4023 89
imp 4024 89
imp 4012 4025
imp 4026 89
imp 4027 89
imp 288 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 475 89
all 4039
imp 4040 89
spec 2454 5 3665
spec 4041 127 4042
= 265 3979
imp 4044 89
all 4045
imp 4046 89
imp 574 1456
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
* 289 607
* 4053 1
= 4054 5
imp 4055 89
all 4056
imp 4057 89
imp 4052 4058
imp 4058 4052
imp 4060 89
imp 4059 4061
imp 4062 89
all 4063
imp 4064 89
imp 4047 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
s 1065
s 4071
* 4072 289
* 5 4073
s 4074
+ 4075 1
= 4076 315
imp 4077 89
all 4078
imp 4079 89
+ 320 4074
= 142 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 308 4088
imp 429 4089
all 4090
all 4091
imp 4092 464
imp 4093 89
imp 4094 89
imp 288 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 649
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 3984
imp 3984 4108
imp 4110 89
imp 4109 4111
imp 4112 89
all 4113
imp 4114 89
imp 3978 4115
imp 4116 89
* 1676 1
spec 4068 4118 3665
imp 1661 1057
all 4120
= 265 289
imp 4122 89
all 4123
imp 4124 89
= 805 5
imp 4126 89
all 4127
imp 4128 89
imp 1558 4129
imp 4129 1558
imp 4131 89
imp 4130 4132
imp 4133 89
all 4134
imp 4135 89
imp 4125 4136
imp 4137 89
* 5 4072
s 4139
+ 4140 1
= 4141 315
imp 4142 89
all 4143
imp 4144 89
+ 320 4139
= 142 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
imp 308 4153
imp 429 4154
all 4155
all 4156
imp 4157 464
imp 4158 89
imp 4159 89
imp 288 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 649
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
= 1123 5
imp 4174 89
all 4175
imp 4176 89
imp 4173 4177
imp 4177 4173
imp 4179 89
imp 4178 4180
imp 4181 89
all 4182
imp 4183 89
imp 3855 4184
imp 4185 89
v n14
s 4187
s 4188
* 5 4189
s 4190
+ 4191 1
= 4192 315
imp 4193 89
all 4194
imp 4195 89
+ 320 4190
= 142 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 308 4204
imp 429 4205
all 4206
all 4207
imp 4208 464
imp 4209 89
imp 4210 89
imp 288 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 1456
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 4000
imp 4000 4224
imp 4226 89
imp 4225 4227
imp 4228 89
all 4229
imp 4230 89
imp 1118 4231
imp 4232 89
imp 475 1456
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 1417
imp 1417 4238
imp 4240 89
imp 4239 4241
imp 4242 89
all 4243
imp 4244 89
imp 269 4245
imp 4246 89
= 59 289
imp 4248 89
all 4249
imp 4250 89
imp 4251 1489
all 4252
= 265 1860
imp 4254 89
all 4255
imp 4256 89
* 4189 430
* 5 4258
s 4259
+ 4260 1
= 4261 315
imp 4262 89
all 4263
imp 4264 89
+ 320 4259
= 142 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 308 4273
imp 429 4274
all 4275
all 4276
imp 4277 464
imp 4278 89
imp 4279 89
imp 288 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 1456
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
* 289 17
* 4294 1
= 4295 5
imp 4296 89
all 4297
imp 4298 89
imp 4293 4299
imp 4299 4293
imp 4301 89
imp 4300 4302
imp 4303 89
all 4304
imp 4305 89
imp 4257 4306
imp 4307 89
imp 4253 4308
imp 4247 4309
imp 4233 4310
imp 1929 4311
imp 1899 4312
imp 1859 4313
imp 1766 4314
imp 1409 4315
imp 1258 4316
imp 666 4317
v n15
s 4319
s 4320
* 5 4321
s 4322
+ 4323 1
= 4324 315
imp 4325 89
all 4326
imp 4327 89
+ 320 4322
= 142 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
imp 308 4336
imp 429 4337
all 4338
all 4339
imp 4340 464
imp 4341 89
imp 4342 89
imp 288 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
+ 51 1032
= 1031 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4351 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 1392
imp 1392 4365
imp 4367 89
imp 4366 4368
imp 4369 89
all 4370
imp 4371 89
imp 1341 4372
imp 4373 89
imp 637 4360
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 1417
imp 1417 4379
imp 4381 89
imp 4380 4382
imp 4383 89
all 4384
imp 4385 89
imp 269 4386
imp 4387 89
* 4321 607
* 5 4389
s 4390
+ 4391 1
= 4392 315
imp 4393 89
all 4394
imp 4395 89
+ 320 4390
= 142 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 308 4404
imp 429 4405
all 4406
all 4407
imp 4408 464
imp 4409 89
imp 4410 89
imp 288 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 4360
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 1536
imp 1536 4424
imp 4426 89
imp 4425 4427
imp 4428 89
all 4429
imp 4430 89
imp 1495 4431
imp 4432 89
imp 1491 4433
imp 4388 4434
imp 4374 4435
imp 1929 4436
imp 1899 4437
imp 1859 4438
imp 1766 4439
imp 1409 4440
imp 1258 4441
imp 666 4442
all 4443
v n16
s 4445
s 4446
* 5 4447
s 4448
+ 4449 1
= 4450 315
imp 4451 89
all 4452
imp 4453 89
+ 320 4448
= 142 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 308 4462
imp 429 4463
all 4464
all 4465
imp 4466 464
imp 4467 89
imp 4468 89
imp 288 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
* 818 5
+ 17 4478
* 818 1
+ 51 4480
= 4479 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4477 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 1392
imp 1392 4494
imp 4496 89
imp 4495 4497
imp 4498 89
all 4499
imp 4500 89
imp 1341 4501
imp 4502 89
imp 637 4489
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 1417
imp 1417 4508
imp 4510 89
imp 4509 4511
imp 4512 89
all 4513
imp 4514 89
imp 269 4515
imp 4516 89
* 4447 607
* 5 4518
s 4519
+ 4520 1
= 4521 315
imp 4522 89
all 4523
imp 4524 89
+ 320 4519
= 142 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4525 4531
imp 4532 89
imp 308 4533
imp 429 4534
all 4535
all 4536
imp 4537 464
imp 4538 89
imp 4539 89
imp 288 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 4489
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 1536
imp 1536 4553
imp 4555 89
imp 4554 4556
imp 4557 89
all 4558
imp 4559 89
imp 1495 4560
imp 4561 89
imp 1491 4562
imp 4517 4563
imp 4503 4564
imp 1929 4565
imp 1899 4566
imp 1859 4567
imp 1766 4568
imp 1409 4569
imp 1258 4570
imp 666 4571
all 4572
all 4573
* 980 5
+ 17 4575
* 980 1
+ 51 4577
= 4576 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 1448 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 1392
imp 1392 4591
imp 4593 89
imp 4592 4594
imp 4595 89
all 4596
imp 4597 89
imp 1341 4598
imp 4599 89
imp 637 4586
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 1417
imp 1417 4605
imp 4607 89
imp 4606 4608
imp 4609 89
all 4610
imp 4611 89
imp 269 4612
imp 4613 89
imp 1526 4586
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 1536
imp 1536 4619
imp 4621 89
imp 4620 4622
imp 4623 89
all 4624
imp 4625 89
imp 1495 4626
imp 4627 89
imp 1491 4628
imp 4614 4629
imp 4600 4630
imp 1929 4631
imp 1899 4632
imp 1859 4633
imp 1766 4634
imp 1409 4635
imp 1258 4636
imp 666 4637
all 4638
all 4639
all 4640
spec 2466 127 3665
spec 4641 1676 4642
spec 4574 1 4643
spec 4444 142 4644
spec 4318 309 4645
mp 666 4646 3665
mp 1258 4647 3665
mp 1409 4648 3665
mp 1766 4649 3665
mp 1859 4650 3665
mp 1899 4651 3665
mp 1929 4652 3665
= 184 1084
imp 4654 89
all 4655
imp 4656 89
imp 4657 3600
all 4658
all 4659
+ 476 1
s 1082
* 4662 5
s 4663
= 4661 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 309
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
imp 4677 89
imp 4660 4678
imp 4679 89
imp 4680 89
imp 288 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 1139 3600
all 4690
all 4691
+ 839 1
= 4693 1144
imp 4694 89
all 4695
imp 4696 89
+ 1149 289
= 17 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4697 4703
imp 4704 89
imp 4705 89
imp 4692 4706
imp 4707 89
imp 4708 89
imp 288 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
= 247 1082
imp 4718 89
all 4719
imp 4720 89
= 59 3359
imp 4722 89
all 4723
imp 4724 89
= 1 1082
imp 257 4726
imp 4725 4727
all 4728
imp 4729 89
imp 4721 4730
imp 4731 89
= 1271 1082
imp 4733 89
all 4734
imp 4735 89
= 184 980
imp 4737 89
all 4738
imp 4739 89
s 1060
* 5 4741
s 4742
+ 4743 1
= 4744 315
imp 4745 89
all 4746
imp 4747 89
+ 320 4742
= 142 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4748 4754
imp 4755 89
imp 308 4756
imp 4740 4757
all 4758
all 4759
s 3751
= 1083 4761
imp 4762 89
all 4763
imp 4764 89
* 1 4761
+ 4766 430
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4765 4772
imp 4773 89
imp 4774 89
imp 4760 4775
imp 4776 89
imp 4777 89
imp 288 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
= 184 3584
imp 4787 89
all 4788
imp 4789 89
imp 4790 4757
all 4791
all 4792
s 3359
* 4794 5
s 4795
= 334 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 127
= 17 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
imp 4809 89
imp 4793 4810
imp 4811 89
imp 4812 89
imp 288 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4219 1383
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 4000
imp 4000 4826
imp 4828 89
imp 4827 4829
imp 4830 89
all 4831
imp 4832 89
imp 1118 4833
imp 4834 89
imp 4821 4835
imp 4786 4836
imp 4736 4837
imp 4732 4838
imp 1929 4839
imp 1899 4840
imp 1859 4841
imp 1766 4842
imp 1409 4843
imp 1258 4844
imp 666 4845
= 247 3359
imp 4847 89
all 4848
imp 4849 89
= 59 1084
imp 4851 89
all 4852
imp 4853 89
= 1 3359
imp 257 4855
imp 4854 4856
all 4857
imp 4858 89
imp 4850 4859
imp 4860 89
= 1271 3359
imp 4862 89
all 4863
imp 4864 89
* 5 4071
s 4866
+ 4867 1
= 4868 315
imp 4869 89
all 4870
imp 4871 89
+ 320 4866
= 142 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 308 4880
imp 1064 4881
all 4882
all 4883
= 769 1086
imp 4885 89
all 4886
imp 4887 89
+ 1091 142
= 17 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4888 4894
imp 4895 89
imp 4896 89
imp 4884 4897
imp 4898 89
imp 4899 89
imp 288 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
= 184 4741
imp 4909 89
all 4910
imp 4911 89
imp 4912 4881
all 4913
all 4914
s 1084
* 4916 5
s 4917
= 334 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 127
= 17 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
imp 4931 89
imp 4915 4932
imp 4933 89
imp 4934 89
imp 288 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4351 1383
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 1392
imp 1392 4948
imp 4950 89
imp 4949 4951
imp 4952 89
all 4953
imp 4954 89
imp 1341 4955
imp 4956 89
imp 4943 4957
imp 4908 4958
imp 4865 4959
imp 4861 4960
imp 1929 4961
imp 1899 4962
imp 1859 4963
imp 1766 4964
imp 1409 4965
imp 1258 4966
imp 666 4967
all 4968
= 247 1084
imp 4970 89
all 4971
imp 4972 89
= 59 3584
imp 4974 89
all 4975
imp 4976 89
= 1 1084
imp 257 4978
imp 4977 4979
all 4980
imp 4981 89
imp 4973 4982
imp 4983 89
= 1271 1084
imp 4985 89
all 4986
imp 4987 89
* 5 4188
s 4989
+ 4990 1
= 4991 315
imp 4992 89
all 4993
imp 4994 89
+ 320 4989
= 142 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4995 5001
imp 5002 89
imp 308 5003
imp 293 5004
all 5005
all 5006
imp 5007 1291
imp 5008 89
imp 5009 89
imp 288 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 1306 5004
all 5019
all 5020
imp 5021 1326
imp 5022 89
imp 5023 89
imp 288 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 4477 1383
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 1392
imp 1392 5037
imp 5039 89
imp 5038 5040
imp 5041 89
all 5042
imp 5043 89
imp 1341 5044
imp 5045 89
imp 5032 5046
imp 5018 5047
imp 4988 5048
imp 4984 5049
imp 1929 5050
imp 1899 5051
imp 1859 5052
imp 1766 5053
imp 1409 5054
imp 1258 5055
imp 666 5056
all 5057
all 5058
spec 2477 476 3665
spec 5059 335 5060
spec 4969 142 5061
spec 4846 127 5062
mp 666 5063 3665
mp 1258 5064 3665
mp 1409 5065 3665
mp 1766 5066 3665
mp 1859 5067 3665
mp 1899 5068 3665
mp 1929 5069 3665
mp 3579 5070 3665
mp 3583 5071 3665
mp 4717 5072 3665
mp 4689 5073 3665
mp 4186 4653 5074
spec 3963 309 3964
mp 3568 3665 3665
intro 5077
intro 5078
mp 3578 3665 5079
intro 5080
dne 5081
mp 3568 5076 5082
mp 4125 3665 5083
= 805 310
imp 5085 89
all 5086
imp 5087 89
imp 5088 4129
imp 4129 5088
imp 5090 89
imp 5089 5091
imp 4251 256
imp 725 5093
all 5094
imp 1488 1057
all 5096
* 17 289
= 59 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 1488
imp 1488 5102
imp 5104 89
imp 5103 5105
imp 5106 89
imp 5097 5107
spec 2881 1 3665
spec 2880 335 5109
spec 5108 289 5110
imp 725 256
imp 4251 5112
all 5113
imp 1056 1489
all 5115
imp 5116 5097
spec 2884 335 3665
spec 5117 289 5118
= 59 818
imp 5120 89
all 5121
imp 5122 89
imp 5123 1489
all 5124
imp 5123 256
imp 1488 5126
all 5127
imp 5125 5128
spec 2884 289 3665
spec 5129 335 5130
= 334 1086
imp 5132 89
all 5133
imp 5134 89
+ 1091 127
= 17 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5135 5141
imp 5142 89
imp 5143 89
imp 4884 5144
imp 5145 89
imp 5146 89
imp 288 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 5125
imp 429 5004
all 5157
all 5158
imp 5159 464
imp 5160 89
imp 5161 89
imp 288 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
= 59 980
imp 5171 89
all 5172
imp 5173 89
imp 5174 1489
all 5175
imp 5170 5176
all 5177
imp 4725 256
imp 725 5179
all 5180
= 59 1060
imp 5182 89
all 5183
imp 5184 89
imp 5185 1489
all 5186
imp 574 5187
all 5188
all 5189
imp 5125 5190
spec 2977 289 3665
spec 5191 839 5192
imp 4725 5112
all 5194
imp 4854 1489
all 5196
imp 4854 256
imp 1488 5198
all 5199
imp 5197 5200
spec 2884 839 3665
spec 5201 289 5202
= 3753 607
imp 5204 89
all 5205
imp 5206 89
+ 3359 1
= 5208 607
imp 5209 89
all 5210
imp 5211 89
spec 196 430 3665
= 5208 3359
imp 5214 89
all 5215
imp 5216 89
+ 1084 1
= 5218 1084
imp 5219 89
all 5220
imp 5221 89
= 5218 5
imp 5223 89
all 5224
imp 5225 89
imp 5226 5226
imp 5222 5227
+ 3584 1
= 5229 17
imp 5230 89
all 5231
imp 5232 89
= 5229 5
imp 5234 89
all 5235
imp 5236 89
imp 123 5237
imp 5233 5238
all 5239
spec 140 1082 3665
spec 5240 1082 5241
spec 5228 430 5242
spec 107 1082 3665
mp 5217 5243 5244
= 430 0
imp 5246 89
= 3873 5
imp 5248 89
all 5249
imp 5250 89
imp 207 5226
imp 5251 5252
spec 1971 1082 3665
spec 5253 430 5254
mp 5207 5255 3665
= 0 430
= 265 607
imp 5258 89
all 5259
imp 5260 89
= 0 1
imp 5262 89
imp 269 5263
spec 204 0 3665
spec 5264 430 5265
spec 3963 430 3964
mp 4850 3665 3665
intro 5268
intro 5269
mp 4860 3665 5270
intro 5271
dne 5272
mp 4850 5267 5273
mp 5261 5266 5274
= 1 607
refl 430
law 5277
subst 5276 430 0 3665 5278
mp 5257 5275 5279
intro 5280
mp 5247 5256 5281
mp 5212 5245 5282
mp 5212 5213 5283
intro 5284
mp 4858 3665 3665
intro 5286
intro 5287
mp 4860 3665 5288
intro 5289
dne 5290
spec 4857 1 5291
mp 4725 5292 3665
mp 257 5293 3665
subst 5123 1 1082 5294 3665
mp 5207 5285 5295
intro 5296
dne 5297
intro 5298
intro 5299
gen 5300
mp 5195 5203 5301
mp 5181 5193 5302
spec 5178 309 5303
spec 5156 335 5304
mp 4786 5305 3665
mp 5095 5131 5306
mp 5114 5119 5307
mp 5095 5111 5308
mp 5089 3665 3665
intro 5310
intro 5311
mp 5092 5309 5312
intro 5313
dne 5314
= 1032 5
imp 5316 89
all 5317
imp 5318 89
* 1 335
* 1 309
= 1123 5321
spec 66 335 3665
spec 5322 1 5323
* 980 309
= 184 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 623
all 5330
all 5331
* 607 142
s 5333
* 5334 5
s 5335
= 334 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 127
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 89
imp 5332 5350
imp 5351 89
imp 5352 89
imp 288 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 3882
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
= 805 1860
imp 5367 89
all 5368
imp 5369 89
imp 5366 5370
imp 5370 5366
imp 5372 89
imp 5371 5373
imp 1448 3925
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 5319
imp 5319 5379
imp 5381 89
imp 5380 5382
imp 5383 89
= 265 430
imp 5385 89
all 5386
imp 5387 89
all 5384
imp 5389 89
imp 5388 5390
mp 5389 3665 3665
intro 5392
intro 5393
mp 5391 3665 5394
intro 5395
dne 5396
spec 5384 577 5397
mp 5371 3665 3665
intro 5399
intro 5400
mp 5374 5398 5401
intro 5402
dne 5403
imp 574 3882
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 5366
imp 5366 5409
imp 5411 89
imp 5410 5412
imp 1139 446
all 5414
all 5415
= 769 1144
imp 5417 89
all 5418
imp 5419 89
+ 1149 142
= 17 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5420 5426
imp 5427 89
imp 5428 89
imp 5416 5429
imp 5430 89
imp 5431 89
imp 288 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 4740 623
all 5441
all 5442
= 838 4761
imp 5444 89
all 5445
imp 5446 89
+ 4766 335
= 17 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5447 5453
imp 5454 89
imp 5455 89
imp 5443 5456
imp 5457 89
imp 5458 89
imp 288 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 475 3925
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
* 1060 309
= 184 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 834
all 5478
all 5479
* 818 142
s 5481
* 5482 5
s 5483
= 334 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 127
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
imp 5497 89
imp 5480 5498
imp 5499 89
imp 5500 89
imp 288 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 3925
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5472 5514
imp 5514 5472
imp 5516 89
imp 5515 5517
imp 5518 89
imp 5467 5519
imp 1929 5520
imp 1899 5521
imp 1859 5522
imp 1766 5523
imp 1409 5524
imp 1258 5525
imp 666 5526
imp 1064 834
all 5528
all 5529
imp 5530 4897
imp 5531 89
imp 5532 89
imp 288 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
* 4741 5
+ 17 5542
* 4741 1
+ 51 5544
= 5543 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 574 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
* 1065 309
= 184 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 996
all 5564
all 5565
* 980 142
s 5567
* 5568 5
s 5569
= 334 5570
imp 5571 89
all 5572
imp 5573 89
* 1 5570
+ 5575 127
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
imp 5583 89
imp 5566 5584
imp 5585 89
imp 5586 89
imp 288 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 5553
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5558 5600
imp 5600 5558
imp 5602 89
imp 5601 5603
imp 5604 89
imp 5541 5605
imp 1929 5606
imp 1899 5607
imp 1859 5608
imp 1766 5609
imp 1409 5610
imp 1258 5611
imp 666 5612
all 5613
imp 293 996
all 5615
all 5616
imp 5617 1291
imp 5618 89
imp 5619 89
imp 288 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
* 4071 5
+ 17 5629
* 4071 1
+ 51 5631
= 5630 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 574 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
* 5 1060
s 5646
+ 5647 1
= 5648 315
imp 5649 89
all 5650
imp 5651 89
+ 320 5646
= 142 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5652 5658
imp 5659 89
imp 308 5660
imp 1563 5661
all 5662
all 5663
imp 5664 1584
imp 5665 89
imp 5666 89
imp 288 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 5640
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5645 5680
imp 5680 5645
imp 5682 89
imp 5681 5683
imp 5684 89
imp 5628 5685
imp 1929 5686
imp 1899 5687
imp 1859 5688
imp 1766 5689
imp 1409 5690
imp 1258 5691
imp 666 5692
all 5693
all 5694
* 4188 5
+ 17 5696
* 4188 1
+ 51 5698
= 5697 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 574 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 1595 5707
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5712 5717
imp 5717 5712
imp 5719 89
imp 5718 5720
imp 5721 89
imp 1302 5722
imp 1929 5723
imp 1899 5724
imp 1859 5725
imp 1766 5726
imp 1409 5727
imp 1258 5728
imp 666 5729
all 5730
all 5731
all 5732
spec 2989 839 3665
spec 5733 127 5734
spec 5695 335 5735
spec 5614 5 5736
spec 5527 1 5737
mp 666 5738 3665
mp 1258 5739 3665
mp 1409 5740 3665
mp 1766 5741 3665
mp 1859 5742 3665
mp 1899 5743 3665
mp 1929 5744 3665
mp 5440 5745 3665
mp 5410 3665 3665
intro 5747
intro 5748
mp 5413 5746 5749
intro 5750
dne 5751
imp 1633 3925
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
spec 5755 1 3665
mp 574 3665 3665
= 3753 309
imp 5760 89
all 5761
imp 5762 89
= 3873 289
imp 5764 89
all 5765
imp 5766 89
+ 127 803
+ 17 805
= 5768 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
+ 127 3914
+ 17 3916
= 5777 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5776 5785
imp 5767 5786
= 3916 430
imp 5788 89
all 5789
imp 5790 89
+ 127 5542
+ 17 5544
= 5792 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 1232 5800
imp 5791 5801
all 5802
= 5544 127
imp 5804 89
all 5805
imp 5806 89
+ 127 5629
+ 17 5631
= 5808 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 2631 5816
imp 5807 5817
all 5818
all 5819
spec 2652 1082 3665
spec 5820 335 5821
spec 5803 1 5822
spec 5787 51 5823
= 1083 4918
imp 5825 89
all 5826
imp 5827 89
+ 4923 430
= 17 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5828 5834
imp 5835 89
imp 5836 89
imp 4915 5837
imp 5838 89
imp 5839 89
imp 288 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 3055 4881
all 5849
all 5850
s 3584
+ 5852 1
= 5853 3060
imp 5854 89
all 5855
imp 5856 89
+ 3065 3584
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5857 5863
imp 5864 89
imp 5865 89
imp 5851 5866
imp 5867 89
imp 5868 89
imp 288 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
= 265 1082
imp 5878 89
all 5879
imp 5880 89
= 265 3359
imp 5882 89
all 5883
imp 5884 89
imp 3055 5004
all 5886
all 5887
s 4741
+ 5889 1
= 5890 3060
imp 5891 89
all 5892
imp 5893 89
+ 3065 4741
= 17 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5894 5900
imp 5901 89
imp 5902 89
imp 5888 5903
imp 5904 89
imp 5905 89
imp 288 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
= 184 4071
imp 5915 89
all 5916
imp 5917 89
imp 5918 5004
all 5919
all 5920
* 5852 5
s 5922
= 334 5923
imp 5924 89
all 5925
imp 5926 89
* 1 5923
+ 5928 127
= 17 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
imp 5936 89
imp 5921 5937
imp 5938 89
imp 5939 89
imp 288 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 5251
imp 5914 5949
imp 5885 5950
= 265 1084
imp 5952 89
all 5953
imp 5954 89
* 5 4320
s 5956
+ 5957 1
= 5958 315
imp 5959 89
all 5960
imp 5961 89
+ 320 5956
= 142 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5962 5968
imp 5969 89
imp 308 5970
imp 3055 5971
all 5972
all 5973
= 769 3060
imp 5975 89
all 5976
imp 5977 89
+ 3065 142
= 17 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5978 5984
imp 5985 89
imp 5986 89
imp 5974 5987
imp 5988 89
imp 5989 89
imp 288 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
= 184 4188
imp 5999 89
all 6000
imp 6001 89
imp 6002 5971
all 6003
all 6004
* 5889 5
s 6006
= 334 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 127
= 17 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 89
imp 6005 6021
imp 6022 89
imp 6023 89
imp 288 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 1417
imp 5998 6033
imp 5955 6034
all 6035
* 5 4446
s 6037
+ 6038 1
= 6039 315
imp 6040 89
all 6041
imp 6042 89
+ 320 6037
= 142 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
imp 308 6051
imp 3055 6052
all 6053
all 6054
imp 6055 5987
imp 6056 89
imp 6057 89
imp 288 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 293 6052
all 6067
all 6068
imp 6069 352
imp 6070 89
imp 6071 89
imp 288 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 1417
imp 6066 6081
imp 408 6082
all 6083
all 6084
v n17
s 6086
* 5 6087
s 6088
+ 6089 1
= 6090 315
imp 6091 89
all 6092
imp 6093 89
+ 320 6088
= 142 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 308 6102
imp 721 6103
all 6104
all 6105
imp 6106 784
imp 6107 89
imp 6108 89
imp 288 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 293 6103
all 6118
all 6119
imp 6120 352
imp 6121 89
imp 6122 89
imp 288 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 1417
imp 6117 6132
imp 147 6133
all 6134
all 6135
all 6136
spec 3050 1082 3665
spec 6137 51 6138
spec 6085 839 6139
spec 6036 1082 6140
spec 5951 335 6141
= 2 430
imp 6143 89
all 6144
imp 6145 89
imp 112 2012
spec 190 0 3665
spec 6147 289 6148
spec 112 289 3665
mp 6146 6149 6150
mp 5881 6142 6151
spec 3085 1082 3665
mp 5877 6152 6153
mp 5848 6154 3665
mp 5763 5824 6155
mp 648 6156 3665
mp 3881 5759 6157
intro 6158
mp 5406 5758 6159
intro 6160
intro 6161
mp 648 3665 3665
intro 6163
intro 6164
mp 1554 3665 6165
intro 6166
dne 6167
mp 648 6162 6168
intro 6169
intro 5759
intro 6171
mp 1554 3665 6172
intro 6173
dne 6174
mp 574 6170 6175
intro 6176
mp 1555 6177 3665
mp 5757 3665 6178
intro 6179
gen 6180
mp 1557 3665 6181
intro 6182
dne 6183
mp 5409 5752 6184
mp 5366 5404 6185
subst 5319 577 5320 5324 6186
mp 5088 5315 6187
intro 6188
mp 4130 3665 6189
imp 1633 1456
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
* 4319 309
= 184 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 623
all 6201
all 6202
* 1065 142
s 6204
* 6205 5
s 6206
= 334 6207
imp 6208 89
all 6209
imp 6210 89
* 1 6207
+ 6212 127
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6211 6218
imp 6219 89
imp 6220 89
imp 6203 6221
imp 6222 89
imp 6223 89
imp 288 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 4360
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
= 184 4187
imp 6238 89
all 6239
imp 6240 89
imp 6241 446
all 6242
all 6243
s 5542
= 334 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 127
= 17 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
imp 6258 89
imp 6244 6259
imp 6260 89
imp 6261 89
imp 288 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 1456
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 3211 834
all 6276
all 6277
imp 6278 3232
imp 6279 89
imp 6280 89
imp 288 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 4489
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
all 6294
imp 4379 6295
imp 574 4489
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 3243 4586
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
all 6306
imp 6301 6307
all 6308
spec 3252 335 3665
spec 6309 17 6310
spec 6296 430 6311
* 1060 4187
= 184 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 834
all 6318
all 6319
* 818 1060
s 6321
* 6322 5
s 6323
= 334 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 127
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
imp 6337 89
imp 6320 6338
imp 6339 89
imp 6340 89
imp 288 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 1456
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6275 6354
imp 6354 6275
imp 6356 89
imp 6355 6357
= 4661 1086
imp 6359 89
all 6360
imp 6361 89
+ 1091 309
= 17 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6362 6368
imp 6369 89
imp 6370 89
imp 5530 6371
imp 6372 89
imp 6373 89
imp 288 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 5595 4360
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 4379 6387
imp 6387 4379
imp 6389 89
imp 6388 6390
imp 6391 89
imp 6382 6392
imp 1929 6393
imp 1899 6394
imp 1859 6395
imp 1766 6396
imp 1409 6397
imp 1258 6398
imp 666 6399
= 184 1065
imp 6401 89
all 6402
imp 6403 89
imp 6404 996
all 6405
all 6406
s 3914
= 769 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 142
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 89
imp 6407 6422
imp 6423 89
imp 6424 89
imp 288 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
* 4187 309
= 184 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 5661
all 6439
all 6440
* 1060 142
s 6442
* 6443 5
s 6444
= 334 6445
imp 6446 89
all 6447
imp 6448 89
* 1 6445
+ 6450 127
= 17 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6449 6456
imp 6457 89
imp 6458 89
imp 6441 6459
imp 6460 89
imp 6461 89
imp 288 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 4489
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6301 6475
imp 6475 6301
imp 6477 89
imp 6476 6478
imp 6479 89
imp 6433 6480
imp 1929 6481
imp 1899 6482
imp 1859 6483
imp 1766 6484
imp 1409 6485
imp 1258 6486
imp 666 6487
all 6488
imp 293 5661
all 6490
all 6491
imp 6492 1291
imp 6493 89
imp 6494 89
imp 288 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 574 4586
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
* 5 1065
s 6509
+ 6510 1
= 6511 315
imp 6512 89
all 6513
imp 6514 89
+ 320 6509
= 142 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6515 6521
imp 6522 89
imp 308 6523
imp 1563 6524
all 6525
all 6526
imp 6527 1584
imp 6528 89
imp 6529 89
imp 288 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 4586
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6508 6543
imp 6543 6508
imp 6545 89
imp 6544 6546
imp 6547 89
imp 6503 6548
imp 1929 6549
imp 1899 6550
imp 1859 6551
imp 1766 6552
imp 1409 6553
imp 1258 6554
imp 666 6555
all 6556
all 6557
* 1060 5
+ 17 6559
* 1060 1
+ 51 6561
= 6560 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 574 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 1595 6570
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6575 6580
imp 6580 6575
imp 6582 89
imp 6581 6583
imp 6584 89
imp 1302 6585
imp 1929 6586
imp 1899 6587
imp 1859 6588
imp 1766 6589
imp 1409 6590
imp 1258 6591
imp 666 6592
all 6593
all 6594
all 6595
spec 2989 335 3665
spec 6596 142 6597
spec 6558 309 6598
spec 6489 17 6599
spec 6400 430 6600
mp 666 6601 3665
mp 1258 6602 3665
mp 1409 6603 3665
mp 1766 6604 3665
mp 1859 6605 3665
mp 1899 6606 3665
mp 1929 6607 3665
mp 5467 6608 3665
mp 6356 3665 3665
intro 6610
intro 6611
mp 6358 6609 6612
intro 6613
dne 6614
imp 6349 89
all 6616
imp 429 996
all 6618
all 6619
imp 6620 464
imp 6621 89
imp 6622 89
imp 288 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
spec 2454 142 3665
spec 6634 3979 6635
* 1065 4319
= 184 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 996
all 6642
all 6643
* 980 1065
s 6645
* 6646 5
s 6647
= 334 6648
imp 6649 89
all 6650
imp 6651 89
* 1 6648
+ 6653 127
= 17 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6652 6659
imp 6660 89
imp 6661 89
imp 6644 6662
imp 6663 89
imp 6664 89
imp 288 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 4360
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
spec 6676 1 3665
mp 6349 3665 3665
imp 5185 730
all 6681
imp 6682 746
imp 6682 89
imp 6684 760
imp 6685 89
imp 6683 6686
imp 6687 89
imp 308 6688
imp 4740 6689
all 6690
all 6691
+ 6322 1
= 6693 4761
imp 6694 89
all 6695
imp 6696 89
+ 4766 6321
= 17 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6697 6703
imp 6704 89
imp 6705 89
imp 6692 6706
imp 6707 89
imp 6708 89
imp 717 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 1056 5093
all 6718
+ 6646 1
= 6720 1086
imp 6721 89
all 6722
imp 6723 89
+ 1091 6645
= 17 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6724 6730
imp 6731 89
imp 6732 89
imp 1081 6733
imp 6734 89
imp 6735 89
imp 717 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6673 4359
imp 6744 6745
imp 1059 6746
imp 1929 6747
imp 1899 6748
imp 1859 6749
imp 1766 6750
imp 1409 6751
imp 1258 6752
imp 666 6753
imp 5123 5112
all 6755
= 59 4187
imp 6757 89
all 6758
imp 6759 89
imp 6760 730
all 6761
imp 6762 746
imp 6762 89
imp 6764 760
imp 6765 89
imp 6763 6766
imp 6767 89
imp 308 6768
imp 6404 6769
all 6770
all 6771
imp 6772 6422
imp 6773 89
imp 6774 89
imp 717 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 429 5661
all 6784
all 6785
imp 6786 464
imp 6787 89
imp 6788 89
imp 288 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 4488
imp 6783 6798
imp 6756 6799
imp 1929 6800
imp 1899 6801
imp 1859 6802
imp 1766 6803
imp 1409 6804
imp 1258 6805
imp 666 6806
all 6807
imp 5174 703
all 6809
= 59 4319
imp 6811 89
all 6812
imp 6813 89
imp 6814 730
all 6815
imp 6816 746
imp 6816 89
imp 6818 760
imp 6819 89
imp 6817 6820
imp 6821 89
imp 308 6822
imp 6241 6823
all 6824
all 6825
= 769 6245
imp 6827 89
all 6828
imp 6829 89
+ 6250 142
= 17 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
imp 6838 89
imp 6826 6839
imp 6840 89
imp 6841 89
imp 717 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 574 4585
imp 6850 6851
imp 6810 6852
imp 1929 6853
imp 1899 6854
imp 1859 6855
imp 1766 6856
imp 1409 6857
imp 1258 6858
imp 666 6859
all 6860
all 6861
spec 3263 309 3665
spec 6862 335 6863
spec 6808 4053 6864
spec 6754 1 6865
mp 666 6866 3665
mp 1258 6867 3665
mp 1409 6868 3665
mp 1766 6869 3665
mp 1859 6870 3665
mp 1899 6871 3665
mp 1929 6872 3665
imp 4251 1057
all 6874
spec 5117 309 5118
= 5208 5923
imp 6877 89
all 6878
imp 6879 89
+ 5928 607
= 17 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6880 6886
imp 6887 89
imp 6888 89
imp 5921 6889
imp 6890 89
imp 6891 89
imp 288 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6032 5116
imp 429 6052
all 6902
all 6903
imp 6904 464
imp 6905 89
imp 6906 89
imp 288 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 725 1489
all 6916
imp 6915 6917
all 6918
imp 4977 256
imp 4251 6920
all 6921
imp 574 5125
all 6923
all 6924
imp 5116 6925
spec 2977 335 3665
spec 6926 3359 6927
imp 4977 5093
all 6929
= 59 4741
imp 6931 89
all 6932
imp 6933 89
imp 6934 1489
all 6935
imp 6934 256
imp 1488 6937
all 6938
imp 6936 6939
spec 2884 3359 3665
spec 6940 335 6941
imp 3055 834
all 6943
all 6944
= 1083 3060
imp 6946 89
all 6947
imp 6948 89
+ 3065 430
= 17 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6949 6955
imp 6956 89
imp 6957 89
imp 6945 6958
imp 6959 89
imp 6960 89
imp 288 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
= 265 818
imp 6970 89
all 6971
imp 6972 89
= 184 4319
imp 6974 89
all 6975
imp 6976 89
imp 6977 996
all 6978
all 6979
s 5629
= 334 6981
imp 6982 89
all 6983
imp 6984 89
* 1 6981
+ 6986 127
= 17 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
imp 6994 89
imp 6980 6995
imp 6996 89
imp 6997 89
imp 288 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 5553
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
= 184 4445
imp 7012 89
all 7013
imp 7014 89
imp 7015 5661
all 7016
all 7017
s 5696
= 334 7019
imp 7020 89
all 7021
imp 7022 89
* 1 7019
+ 7024 127
= 17 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7023 7030
imp 7031 89
imp 7032 89
imp 7018 7033
imp 7034 89
imp 7035 89
imp 288 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 5640
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
= 265 980
imp 7050 89
all 7051
imp 7052 89
imp 3055 996
all 7054
all 7055
imp 7056 3074
imp 7057 89
imp 7058 89
imp 288 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 6936
imp 7053 7068
imp 7049 7069
imp 1929 7070
imp 1899 7071
imp 1859 7072
imp 1766 7073
imp 1409 7074
imp 1258 7075
imp 666 7076
= 184 6086
imp 7078 89
all 7079
imp 7080 89
imp 7081 6524
all 7082
all 7083
* 4320 5
s 7085
= 334 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 127
= 17 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
imp 7099 89
imp 7084 7100
imp 7101 89
imp 7102 89
imp 288 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 5707
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
= 25 1060
imp 7117 89
all 7118
imp 7119 89
= 59 4071
imp 7121 89
all 7122
imp 7123 89
imp 7124 1489
all 7125
imp 6797 7126
imp 7120 7127
imp 7116 7128
imp 1929 7129
imp 1899 7130
imp 1859 7131
imp 1766 7132
imp 1409 7133
imp 1258 7134
imp 666 7135
all 7136
* 5 4187
s 7138
+ 7139 1
= 7140 315
imp 7141 89
all 7142
imp 7143 89
+ 320 7138
= 142 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7144 7150
imp 7151 89
imp 308 7152
imp 721 7153
all 7154
all 7155
imp 7156 1212
imp 7157 89
imp 7158 89
imp 288 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
+ 17 7085
* 4320 1
+ 51 7169
= 7168 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7167 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 429 6524
all 7184
all 7185
imp 7186 464
imp 7187 89
imp 7188 89
imp 288 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
= 59 4188
imp 7198 89
all 7199
imp 7200 89
imp 7201 1489
all 7202
imp 7197 7203
imp 1919 7204
imp 7183 7205
imp 1929 7206
imp 1899 7207
imp 1859 7208
imp 1766 7209
imp 1409 7210
imp 1258 7211
imp 666 7212
all 7213
all 7214
* 4446 5
+ 17 7216
* 4446 1
+ 51 7218
= 7217 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 1910 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
= 59 4320
imp 7233 89
all 7234
imp 7235 89
imp 7236 1489
all 7237
imp 475 7238
imp 1919 7239
imp 7232 7240
imp 1929 7241
imp 1899 7242
imp 1859 7243
imp 1766 7244
imp 1409 7245
imp 1258 7246
imp 666 7247
all 7248
all 7249
all 7250
spec 3275 3359 3665
spec 7251 335 7252
spec 7215 607 7253
spec 7137 51 7254
spec 7077 335 7255
mp 666 7256 3665
mp 1258 7257 3665
mp 1409 7258 3665
mp 1766 7259 3665
mp 1859 7260 3665
mp 1899 7261 3665
mp 1929 7262 3665
= 4480 818
imp 7264 89
all 7265
imp 7266 89
imp 7011 7267
imp 7267 7011
imp 7269 89
imp 7268 7270
imp 6797 5640
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
= 4577 5
imp 7277 89
all 7278
imp 7279 89
imp 7276 7280
imp 7280 7276
imp 7282 89
imp 7281 7283
imp 7284 89
all 7285
imp 7286 89
imp 6973 7287
mp 7286 3665 3665
intro 7289
intro 7290
mp 7288 3665 7291
intro 7292
dne 7293
spec 7285 607 7294
mp 7269 3665 3665
intro 7296
intro 7297
mp 7271 7295 7298
intro 7299
dne 7300
spec 92 607 3665
mp 7267 7301 7302
mp 7011 7263 7303
spec 3963 607 3964
mp 4973 3665 3665
intro 7306
intro 7307
mp 4983 3665 7308
intro 7309
dne 7310
mp 4973 7305 7311
mp 6973 7304 7312
spec 3085 335 3665
mp 6969 7313 7314
mp 6930 6942 7315
mp 6922 6928 7316
spec 6919 1082 7317
spec 6901 309 7318
mp 6900 7319 3665
mp 6875 6876 7320
mp 6719 6873 7321
imp 6404 5004
all 7323
all 7324
= 5218 6408
imp 7326 89
all 7327
imp 7328 89
+ 6413 818
= 17 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7329 7335
imp 7336 89
imp 7337 89
imp 7325 7338
imp 7339 89
imp 7340 89
imp 288 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 6241 5971
all 7350
all 7351
= 5229 6245
imp 7353 89
all 7354
imp 7355 89
+ 6250 980
= 17 7357
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 7356 7362
imp 7363 89
imp 7364 89
imp 7352 7365
imp 7366 89
imp 7367 89
imp 288 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
= 6720 1827
imp 7377 89
all 7378
imp 7379 89
+ 1832 6645
= 17 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7380 7386
imp 7387 89
imp 7388 89
imp 1822 7389
imp 7390 89
imp 7391 89
imp 717 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 6032 7400
imp 7376 7401
imp 6977 6052
all 7403
all 7404
= 769 6981
imp 7406 89
all 7407
imp 7408 89
+ 6986 142
= 17 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7409 7415
imp 7416 89
imp 7417 89
imp 7405 7418
imp 7419 89
imp 7420 89
imp 288 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
= 184 4320
imp 7430 89
all 7431
imp 7432 89
imp 7433 6052
all 7434
all 7435
* 4072 5
s 7437
= 334 7438
imp 7439 89
all 7440
imp 7441 89
* 1 7438
+ 7443 127
= 17 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7442 7449
imp 7450 89
imp 7451 89
imp 7436 7452
imp 7453 89
imp 7454 89
imp 288 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
* 142 4187
s 7464
+ 7465 1
= 7466 1827
imp 7467 89
all 7468
imp 7469 89
+ 1832 7464
= 17 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 7478 89
imp 1822 7479
imp 7480 89
imp 7481 89
imp 717 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7463 7490
imp 7429 7491
all 7492
imp 6120 1291
imp 7494 89
imp 7495 89
imp 288 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 1306 6103
all 7505
all 7506
imp 7507 1326
imp 7508 89
imp 7509 89
imp 288 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
* 142 4319
s 7519
+ 7520 1
= 7521 1827
imp 7522 89
all 7523
imp 7524 89
+ 1832 7519
= 17 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7525 7531
imp 7532 89
imp 7533 89
imp 1822 7534
imp 7535 89
imp 7536 89
imp 717 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7518 7545
imp 7504 7546
all 7547
all 7548
spec 3283 607 3665
mp 666 7550 3665
mp 1258 7551 3665
mp 1409 7552 3665
mp 1766 7553 3665
mp 1859 7554 3665
mp 1899 7555 3665
mp 1929 7556 3665
mp 4984 7557 3665
spec 7549 430 7558
spec 7493 289 7559
spec 7402 309 7560
mp 7349 7561 3665
mp 6900 7562 3665
mp 6717 7322 7563
mp 6349 7564 3665
mp 1455 6680 7565
intro 7566
mp 6351 6679 7567
intro 7568
mp 6678 3665 7569
intro 7570
gen 7571
mp 6617 6636 7572
intro 7573
dne 7574
mp 6354 6615 7575
mp 6275 6312 7576
spec 6237 1 7577
subst 4379 805 5 3665 7578
mp 6195 3665 7579
intro 7580
gen 7581
mp 4128 3665 7582
intro 7583
dne 7584
intro 7585
mp 4131 6190 7586
intro 7587
gen 7588
mp 4135 5084 7589
intro 7590
mp 4138 5075 7591
imp 1661 256
imp 1056 7593
all 7594
imp 1488 5112
all 7596
imp 6917 7597
spec 2884 309 3665
spec 7598 142 7599
= 334 4761
imp 7601 89
all 7602
imp 7603 89
+ 4766 127
= 17 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
imp 4760 7613
imp 7614 89
imp 7615 89
imp 288 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 6917
imp 429 4881
all 7626
all 7627
imp 7628 464
imp 7629 89
imp 7630 89
imp 288 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 5125
all 7640
imp 3572 256
imp 1056 7642
all 7643
imp 574 5176
all 7645
all 7646
imp 6917 7647
spec 2977 309 3665
spec 7648 476 7649
imp 3572 1057
all 7651
imp 4725 1489
all 7653
imp 1488 5179
all 7655
imp 7654 7656
spec 2884 476 3665
spec 7657 309 7658
= 3857 430
imp 7660 89
all 7661
imp 7662 89
= 1083 430
imp 7664 89
all 7665
imp 7666 89
spec 196 289 3665
= 1083 1082
imp 7669 89
all 7670
imp 7671 89
= 5208 5
imp 7673 89
all 7674
imp 7675 89
imp 7676 7676
imp 5217 7677
= 5218 17
imp 7679 89
all 7680
imp 7681 89
imp 123 5226
imp 7682 7683
all 7684
spec 140 839 3665
spec 7685 839 7686
spec 7678 289 7687
spec 107 839 3665
mp 7672 7688 7689
= 289 0
imp 7691 89
= 3753 5
imp 7693 89
all 7694
imp 7695 89
imp 207 7676
imp 7696 7697
spec 1971 839 3665
spec 7698 289 7699
mp 7663 7700 3665
= 0 289
spec 5264 289 5265
spec 3963 289 3964
mp 4721 3665 3665
intro 7705
intro 7706
mp 4731 3665 7707
intro 7708
dne 7709
mp 4721 7704 7710
mp 5388 7703 7711
= 1 430
refl 289
law 7714
subst 7713 289 0 3665 7715
mp 7702 7712 7716
intro 7717
mp 7692 7701 7718
mp 7667 7690 7719
mp 7667 7668 7720
intro 7721
mp 4729 3665 3665
intro 7723
intro 7724
mp 4731 3665 7725
intro 7726
dne 7727
spec 4728 1 7728
mp 3572 7729 3665
mp 257 7730 3665
subst 725 1 839 7731 3665
mp 7663 7722 7732
intro 7733
dne 7734
intro 7735
intro 7736
gen 7737
mp 7652 7659 7738
mp 7644 7650 7739
spec 7641 335 7740
spec 7625 142 7741
mp 4717 7742 3665
mp 7595 7600 7743
mp 4121 7592 7744
mp 4117 4119 7745
intro 7746
mp 4070 3665 7747
intro 7748
gen 7749
mp 4038 4043 7750
intro 7751
dne 7752
intro 7753
subst 3896 1 335 3665 3665
mp 4009 7754 7755
intro 7756
imp 1662 89
= 7 309
imp 7759 89
all 7760
imp 7761 89
= 397 607
imp 7763 89
all 7764
imp 7765 89
= 414 607
imp 7767 89
imp 412 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 408 7773
imp 7774 89
imp 404 7775
imp 7776 89
imp 7777 3883
imp 7766 7778
imp 396 7779
all 7780
all 7781
all 7782
imp 4740 560
all 7784
all 7785
imp 7786 7613
imp 7787 89
imp 7788 89
imp 288 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 3866
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 1064 446
all 7803
all 7804
imp 7805 5144
imp 7806 89
imp 7807 89
imp 288 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 3762
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
= 397 818
imp 7822 89
all 7823
imp 7824 89
= 414 818
imp 7826 89
imp 412 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 408 7832
imp 7833 89
imp 404 7834
imp 7835 89
imp 7836 5375
imp 7825 7837
imp 396 7838
all 7839
all 7840
all 7841
= 7 289
imp 7843 89
all 7844
imp 7845 89
imp 3840 89
imp 7846 7847
imp 269 7848
imp 7842 7849
imp 7821 7850
imp 1929 7851
imp 1899 7852
imp 1859 7853
imp 1766 7854
imp 1409 7855
imp 1258 7856
imp 666 7857
imp 973 3882
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 6631 5553
imp 425 7864
imp 401 7865
imp 396 7866
all 7867
all 7868
all 7869
imp 3887 89
imp 1885 7871
imp 269 7872
imp 7870 7873
imp 7863 7874
imp 1929 7875
imp 1899 7876
imp 1859 7877
imp 1766 7878
imp 1409 7879
imp 1258 7880
imp 666 7881
all 7882
imp 1448 5640
imp 425 7884
imp 401 7885
imp 396 7886
all 7887
all 7888
all 7889
imp 5472 89
imp 1885 7891
imp 269 7892
imp 7890 7893
imp 5757 7894
imp 1929 7895
imp 1899 7896
imp 1859 7897
imp 1766 7898
imp 1409 7899
imp 1258 7900
imp 666 7901
all 7902
all 7903
spec 1960 336 3665
spec 7904 5 7905
spec 7883 335 7906
spec 7858 1 7907
mp 666 7908 3665
mp 1258 7909 3665
mp 1409 7910 3665
mp 1766 7911 3665
mp 1859 7912 3665
mp 1899 7913 3665
mp 1929 7914 3665
mp 7802 7915 3665
mp 7783 7916 3665
mp 269 3665 3665
intro 7918
intro 7919
mp 3848 3665 7920
intro 7921
dne 7922
mp 269 7917 7923
= 8 309
imp 7925 89
all 7926
imp 7927 89
spec 225 1 3665
spec 224 335 7929
imp 1112 89
spec 1971 1 3665
spec 1970 335 7932
imp 7802 1661
imp 1661 7802
imp 7935 89
imp 7934 7936
mp 3846 3665 3665
intro 7938
intro 7939
mp 3848 3665 7940
intro 7941
dne 7942
spec 3845 335 7943
mp 7934 3665 3665
intro 7945
intro 7946
mp 7937 7944 7947
intro 7948
dne 7949
mp 7802 7950 3665
mp 1661 7933 7951
= 0 335
spec 5264 335 5265
spec 3963 335 3964
mp 3466 3665 3665
intro 7956
intro 7957
mp 3476 3665 7958
intro 7959
dne 7960
mp 3466 7955 7961
mp 1118 7954 7962
= 1 309
refl 335
law 7965
subst 7964 335 0 3665 7966
mp 7953 7963 7967
intro 7968
mp 7931 7952 7969
mp 7928 7930 7970
mp 7758 7971 3665
mp 7762 7924 7972
imp 3871 92
imp 92 3871
imp 7975 89
imp 7974 7976
spec 3845 1 7943
mp 7975 3665 3665
intro 7979
intro 7980
mp 7977 7978 7981
intro 7982
dne 7983
spec 92 1 3665
mp 92 7984 7985
mp 3871 7973 7986
intro 7987
dne 7988
mp 1662 3665 7989
intro 7990
mp 1662 3665 3665
intro 7992
mp 7758 7991 7993
intro 7994
dne 7995
mp 1662 7757 7996
mp 3996 3665 7997
intro 7998
gen 7999
mp 3851 3974 8000
intro 8001
dne 8002
intro 8003
mp 3796 3665 3665
intro 8005
intro 8006
mp 3798 3665 8007
intro 8008
dne 8009
mp 3796 8004 8010
intro 8011
mp 3769 3665 3665
intro 8013
intro 8014
mp 3798 3665 8015
intro 8016
dne 8017
mp 3769 8012 8018
intro 8019
mp 3799 3665 3665
intro 8021
intro 8022
mp 3801 3665 8023
intro 8024
dne 8025
mp 3799 8020 8026
intro 8027
mp 3735 3665 3665
intro 8029
intro 8030
mp 3801 3665 8031
intro 8032
dne 8033
mp 3735 8028 8034
intro 8035
mp 3802 3665 3665
intro 8037
intro 8038
mp 3804 3665 8039
intro 8040
dne 8041
mp 3802 8036 8042
intro 8043
mp 3692 3665 3665
intro 8045
intro 8046
mp 3804 3665 8047
intro 8048
dne 8049
mp 3692 8044 8050
intro 8051
mp 3805 3665 3665
intro 8053
intro 8054
mp 3807 3665 8055
intro 8056
dne 8057
mp 3805 8052 8058
intro 8059
mp 3807 3665 7920
intro 8061
dne 8062
mp 269 8060 8063
intro 8064
mp 3808 8065 3665
mp 3836 3665 8066
intro 8067
gen 8068
mp 3810 3819 8069
intro 8070
dne 8071
intro 8072
intro 8073
intro 8074
intro 8075
intro 8076
intro 8077
intro 8078
intro 8079
intro 8080
intro 8081
intro 8082
gen 8083
gen 8084
gen 8085
gen 8086
mp 3339 3688 8087
intro 8088
spec 1858 1 3665
intro 8090
intro 8091
intro 8092
intro 8093
intro 8094
intro 8095
intro 8096
gen 8097
mp 3284 8089 8098
intro 8099
imp 837 4025
imp 8101 89
imp 8102 89
imp 288 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 1456
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
= 128 142
imp 8117 89
all 8118
imp 8119 89
imp 973 4253
imp 8120 8121
imp 8116 8122
imp 1142 3708
imp 8124 89
imp 8125 89
imp 288 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 4360
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
= 25 335
imp 8140 89
all 8141
imp 8142 89
imp 1448 5116
imp 8143 8144
imp 8139 8145
all 8146
imp 721 5661
all 8148
all 8149
imp 8150 1212
imp 8151 89
imp 8152 89
imp 288 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 4489
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 6631 6917
imp 1919 8167
imp 8166 8168
all 8169
all 8170
imp 1910 4586
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 475 5125
imp 1919 8177
imp 8176 8178
all 8179
all 8180
all 8181
spec 1928 142 3665
spec 8182 127 8183
spec 8171 17 8184
spec 8147 5 8185
spec 8123 1 8186
intro 8187
intro 8188
intro 8189
intro 8190
intro 8191
intro 8192
intro 8193
gen 8194
gen 8195
gen 8196
gen 8197
gen 8198
mp 3276 8100 8199
intro 8200
imp 702 256
imp 1661 8202
all 8203
imp 5123 730
all 8205
imp 8206 746
imp 8206 89
imp 8208 760
imp 8209 89
imp 8207 8210
imp 8211 89
imp 308 8212
imp 817 8213
all 8214
all 8215
imp 8216 855
imp 8217 89
imp 8218 89
imp 717 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 1633 1869
imp 8227 8228
imp 8204 8229
imp 4251 7593
all 8231
imp 5174 730
all 8233
imp 8234 746
imp 8234 89
imp 8236 760
imp 8237 89
imp 8235 8238
imp 8239 89
imp 308 8240
imp 1139 8241
all 8242
all 8243
imp 8244 5429
imp 8245 89
imp 8246 89
imp 717 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 637 648
imp 8255 8256
imp 8232 8257
all 8258
imp 1056 703
all 8260
= 769 4761
imp 8262 89
all 8263
imp 8264 89
+ 4766 142
= 17 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8265 8271
imp 8272 89
imp 8273 89
imp 6692 8274
imp 8275 89
imp 8276 89
imp 717 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 574 1455
imp 8285 8286
imp 8261 8287
all 8288
all 8289
mp 1255 3665 3665
intro 8291
intro 8292
mp 1257 3665 8293
intro 8294
dne 8295
mp 802 3665 3665
intro 8297
intro 8298
mp 1254 8296 8299
intro 8300
dne 8301
spec 801 127 8302
spec 8290 17 8303
spec 8259 5 8304
spec 8230 1 8305
intro 8306
intro 8307
intro 8308
intro 8309
intro 8310
intro 8311
intro 8312
gen 8313
gen 8314
gen 8315
gen 8316
mp 3264 8201 8317
intro 8318
* 289 476
= 184 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 446
all 8325
all 8326
* 335 364
s 8328
* 8329 5
s 8330
= 334 8331
imp 8332 89
all 8333
imp 8334 89
* 1 8331
+ 8336 127
= 17 8337
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 8335 8342
imp 8343 89
imp 8344 89
imp 8327 8345
imp 8346 89
imp 8347 89
imp 288 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 1870
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 3248 8361
all 8362
* 309 0
= 184 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 560
all 8369
all 8370
* 142 0
s 8372
* 8373 5
s 8374
= 334 8375
imp 8376 89
all 8377
imp 8378 89
* 1 8375
+ 8380 127
= 17 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8379 8386
imp 8387 89
imp 8388 89
imp 8371 8389
imp 8390 89
imp 8391 89
imp 288 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 586
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
ind 3248
* 1 0
* 5 0
= 1 8408
mul0 1
law 8410
refl 8407
law 8412
subst 8409 8407 0 8411 8413
imp 2900 1996
imp 8415 89
imp 8416 89
imp 288 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
+ 51 1372
= 8426 1375
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 8425 8434
imp 8435 89
imp 1976 560
all 8437
all 8438
imp 8439 2913
imp 8440 89
imp 8441 89
imp 288 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 586
imp 8451 89
imp 8452 89
spec 8453 51 3665
spec 2007 5 3665
mp 8425 3665 8455
= 576 2602
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
spec 3095 17 3665
spec 8463 51 8464
mp 8433 8456 8465
intro 8466
mp 8436 8454 8467
intro 8468
subst 1890 0 8407 8414 8469
mp 8405 8406 8470
+ 59 5
+ 69 17
= 8473 1
+ 64 5
* 17 6
= 1 8476
= 8476 1
* 5 265
+ 51 5
* 17 8480
= 8481 1
+ 5 64
= 25 42
spec 15 5 3665
spec 8484 64 8485
* 5 51
+ 8487 59
* 17 51
+ 8489 69
= 8490 1
+ 5 59
+ 17 69
= 8493 25
* 1 17
= 70 8495
spec 66 5 3665
spec 8496 1 8497
refl 8492
law 8499
subst 8494 59 64 8498 8500
+ 1 69
= 8490 8502
spec 53 5 3665
refl 8488
law 8505
subst 8503 8487 5 8504 8506
subst 8491 8492 8483 8501 8507
* 17 265
+ 8489 70
= 8509 8510
* 127 8
+ 163 397
= 8512 8513
all 8514
spec 74 5 3665
spec 8515 51 8516
spec 8511 1 8517
subst 8482 8488 8483 8508 8518
subst 8482 8483 8475 8486 8519
= 8476 70
= 6 1
+ 1 51
spec 15 1 3665
spec 14 51 8524
+ 5 51
= 1 8526
= 8526 1
+ 1 0
s 8529
+ 5 0
s 8531
= 8532 208
add0 1
law 8534
refl 8530
law 8536
subst 8533 8529 1 8535 8537
addS 1 0
law 8539
subst 8528 8530 208 8538 8540
refl 8523
law 8542
subst 8527 8523 208 8541 8543
subst 8522 8523 265 8525 8544
refl 236
law 8546
subst 8521 208 265 8545 8547
subst 8478 8479 8475 8520 8548
subst 8477 236 8475 8549 8547
= 8473 42
refl 8472
law 8552
subst 8551 59 64 8498 8553
subst 8474 8475 236 8550 8554
* 430 289
= 184 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 623
all 8561
all 8562
* 309 335
s 8564
* 8565 5
s 8566
= 334 8567
imp 8568 89
all 8569
imp 8570 89
* 1 8567
+ 8572 127
= 17 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8571 8578
imp 8579 89
imp 8580 89
imp 8563 8581
imp 8582 89
imp 8583 89
imp 288 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 649
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
+ 8556 309
= 184 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 623
all 8603
all 8604
+ 8564 142
s 8606
* 8607 5
s 8608
= 334 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 127
= 17 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
imp 8622 89
imp 8605 8623
imp 8624 89
imp 8625 89
imp 288 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 649
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 1413 8639
imp 8597 8640
imp 293 834
all 8642
all 8643
imp 8644 352
imp 8645 89
imp 8646 89
imp 288 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 1456
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 3163 834
all 8661
all 8662
imp 8663 3184
imp 8664 89
imp 8665 89
imp 288 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 1456
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 1461 8679
imp 8660 8680
all 8681
imp 1633 4360
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 475 4360
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 3195 4360
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8692 8697
imp 8687 8698
all 8699
all 8700
spec 3205 127 3665
spec 8701 17 8702
spec 8682 59 8703
spec 8641 5 8704
mp 3248 8705 3665
mp 1875 8706 3665
subst 1413 8472 236 8555 8707
intro 8708
gen 8709
mp 8363 8471 8710
intro 8711
gen 8712
gen 8713
gen 8714
mp 3253 8319 8715
intro 8716
+ 430 289
= 184 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 623
all 8723
all 8724
+ 309 335
s 8726
* 8727 5
s 8728
= 334 8729
imp 8730 89
all 8731
imp 8732 89
* 1 8729
+ 8734 127
= 17 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8733 8740
imp 8741 89
imp 8742 89
imp 8725 8743
imp 8744 89
imp 8745 89
imp 288 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 649
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 973 649
imp 8760 89
imp 8761 89
all 8762
+ 607 430
= 184 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 834
all 8769
all 8770
s 3159
* 8772 5
s 8773
= 334 8774
imp 8775 89
all 8776
imp 8777 89
* 1 8774
+ 8779 127
= 17 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8778 8785
imp 8786 89
imp 8787 89
imp 8771 8788
imp 8789 89
imp 8790 89
imp 288 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 1456
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
s 2699
+ 8805 1
= 8806 8729
imp 8807 89
all 8808
imp 8809 89
+ 8734 2699
= 17 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 8810 8816
imp 8817 89
imp 8818 89
imp 8725 8819
imp 8820 89
imp 8821 89
imp 288 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
+ 413 638
= 8831 641
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8830 8839
imp 8840 89
spec 8802 59 3665
imp 869 1212
imp 8843 89
imp 8844 89
imp 288 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
= 3007 8774
imp 8854 89
all 8855
imp 8856 89
+ 8779 3005
= 17 8858
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 8857 8863
imp 8864 89
imp 8865 89
imp 8771 8866
imp 8867 89
imp 8868 89
imp 288 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8853 8877
+ 818 309
= 184 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 996
all 8884
all 8885
* 309 127
s 8887
+ 8888 1
+ 430 142
s 8890
* 8891 5
s 8892
= 8889 8893
imp 8894 89
all 8895
imp 8896 89
* 1 8893
+ 8898 8887
= 17 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8897 8904
imp 8905 89
imp 8906 89
imp 8886 8907
imp 8908 89
imp 8909 89
imp 288 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 6631 8918
all 8919
+ 980 309
= 184 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 5661
all 8926
all 8927
+ 607 142
s 8929
* 8930 5
s 8931
= 3007 8932
imp 8933 89
all 8934
imp 8935 89
* 1 8932
+ 8937 3005
= 17 8938
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
imp 8936 8943
imp 8944 89
imp 8945 89
imp 8928 8946
imp 8947 89
imp 8948 89
imp 288 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 6797 8957
all 8958
all 8959
imp 8111 8960
imp 3001 6524
all 8962
all 8963
imp 8964 3025
imp 8965 89
imp 8966 89
imp 288 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 7197 8975
all 8976
all 8977
imp 6631 8978
all 8979
spec 3042 142 3665
spec 8980 127 8981
spec 8961 5 8982
mp 959 8983 3665
spec 8920 17 8984
spec 8878 1 8985
mp 973 8986 3665
mp 8830 3665 8987
+ 2699 803
= 8989 5769
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
* 51 51
spec 56 51 3665
+ 8997 805
= 918 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
refl 59
law 9007
* 51 17
+ 9009 805
= 8989 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 5776 9017
imp 813 9018
+ 335 1030
= 9020 4352
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
+ 3005 1030
+ 9009 1032
= 9028 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 1232 9036
imp 9027 9037
all 9038
+ 309 4478
+ 142 4480
= 9040 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
+ 127 4478
+ 17 4480
= 9049 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
+ 8887 4478
+ 161 4480
= 9058 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9057 9066
imp 9048 9067
all 9068
all 9069
+ 335 4575
+ 142 4577
= 9071 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
+ 127 4575
+ 17 4577
= 9080 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
+ 3005 4575
+ 161 4577
= 9089 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9088 9097
imp 9079 9098
all 9099
all 9100
all 9101
spec 3157 335 3665
spec 9102 5 9103
spec 9070 51 9104
spec 9039 1 9105
spec 9019 51 9106
mp 945 9107 3665
mp 648 9108 3665
subst 9006 59 59 9008 9109
subst 8996 8997 51 8998 9110
mp 8838 8988 9111
intro 9112
mp 8841 8842 9113
intro 9114
intro 9115
mp 8760 3665 6165
intro 9117
dne 9118
mp 648 9116 9119
intro 9120
mp 973 3665 3665
intro 9122
intro 9123
mp 8760 3665 9124
intro 9125
dne 9126
mp 973 9121 9127
intro 9128
mp 8761 9129 3665
mp 8804 3665 9130
intro 9131
gen 9132
mp 8763 3665 9133
intro 9134
dne 9135
intro 9136
mp 1869 3665 3665
intro 9138
intro 9139
mp 1871 3665 9140
intro 9141
dne 9142
mp 1869 9137 9143
intro 9144
mp 1633 3665 3665
intro 9146
intro 9147
mp 1871 3665 9148
intro 9149
dne 9150
mp 1633 9145 9151
intro 9152
mp 1872 9153 3665
mp 8759 3665 9154
intro 9155
gen 9156
mp 1874 3665 9157
intro 9158
dne 9159
intro 9160
intro 9161
gen 9162
gen 9163
gen 9164
gen 9165
mp 3206 8717 9166
intro 9167
+ 2699 1860
= 9169 3144
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
+ 2699 1123
= 3143 9177
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
+ 1567 638
+ 3215 640
= 9185 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
+ 3215 638
+ 17 640
= 9194 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
= 9185 9195
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9202 9209
imp 9193 9210
* 289 335
+ 9212 803
= 9213 919
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
= 9213 5769
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 5776 9227
imp 9220 9228
all 9229
+ 142 1030
+ 127 1032
= 9231 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
= 9231 1225
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 1232 9246
imp 9239 9247
all 9248
all 9249
spec 2621 142 3665
spec 9250 163 9251
spec 9230 69 9252
spec 9211 70 9253
+ 309 638
+ 335 640
= 9255 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
* 309 17
+ 9264 638
* 335 17
+ 9266 640
= 9265 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9263 9274
+ 289 803
= 9276 919
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
+ 4294 803
+ 413 805
= 9284 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9283 9292
all 9293
+ 161 1030
+ 413 1032
= 9295 9296
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9239 9303
all 9304
all 9305
spec 3109 142 3665
spec 9306 127 9307
spec 9294 17 9308
spec 9275 5 9309
mp 3133 9310 3665
mp 9184 9254 9311
+ 142 638
+ 127 640
= 9313 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
+ 2827 638
+ 2832 640
= 9322 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9321 9330
+ 335 803
= 9332 919
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
+ 2822 803
+ 2832 805
= 9340 9341
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9339 9348
all 9349
+ 2827 1030
+ 2832 1032
= 9351 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9239 9359
all 9360
all 9361
spec 3123 142 3665
spec 9362 5 9363
spec 9350 1 9364
spec 9331 17 9365
mp 3142 9366 3665
mp 9176 9312 9367
intro 9368
intro 9369
gen 9370
gen 9371
gen 9372
gen 9373
gen 9374
mp 3158 9168 9375
intro 9376
+ 2416 1860
* 127 142
+ 9379 1123
= 9378 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
+ 1823 638
* 142 335
+ 9389 640
= 9388 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
* 309 413
+ 2416 9398
= 9399 9380
imp 9400 89
all 9401
imp 9402 89
spec 9395 69 3665
* 335 69
+ 2827 9405
* 335 70
+ 2832 9407
= 9406 9408
spec 9401 70 3665
= 9399 1
* 17 2592
+ 335 9264
* 127 9413
= 9414 1
* 17 2593
+ 142 1860
* 127 9417
= 9418 1
* 1 2822
+ 9420 2832
* 309 163
+ 9379 9422
= 1 9423
= 9423 1
+ 2832 9420
+ 9379 1
+ 1 9379
= 9427 9428
spec 15 2832 3665
spec 9429 9420 9430
= 9423 9427
= 9422 1
* 335 8495
* 5 127
* 309 9435
= 9436 1
* 1 9266
* 5 8887
= 9439 59
spec 5322 17 5323
refl 9438
law 9442
subst 9440 9266 2822 9441 9443
* 5320 17
* 310 1
* 5 1123
= 9446 9447
spec 86 1 3665
spec 85 335 9449
spec 9448 17 9450
* 577 17
* 1860 127
= 9453 2952
refl 9452
law 9455
subst 9454 577 5320 5324 9456
= 1 9453
* 1860 1
* 309 59
= 9459 9460
* 638 1
* 289 59
= 9462 9463
all 9464
spec 86 335 3665
spec 9465 1 9466
spec 9461 17 9467
subst 9458 9452 9434 9468 9456
subst 9437 9452 9445 9457 9469
subst 9437 9445 9438 9451 9470
subst 9437 9438 9420 9444 9471
= 9422 1123
= 397 2952
spec 66 17 3665
spec 9474 1 9475
refl 9407
law 9477
subst 9473 70 8495 9476 9478
subst 9433 9434 9420 9472 9479
refl 9408
law 9481
subst 9432 9407 9420 9480 9482
subst 9425 9426 9421 9431 9483
subst 9424 9408 9421 9484 9482
+ 5320 127
* 17 9486
+ 310 142
* 127 9488
= 9489 1
* 17 5320
+ 9491 2832
* 127 310
+ 9493 9379
= 9494 9428
= 9493 1
* 8495 335
* 9435 1
* 5 397
= 9498 9499
spec 85 17 9449
spec 9500 335 9501
* 70 335
* 163 309
= 9504 5321
refl 9503
law 9506
subst 9505 70 8495 9476 9507
= 1 9504
* 163 1
* 127 59
= 9510 9511
* 1372 1
* 142 59
= 9513 9514
all 9515
spec 86 17 3665
spec 9516 1 9517
spec 9512 335 9518
subst 9509 9503 9491 9519 9507
subst 9496 9503 9497 9508 9520
subst 9496 9497 9420 9502 9521
refl 9492
law 9523
subst 9495 9491 9420 9522 9524
+ 310 1
* 127 9526
+ 9493 397
= 9527 9528
* 142 8
+ 1372 1374
= 9530 9531
all 9532
spec 74 17 3665
spec 9533 5320 9534
spec 9529 127 9535
subst 9490 9492 9421 9525 9536
= 9418 397
= 9417 1
+ 127 5320
+ 1 142
= 143 9541
spec 15 127 3665
spec 9542 5320 9543
= 9417 143
refl 2593
law 9546
subst 9545 577 5320 5324 9547
subst 9539 9540 9486 9544 9548
refl 9416
law 9550
subst 9538 2593 9486 9549 9551
subst 9419 9487 9421 9537 9552
subst 9419 9421 9408 9485 9553
= 9414 397
refl 9412
law 9556
subst 9555 2592 2593 3665 9557
subst 9415 9416 9408 9554 9558
* 5 2822
+ 9560 2827
= 1 9414
+ 1977 142
* 17 9563
* 17 309
+ 9565 335
* 127 9566
= 9567 1
* 17 1977
+ 9569 2827
* 127 9565
+ 9571 2416
+ 1 2416
= 9572 9573
= 9571 1
* 5 17
* 9576 335
* 2832 1
* 17 397
= 9578 9579
all 9512
spec 86 5 3665
spec 9581 17 9582
spec 9580 335 9583
* 69 335
* 413 309
= 9586 5321
spec 9474 5 9475
refl 9585
law 9589
subst 9587 69 9576 9588 9590
= 1 9586
* 127 70
= 1532 9593
spec 9516 5 9517
spec 9594 335 9595
subst 9592 9585 9569 9596 9590
subst 9575 9585 9577 9591 9597
subst 9575 9577 9560 9584 9598
refl 9570
law 9600
subst 9574 9569 9560 9599 9601
+ 9565 1
* 127 9603
+ 9571 397
= 9604 9605
spec 9533 1977 9534
spec 9606 142 9607
subst 9568 9570 9561 9602 9608
= 9413 1
+ 142 1977
+ 335 1
+ 1 335
= 9612 9613
spec 15 142 3665
spec 9614 1977 9615
= 9413 9612
spec 5322 5 5323
refl 2592
law 9619
subst 9617 575 1977 9618 9620
subst 9610 9611 9563 9616 9621
subst 9555 2592 9563 9622 9557
subst 9415 9564 9561 9609 9623
subst 9562 9412 9561 9624 9557
+ 2827 9560
+ 2416 1
= 9627 9573
spec 15 2827 3665
spec 9628 9560 9629
= 9399 9627
= 9398 1
* 335 9576
* 309 2832
= 9634 1
* 5 9266
* 17 8887
= 9637 70
refl 9636
law 9639
subst 9638 9266 2822 9441 9640
* 1977 17
* 9565 1
* 17 1123
= 9643 9644
spec 9581 335 9582
spec 9645 17 9646
* 575 17
* 9264 127
= 9649 2952
refl 9648
law 9651
subst 9650 575 1977 9618 9652
= 1 9649
* 9264 1
* 309 70
= 9655 9656
spec 9465 5 9466
spec 9657 17 9658
subst 9654 9648 9633 9659 9652
subst 9635 9648 9642 9653 9660
subst 9635 9642 9636 9647 9661
subst 9635 9636 9560 9641 9662
= 9398 1123
refl 9405
law 9665
subst 9664 69 9576 9588 9666
subst 9632 9633 9560 9663 9667
refl 9406
law 9669
subst 9631 9405 9560 9668 9670
subst 9411 9626 9561 9630 9671
subst 9411 9561 9412 9625 9672
subst 9411 9412 9408 9559 9673
mp 9409 9410 9674
intro 9675
mp 9403 9404 9676
intro 9677
mp 9397 3665 9678
intro 9679
gen 9680
mp 2596 3665 9681
intro 9682
dne 9683
mp 9387 3665 9684
intro 9685
gen 9686
mp 2599 3665 9687
intro 9688
dne 9689
intro 9690
gen 9691
gen 9692
gen 9693
gen 9694
mp 3124 9377 9695
intro 9696
+ 3005 9398
= 9698 9177
imp 9699 89
all 9700
imp 9701 89
spec 9191 69 3665
+ 161 9405
+ 413 9407
= 9704 9705
spec 9700 70 3665
= 9698 1
* 2592 17
* 9413 127
= 9710 1
* 2593 17
* 9417 127
= 9713 1
+ 2699 9422
= 1 9715
= 9715 1
+ 1 9422
= 9715 9718
* 1 142
= 1374 9720
spec 66 127 3665
spec 9721 17 9722
refl 9705
law 9724
subst 9719 413 2832 9723 9725
subst 9717 9408 9426 9483 9726
subst 9717 9426 9421 9431 9727
subst 9716 9705 9421 9728 9725
* 9486 17
* 9488 127
= 9731 1
+ 9445 413
* 310 127
+ 9734 2699
= 9735 1
+ 9420 413
* 127 309
* 5 9738
+ 9739 2699
+ 9739 1
= 9740 9741
refl 9737
law 9743
subst 9742 413 2832 9723 9744
+ 1 2699
= 9735 9746
= 9734 1
subst 9748 9438 9420 9444 9451
refl 9733
law 9750
subst 9747 9445 9420 9749 9751
subst 9736 9737 9421 9745 9752
* 9488 1
+ 9446 1374
= 9754 9755
+ 5098 5
* 9757 1
* 5098 1
+ 9759 59
= 9758 9760
all 9761
spec 80 5320 3665
spec 9762 127 9763
spec 9756 17 9764
subst 9732 9733 9421 9753 9765
= 9713 2952
refl 9712
law 9768
subst 9767 2593 9486 9549 9769
subst 9714 9730 9421 9766 9770
subst 9714 9421 9705 9729 9771
= 9710 2952
refl 9709
law 9774
subst 9773 2592 2593 3665 9775
subst 9711 9712 9705 9772 9776
= 1 9710
* 9563 17
* 9566 127
= 9780 1
+ 9642 161
* 9565 127
+ 9783 3005
= 9784 1
+ 9560 161
* 17 9738
+ 9787 3005
+ 9787 1
= 9788 9789
= 577 5320
spec 66 142 3665
spec 9791 17 9792
refl 9786
law 9794
subst 9790 161 2827 9793 9795
+ 1 3005
= 9784 9797
= 9783 1
subst 9799 9636 9560 9641 9647
refl 9782
law 9801
subst 9798 9642 9560 9800 9802
subst 9785 9786 9561 9796 9803
* 9566 1
+ 9643 577
= 9805 9806
+ 3531 5
* 9808 1
* 3531 1
+ 9810 59
= 9809 9811
all 9812
spec 80 1977 3665
spec 9813 142 9814
spec 9807 17 9815
subst 9781 9782 9561 9804 9816
subst 9773 2592 9563 9622 9775
subst 9711 9779 9561 9817 9818
subst 9778 9709 9561 9819 9775
+ 1 9398
= 9698 9821
refl 9704
law 9823
subst 9822 161 2827 9793 9824
subst 9708 9406 9626 9671 9825
subst 9708 9626 9561 9630 9826
subst 9708 9561 9709 9820 9827
subst 9708 9709 9705 9777 9828
mp 9706 9707 9829
intro 9830
mp 9702 9703 9831
intro 9832
mp 9193 3665 9833
intro 9834
gen 9835
mp 2596 3665 9836
intro 9837
dne 9838
mp 9184 3665 9839
intro 9840
gen 9841
mp 2599 3665 9842
intro 9843
dne 9844
intro 9845
gen 9846
gen 9847
gen 9848
gen 9849
mp 3110 9697 9850
intro 9851
* 17 0
+ 5 9853
+ 5 70
= 9854 9855
imp 9856 89
all 9857
imp 9858 89
spec 3092 0 3665
+ 1 8408
= 9861 9861
spec 9857 0 3665
refl 9861
law 9864
mp 9862 9863 9865
intro 9866
mp 9859 9860 9867
intro 9868
gen 9869
gen 9870
mp 3096 9852 9871
intro 9872
imp 3055 329
all 9874
all 9875
imp 9876 3074
imp 9877 89
imp 9878 89
imp 288 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
spec 56 1 3665
s 9379
+ 9889 1
= 9890 3060
imp 9891 89
all 9892
imp 9893 89
+ 3065 9379
= 17 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 9902 89
imp 9876 9903
imp 9904 89
imp 9905 89
imp 288 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 2924 9914
spec 2449 1 3665
spec 2448 0 9916
spec 9915 51 9917
spec 2007 1 3665
mp 2007 9918 9919
subst 9887 55 1 9888 9920
gen 9921
mp 3086 9873 9922
intro 9923
imp 6797 89
all 9925
imp 9926 89
spec 2454 335 3665
spec 9927 1 9928
imp 1172 855
imp 9930 89
imp 9931 89
imp 288 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
= 8889 841
imp 9941 89
all 9942
imp 9943 89
+ 846 8887
= 17 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 9944 9950
imp 9951 89
imp 9952 89
imp 1172 9953
imp 9954 89
imp 9955 89
imp 288 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 1139 5661
all 9965
all 9966
* 289 142
s 9968
+ 9969 1
= 9970 1144
imp 9971 89
all 9972
imp 9973 89
+ 1149 9968
= 17 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9974 9980
imp 9981 89
imp 9982 89
imp 9967 9983
imp 9984 89
imp 9985 89
imp 288 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9967 3708
imp 9995 89
imp 9996 89
imp 288 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
= 1372 1
imp 10005 10006
imp 9994 10007
imp 4740 6524
all 10009
all 10010
imp 10011 8274
imp 10012 89
imp 10013 89
imp 288 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 10011 7613
imp 10023 89
imp 10024 89
imp 288 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 119
imp 10022 10034
all 10035
imp 293 7153
all 10037
all 10038
imp 10039 1291
imp 10040 89
imp 10041 89
imp 288 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10039 352
imp 10051 89
imp 10052 89
imp 288 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 119
imp 10050 10062
all 10063
all 10064
spec 2995 309 3665
spec 10065 142 10066
spec 10036 397 10067
spec 10008 17 10068
imp 503 5661
all 10070
all 10071
= 9970 1827
imp 10073 89
all 10074
imp 10075 89
+ 1832 9968
= 17 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10076 10082
imp 10083 89
imp 10084 89
imp 10072 10085
imp 10086 89
imp 10087 89
imp 288 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 6492 352
imp 10097 89
imp 10098 89
imp 288 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
+ 980 289
= 184 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 5661
all 10113
all 10114
* 289 127
s 10116
+ 10117 1
+ 607 335
s 10119
* 10120 5
s 10121
= 10118 10122
imp 10123 89
all 10124
imp 10125 89
* 1 10122
+ 10127 10116
= 17 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10126 10133
imp 10134 89
imp 10135 89
imp 10115 10136
imp 10137 89
imp 10138 89
imp 288 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10107 10147
+ 1060 309
= 184 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 6524
all 10154
all 10155
* 430 127
s 10157
+ 10158 1
+ 818 142
s 10160
* 10161 5
s 10162
= 10159 10163
imp 10164 89
all 10165
imp 10166 89
* 1 10163
+ 10168 10157
= 17 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
imp 10167 10174
imp 10175 89
imp 10176 89
imp 10156 10177
imp 10178 89
imp 10179 89
imp 288 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 7197 10188
all 10189
= 4661 1144
imp 10191 89
all 10192
imp 10193 89
+ 1149 309
= 17 10195
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 10194 10200
imp 10201 89
imp 10202 89
imp 1142 10203
imp 10204 89
imp 10205 89
imp 288 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 4740 5661
all 10215
all 10216
imp 10217 7613
imp 10218 89
imp 10219 89
imp 288 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 429 7153
all 10229
all 10230
imp 10231 464
imp 10232 89
imp 10233 89
imp 288 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
+ 1065 309
= 184 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 7153
all 10248
all 10249
+ 980 142
s 10251
* 10252 5
s 10253
= 3007 10254
imp 10255 89
all 10256
imp 10257 89
* 1 10254
+ 10259 3005
= 17 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10258 10265
imp 10266 89
imp 10267 89
imp 10250 10268
imp 10269 89
imp 10270 89
imp 288 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10242 10279
all 10280
all 10281
imp 10228 10282
* 5 4319
s 10284
+ 10285 1
= 10286 315
imp 10287 89
all 10288
imp 10289 89
+ 320 10284
= 142 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10290 10296
imp 10297 89
imp 308 10298
imp 429 10299
all 10300
all 10301
imp 10302 464
imp 10303 89
imp 10304 89
imp 288 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 3001 10299
all 10314
all 10315
imp 10316 3025
imp 10317 89
imp 10318 89
imp 288 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10313 10327
all 10328
all 10329
imp 7197 10330
all 10331
spec 3042 309 3665
spec 10332 335 10333
spec 10283 127 10334
mp 10214 10335 3665
spec 10190 5 10336
spec 10148 1 10337
mp 6631 10338 3665
subst 10096 2198 142 3665 10339
mp 9964 10069 10340
mp 9940 10341 3665
= 397 397
= 1374 1372
imp 10344 89
spec 10345 1 3665
refl 397
law 10347
mp 10343 10346 10348
intro 10349
subst 1731 397 17 10342 10350
mp 2647 3665 10351
intro 10352
gen 10353
mp 6633 9929 10354
intro 10355
dne 10356
mp 2021 3665 10357
intro 10358
gen 10359
mp 146 3665 10360
intro 10361
dne 10362
intro 10363
intro 10364
intro 10365
gen 10366
gen 10367
gen 10368
gen 10369
gen 10370
mp 3051 9924 10371
intro 10372
imp 2412 623
all 10374
all 10375
imp 10376 2940
imp 10377 89
imp 10378 89
imp 288 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
+ 430 476
= 184 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 623
all 10393
all 10394
+ 309 364
s 10396
* 10397 5
s 10398
= 3007 10399
imp 10400 89
all 10401
imp 10402 89
* 1 10399
+ 10404 3005
= 17 10405
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10403 10410
imp 10411 89
imp 10412 89
imp 10395 10413
imp 10414 89
imp 10415 89
imp 288 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10387 10424
all 10425
imp 3038 10426
all 10427
imp 1976 446
all 10429
all 10430
imp 10431 2913
imp 10432 89
imp 10433 89
imp 288 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
+ 289 0
= 184 10443
imp 10444 89
all 10445
imp 10446 89
imp 10447 446
all 10448
all 10449
+ 335 0
s 10451
* 10452 5
s 10453
= 8806 10454
imp 10455 89
all 10456
imp 10457 89
* 1 10454
+ 10459 2699
= 17 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10458 10465
imp 10466 89
imp 10467 89
imp 10450 10468
imp 10469 89
imp 10470 89
imp 288 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10442 10479
all 10480
ind 3038
+ 430 0
= 184 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 623
all 10488
all 10489
+ 309 0
s 10491
* 10492 5
s 10493
= 334 10494
imp 10495 89
all 10496
imp 10497 89
* 1 10494
+ 10499 127
= 17 10500
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 10498 10505
imp 10506 89
imp 10507 89
imp 10490 10508
imp 10509 89
imp 10510 89
imp 288 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
= 1 69
= 70 17
imp 1976 623
all 10522
all 10523
imp 10524 2913
imp 10525 89
imp 10526 89
imp 288 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 256
spec 2926 127 3665
spec 10536 1 10537
mp 10442 10538 3665
refl 1
law 10540
subst 1616 1 51 10539 10541
subst 10521 51 1 10542 8504
subst 10520 59 5 10543 9008
imp 503 623
all 10545
all 10546
= 838 1827
imp 10548 89
all 10549
imp 10550 89
+ 1832 335
= 17 10552
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10551 10557
imp 10558 89
imp 10559 89
imp 10547 10560
imp 10561 89
imp 10562 89
imp 288 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
+ 17 0
+ 127 0
= 1 10573
add0 17
law 10575
refl 10572
law 10577
subst 10574 10572 17 10576 10578
subst 10571 17 10572 10579 3665
subst 10519 5 59 10544 10580
intro 10581
gen 10582
mp 10481 10482 10583
= 5 5320
imp 10585 89
imp 8655 10586
imp 10587 89
imp 10588 89
all 10589
imp 1306 834
all 10591
all 10592
imp 10593 1326
imp 10594 89
imp 10595 89
imp 288 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
= 5 5321
imp 10605 89
imp 1223 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10604 10611
imp 2412 996
all 10613
all 10614
imp 10615 2940
imp 10616 89
imp 10617 89
imp 288 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
* 1 289
= 5 10627
imp 10628 89
imp 10107 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10626 10634
all 10635
spec 2962 142 3665
spec 10636 5 10637
spec 10612 1 10638
mp 10387 10639 3665
+ 607 839
= 184 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 834
all 10646
all 10647
+ 1568 1
+ 289 336
s 10650
* 10651 5
s 10652
= 10649 10653
imp 10654 89
all 10655
imp 10656 89
* 1 10653
+ 10658 1567
= 17 10659
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 10657 10664
imp 10665 89
imp 10666 89
imp 10648 10667
imp 10668 89
imp 10669 89
imp 288 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
+ 818 1082
= 184 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 996
all 10684
all 10685
s 10388
* 10687 5
s 10688
= 334 10689
imp 10690 89
all 10691
imp 10692 89
* 1 10689
+ 10694 127
= 17 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10693 10700
imp 10701 89
imp 10702 89
imp 10686 10703
imp 10704 89
imp 10705 89
imp 288 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
* 397 335
* 1372 309
= 10716 1
* 127 5320
* 142 310
= 10719 1374
refl 5
law 10721
subst 1704 5 5320 3665 10722
refl 10718
law 10724
subst 10720 5320 5 10723 10725
* 1 2416
= 1 10719
= 10719 1
* 2952 335
* 5 142
* 10731 1
* 5 1374
= 10732 10733
spec 85 127 9449
spec 10734 335 10735
= 10716 5321
spec 9721 1 9722
refl 10715
law 10739
subst 10737 397 2952 10738 10740
= 1 10716
* 575 1
* 335 59
= 10743 10744
all 10745
spec 86 127 3665
spec 10746 1 10747
spec 9515 335 10748
subst 10742 10715 10718 10749 10740
subst 10729 10715 10730 10741 10750
subst 10729 10730 10727 10736 10751
subst 10728 10718 10727 10752 10725
subst 10717 10730 10727 10736 10741
subst 10717 10727 10718 10753 10754
subst 10717 10718 163 10726 10755
imp 503 996
all 10757
all 10758
* 9968 607
s 10760
+ 10761 1
= 10762 1827
imp 10763 89
all 10764
imp 10765 89
+ 1832 10760
= 17 10767
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 10766 10772
imp 10773 89
imp 10774 89
imp 10759 10775
imp 10776 89
imp 10777 89
imp 288 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
s 148
+ 142 183
+ 335 127
s 10789
= 10790 1
+ 17 142
+ 51 10792
+ 335 333
= 1 10794
= 10794 1
+ 51 17
+ 142 10797
+ 51 127
+ 335 10799
= 10800 1
+ 51 148
+ 51 10789
= 10803 265
spec 9614 17 9615
refl 10802
law 10806
subst 10804 148 10792 10805 10807
+ 335 265
+ 51 9612
= 10809 10810
+ 309 8
+ 309 1
+ 5 10813
= 10812 10814
all 10815
spec 34 142 3665
spec 10816 51 10817
spec 10811 17 10818
subst 10801 10802 10793 10808 10819
= 10794 9612
= 333 1
+ 17 51
+ 1 127
= 128 10824
spec 15 17 3665
spec 10825 51 10826
+ 127 51
= 1 10828
= 10828 1
s 10572
s 10573
= 10832 208
refl 10831
law 10834
subst 10833 10572 17 10576 10835
addS 17 0
law 10837
subst 10830 10831 183 10836 10838
refl 10823
law 10840
subst 10829 10823 183 10839 10841
subst 10822 10823 10797 10827 10842
refl 10788
law 10844
subst 10821 183 10797 10843 10845
subst 10796 10798 10793 10820 10846
subst 10795 10788 10793 10847 10845
+ 10792 51
+ 127 335
+ 10850 51
= 10851 1
+ 51 142
+ 17 10853
+ 127 265
+ 51 128
= 10855 10856
+ 142 8
+ 5 143
= 10858 10859
all 10860
spec 34 17 3665
spec 10861 51 10862
spec 10857 142 10863
+ 142 51
+ 17 10865
+ 335 51
+ 127 10867
= 10868 128
spec 9614 51 9615
refl 10866
law 10871
subst 10869 10865 10853 10870 10872
+ 10850 1
+ 127 9612
= 10874 10875
+ 142 5
+ 10877 1
= 10878 10858
all 10879
spec 23 17 3665
spec 10880 142 10881
spec 10876 51 10882
subst 10852 10866 10854 10873 10883
subst 10852 10854 10793 10864 10884
s 10792
= 1 10851
+ 10792 0
s 10888
+ 10850 0
s 10890
= 10891 208
add0 10792
law 10893
refl 10889
law 10895
subst 10892 10888 10792 10894 10896
addS 10792 0
law 10898
subst 10852 10889 10886 10897 10899
refl 10849
law 10901
subst 10887 10849 10886 10900 10902
= 10790 208
refl 10787
law 10905
subst 10904 148 10792 10805 10906
subst 10791 10886 10849 10903 10907
subst 10791 10849 10793 10885 10908
subst 10791 10793 10788 10848 10909
+ 607 289
= 184 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 834
all 10916
all 10917
+ 289 335
s 10919
* 10920 5
s 10921
= 8889 10922
imp 10923 89
all 10924
imp 10925 89
* 1 10922
+ 10927 8887
= 17 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10926 10933
imp 10934 89
imp 10935 89
imp 10918 10936
imp 10937 89
imp 10938 89
imp 288 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
+ 818 430
= 184 10948
imp 10949 89
all 10950
imp 10951 89
imp 10952 996
all 10953
all 10954
s 2997
* 10956 5
s 10957
= 334 10958
imp 10959 89
all 10960
imp 10961 89
* 1 10958
+ 10963 127
= 17 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10962 10969
imp 10970 89
imp 10971 89
imp 10955 10972
imp 10973 89
imp 10974 89
imp 288 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
s 10948
= 184 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 996
all 10989
all 10990
* 127 607
s 10992
+ 10993 1
s 10956
* 10995 5
s 10996
= 10994 10997
imp 10998 89
all 10999
imp 11000 89
* 1 10997
+ 11002 10992
= 17 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11001 11008
imp 11009 89
imp 11010 89
imp 10991 11011
imp 11012 89
imp 11013 89
imp 288 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 10983 11022
imp 2412 5661
all 11024
all 11025
* 127 818
s 11027
+ 11028 1
= 11029 2421
imp 11030 89
all 11031
imp 11032 89
+ 2426 11027
= 17 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 11033 11039
imp 11040 89
imp 11041 89
imp 11026 11042
imp 11043 89
imp 11044 89
imp 288 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 6797 11053
all 11054
spec 2449 335 3665
spec 11055 148 11056
spec 11023 397 11057
= 10118 10958
imp 11059 89
all 11060
imp 11061 89
+ 10963 10116
= 17 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11062 11068
imp 11069 89
imp 11070 89
imp 10955 11071
imp 11072 89
imp 11073 89
imp 288 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 1223 11082
spec 11083 1 3665
mp 8655 11084 3665
mp 10947 11058 11085
subst 10786 10787 10788 10910 11086
subst 10714 10715 163 10756 11087
intro 11088
mp 10585 3665 3665
intro 11090
intro 11091
mp 10587 3665 11092
intro 11093
dne 11094
mp 10585 11089 11095
intro 11096
mp 8655 3665 3665
intro 11098
intro 11099
mp 10587 3665 11100
intro 11101
dne 11102
mp 8655 11097 11103
intro 11104
mp 10588 11105 3665
mp 10678 3665 11106
intro 11107
gen 11108
mp 10590 10640 11109
intro 11110
dne 11111
intro 11112
gen 11113
intro 11114
gen 11115
mp 10428 10584 11116
intro 11117
gen 11118
gen 11119
gen 11120
mp 3043 10373 11121
intro 11122
= 769 1312
imp 11124 89
all 11125
imp 11126 89
+ 1317 142
= 17 11128
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 11127 11133
imp 11134 89
imp 11135 89
imp 1309 11136
imp 11137 89
imp 11138 89
imp 288 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 1337 119
imp 11147 11148
all 11149
all 11150
imp 2994 11151
all 11152
= 769 275
imp 11154 89
all 11155
imp 11156 89
+ 280 142
= 17 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 11157 11163
imp 11164 89
imp 11165 89
imp 8439 11166
imp 11167 89
imp 11168 89
imp 288 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 8450 119
imp 11177 11178
all 11179
all 11180
ind 2994
imp 10442 256
spec 2926 17 3665
spec 11183 1 11184
mp 8450 11185 3665
subst 1616 1 51 11186 10541
spec 11183 5 11184
mp 11177 11188 3665
subst 2715 51 1 11187 11189
intro 11190
intro 11191
gen 11192
gen 11193
mp 11181 11182 11194
= 17 9720
imp 11196 89
imp 1910 11197
imp 11198 89
imp 11199 89
all 11200
imp 1675 3418
imp 11202 89
imp 11203 89
imp 288 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 8111 10586
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11212 11217
imp 2412 834
all 11219
all 11220
imp 11221 2940
imp 11222 89
imp 11223 89
imp 288 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 5617 352
imp 11233 89
imp 11234 89
imp 288 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 10606
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11232 11248
all 11249
spec 2962 127 3665
spec 11250 17 11251
spec 11218 5 11252
mp 11147 11253 3665
= 17 5320
imp 11255 89
imp 8111 11256
imp 11257 89
imp 11258 89
all 11259
= 769 1678
imp 11261 89
all 11262
imp 11263 89
+ 1683 142
= 17 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11264 11270
imp 11271 89
imp 11272 89
imp 1675 11273
imp 11274 89
imp 11275 89
imp 288 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 3499 834
all 11285
all 11286
imp 11287 3519
imp 11288 89
imp 11289 89
imp 288 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 8134 10606
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11298 11303
spec 10636 127 10637
spec 11304 5 11305
mp 11284 11306 3665
= 127 17
= 142 1
= 9565 1
mp 11255 3665 3665
intro 11311
intro 11312
mp 11257 3665 11313
intro 11314
dne 11315
refl 17
law 11317
subst 390 17 5320 11316 11318
= 9565 5321
imp 837 1185
imp 11321 89
imp 11322 89
imp 288 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 8134 2715
imp 1169 11332
imp 10217 8274
imp 11334 89
imp 11335 89
imp 288 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 10228 119
imp 11344 11345
all 11346
spec 11347 5 3665
spec 11333 1 11348
= 127 1977
imp 11350 89
imp 11331 11351
mp 11331 3665 3665
intro 11353
intro 11354
mp 11352 3665 11355
intro 11356
dne 11357
mp 11331 11349 11358
mp 8111 3665 3665
intro 11360
intro 11361
mp 11257 3665 11362
intro 11363
dne 11364
mp 8111 11359 11365
refl 1977
law 11367
subst 11320 5 1 11366 11368
subst 11310 5320 17 11319 11369
mp 11350 3665 3665
intro 11371
intro 11372
mp 11352 3665 11373
intro 11374
dne 11375
subst 11309 1977 17 11370 11376
mp 11308 3665 11377
intro 11378
gen 11379
mp 11260 11307 11380
intro 11381
dne 11382
mp 37 3665 11383
intro 11384
gen 11385
mp 11201 11254 11386
intro 11387
dne 11388
intro 11389
intro 11390
gen 11391
gen 11392
intro 11393
gen 11394
mp 11153 11195 11395
gen 11396
mp 2996 11123 11397
intro 11398
imp 948 3391
imp 11400 89
imp 11401 89
imp 288 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
* 607 309
= 184 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 834
all 11416
all 11417
* 9969 5
s 11419
= 334 11420
imp 11421 89
all 11422
imp 11423 89
* 1 11420
+ 11425 127
= 17 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11424 11431
imp 11432 89
imp 11433 89
imp 11418 11434
imp 11435 89
imp 11436 89
imp 288 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 11445 1456
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 4238 11450
imp 11450 4238
imp 11452 89
imp 11451 11453
imp 11454 89
imp 11410 11455
imp 574 4360
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
* 818 309
= 184 11462
imp 11463 89
all 11464
imp 11465 89
imp 11466 996
all 11467
all 11468
* 430 142
s 11470
* 11471 5
s 11472
= 334 11473
imp 11474 89
all 11475
imp 11476 89
* 1 11473
+ 11478 127
= 17 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11477 11484
imp 11485 89
imp 11486 89
imp 11469 11487
imp 11488 89
imp 11489 89
imp 288 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 4360
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11461 11503
imp 11503 11461
imp 11505 89
imp 11504 11506
imp 11507 89
imp 11331 11508
all 11509
imp 5675 4489
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 6301 11515
imp 11515 6301
imp 11517 89
imp 11516 11518
imp 11519 89
imp 5628 11520
all 11521
all 11522
imp 1595 4586
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 6508 11528
imp 11528 6508
imp 11530 89
imp 11529 11531
imp 11532 89
imp 1302 11533
all 11534
all 11535
all 11536
mp 1763 3665 3665
intro 11538
intro 11539
mp 1765 3665 11540
intro 11541
dne 11542
mp 1760 3665 3665
intro 11544
intro 11545
mp 1762 11543 11546
intro 11547
dne 11548
mp 1611 3665 3665
intro 11550
intro 11551
mp 1759 11549 11552
intro 11553
dne 11554
spec 1610 142 11555
spec 11537 127 11556
spec 11523 17 11557
spec 11510 5 11558
spec 11456 1 11559
intro 11560
intro 11561
intro 11562
intro 11563
intro 11564
intro 11565
intro 11566
gen 11567
gen 11568
gen 11569
gen 11570
gen 11571
mp 2990 11399 11572
intro 11573
imp 2951 2972
all 11575
imp 2974 11576
all 11577
imp 2924 2965
all 11579
ind 2974
spec 2896 1 3665
subst 1417 5 51 11189 3665
mp 2855 11582 11583
intro 11584
intro 11585
gen 11586
intro 11587
gen 11588
mp 11580 11581 11589
= 5 9720
imp 11591 89
imp 1910 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 1337 11597
imp 10590 89
imp 10387 11599
all 11600
spec 2962 17 3665
spec 11601 5 11602
spec 11598 1 11603
mp 2951 11604 3665
imp 4251 730
spec 11606 1 3665
mp 1661 11607 3665
imp 2826 1488
imp 1488 2826
imp 11610 89
imp 11609 11611
imp 1488 7593
all 11613
imp 1488 5093
all 11615
= 59 9738
imp 11617 89
all 11618
imp 11619 89
imp 11620 729
imp 729 11620
imp 11622 89
imp 11621 11623
imp 11624 89
imp 11616 11625
= 59 161
imp 11627 89
all 11628
imp 11629 89
imp 11630 389
imp 389 11630
imp 11632 89
imp 11631 11633
imp 11634 89
imp 2869 11635
all 11636
spec 2881 5 3665
spec 11637 142 11638
spec 11626 1 11639
= 70 289
imp 11641 89
all 11642
imp 11643 89
imp 5116 1491
imp 11644 11645
spec 2969 1 3665
spec 2968 335 11647
spec 11646 142 11648
mp 1661 11649 3665
mp 8232 11650 3665
mp 11614 11640 11651
mp 11609 3665 3665
intro 11653
intro 11654
mp 11612 11652 11655
intro 11656
dne 11657
subst 1417 17 10731 3665 3665
mp 2826 11658 11659
mp 1488 11608 11660
intro 11661
intro 11662
gen 11663
intro 11664
imp 1910 4253
spec 11666 1 3665
mp 1633 11667 3665
mp 1921 11665 11668
intro 11669
mp 2953 3665 3665
intro 11671
intro 11672
mp 2955 3665 11673
intro 11674
dne 11675
mp 2953 11670 11676
intro 11677
mp 2955 3665 9148
intro 11679
dne 11680
mp 1633 11678 11681
intro 11682
mp 2956 11683 3665
mp 1812 3665 11684
intro 11685
gen 11686
mp 2958 11605 11687
intro 11688
dne 11689
intro 11690
gen 11691
intro 11692
gen 11693
mp 11578 11590 11694
intro 11695
gen 11696
gen 11697
mp 2978 11574 11698
intro 11699
imp 389 730
spec 11701 1 3665
= 70 335
imp 11703 89
all 11704
imp 11705 89
imp 1731 1417
imp 11706 11707
spec 2797 1 3665
spec 2796 127 11709
spec 11708 17 11710
mp 389 11711 3665
mp 2647 11712 3665
mp 729 11702 11713
mp 1488 11714 3665
intro 11715
intro 11716
gen 11717
intro 11718
intro 11719
gen 11720
gen 11721
gen 11722
mp 2970 11700 11723
intro 11724
imp 11201 89
= 127 5320
imp 11727 89
imp 8111 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
* 336 17
s 11734
= 7 11735
imp 11736 89
all 11737
imp 11738 89
* 1 11735
+ 11740 5
= 127 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11739 11746
imp 11747 89
imp 11748 89
all 11749
= 335 301
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 299 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
all 11760
spec 2080 5 3665
spec 11761 1 11762
spec 2078 127 11763
= 142 5321
imp 11765 89
imp 8134 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
spec 11769 1 3665
= 142 281
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
imp 279 11777
imp 11778 89
= 309 301
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 299 11784
imp 11785 89
= 309 615
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 614 11791
imp 11792 89
imp 11786 11793
imp 721 11794
all 11795
all 11796
= 184 770
imp 11798 89
all 11799
imp 11800 89
+ 775 17
= 142 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11801 11807
imp 11808 89
imp 11809 89
imp 11797 11810
imp 11811 89
imp 11812 89
imp 11779 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
spec 8109 17 3665
s 9009
= 247 11820
imp 11821 89
all 11822
imp 11823 89
* 1 11820
+ 11825 51
= 127 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11824 11831
imp 11832 89
* 313 142
s 11834
= 433 11835
imp 11836 89
all 11837
imp 11838 89
* 1 11835
+ 11840 431
= 335 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11839 11846
imp 11847 89
imp 2398 11848
imp 293 11849
all 11850
all 11851
imp 11852 11749
imp 11853 89
imp 11854 89
imp 11833 11855
imp 11856 89
spec 11816 5 3665
mp 11833 3665 3665
= 334 1082
imp 11860 89
all 11861
imp 11862 89
= 7 2111
imp 11864 89
all 11865
imp 11866 89
* 1 2111
+ 11868 5
= 309 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11867 11874
imp 11875 89
s 333
* 11877 335
s 11878
= 610 11879
imp 11880 89
all 11881
imp 11882 89
* 1 11879
+ 11884 608
= 309 11885
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 11883 11890
imp 11891 89
imp 11876 11892
imp 11863 11893
* 313 309
s 11895
= 821 11896
imp 11897 89
all 11898
imp 11899 89
* 1 11896
+ 11901 819
= 289 11902
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 11900 11907
imp 11908 89
imp 2237 11909
imp 3499 11910
all 11911
spec 11912 5 3665
spec 11894 1 11913
+ 289 1
= 11915 839
imp 11916 89
all 11917
imp 11918 89
= 334 430
imp 11920 89
all 11921
imp 11922 89
+ 430 1
= 11924 5
imp 11925 89
all 11926
imp 11927 89
= 334 5
imp 11929 89
all 11930
imp 11931 89
imp 11928 11932
imp 11923 11933
= 769 17
imp 11935 89
all 11936
imp 11937 89
= 769 5
imp 11939 89
all 11940
imp 11941 89
imp 123 11942
imp 11938 11943
all 11944
spec 140 6 3665
spec 11945 309 11946
spec 11934 476 11947
mp 293 11948 3665
spec 117 309 3665
mp 11919 11949 11950
mp 1306 11914 11951
mp 2398 11952 3665
intro 11953
intro 11954
gen 11955
gen 11956
mp 11852 3665 11957
mp 11748 11958 3665
intro 11959
mp 11854 11859 11960
intro 11961
mp 11857 11858 11962
intro 11963
mp 11818 11819 11964
intro 11965
mp 8111 3665 11966
* 1310 17
s 11968
= 312 11969
imp 11970 89
all 11971
imp 11972 89
* 1 11969
+ 11974 310
= 127 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11973 11980
imp 11981 89
= 769 11969
imp 11983 89
all 11984
imp 11985 89
+ 11974 142
= 127 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11986 11992
imp 11993 89
* 1676 127
s 11995
= 838 11996
imp 11997 89
all 11998
imp 11999 89
* 1 11996
+ 12001 335
= 142 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12000 12007
imp 12008 89
= 7 11996
imp 12010 89
all 12011
imp 12012 89
+ 12001 5
= 142 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 12013 12019
imp 12020 89
imp 12021 11309
imp 12009 12022
* 3503 142
s 12024
= 184 12025
imp 12026 89
all 12027
imp 12028 89
* 1 12025
+ 12030 17
= 335 12031
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
imp 12029 12036
imp 12037 89
= 7 12025
imp 12039 89
all 12040
imp 12041 89
+ 12030 5
= 335 12043
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 12042 12048
imp 12049 89
imp 12050 119
imp 12038 12051
all 12052
= 184 2111
imp 12054 89
all 12055
imp 12056 89
+ 11868 17
= 309 12058
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 12057 12063
imp 12064 89
imp 11876 119
imp 12065 12066
all 12067
all 12068
= 289 2185
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 2183 12074
imp 12075 89
= 289 2321
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
imp 2320 12081
imp 12082 89
imp 12083 119
imp 12076 12084
all 12085
all 12086
all 12087
spec 2334 17 3665
spec 12088 5 12089
spec 12069 364 12090
spec 12053 127 12091
spec 12023 5320 12092
mp 11994 12093 3665
= 838 336
imp 12095 89
all 12096
imp 12097 89
= 4661 476
imp 12099 89
all 12100
imp 12101 89
* 476 127
s 12103
= 7 12104
imp 12105 89
all 12106
imp 12107 89
* 1 12104
+ 12109 5
= 142 12110
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 12108 12115
imp 12116 89
= 547 11996
imp 12118 89
all 12119
imp 12120 89
+ 12001 545
= 142 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12121 12127
imp 12128 89
imp 12117 12129
imp 12102 12130
imp 1306 11849
all 12132
spec 12133 142 3665
spec 12131 1 12134
spec 107 364 3665
mp 12098 12135 12136
mp 11748 12137 3665
mp 11982 12094 12138
mp 11727 11967 12139
intro 12140
mp 11730 11772 12141
intro 12142
mp 11771 3665 12143
intro 12144
gen 12145
mp 11750 11764 12146
intro 12147
dne 12148
intro 12149
mp 2939 3665 3665
intro 12151
intro 12152
mp 2941 3665 12153
intro 12154
dne 12155
mp 2939 12150 12156
intro 12157
mp 2415 3665 3665
intro 12159
intro 12160
mp 2941 3665 12161
intro 12162
dne 12163
mp 2415 12158 12164
intro 12165
mp 2942 3665 3665
intro 12167
intro 12168
mp 2944 3665 12169
intro 12170
dne 12171
mp 2942 12166 12172
intro 12173
mp 288 3665 3665
intro 12175
intro 12176
mp 2944 3665 12177
intro 12178
dne 12179
mp 288 12174 12180
intro 12181
mp 2945 12182 3665
mp 11733 3665 12183
intro 12184
gen 12185
mp 2947 3665 12186
intro 12187
dne 12188
mp 11726 3665 12189
intro 12190
gen 12191
mp 2950 3665 12192
intro 12193
dne 12194
intro 12195
gen 12196
gen 12197
gen 12198
mp 2963 11725 12199
intro 12200
= 5 51
= 17 51
= 769 11820
imp 12204 89
all 12205
imp 12206 89
+ 11825 142
= 127 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 12207 12213
imp 12214 89
= 7 11820
imp 12216 89
all 12217
imp 12218 89
+ 11825 5
= 127 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12219 12225
imp 12226 89
imp 12227 1638
imp 12215 12228
* 51 127
s 12230
= 184 12231
imp 12232 89
all 12233
imp 12234 89
* 1 12231
+ 12236 17
= 142 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12235 12242
imp 12243 89
= 7 12231
imp 12245 89
all 12246
imp 12247 89
+ 12236 5
= 142 12249
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 12248 12254
imp 12255 89
imp 12256 119
imp 12244 12257
all 12258
= 309 2185
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 2183 12264
imp 12265 89
= 309 2321
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 2320 12271
imp 12272 89
imp 12273 119
imp 12266 12274
all 12275
all 12276
all 12277
spec 2334 5 3665
spec 12278 1 12279
spec 2332 0 12280
spec 12259 17 12281
spec 12229 51 12282
mp 2912 12283 3665
mp 288 12284 3665
intro 12285
mp 2912 3665 3665
intro 12287
intro 12288
mp 2914 3665 12289
intro 12290
dne 12291
mp 2912 12286 12292
intro 12293
mp 2900 3665 3665
intro 12295
intro 12296
mp 2914 3665 12297
intro 12298
dne 12299
mp 2900 12294 12300
intro 12301
mp 2915 3665 3665
intro 12303
intro 12304
mp 2917 3665 12305
intro 12306
dne 12307
mp 2915 12302 12308
intro 12309
mp 2917 3665 12177
intro 12311
dne 12312
mp 288 12310 12313
intro 12314
mp 2918 12315 3665
mp 12203 3665 12316
intro 12317
gen 12318
mp 2920 3665 12319
intro 12320
dne 12321
mp 12202 3665 12322
intro 12323
gen 12324
mp 2923 3665 12325
intro 12326
dne 12327
intro 12328
gen 12329
gen 12330
mp 2927 12201 12331
intro 12332
spec 2894 1 3665
spec 2893 51 12334
mp 2855 12335 3665
spec 97 1 3665
mp 97 12336 12337
intro 12338
gen 12339
mp 2897 12333 12340
intro 12341
imp 403 89
imp 2033 2715
imp 136 12344
spec 229 5 3665
spec 12345 1 12346
imp 207 136
imp 1392 12348
spec 1971 5 3665
spec 12349 1 12350
mp 1417 12351 3665
mp 207 12352 3665
mp 123 12347 12353
spec 1970 5 7932
mp 1488 12355 3665
mp 12343 12356 3665
mp 219 12354 12357
mp 119 3665 12358
intro 12359
subst 1704 5 0 3665 10722
subst 119 0 5 12361 3665
intro 12362
= 48 17
imp 12364 89
all 12365
imp 12366 89
spec 2890 5 3665
subst 729 1 0 3665 3665
mp 12367 12368 12369
mp 403 12363 12370
subst 1616 1 5 12371 10541
mp 119 3665 12372
intro 12373
mp 207 12360 12374
intro 12375
dne 12376
mp 119 3665 12377
intro 12378
subst 1616 1 0 3665 10541
subst 2715 0 1 12380 3665
intro 12381
spec 2890 1 3665
subst 1488 5 0 3665 3665
mp 2889 12383 12384
mp 206 12382 12385
mp 119 3665 12386
intro 12387
mp 12343 12379 12388
intro 12389
dne 12390
intro 12391
intro 12392
gen 12393
gen 12394
mp 2895 12342 12395
intro 12396
spec 49 1 3665
* 0 5
= 1 12399
refl 48
law 12401
subst 12400 48 5 3665 12402
subst 2715 48 0 12398 12403
mp 403 3665 12404
intro 12405
gen 12406
mp 2888 3665 12407
intro 12408
dne 12409
intro 12410
gen 12411
mp 2891 12397 12412
intro 12413
mp 729 11702 3665
mp 1488 12415 3665
intro 12416
intro 12417
gen 12418
intro 12419
gen 12420
gen 12421
mp 2885 12414 12422
intro 12423
spec 53 17 3665
= 59 163
imp 12426 89
all 12427
imp 12428 89
imp 729 2855
imp 1488 12430
all 12431
imp 12432 89
imp 2851 12433
imp 12434 89
imp 12435 89
imp 97 12436
imp 12437 89
= 55 127
imp 12439 89
all 12440
imp 12441 89
imp 389 2855
imp 729 12443
all 12444
imp 12445 89
imp 12442 12446
imp 12447 89
imp 12448 89
imp 2851 12449
imp 12450 89
= 59 2699
imp 12452 89
all 12453
imp 12454 89
* 142 51
= 59 12456
imp 12457 89
all 12458
imp 12459 89
imp 12455 12460
imp 11630 12461
imp 12451 12462
= 55 142
imp 12464 89
all 12465
imp 12466 89
imp 702 2855
imp 389 12468
all 12469
imp 12470 89
imp 12467 12471
imp 12472 89
imp 12473 89
imp 12442 12474
imp 12475 89
= 59 8489
imp 12477 89
all 12478
imp 12479 89
imp 2831 12480
imp 2836 12481
imp 12476 12482
all 12483
imp 1661 389
imp 702 12485
all 12486
imp 12487 89
imp 401 12488
imp 12489 89
imp 12490 89
imp 595 12491
imp 12492 89
imp 2826 2836
imp 2831 12494
imp 12493 12495
all 12496
all 12497
spec 2843 1 3665
spec 2842 5 12499
spec 12498 51 12500
spec 12484 17 12501
spec 12463 1 12502
spec 2866 1 3665
spec 2865 5 12504
mp 2869 12505 3665
mp 12438 12503 12506
= 8495 70
spec 12427 17 3665
= 1 163
refl 70
law 12511
subst 12510 70 8495 9476 12512
mp 12508 12509 12513
intro 12514
mp 12429 12507 12515
mp 2873 12516 3665
subst 1417 8489 17 12425 12517
intro 12518
mp 2874 3665 12519
= 70 142
imp 12521 89
all 12522
imp 12523 89
= 70 1372
imp 12525 89
all 12526
imp 12527 89
imp 12524 12528
spec 2028 1 3665
spec 2027 17 12530
spec 12529 5 12531
mp 729 12532 3665
intro 12533
mp 2875 12520 12534
intro 12535
intro 12536
gen 12537
gen 12538
gen 12539
mp 2882 12424 12540
intro 12541
spec 97 5 3665
mp 2851 3665 12543
mp 97 3665 12337
spec 2846 1 3665
spec 2845 51 12546
mp 256 12547 12416
intro 12548
intro 12549
gen 12550
mp 2858 12545 12551
intro 12552
mp 2861 12544 12553
intro 12554
intro 12555
gen 12556
gen 12557
mp 2867 12542 12558
intro 12559
spec 92 5 3665
subst 1392 5 1 3665 12561
intro 12562
gen 12563
gen 12564
mp 2847 12560 12565
intro 12566
= 59 2416
imp 12568 89
all 12569
imp 12570 89
* 142 289
= 59 12572
imp 12573 89
all 12574
imp 12575 89
= 59 1823
imp 12577 89
all 12578
imp 12579 89
imp 12580 1488
imp 12576 12581
all 12582
imp 12583 89
imp 12571 12584
imp 12585 89
imp 12586 89
imp 11620 12587
imp 12588 89
imp 12589 89
all 12590
* 335 430
= 59 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 2544
all 12597
imp 12598 89
imp 1488 12599
imp 12600 89
imp 12601 89
imp 12576 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
spec 2792 10731 3665
spec 12607 9435 12608
= 70 9379
imp 12610 89
all 12611
imp 12612 89
= 397 2416
imp 12614 89
all 12615
imp 12616 89
= 397 9738
imp 12618 89
all 12619
imp 12620 89
mp 12586 3665 3665
intro 12622
intro 12623
mp 12588 3665 12624
intro 12625
dne 12626
mp 12583 3665 3665
intro 12628
intro 12629
mp 12585 12627 12630
intro 12631
dne 12632
spec 12582 17 12633
= 2822 2822
spec 12619 335 3665
refl 2822
law 12637
mp 12635 12636 12638
intro 12639
mp 12621 12634 12640
= 2827 2827
spec 12615 142 3665
refl 2827
law 12644
mp 12642 12643 12645
intro 12646
mp 12617 12641 12647
= 397 9389
imp 12649 89
all 12650
imp 12651 89
= 70 9389
imp 12653 89
all 12654
imp 12655 89
= 1374 5
imp 12657 89
all 12658
imp 12659 89
imp 1392 12660
imp 2647 12661
= 577 17
imp 12663 89
all 12664
imp 12665 89
imp 1417 1731
imp 12666 12667
all 12668
spec 2797 17 3665
spec 12669 5 12670
spec 12662 9379 12671
= 397 1823
imp 12673 89
all 12674
imp 12675 89
= 397 12572
imp 12677 89
all 12678
imp 12679 89
= 59 3434
imp 12681 89
all 12682
imp 12683 89
imp 12684 729
imp 12596 12685
= 70 1823
imp 12687 89
all 12688
imp 12689 89
all 12686
imp 12691 89
imp 12690 12692
= 70 12572
imp 12694 89
all 12695
imp 12696 89
imp 12693 89
imp 12698 89
imp 12697 12699
mp 12698 3665 3665
intro 12701
intro 12702
mp 12700 3665 12703
intro 12704
dne 12705
mp 12691 3665 3665
intro 12707
intro 12708
mp 12693 12706 12709
intro 12710
dne 12711
spec 12686 17 12712
mp 12680 12713 3665
mp 12676 12714 3665
mp 2021 12672 12715
* 335 309
= 59 12717
imp 12718 89
all 12719
imp 12720 89
* 9266 1
= 12722 575
imp 12723 89
all 12724
imp 12725 89
imp 1417 12726
= 9655 1860
imp 12728 89
all 12729
imp 12730 89
imp 1417 12731
all 12732
spec 2805 127 3665
spec 12733 1 12734
spec 12727 142 12735
imp 4251 1661
imp 1056 12737
= 577 309
imp 12739 89
all 12740
imp 12741 89
all 12738
imp 12743 89
imp 12742 12744
= 577 289
imp 12746 89
all 12747
imp 12748 89
imp 12745 89
imp 12750 89
imp 12749 12751
mp 12750 3665 3665
intro 12753
intro 12754
mp 12752 3665 12755
intro 12756
dne 12757
mp 12743 3665 3665
intro 12759
intro 12760
mp 12745 12758 12761
intro 12762
dne 12763
spec 12738 1 12764
= 9513 12572
imp 12766 89
all 12767
imp 12768 89
imp 2752 89
= 142 0
imp 12771 89
imp 12726 1417
imp 12772 12773
imp 12731 1417
imp 7931 12775
all 12776
spec 2811 127 3665
spec 12777 1 12778
spec 12774 309 12779
mp 12770 12780 3665
= 1 1372
subst 12782 397 5 3665 10348
mp 12697 3665 3665
intro 12784
intro 12785
mp 12700 3665 12786
intro 12787
dne 12788
subst 12596 5 397 12783 12789
mp 12769 12781 12790
mp 4251 12765 12791
= 9513 1823
imp 12793 89
all 12794
imp 12795 89
spec 12774 335 12779
mp 12770 12797 3665
mp 12690 3665 3665
intro 12799
intro 12800
mp 12693 12706 12801
intro 12802
dne 12803
subst 12684 5 397 12783 12804
mp 12796 12798 12805
mp 1661 12792 12806
mp 702 12736 12807
subst 12721 397 5 3665 12808
mp 12656 12716 12809
mp 12652 3665 12810
intro 12811
gen 12812
mp 1391 12648 12813
intro 12814
dne 12815
mp 12613 3665 12816
intro 12817
gen 12818
mp 12591 12609 12819
intro 12820
dne 12821
mp 2836 3665 12822
intro 12823
= 1 2832
= 2952 0
spec 49 17 3665
subst 12826 0 5 12361 12827
refl 9576
law 12829
subst 12825 9576 0 12828 12830
spec 102 1 3665
subst 1417 0 9576 12831 12832
mp 2836 3665 12833
intro 12834
mp 12343 12824 12835
intro 12836
dne 12837
intro 12838
intro 12839
intro 12840
gen 12841
gen 12842
gen 12843
gen 12844
gen 12845
mp 2844 12567 12846
intro 12847
spec 2019 1 3665
= 142 208
imp 12850 89
all 12851
spec 213 127 3665
mp 12770 12853 3665
= 163 17
* 163 208
= 12856 235
* 161 208
* 127 208
= 12858 12859
= 161 127
imp 12860 12861
* 3005 208
= 12863 236
= 3005 5
imp 12864 12865
all 12866
spec 244 163 3665
spec 12867 17 12868
spec 12862 1 12869
* 161 1
= 12871 397
* 161 335
= 12873 1
* 2699 5
* 3215 17
= 12876 1
subst 12877 161 2827 9793 3665
* 5 9379
= 1 12876
* 9379 5
* 9389 17
= 12882 1
* 127 10731
* 142 2822
= 12885 1
* 9435 142
* 2827 1
* 17 1374
= 12888 12889
spec 9581 127 9582
spec 12890 142 12891
* 163 142
= 12873 5320
spec 9721 5 9722
refl 12893
law 12896
subst 12894 163 9435 12895 12897
= 1 12873
* 142 70
= 12871 12900
spec 10746 5 10747
spec 12901 142 12902
subst 12899 12893 12884 12903 12897
subst 12886 12893 12887 12898 12904
subst 12886 12887 12879 12892 12905
* 127 1372
* 142 9266
= 12908 1374
spec 9791 5 9792
refl 12907
law 12911
subst 12909 1372 10731 12910 12912
* 9389 1
* 142 577
= 12914 12915
spec 10746 142 10747
spec 12916 5 12917
subst 12883 12907 12884 12913 12918
subst 12883 12884 12879 12906 12919
= 12876 8495
spec 9791 127 9792
refl 12875
law 12923
subst 12921 2699 9379 12922 12924
subst 12877 12881 12879 12920 12925
subst 12880 12875 12879 12926 12924
subst 12874 12887 12879 12892 12898
subst 12874 12879 12875 12927 12928
subst 12874 12875 2827 12878 12929
subst 12872 142 208 3665 12930
mp 12857 12870 12931
mp 12855 3665 12932
intro 12933
gen 12934
mp 12852 12854 12935
intro 12936
dne 12937
mp 1414 12849 12938
intro 12939
mp 2021 3665 12940
intro 12941
gen 12942
mp 2801 3665 12943
intro 12944
dne 12945
intro 12946
intro 12947
gen 12948
gen 12949
gen 12950
mp 2812 12848 12951
intro 12952
* 2699 1
= 12954 161
imp 12955 89
all 12956
imp 12957 89
spec 12956 1 3665
= 12875 1
* 142 163
= 12961 1374
refl 9593
law 12963
subst 12962 70 5 3665 12964
* 1 2832
= 1 12961
= 12961 1
* 127 8495
* 142 9435
= 12970 1
* 1 413
* 5 2699
= 12973 59
refl 12972
law 12975
subst 12974 413 2832 9723 12976
* 2952 17
spec 10734 17 10735
* 397 17
* 1372 127
= 12981 2952
refl 12980
law 12983
subst 12982 397 2952 10738 12984
= 1 12981
spec 9515 17 10748
subst 12986 12980 12969 12987 12984
subst 12971 12980 12978 12985 12988
subst 12971 12978 12972 12979 12989
subst 12971 12972 12966 12977 12990
subst 12962 70 8495 9476 12964
subst 12968 12969 12966 12991 12992
subst 12967 9593 12966 12993 12964
= 12881 1
* 17 2952
= 12884 1
* 8495 127
spec 9500 127 9501
* 70 127
= 12893 9720
refl 13000
law 13002
subst 13001 70 8495 9476 13003
= 1 12893
spec 9512 127 9518
subst 13005 13000 12996 13006 13003
subst 12997 13000 12998 13004 13007
subst 12997 12998 12966 12999 13008
= 12907 397
refl 9579
law 13011
subst 13010 397 2952 10738 13012
* 9379 1
* 127 1374
= 13014 13015
spec 9516 127 9517
spec 13016 1 13017
subst 12995 9579 12996 13013 13018
subst 12995 12996 12966 13009 13019
= 12875 64
refl 1532
law 13022
subst 13021 413 2832 9723 13023
subst 12960 9578 12966 13020 13024
subst 12960 12966 9593 12994 13025
subst 12960 9593 163 12965 13026
mp 2799 12959 13027
intro 13028
mp 12958 3665 13029
intro 13030
gen 13031
mp 1416 3665 13032
intro 13033
dne 13034
intro 13035
gen 13036
gen 13037
gen 13038
mp 2806 12953 13039
intro 13040
= 1374 17
imp 13042 89
all 13043
imp 13044 89
= 577 127
imp 13046 89
all 13047
imp 13048 89
= 9514 17
spec 13047 59 3665
= 9405 1
* 9266 5
= 13053 1
= 13053 64
refl 9513
law 13056
subst 13055 1372 127 3665 13057
subst 13054 397 17 3665 13058
= 1 13053
= 12722 9407
all 9461
spec 86 142 3665
spec 13062 5 13063
spec 13061 1 13064
subst 13060 9513 9514 13065 13057
subst 13052 9513 17 13059 13066
mp 13050 13051 13067
intro 13068
mp 13049 3665 13069
intro 13070
gen 13071
mp 2020 3665 13072
intro 13073
dne 13074
mp 13045 3665 13075
intro 13076
gen 13077
mp 2020 3665 13078
intro 13079
dne 13080
intro 13081
intro 13082
gen 13083
gen 13084
gen 13085
mp 2798 13041 13086
intro 13087
= 25 17
imp 13089 89
all 13090
imp 13091 89
= 128 127
imp 13093 89
all 13094
imp 13095 89
imp 702 2544
all 13097
imp 13098 89
imp 1488 13099
imp 13100 89
imp 13101 89
imp 389 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13096 13107
= 25 142
imp 13109 89
all 13110
imp 13111 89
imp 13112 2787
all 13113
spec 2790 5 3665
spec 13114 5 13115
spec 13108 1 13116
spec 107 5 3665
mp 13092 13117 13118
gen 13119
gen 13120
mp 2793 13088 13121
intro 13122
= 25 333
imp 13124 89
all 13125
imp 13126 89
imp 13127 2787
all 13128
all 13129
imp 2790 13130
all 13131
= 25 0
imp 13133 89
all 13134
imp 13135 89
imp 13136 2787
all 13137
all 13138
ind 2790
imp 729 2484
all 13141
imp 13142 89
imp 92 13143
imp 13144 89
imp 13145 89
imp 1488 13146
imp 13147 89
spec 2785 1 3665
imp 10521 89
all 13150
imp 13151 89
imp 729 729
imp 1488 13153
all 13154
imp 13155 89
imp 13152 13156
imp 13157 89
imp 13158 89
imp 1417 13159
imp 13160 89
spec 2482 5 3665
mp 13136 13162 3665
subst 1704 5 0 13163 10722
spec 2492 1 3665
subst 13161 0 5 13164 13165
mp 13148 13149 13166
intro 13167
intro 13168
gen 13169
gen 13170
mp 13139 13140 13171
imp 402 1616
= 2509 17
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 2146 13178
imp 13179 89
imp 408 13180
imp 13181 89
imp 13173 13182
imp 13183 89
imp 13184 89
all 13185
spec 2542 1 3665
spec 2541 5 13187
imp 2778 89
all 13189
imp 13190 89
imp 2673 89
all 13192
imp 8143 2787
= 25 309
imp 13195 89
all 13196
imp 13197 89
imp 13198 2787
all 13199
spec 13200 1 3665
spec 13194 17 13201
= 7 364
imp 13203 89
all 13204
imp 13205 89
spec 1949 1 3665
spec 1948 127 13207
= 128 364
imp 13209 89
all 13210
imp 13211 89
imp 2339 201
imp 2758 13213
= 334 17
imp 13215 89
all 13216
imp 13217 89
imp 123 11932
imp 13218 13219
all 13220
spec 140 208 3665
spec 13221 17 13222
spec 13214 333 13223
mp 13181 3665 3665
intro 13225
intro 13226
mp 13183 3665 13227
intro 13228
dne 13229
= 0 17
imp 13231 89
= 2 127
imp 13233 89
all 13234
imp 13235 89
imp 5263 269
imp 112 13237
spec 225 0 3665
spec 13238 17 13239
spec 112 17 3665
mp 13236 13240 13241
refl 0
law 13243
subst 206 0 17 3665 13244
mp 402 3665 13245
intro 13246
mp 13232 13242 13247
mp 408 13230 13248
mp 2146 3665 3665
intro 13250
intro 13251
mp 13179 13249 13252
intro 13253
dne 13254
mp 2146 13224 13255
mp 13212 13256 3665
mp 13206 13208 13257
mp 1637 13202 13258
imp 1661 2657
all 13260
imp 13261 89
imp 389 13262
imp 13263 89
imp 13264 89
imp 702 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
spec 13268 1 3665
= 17 127
imp 12771 13272
+ 577 127
= 13274 142
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 2698 13279
imp 13280 89
imp 3855 13281
imp 13282 89
imp 13273 13283
imp 13284 89
imp 1661 1488
imp 389 13286
all 13287
imp 13288 89
imp 702 13289
imp 13290 89
imp 13291 89
imp 729 13292
imp 13293 89
imp 13294 13267
imp 13285 13295
= 5 142
imp 1112 13297
+ 1123 17
= 13299 335
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 429 13304
imp 13305 89
imp 1118 13306
imp 13307 89
imp 13298 13308
imp 13309 89
imp 4251 1488
imp 729 13311
all 13312
imp 13313 89
imp 1661 13314
imp 13315 89
imp 13316 89
imp 1488 13317
imp 13318 89
imp 4251 13286
all 13320
imp 13321 89
imp 702 13322
imp 13323 89
imp 13324 89
imp 1661 13325
imp 13326 89
imp 13319 13327
imp 13310 13328
all 13329
= 309 0
imp 13331 2753
+ 640 17
= 13333 127
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 293 13338
imp 13339 89
imp 4125 13340
imp 13341 89
imp 13332 13342
imp 13343 89
imp 1056 1488
imp 729 13345
all 13346
imp 13347 89
imp 4251 13348
imp 13349 89
imp 13350 89
imp 1488 13351
imp 13352 89
imp 1056 2553
all 13354
imp 13355 89
imp 729 13356
imp 13357 89
imp 13358 89
imp 4251 13359
imp 13360 89
imp 13353 13361
imp 13344 13362
all 13363
all 13364
spec 2783 127 3665
spec 13365 17 13366
spec 13330 5 13367
spec 13296 1 13368
mp 2770 13369 3665
mp 2673 13370 3665
mp 2778 13271 13371
intro 13372
mp 13270 3665 13373
intro 13374
gen 13375
mp 13193 13259 13376
intro 13377
dne 13378
mp 13191 3665 13379
intro 13380
gen 13381
mp 13186 13188 13382
intro 13383
dne 13384
mp 2787 3665 13385
intro 13386
subst 13161 0 5 12361 13165
mp 13148 13149 13388
intro 13389
mp 2787 3665 13390
intro 13391
mp 12343 13387 13392
intro 13393
dne 13394
intro 13395
gen 13396
gen 13397
intro 13398
gen 13399
mp 13132 13172 13400
mp 2791 13123 13401
intro 13402
imp 702 13286
all 13404
imp 13405 89
imp 702 13406
imp 13407 89
imp 13408 89
imp 389 13409
imp 13410 89
imp 13411 13267
imp 1661 2544
all 13413
imp 13414 89
imp 1488 13415
imp 13416 89
imp 13417 89
imp 702 13418
imp 13419 89
imp 729 13286
all 13421
imp 13422 89
imp 702 13423
imp 13424 89
imp 13425 89
imp 1488 13426
imp 13427 89
imp 13420 13428
all 13429
spec 2564 17 3665
spec 13430 127 13431
spec 13412 1 13432
+ 142 577
= 2601 13434
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
+ 335 1123
= 9417 13442
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13294 13411
imp 13449 13450
+ 335 638
= 13452 9314
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 702 13311
all 13460
imp 13461 89
imp 1661 13462
imp 13463 89
imp 13464 89
imp 389 13465
imp 13466 89
imp 13467 13319
imp 13459 13468
all 13469
= 804 919
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 389 13345
all 13478
imp 13479 89
imp 4251 13480
imp 13481 89
imp 13482 89
imp 729 13483
imp 13484 89
imp 13485 13353
imp 13477 13486
all 13487
all 13488
spec 2678 127 3665
spec 13489 5 13490
spec 13470 17 13491
spec 13451 1 13492
imp 12771 390
+ 577 5
= 13495 142
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 2708 13500
imp 13501 89
imp 3855 13502
imp 13503 89
imp 13494 13504
imp 13505 89
= 1861 13442
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13506 13513
imp 403 1263
= 2527 335
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 1885 13520
imp 13521 89
imp 1341 13522
imp 13523 89
imp 13515 13524
imp 13525 89
+ 309 397
= 2580 13527
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13526 13534
all 13535
spec 2750 17 3665
spec 13536 127 13537
spec 13514 5 13538
mp 2770 13539 3665
mp 13441 13493 13540
mp 2673 13541 3665
mp 2665 13433 13542
intro 13543
intro 13544
gen 13545
gen 13546
gen 13547
gen 13548
mp 2784 13403 13549
intro 13550
imp 402 206
+ 163 1
= 13553 142
imp 13554 89
imp 412 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 408 13560
imp 13561 89
imp 13552 13562
imp 13563 89
imp 13564 89
all 13565
= 2494 335
imp 13567 89
imp 2146 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
imp 1341 13573
imp 13574 89
imp 2685 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
spec 2693 17 3665
spec 13580 5 13581
+ 335 1374
= 2623 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
spec 13588 1 3665
+ 127 9853
= 9855 13592
spec 2742 0 3665
= 2580 1
+ 163 17
= 13596 1
* 127 0
+ 142 13598
= 1 13599
= 13599 1
add0 127
law 13602
= 13599 143
mul0 17
law 13605
refl 13592
law 13607
subst 13604 9853 0 13606 13608
subst 13601 10573 127 13603 13609
subst 13600 13592 127 13610 13608
= 5 127
imp 402 13612
+ 397 17
= 13614 142
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 2391 13619
imp 13620 89
imp 408 13621
imp 13622 89
imp 13613 13623
imp 13624 89
imp 2752 403
= 162 335
imp 13627 89
imp 2708 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 2103 13633
imp 13634 89
imp 13626 13635
imp 13636 89
imp 2752 1263
+ 1374 5
= 13639 335
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 412 13644
imp 13645 89
imp 2103 13646
imp 13647 89
imp 13638 13648
imp 13649 89
imp 13650 13554
imp 13637 13651
imp 12771 403
+ 9266 1
= 13654 309
imp 13655 89
imp 7762 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 3855 13661
imp 13662 89
imp 13653 13663
imp 13664 89
imp 12771 1662
= 13495 309
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 2708 13671
imp 13672 89
imp 3855 13673
imp 13674 89
imp 13666 13675
imp 13676 89
imp 13677 2710
imp 13665 13678
all 13679
= 414 289
imp 13681 89
imp 412 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 408 13687
imp 13688 89
imp 404 13689
imp 13690 89
imp 402 7964
= 2509 289
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 2146 13697
imp 13698 89
imp 408 13699
imp 13700 89
imp 13692 13701
imp 13702 89
= 2494 309
imp 13703 13704
imp 13691 13705
all 13706
all 13707
spec 2738 127 3665
spec 13708 17 13709
spec 13680 1 13710
spec 13652 5 13711
mp 13564 13712 3665
mp 13625 13713 3665
subst 13597 127 13592 13611 13714
+ 8495 5
= 1 13596
= 13596 42
refl 2527
law 13719
subst 13718 70 8495 9476 13720
subst 13717 2527 13716 13721 13720
+ 5 8495
spec 8484 8495 8485
= 2580 25
refl 9855
law 13726
subst 13725 70 8495 9476 13727
subst 13595 13723 13716 13724 13728
subst 13595 13716 2527 13722 13729
subst 13595 2527 13592 13715 13730
mp 13593 13594 13731
intro 13732
mp 2744 13591 13733
intro 13734
mp 13590 3665 13735
intro 13736
gen 13737
mp 13566 13582 13738
intro 13739
dne 13740
intro 13741
gen 13742
gen 13743
gen 13744
mp 2751 13551 13745
intro 13746
imp 2752 402
+ 2699 1
= 13749 335
imp 13750 89
imp 2708 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 2103 13756
imp 13757 89
imp 13748 13758
imp 13759 89
imp 13650 599
imp 13760 13761
imp 2103 13762
imp 13677 2713
imp 13665 13764
imp 3855 13765
all 13766
imp 13704 89
imp 2146 13768
imp 13769 89
imp 13703 13770
imp 13691 13771
imp 408 13772
all 13773
all 13774
spec 2732 127 3665
spec 13775 17 13776
spec 13767 5 13777
spec 13763 1 13778
mp 408 13779 13248
mp 606 13780 3665
mp 2520 13781 3665
mp 2495 3665 3665
intro 13783
intro 13784
mp 2497 13782 13785
intro 13786
dne 13787
mp 2495 3665 13788
intro 13789
= 2168 1
mp 2508 3665 3665
intro 13792
intro 13793
mp 2519 3665 13794
intro 13795
dne 13796
mp 402 13797 3665
spec 3 1 3665
= 2168 13
= 413 1
spec 49 5 3665
= 413 8495
refl 69
law 13804
subst 13803 17 0 3665 13805
subst 13801 12399 0 13802 13806
refl 2494
law 13808
subst 13800 69 0 13807 13809
subst 13791 2 1 13799 13810
subst 13791 1 127 13798 13811
mp 2495 3665 13812
intro 13813
mp 2807 13790 13814
intro 13815
dne 13816
intro 13817
intro 13818
gen 13819
gen 13820
gen 13821
gen 13822
mp 2739 13747 13823
intro 13824
mp 603 3665 3665
intro 13826
intro 13827
mp 605 3665 13828
intro 13829
dne 13830
mp 408 13831 3665
= 2168 142
imp 13833 89
imp 2758 13834
imp 13835 89
= 2759 335
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 2758 13841
imp 13842 89
imp 2698 13838
imp 13844 89
+ 3215 1
= 13846 309
imp 13847 89
imp 7762 13848
imp 13849 89
imp 2753 89
imp 1638 13851
+ 2699 5
= 13853 335
imp 13854 89
imp 503 13855
imp 13856 89
= 334 309
imp 13858 89
all 13859
imp 13860 89
+ 3215 17
= 13862 309
imp 13863 89
imp 13861 13864
imp 13865 89
+ 575 1
= 13867 309
imp 13868 89
imp 7762 13869
imp 13870 89
= 142 5
imp 13872 2716
imp 13873 89
imp 13871 13874
imp 13866 13875
= 769 289
imp 13877 89
all 13878
imp 13879 89
+ 8564 127
= 13881 289
imp 13882 89
imp 13880 13883
imp 13884 89
+ 1860 1
= 13886 289
imp 13887 89
imp 7846 13888
imp 13889 89
= 335 5
imp 1638 89
imp 13891 13892
imp 13893 89
imp 13890 13894
imp 13885 13895
all 13896
+ 3207 17
= 13898 430
imp 13899 89
imp 11923 13900
imp 13901 89
= 7 430
imp 13903 89
all 13904
imp 13905 89
+ 638 1
= 13907 430
imp 13908 89
imp 13906 13909
imp 13910 89
= 309 5
imp 13912 2716
imp 13913 89
imp 13911 13914
imp 13902 13915
all 13916
all 13917
= 334 607
imp 13919 89
all 13920
imp 13921 89
+ 10157 17
= 13923 607
imp 13924 89
imp 13922 13925
imp 13926 89
= 7 607
imp 13928 89
all 13929
imp 13930 89
+ 803 1
= 13932 607
imp 13933 89
imp 13931 13934
imp 13935 89
imp 13936 2718
imp 13927 13937
all 13938
all 13939
all 13940
= 2700 818
imp 13942 89
imp 2698 13943
imp 13944 89
= 2709 818
imp 13946 89
imp 2708 13947
imp 13948 89
imp 13949 2718
imp 13945 13950
all 13951
all 13952
all 13953
all 13954
spec 2725 335 3665
spec 13955 142 13956
spec 13941 127 13957
spec 13918 5 13958
spec 13897 1 13959
spec 13876 17 13960
mp 13857 13961 3665
mp 13845 13962 3665
mp 2753 3665 3665
intro 13964
intro 13965
mp 13852 13963 13966
intro 13967
dne 13968
subst 13850 5 17 13969 3665
intro 13970
mp 2698 3665 3665
mp 13837 13972 3665
intro 13973
mp 13845 13971 13974
mp 2704 3665 13975
intro 13976
gen 13977
mp 13839 3665 13978
intro 13979
dne 13980
intro 13981
mp 13840 3665 3665
intro 13983
intro 13984
mp 13842 3665 13985
intro 13986
dne 13987
mp 13840 13982 13988
intro 13989
mp 2758 3665 3665
intro 13991
intro 13992
mp 13842 3665 13993
intro 13994
dne 13995
mp 2758 13990 13996
intro 13997
imp 2752 13297
imp 2103 13843
imp 14000 89
imp 13999 14001
mp 14000 3665 3665
intro 14003
intro 14004
mp 14002 3665 14005
intro 14006
dne 14007
mp 2103 14008 3665
mp 13843 13998 14009
intro 14010
mp 596 3665 3665
intro 14012
intro 14013
mp 598 3665 14014
intro 14015
dne 14016
mp 596 14011 14017
intro 14018
mp 412 3665 3665
intro 14020
intro 14021
mp 598 3665 14022
intro 14023
dne 14024
mp 412 14019 14025
intro 14026
mp 599 14027 3665
mp 13836 3665 14028
intro 14029
gen 14030
mp 601 13832 14031
intro 14032
dne 14033
intro 14034
intro 14035
intro 14036
gen 14037
gen 14038
gen 14039
gen 14040
mp 2733 13825 14041
intro 14042
= 335 208
imp 14044 89
all 14045
spec 2082 142 3665
= 265 333
imp 14048 89
all 14049
imp 14050 89
= 265 364
imp 14052 89
all 14053
imp 14054 89
imp 11942 269
imp 14055 14056
imp 123 269
imp 1341 14058
all 14059
spec 140 51 3665
spec 14060 183 14061
spec 14057 142 14062
spec 6147 17 6148
mp 13236 14064 13241
mp 14051 14063 14065
intro 13972
intro 14067
mp 2703 3665 14068
intro 14069
dne 14070
mp 2698 14066 14071
mp 3855 14047 14072
= 142 17
imp 2714 89
imp 14074 14075
imp 14076 89
= 769 6
imp 14078 89
all 14079
imp 14080 89
* 208 142
+ 14082 127
= 14083 309
imp 14084 89
imp 14081 14085
imp 14086 89
* 208 17
+ 14088 5
= 14089 309
imp 14090 89
imp 188 14091
imp 14092 89
= 128 335
imp 14094 89
all 14095
imp 14096 89
= 9612 127
imp 14098 89
all 14099
imp 14100 89
= 10813 5
imp 14102 89
all 14103
imp 14104 89
= 335 1
imp 7928 14106
imp 14105 14107
spec 229 142 3665
spec 14108 17 14109
= 334 183
imp 14111 89
all 14112
imp 14113 89
* 6 127
+ 14115 17
= 14116 289
+ 58 142
= 14118 289
imp 14119 1637
imp 14117 14120
imp 14114 14121
= 769 333
imp 14123 89
all 14124
imp 14125 89
* 183 5
+ 14127 127
= 14128 430
* 183 1
+ 14130 335
= 14131 430
imp 14132 219
imp 14129 14133
imp 14126 14134
all 14135
= 838 364
imp 14137 89
all 14138
imp 14139 89
+ 1826 142
= 14141 607
= 2291 607
imp 14143 219
imp 14142 14144
imp 14140 14145
all 14146
all 14147
= 2274 818
= 2276 818
imp 14150 219
imp 14149 14151
imp 2273 14152
all 14153
all 14154
all 14155
= 2274 980
= 2276 980
imp 14158 219
imp 14157 14159
imp 2273 14160
all 14161
all 14162
all 14163
all 14164
spec 2285 309 3665
spec 14165 1 14166
spec 14156 5 14167
spec 14148 127 14168
spec 14136 17 14169
spec 14122 142 14170
mp 188 14171 3665
mp 14090 14172 3665
mp 14084 14173 3665
mp 14101 14110 14174
= 838 183
imp 14176 89
all 14177
imp 14178 89
* 6 335
+ 14180 142
= 14181 289
+ 58 17
= 14183 289
imp 14184 7928
imp 14182 14185
imp 14179 14186
= 4661 333
imp 14188 89
all 14189
imp 14190 89
+ 14127 335
= 14192 430
+ 14130 127
= 14194 430
imp 14195 219
imp 14193 14196
imp 14191 14197
all 14198
= 4693 364
imp 14200 89
all 14201
imp 14202 89
+ 1826 309
= 14204 607
imp 14205 14144
imp 14203 14206
all 14207
all 14208
spec 14156 127 14167
spec 14209 5 14210
spec 14199 142 14211
spec 14187 17 14212
mp 14081 14213 3665
mp 14084 14214 3665
mp 14090 14215 3665
mp 14097 14175 14216
mp 14074 3665 14217
+ 14082 5
= 14083 14219
= 9541 42
imp 14221 14074
= 9613 13
imp 14223 13891
all 14224
spec 46 127 3665
spec 14225 5 14226
spec 14222 14082 14227
= 14181 1
= 289 1
= 14116 14183
refl 142
law 14232
subst 1662 142 17 14217 14233
refl 14089
law 14235
subst 14231 17 142 14234 14236
= 1 14116
subst 14238 14089 309 3665 14236
subst 14230 14089 14219 14237 14239
subst 14229 309 14219 14240 3665
mp 14220 14228 14241
mp 2714 14218 14242
intro 14243
intro 14244
mp 14090 3665 3665
intro 14246
intro 14247
mp 14092 3665 14248
intro 14249
dne 14250
mp 14090 14245 14251
intro 14252
mp 188 3665 3665
intro 14254
intro 14255
mp 14092 3665 14256
intro 14257
dne 14258
mp 188 14253 14259
intro 14260
+ 2952 17
= 14262 289
imp 14263 89
imp 11932 14264
imp 14265 89
subst 14266 335 208 3665 3665
mp 14093 14261 14267
intro 14268
mp 14084 3665 3665
intro 14270
intro 14271
mp 14086 3665 14272
intro 14273
dne 14274
mp 14084 14269 14275
intro 14276
mp 14081 3665 3665
intro 14278
intro 14279
mp 14086 3665 14280
intro 14281
dne 14282
mp 14081 14277 14283
intro 14284
= 838 5
imp 14286 89
all 14287
imp 14288 89
+ 5320 142
= 14290 289
imp 14291 89
imp 14289 14292
imp 14293 89
subst 14294 335 208 3665 3665
mp 14087 14285 14295
mp 14077 3665 14296
intro 14297
gen 14298
mp 14046 14073 14299
intro 14300
dne 14301
intro 14302
intro 14303
gen 14304
gen 14305
gen 14306
gen 14307
gen 14308
gen 14309
mp 2726 14043 14310
intro 14311
= 2494 142
imp 14313 89
imp 2146 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 269 14322
spec 2506 5 3665
spec 14323 1 14324
spec 13238 1 13239
spec 112 1 3665
mp 112 14326 14327
subst 206 0 1 3665 13244
mp 206 3665 14329
intro 14330
mp 5263 14328 14331
mp 269 14325 14332
imp 13566 89
imp 2752 206
imp 2713 89
all 14336
imp 14337 89
imp 2103 14338
imp 14339 89
imp 14335 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
spec 14343 5 3665
imp 599 13760
imp 2713 13665
all 14348
imp 13770 13691
all 14350
all 14351
spec 2683 127 3665
spec 14352 17 14353
spec 14349 5 14354
spec 14347 1 14355
mp 2498 14356 3665
mp 606 14346 14357
intro 14358
mp 14345 3665 14359
intro 14360
gen 14361
mp 2500 3665 14362
intro 14363
dne 14364
mp 14334 3665 14365
intro 14366
gen 14367
mp 2503 14333 14368
intro 14369
dne 14370
mp 2692 3665 14371
intro 14372
= 0 0
imp 206 14374
+ 8408 1
= 14376 17
imp 14377 89
imp 1885 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 269 14383
imp 14384 89
imp 14375 14385
imp 14386 89
spec 2690 0 3665
intro 13244
mp 14375 3665 14389
spec 5264 1 5265
mp 269 14391 3665
mp 5262 14392 12380
intro 14393
dne 14394
intro 14395
mp 14384 14390 14396
intro 14397
mp 14387 14388 14398
intro 14399
mp 2692 3665 14400
intro 14401
mp 207 14373 14402
intro 14403
dne 14404
gen 14405
gen 14406
mp 2694 14312 14407
intro 14408
spec 5264 17 5265
= 265 183
imp 14411 89
all 14412
imp 14413 89
imp 201 269
imp 14414 14415
spec 14060 208 14061
spec 14416 17 14417
spec 6147 1 6148
mp 112 14419 14327
mp 2012 14418 14420
mp 2497 3665 13252
intro 14422
dne 14423
mp 2146 14421 14424
mp 408 14410 14425
subst 390 17 0 3665 11318
mp 13231 14426 14427
intro 14428
dne 14429
intro 14430
mp 404 3665 14431
spec 600 1 3665
mp 2498 14433 3665
intro 14434
intro 14435
mp 603 14432 14436
intro 14437
intro 14438
gen 14439
gen 14440
gen 14441
gen 14442
mp 2684 14409 14443
intro 14444
+ 127 69
+ 0 70
= 14446 14447
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
spec 2590 1 3665
spec 2589 5 14455
+ 142 69
= 14457 14447
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
+ 142 70
= 14446 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
+ 142 163
+ 335 397
= 14473 14474
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
+ 335 163
= 14482 3087
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
= 14473 3087
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
imp 14489 14496
imp 14481 14497
+ 335 1372
= 14499 2632
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
= 14499 2624
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 2631 14513
imp 14506 14514
all 14515
spec 2621 1 3665
spec 2620 5 14517
spec 14516 17 14518
spec 14498 0 14519
+ 127 70
= 14457 14521
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
= 2580 14474
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14489 14535
spec 2642 1 3665
spec 2641 17 14537
spec 14536 5 14538
= 3125 3135
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14546 14489
imp 11706 14547
= 397 309
imp 14549 89
all 14550
imp 14551 89
= 938 9195
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 14559 2631
imp 14552 14560
all 14561
spec 2652 1 3665
spec 2651 127 14563
spec 14562 17 14564
spec 14548 5 14565
mp 2662 3665 3665
intro 14567
intro 14568
mp 2664 3665 14569
intro 14570
dne 14571
mp 389 3665 3665
intro 14573
intro 14574
mp 2661 14572 14575
intro 14576
dne 14577
mp 389 14566 14578
mp 2600 14579 3665
mp 14528 14539 14580
mp 14472 14520 14581
spec 2655 1 3665
spec 2654 17 14583
mp 729 3665 3665
intro 14585
intro 14586
mp 2664 3665 14587
intro 14588
dne 14589
mp 729 14584 14590
mp 14464 14582 14591
mp 14454 14456 14592
mp 1488 3665 14593
mp 389 3665 14578
imp 1661 729
imp 702 14596
all 14597
imp 14598 89
imp 11706 14599
imp 14600 89
imp 14601 89
imp 12524 14602
mp 14601 3665 3665
intro 14604
intro 14605
mp 14603 3665 14606
intro 14607
dne 14608
mp 14598 3665 3665
intro 14610
intro 14611
mp 14600 14609 14612
intro 14613
dne 14614
spec 14597 1 14615
+ 335 69
= 14617 14447
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
spec 2589 127 14455
= 14617 14465
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
+ 309 163
= 14633 14474
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
= 14633 3087
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14489 14647
imp 14640 14648
+ 289 1372
= 14650 2632
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
= 14650 2624
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 2631 14664
imp 14657 14665
all 14666
spec 2620 127 14517
spec 14667 17 14668
spec 14649 0 14669
+ 335 70
= 14457 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
spec 14536 127 14538
= 70 309
imp 14680 89
all 14681
imp 14682 89
= 13452 9195
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
imp 14690 14489
imp 14683 14691
= 397 289
imp 14693 89
all 14694
imp 14695 89
imp 5776 2631
imp 14696 14697
all 14698
spec 2651 142 14563
spec 14699 17 14700
spec 14692 127 14701
mp 702 14702 3665
= 9255 9195
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
+ 309 640
= 639 14711
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14710 14718
imp 5776 926
all 14720
spec 2642 142 3665
spec 14721 127 14722
spec 14719 17 14723
mp 3133 14724 3665
mp 13449 14703 14725
mp 14678 14679 14726
mp 14632 14670 14727
mp 729 14584 3665
mp 14464 14728 14729
mp 14624 14625 14730
mp 389 14616 14731
mp 702 14732 3665
intro 14733
intro 14734
gen 14735
mp 2667 14595 14736
intro 14737
mp 2670 14594 14738
intro 14739
intro 14740
intro 14741
gen 14742
gen 14743
gen 14744
gen 14745
mp 2679 14445 14746
intro 14747
+ 0 1374
= 2623 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
+ 17 13598
= 14757 2581
imp 14758 89
all 14759
imp 14760 89
spec 14754 0 3665
= 9854 14447
spec 14759 1 3665
= 14757 1
= 163 1
+ 0 163
= 1 14767
= 14767 1
+ 0 8495
spec 3 8495 3665
= 14767 2
refl 14447
law 14773
subst 14772 70 8495 9476 14774
subst 14769 14770 8495 14771 14775
subst 14768 14447 8495 14776 14774
subst 14766 8495 14447 14777 9476
subst 12510 70 5 3665 12512
subst 2715 70 14447 14778 14779
add0 5
law 14781
= 14757 25
refl 9854
law 14784
subst 14783 9853 0 13606 14785
subst 14765 8531 5 14782 14786
subst 14765 5 14447 14780 14787
mp 14763 14764 14788
intro 14789
mp 14761 14762 14790
intro 14791
mp 14756 3665 14792
intro 14793
gen 14794
mp 1416 3665 14795
intro 14796
dne 14797
intro 14798
gen 14799
gen 14800
mp 2656 14748 14801
intro 14802
+ 127 1123
= 9417 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
+ 142 640
= 13452 14812
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
+ 309 803
+ 335 805
= 14820 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
* 289 413
+ 335 14829
= 14830 14812
imp 14831 89
all 14832
imp 14833 89
spec 14826 69 3665
* 309 69
+ 142 14836
+ 127 9656
= 14837 14838
spec 14832 70 3665
= 14830 1
* 9264 5
+ 142 14842
* 10116 17
+ 335 14844
= 14845 1
+ 127 9655
* 10116 5
+ 142 14848
= 14849 1
* 1 9565
+ 14851 127
* 289 163
+ 142 14853
= 1 14854
= 14854 1
+ 127 14851
spec 9542 14851 9543
= 14854 143
= 14853 1
* 309 8495
* 289 9435
= 14862 1
* 1 9264
* 5 10116
= 14865 59
= 640 10627
spec 66 309 3665
spec 14867 17 14868
refl 14864
law 14870
subst 14866 9264 9565 14869 14871
* 5321 17
* 545 1
* 5 640
= 14874 14875
spec 85 309 9449
spec 14876 17 14877
* 1123 17
* 638 127
= 14880 2952
spec 14867 1 14868
refl 14879
law 14883
subst 14881 1123 5321 14882 14884
= 1 14880
* 803 1
* 430 59
= 14887 14888
all 14889
spec 86 309 3665
spec 14890 1 14891
spec 9464 17 14892
subst 14886 14879 14861 14893 14884
subst 14863 14879 14873 14885 14894
subst 14863 14873 14864 14878 14895
subst 14863 14864 14851 14872 14896
= 14853 640
refl 9656
law 14899
subst 14898 70 8495 9476 14900
subst 14860 14861 14851 14897 14901
refl 14838
law 14903
subst 14859 9656 14851 14902 14904
subst 14856 14857 14852 14858 14905
subst 14855 14838 14852 14906 14904
= 14849 143
= 14848 1
* 3531 5
= 14910 1
* 17 5321
* 127 545
= 14913 1
* 8495 309
spec 9500 309 9501
* 70 309
* 163 289
= 14918 10627
refl 14917
law 14920
subst 14919 70 8495 9476 14921
= 1 14918
spec 9512 309 9518
subst 14923 14917 14912 14924 14921
subst 14914 14917 14915 14922 14925
subst 14914 14915 14851 14916 14926
* 127 638
= 14928 397
refl 9644
law 14930
subst 14929 1123 5321 14882 14931
* 127 640
= 9810 14933
spec 9516 309 9517
spec 14934 1 14935
subst 14911 9644 14912 14932 14936
subst 14911 14912 14851 14927 14937
= 14848 64
refl 9655
law 14940
subst 14939 9264 9565 14869 14941
subst 14909 9643 14851 14938 14942
refl 14847
law 14944
subst 14908 9655 14851 14943 14945
subst 14850 14857 14852 14858 14946
subst 14850 14852 14838 14907 14947
+ 142 64
= 9417 14949
= 1 10116
refl 9264
law 14952
subst 14951 9264 335 3665 14953
subst 14950 335 9264 14954 9547
subst 9539 14847 14838 14948 14955
subst 9610 2593 14838 14956 3665
+ 335 8495
= 14845 14958
refl 14843
law 14960
subst 14959 9264 335 3665 14961
subst 14846 2592 14838 14957 14962
* 5 9565
+ 14964 142
= 1 14845
+ 142 14964
spec 9614 14964 9615
= 14845 9612
= 14844 1
* 9565 5
* 3531 17
= 14972 1
* 17 310
* 127 5098
= 14975 1
* 9576 309
spec 9580 309 9583
* 69 309
* 413 289
= 14980 10627
refl 14979
law 14982
subst 14981 69 9576 9588 14983
= 1 14980
spec 9594 309 9595
subst 14985 14979 14974 14986 14983
subst 14976 14979 14977 14984 14987
subst 14976 14977 14964 14978 14988
* 17 1860
* 127 4294
= 14991 397
spec 14867 5 14868
refl 14990
law 14994
subst 14992 1860 310 14993 14995
spec 14934 5 14935
subst 14973 14990 14974 14996 14997
subst 14973 14974 14964 14989 14998
= 14844 8495
refl 14842
law 15001
subst 15000 9264 9565 14869 15002
subst 14970 14971 14964 14999 15003
subst 14969 14842 14964 15004 14961
subst 14846 14967 14965 14968 15005
subst 14966 14843 14965 15006 14961
= 14830 9612
= 14829 1
* 309 9576
* 289 2832
= 15011 1
* 5 9264
* 17 10116
= 15014 70
refl 15013
law 15016
subst 15015 9264 9565 14869 15017
* 310 17
* 17 640
= 9759 15020
spec 9581 309 9582
spec 15021 17 15022
* 1860 17
* 4294 127
= 15025 2952
refl 15024
law 15027
subst 15026 1860 310 14993 15028
= 1 15025
* 289 70
= 4295 15031
spec 14890 5 14891
spec 15032 17 15033
subst 15030 15024 15010 15034 15028
subst 15012 15024 15019 15029 15035
subst 15012 15019 15013 15023 15036
subst 15012 15013 14964 15018 15037
= 14829 640
refl 14836
law 15040
subst 15039 69 9576 9588 15041
subst 15009 15010 14964 15038 15042
refl 14837
law 15044
subst 15008 14836 14964 15043 15045
subst 14841 14967 14965 14968 15046
subst 14841 14965 14843 15007 15047
subst 14841 14843 14838 14963 15048
mp 14839 14840 15049
intro 15050
mp 14834 14835 15051
intro 15052
mp 14828 3665 15053
intro 15054
gen 15055
mp 2596 3665 15056
intro 15057
dne 15058
mp 14819 3665 15059
intro 15060
gen 15061
mp 2599 3665 15062
intro 15063
dne 15064
mp 14811 3665 15065
intro 15066
gen 15067
mp 2646 3665 15068
intro 15069
dne 15070
intro 15071
intro 15072
gen 15073
gen 15074
gen 15075
gen 15076
mp 2653 14803 15077
intro 15078
spec 13447 1 3665
= 2624 2623
spec 13436 5 3665
+ 142 9266
= 1 15083
refl 2623
law 15085
subst 15084 2623 2624 3665 15086
mp 15081 15082 15087
intro 15088
mp 13438 15080 15089
intro 15090
mp 13449 3665 15091
intro 15092
gen 15093
mp 2627 3665 15094
intro 15095
dne 15096
mp 13441 3665 15097
intro 15098
gen 15099
mp 2630 3665 15100
intro 15101
dne 15102
intro 15103
gen 15104
gen 15105
gen 15106
mp 2643 15079 15107
intro 15108
= 3125 14804
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
= 9255 14812
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
all 15121
imp 15122 89
= 9276 14821
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
+ 430 1030
+ 309 1032
= 15131 15132
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
* 430 148
+ 289 15140
= 15141 14821
imp 15142 89
all 15143
imp 15144 89
spec 15137 150 3665
* 289 150
+ 309 15147
* 289 25
+ 142 15149
= 15148 15150
spec 15143 25 3665
= 15141 1
+ 309 10116
+ 15154 638
+ 289 11470
* 430 17
+ 15156 15157
= 15158 1
+ 335 4294
+ 15160 638
+ 309 10157
+ 15162 15157
= 15163 1
+ 13452 4294
+ 309 15157
+ 15166 10157
= 15167 1
+ 14812 4294
+ 9332 10157
= 15170 1
+ 5098 142
+ 10627 15172
* 430 150
+ 335 15174
= 1 15175
= 15175 1
+ 10627 5098
+ 142 15178
+ 431 3629
+ 335 15180
= 15181 1
+ 142 5098
+ 10627 15183
+ 335 3629
+ 431 15185
+ 431 1
= 15186 15187
spec 9614 5098 9615
refl 15184
law 15190
subst 15188 15183 15172 15189 15191
+ 335 15187
+ 431 9612
= 15193 15194
spec 10816 10627 10817
spec 15195 5098 15196
subst 15182 15184 15173 15192 15197
= 15175 9612
= 15174 1
* 289 42
+ 5 127
* 430 15202
= 15203 1
+ 640 4294
+ 803 10157
= 15206 1
+ 10627 4294
+ 431 10157
= 15209 15187
* 1 430
= 805 15211
spec 66 289 3665
spec 15212 17 15213
refl 15208
law 15215
subst 15210 4294 5098 15214 15216
+ 1 10157
= 15206 15218
spec 15212 1 15213
refl 15205
law 15221
subst 15219 640 10627 15220 15222
subst 15207 15208 15178 15217 15223
* 430 8
+ 803 805
= 15225 15226
* 607 8
+ 1030 1032
= 15228 15229
all 15230
spec 74 289 3665
spec 15231 1 15232
spec 15227 17 15233
subst 15204 15205 15178 15224 15234
= 15174 805
spec 10825 1 10826
refl 15149
law 15238
subst 15236 25 42 15237 15239
subst 15200 15201 15178 15235 15240
refl 15150
law 15242
subst 15199 15149 15178 15241 15243
subst 15177 15179 15173 15198 15244
subst 15176 15150 15173 15245 15243
+ 10627 142
+ 15247 5098
+ 431 335
+ 15249 3629
= 15250 1
+ 15249 1
= 15252 15194
* 17 607
+ 15254 5
+ 15255 1
+ 15254 8
= 15256 15257
all 15258
spec 23 10627 3665
spec 15259 142 15260
spec 15253 5098 15261
subst 15251 15184 15173 15192 15262
+ 15247 4294
+ 15249 10157
= 15265 15252
refl 15264
law 15267
subst 15266 4294 5098 15214 15268
= 15170 15218
= 9332 1
+ 142 10627
spec 9614 10627 9615
= 9332 9612
refl 14812
law 15275
subst 15274 640 10627 15220 15276
subst 15271 15272 15247 15273 15277
refl 15169
law 15279
subst 15270 14812 15247 15278 15280
subst 15171 15264 15248 15269 15281
subst 15171 15248 15173 15263 15282
subst 15171 15173 15150 15246 15283
= 15167 15218
refl 15165
law 15286
subst 15285 13452 14812 3665 15287
subst 15168 15169 15150 15284 15288
+ 5098 335
+ 545 15290
= 1 15167
+ 545 335
+ 15293 5098
* 17 430
+ 15295 309
+ 15296 3629
= 15297 1
+ 335 5098
+ 545 15299
+ 309 3629
+ 15295 15301
+ 15295 1
= 15302 15303
+ 1 309
= 10813 15305
spec 15 335 3665
spec 15306 5098 15307
refl 15300
law 15309
subst 15304 15299 15290 15308 15310
+ 15296 1
+ 15295 10813
= 15312 15313
+ 10992 5
+ 15315 1
+ 10992 8
= 15316 15317
all 15318
spec 23 545 3665
spec 15319 335 15320
spec 15314 5098 15321
subst 15298 15300 15291 15311 15322
+ 15293 4294
+ 15296 10157
= 15325 15312
refl 15324
law 15327
subst 15326 4294 5098 15214 15328
= 15166 1
+ 335 545
spec 15306 545 15307
= 15166 10813
spec 15212 5 15213
refl 13452
law 15335
subst 15333 638 545 15334 15336
subst 15330 15331 15293 15332 15337
subst 15285 13452 15293 15338 15287
subst 15168 15324 15294 15329 15339
subst 15168 15294 15291 15323 15340
subst 15292 15165 15291 15341 15287
+ 15290 545
+ 3629 309
+ 15344 15295
= 15345 1
+ 5098 15293
+ 3629 15303
+ 3629 1
+ 15295 15349
= 15348 15350
+ 3634 8
+ 3634 1
+ 5 15353
= 15352 15354
all 15355
spec 34 5098 3665
spec 15356 545 15357
spec 15351 335 15358
+ 5098 15331
+ 309 15295
+ 3629 15361
= 15362 15349
refl 15360
law 15364
subst 15363 15331 15293 15332 15365
+ 15344 1
+ 3629 10813
= 15367 15368
+ 3634 5
+ 15370 1
= 15371 15352
all 15372
spec 23 5098 3665
spec 15373 335 15374
spec 15369 545 15375
subst 15346 15360 15347 15366 15376
subst 15346 15347 15291 15359 15377
+ 15290 638
+ 15344 15157
= 15380 15367
refl 15379
law 15382
subst 15381 638 545 15334 15383
+ 1 15157
= 15163 15385
= 15162 1
= 15162 10813
refl 15160
law 15389
subst 15388 4294 5098 15214 15390
subst 15387 15299 15290 15308 15391
refl 15161
law 15393
subst 15386 15160 15290 15392 15394
subst 15164 15379 15343 15384 15395
subst 15164 15343 15291 15378 15396
subst 15164 15291 15165 15342 15397
subst 15164 15165 15150 15289 15398
= 15158 15385
refl 15155
law 15401
subst 15400 15154 15160 3665 15402
subst 15159 15161 15150 15399 15403
+ 3531 309
+ 545 15405
= 1 15158
+ 15405 545
+ 1000 289
+ 15409 15295
= 15410 1
+ 545 309
+ 3531 15412
+ 1000 15303
+ 1000 1
+ 15295 15415
= 15414 15416
* 335 607
+ 15418 8
+ 15418 1
+ 5 15420
= 15419 15421
all 15422
spec 34 3531 3665
spec 15423 545 15424
spec 15417 309 15425
+ 309 545
+ 3531 15427
+ 289 15295
+ 1000 15429
= 15430 15415
+ 1 289
= 11915 15432
spec 15 309 3665
spec 15433 545 15434
refl 15428
law 15436
subst 15431 15427 15412 15435 15437
+ 15409 1
+ 1000 11915
= 15439 15440
+ 15418 5
+ 15442 1
= 15443 15419
all 15444
spec 23 3531 3665
spec 15445 309 15446
spec 15441 545 15447
subst 15411 15428 15413 15438 15448
subst 15411 15413 15406 15426 15449
+ 15405 638
+ 15409 15157
= 15452 15439
refl 15451
law 15454
subst 15453 638 545 15334 15455
= 15156 1
+ 309 3531
spec 15433 3531 15434
= 15156 11915
spec 15212 127 15213
refl 15154
law 15462
subst 15460 10116 3531 15461 15463
subst 15457 15458 15405 15459 15464
subst 15400 15154 15405 15465 15402
subst 15159 15451 15408 15456 15466
subst 15159 15408 15406 15450 15467
subst 15407 15155 15406 15468 15402
+ 545 3531
+ 309 15470
+ 15295 1000
+ 289 15472
= 15473 1
+ 545 15458
+ 15295 1001
= 15476 15303
refl 15475
law 15478
subst 15477 15458 15405 15459 15479
+ 289 15303
+ 15295 11915
= 15481 15482
+ 430 8
+ 5 11924
= 15484 15485
all 15486
spec 34 309 3665
spec 15487 545 15488
spec 15483 3531 15489
subst 15474 15475 15406 15480 15490
= 15141 11915
= 15140 1
* 289 15202
* 430 10792
= 15495 1
+ 638 10116
+ 15157 11470
= 15498 1
+ 545 10116
+ 15295 11470
= 15501 15303
refl 15500
law 15503
subst 15502 10116 3531 15461 15504
+ 1 11470
= 15498 15506
refl 15497
law 15508
subst 15507 638 545 15334 15509
subst 15499 15500 15470 15505 15510
* 430 25
+ 15157 805
= 15512 15513
spec 15231 5 15232
spec 15514 127 15515
subst 15496 15497 15470 15511 15516
= 15140 805
spec 9542 5 9543
refl 15147
law 15520
subst 15518 150 15202 15519 15521
subst 15493 15494 15470 15517 15522
refl 15148
law 15524
subst 15492 15147 15470 15523 15525
subst 15153 15471 15406 15491 15526
subst 15153 15406 15155 15469 15527
subst 15153 15155 15150 15404 15528
mp 15151 15152 15529
intro 15530
mp 15145 15146 15531
intro 15532
mp 15139 3665 15533
intro 15534
gen 15535
mp 14815 3665 15536
intro 15537
dne 15538
mp 15130 3665 15539
intro 15540
gen 15541
mp 14818 3665 15542
intro 15543
dne 15544
mp 15123 3665 15545
intro 15546
gen 15547
mp 2596 3665 15548
intro 15549
dne 15550
mp 15116 3665 15551
intro 15552
gen 15553
mp 2599 3665 15554
intro 15555
dne 15556
intro 15557
intro 15558
gen 15559
gen 15560
gen 15561
gen 15562
mp 2622 15109 15563
intro 15564
+ 127 161
= 1374 15566
imp 15567 89
all 15568
imp 15569 89
= 1374 161
imp 15571 89
all 15572
imp 15573 89
= 577 10877
imp 15575 89
all 15576
imp 15577 89
= 577 142
imp 15579 89
all 15580
imp 15581 89
imp 15578 15582
imp 1731 15583
= 1123 18
imp 15585 89
all 15586
imp 15587 89
= 1123 17
imp 15589 89
all 15590
imp 15591 89
imp 15588 15592
imp 4177 15593
all 15594
spec 2578 127 3665
spec 15595 17 15596
spec 15584 163 15597
= 163 163
spec 15572 5 3665
refl 163
law 15601
mp 15599 15600 15602
intro 15603
mp 15574 15598 15604
= 397 2580
spec 15568 1 3665
= 1 15566
refl 2580
law 15609
subst 15608 2580 2581 3665 15610
+ 0 1372
= 1 15612
= 15612 1
+ 0 2952
spec 3 2952 3665
= 15612 2
refl 2581
law 15618
subst 15617 397 2952 10738 15619
subst 15614 15615 2952 15616 15620
subst 15613 2581 2952 15621 15619
subst 10006 2952 2581 15622 10738
subst 10006 2581 2580 15611 15623
mp 15606 15607 15624
intro 15625
mp 15570 15605 15626
mp 2647 3665 15627
intro 15628
gen 15629
mp 2584 3665 15630
intro 15631
dne 15632
mp 2021 3665 15633
intro 15634
gen 15635
mp 2587 3665 15636
intro 15637
dne 15638
intro 15639
gen 15640
gen 15641
mp 2591 15565 15642
intro 15643
+ 5 17
= 397 15645
imp 15646 89
all 15647
imp 15648 89
= 1374 18
imp 15650 89
all 15651
imp 15652 89
imp 15653 12660
imp 13045 15654
= 577 18
imp 15656 89
all 15657
imp 15658 89
imp 15659 1731
imp 12666 15660
all 15661
spec 2573 17 3665
spec 15662 1 15663
spec 15655 5 15664
mp 1392 15665 3665
spec 8484 1 8485
subst 12660 8 13 15667 3665
mp 15649 15666 15668
intro 15669
intro 15670
gen 15671
gen 15672
gen 15673
mp 2579 15644 15674
intro 15675
+ 127 17
= 1374 15677
imp 15678 89
all 15679
+ 142 127
+ 15681 1
= 15682 142
imp 15683 89
all 15684
imp 15685 89
spec 102 142 3665
subst 4177 0 17 14427 15687
intro 15688
= 128 0
imp 15690 89
all 15691
imp 15692 89
spec 2482 17 3665
+ 127 142
+ 15695 1
+ 0 142
= 15696 15697
imp 15698 89
all 15699
imp 15700 89
+ 0 5
= 10878 15702
imp 15703 89
all 15704
imp 15705 89
= 143 0
imp 15707 89
all 15708
imp 15709 89
imp 15706 15710
+ 2198 1
= 15712 18
imp 15713 89
all 15714
imp 15715 89
= 9612 17
imp 15717 89
all 15718
imp 15719 89
imp 15716 15720
all 15721
spec 181 17 3665
spec 15722 0 15723
spec 15711 127 15724
= 15682 15697
imp 15726 89
all 15727
imp 15728 89
= 15696 15681
imp 15730 89
all 15731
imp 15732 89
+ 142 335
+ 15734 1
= 15735 3167
imp 15736 89
all 15737
imp 15738 89
+ 3167 1
= 15740 5
imp 15741 89
all 15742
imp 15743 89
= 15735 5
imp 15745 89
all 15746
imp 15747 89
imp 15744 15748
imp 15739 15749
+ 0 127
+ 335 309
+ 15752 1
= 15753 17
imp 15754 89
all 15755
imp 15756 89
= 15753 5
imp 15758 89
all 15759
imp 15760 89
imp 123 15761
imp 15757 15762
all 15763
+ 17 127
spec 140 15765 3665
spec 15764 15677 15766
spec 15750 15751 15767
= 15765 15677
= 15695 1
imp 15770 15748
spec 125 15765 3665
spec 15771 15677 15772
= 1 15681
spec 9542 17 9543
refl 15677
law 15776
subst 15774 15677 15765 15775 15777
mp 15769 15773 15778
mp 15733 15768 15779
= 143 15697
imp 15781 89
all 15782
imp 15783 89
= 15740 335
imp 15785 89
all 15786
imp 15787 89
= 9612 5
imp 15789 89
all 15790
imp 15791 89
imp 15792 15744
imp 15788 15793
+ 8726 1
= 15795 17
imp 15796 89
all 15797
imp 15798 89
= 15795 5
imp 15800 89
all 15801
imp 15802 89
imp 123 15803
imp 15799 15804
all 15805
spec 140 15677 3665
spec 15806 127 15807
spec 15794 15751 15808
mp 15686 15809 3665
= 127 15751
imp 11309 15792
spec 125 127 3665
spec 15812 15751 15813
= 1 15697
spec 3 127 3665
refl 15751
law 15817
subst 15815 15751 127 15816 15818
mp 15811 15814 15819
mp 15784 15810 15820
mp 15729 15780 15821
mp 15701 15725 15822
mp 15693 15694 15823
mp 402 15689 15824
intro 15825
= 13867 142
imp 15827 89
all 15828
imp 15829 89
= 15682 575
imp 15831 89
all 15832
imp 15833 89
= 15740 9264
imp 15835 89
all 15836
imp 15837 89
+ 9264 1
= 15839 5
imp 15840 89
all 15841
imp 15842 89
imp 15843 15744
imp 15838 15844
spec 15806 1374 15807
spec 15845 127 15846
= 15677 1374
= 15681 1
imp 15849 15744
spec 125 15677 3665
spec 15850 1374 15851
= 1 575
refl 1374
law 15854
subst 15853 1374 15677 3665 15855
mp 15848 15852 15856
mp 15834 15847 15857
= 13654 142
imp 15859 89
all 15860
imp 15861 89
= 13867 9266
imp 15863 89
all 15864
imp 15865 89
= 15839 8887
imp 15867 89
all 15868
imp 15869 89
+ 8887 1
= 15871 5
imp 15872 89
all 15873
imp 15874 89
imp 15875 15843
imp 15870 15876
+ 10116 1
= 15878 17
imp 15879 89
all 15880
imp 15881 89
= 15878 5
imp 15883 89
all 15884
imp 15885 89
imp 123 15886
imp 15882 15887
all 15888
spec 140 1374 3665
spec 15889 1372 15890
spec 15877 127 15891
= 9612 335
imp 15893 89
all 15894
imp 15895 89
= 10813 309
imp 15897 89
all 15898
imp 15899 89
= 15839 1860
imp 15901 89
all 15902
imp 15903 89
imp 123 15904
imp 15900 15905
= 11915 289
imp 15907 89
all 15908
imp 15909 89
+ 4294 1
= 15911 638
imp 15912 89
all 15913
imp 15914 89
imp 123 15915
imp 15910 15916
all 15917
= 11924 127
imp 15919 89
all 15920
imp 15921 89
+ 15157 1
= 15923 163
imp 15924 89
all 15925
imp 15926 89
imp 123 15927
imp 15922 15928
all 15929
all 15930
spec 172 142 3665
spec 15931 142 15932
spec 15918 1 15933
spec 15906 5 15934
spec 107 142 3665
mp 15896 15935 15936
imp 2037 2033
spec 221 5 3665
spec 15938 1 15939
mp 215 15940 3665
mp 219 15937 15941
mp 15866 15892 15942
= 1372 127
= 9266 1
imp 15945 15875
spec 125 1372 3665
spec 15946 127 15947
mp 15944 15948 3665
mp 15862 15943 15949
mp 15830 15858 15950
mp 15686 15826 15951
mp 13049 3665 15952
intro 15953
= 1123 142
imp 15955 89
all 15956
imp 15957 89
spec 15956 1 3665
= 13434 15681
+ 1 1860
= 15961 9541
= 1860 142
imp 15962 15963
+ 1 4294
= 15965 13
= 4294 5
imp 15966 15967
all 15968
spec 46 577 3665
spec 15969 127 15970
spec 15964 142 15971
= 3125 1
+ 9266 577
+ 8887 1860
= 15975 1
* 335 25
* 309 150
= 15978 1
= 15978 1123
refl 15977
law 15981
subst 15980 25 5 3665 15982
subst 15979 575 15681 3665 15983
= 1 15978
* 309 128
+ 8887 1123
= 15986 15987
* 289 8
+ 638 640
= 15989 15990
all 15991
spec 74 335 3665
spec 15992 17 15993
spec 15988 1 15994
subst 15985 15977 15974 15995 15982
subst 15976 15977 15681 15984 15996
= 3125 15961
= 1 8887
refl 9266
law 16000
subst 15999 9266 142 3665 16001
refl 13434
law 16003
subst 15998 142 9266 16002 16004
subst 15973 15974 15681 15997 16005
mp 15960 15972 16006
mp 13046 15959 16007
intro 16008
mp 15958 3665 16009
intro 16010
gen 16011
mp 122 3665 16012
intro 16013
dne 16014
mp 13049 3665 16015
intro 16016
mp 215 15954 16017
intro 16018
dne 16019
mp 13049 3665 16020
intro 16021
gen 16022
mp 15680 3665 16023
intro 16024
dne 16025
mp 13045 3665 16026
intro 16027
gen 16028
mp 2020 3665 16029
intro 16030
dne 16031
intro 16032
intro 16033
gen 16034
gen 16035
gen 16036
mp 2574 15676 16037
intro 16038
mp 2549 3665 3665
intro 16040
intro 16041
mp 2551 3665 16042
intro 16043
dne 16044
mp 1488 3665 3665
intro 16046
intro 16047
mp 2548 16045 16048
intro 16049
dne 16050
mp 1488 3665 16051
mp 2551 3665 14587
intro 16053
dne 16054
mp 729 3665 16055
imp 389 729
imp 702 16057
= 70 127
imp 16059 89
all 16060
imp 16061 89
all 16058
imp 16063 89
imp 16062 16064
imp 16065 89
imp 16066 89
imp 12524 16067
mp 16066 3665 3665
intro 16069
intro 16070
mp 16068 3665 16071
intro 16072
dne 16073
mp 16063 3665 3665
intro 16075
intro 16076
mp 16065 16074 16077
intro 16078
dne 16079
spec 16058 1 16080
mp 389 16081 3665
mp 729 16082 3665
intro 16083
intro 16084
gen 16085
mp 2555 16056 16086
intro 16087
mp 2558 16052 16088
intro 16089
intro 16090
gen 16091
gen 16092
gen 16093
mp 2565 16039 16094
intro 16095
imp 2520 89
all 16097
imp 16098 89
imp 13650 89
all 16100
imp 16101 89
spec 16100 1 3665
imp 599 13650
imp 2713 13677
all 16105
imp 13770 13703
all 16107
all 16108
spec 2524 127 3665
spec 16109 17 16110
spec 16106 5 16111
spec 16104 1 16112
mp 2498 16113 3665
mp 2520 16103 16114
intro 16115
mp 16102 3665 16116
intro 16117
gen 16118
mp 2500 3665 16119
intro 16120
dne 16121
mp 16099 3665 16122
intro 16123
gen 16124
mp 2503 14333 16125
intro 16126
dne 16127
mp 2541 3665 16128
intro 16129
= 5 5
imp 206 16131
+ 59 17
= 16133 17
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 201 16138
imp 16139 89
imp 269 16140
imp 16141 89
imp 16132 16142
imp 16143 89
spec 2539 5 3665
intro 10722
mp 16132 3665 16146
mp 16141 16147 14396
intro 16148
mp 16144 16145 16149
intro 16150
mp 2541 3665 16151
intro 16152
mp 207 16130 16153
intro 16154
dne 16155
gen 16156
gen 16157
mp 2543 16096 16158
intro 16159
mp 2508 3665 14431
mp 2146 3665 14424
spec 2511 5 3665
mp 2497 3665 13785
intro 16164
dne 16165
mp 2495 16163 16166
intro 16167
mp 2513 16162 16168
intro 16169
intro 16170
mp 2517 16161 16171
intro 16172
intro 16173
gen 16174
gen 16175
gen 16176
gen 16177
mp 2525 16160 16178
intro 16179
spec 2082 1 3665
mp 269 16181 3665
imp 13560 89
all 16183
imp 16184 89
imp 13573 89
all 16186
imp 16187 89
subst 1704 5 208 3665 10722
+ 14130 5
= 16190 142
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 273 16195
imp 16196 89
imp 16197 89
all 16198
spec 2060 1 3665
spec 2059 17 16200
+ 1826 1
= 16202 335
imp 16203 89
imp 13206 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
+ 365 1
= 16213 309
imp 16214 89
imp 3692 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
spec 16221 1 3665
imp 2290 16192
imp 16225 89
spec 16207 5 3665
mp 2290 3665 3665
mp 16191 16228 3665
intro 16229
mp 16226 16227 16230
intro 16231
mp 16209 16224 16232
intro 16233
mp 16223 3665 16234
intro 16235
gen 16236
mp 16193 3665 16237
intro 16238
dne 16239
intro 16240
mp 16194 3665 3665
intro 16242
intro 16243
mp 16196 3665 16244
intro 16245
dne 16246
mp 16194 16241 16247
intro 16248
mp 273 3665 3665
intro 16250
intro 16251
mp 16196 3665 16252
intro 16253
dne 16254
mp 273 16249 16255
intro 16256
mp 16197 16257 3665
mp 16212 3665 16258
intro 16259
gen 16260
mp 16199 16201 16261
intro 16262
dne 16263
subst 16188 208 5 16189 16264
mp 16185 3665 16265
intro 16266
gen 16267
mp 211 16182 16268
intro 16269
dne 16270
intro 16271
gen 16272
gen 16273
mp 2507 16180 16274
intro 16275
mp 102 3665 12832
mp 92 3665 7985
intro 3665
intro 16279
gen 16280
mp 2486 16278 16281
intro 16282
mp 2489 16277 16283
intro 16284
gen 16285
mp 2493 16276 16286
intro 16287
spec 229 1 3665
spec 228 0 16289
mp 2481 16290 3665
mp 112 16291 14327
intro 16292
gen 16293
mp 2483 16288 16294
intro 16295
= 1271 335
imp 16297 89
all 16298
imp 16299 89
imp 429 3600
all 16301
all 16302
imp 16303 464
imp 16304 89
imp 16305 89
imp 288 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 1383
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 12660
imp 12660 16319
imp 16321 89
imp 16320 16322
imp 16323 89
all 16324
imp 16325 89
imp 408 16326
imp 16327 89
imp 11212 16328
imp 11410 16329
imp 16300 16330
imp 1668 16331
= 247 309
imp 16333 89
all 16334
imp 16335 89
imp 257 7964
imp 4251 16337
all 16338
imp 16339 89
imp 16336 16340
imp 16341 89
= 1271 309
imp 16343 89
all 16344
imp 16345 89
imp 429 4757
all 16347
all 16348
imp 16349 464
imp 16350 89
imp 16351 89
imp 288 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 1383
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
imp 16365 1392
imp 1392 16365
imp 16367 89
imp 16366 16368
imp 16369 89
all 16370
imp 16371 89
imp 1341 16372
imp 16373 89
imp 11298 16374
imp 11331 16375
imp 16346 16376
imp 16342 16377
all 16378
= 247 289
imp 16380 89
all 16381
imp 16382 89
= 1 289
imp 257 16384
imp 1056 16385
all 16386
imp 16387 89
imp 16383 16388
imp 16389 89
= 1271 289
imp 16391 89
all 16392
imp 16393 89
imp 1306 996
all 16395
all 16396
imp 16397 1326
imp 16398 89
imp 16399 89
imp 288 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 7639 1383
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 16413 1392
imp 1392 16413
imp 16415 89
imp 16414 16416
imp 16417 89
all 16418
imp 16419 89
imp 1341 16420
imp 16421 89
imp 16408 16422
imp 5628 16423
imp 16394 16424
imp 16390 16425
all 16426
all 16427
spec 1408 127 3665
spec 16428 17 16429
spec 16379 5 16430
spec 16332 1 16431
intro 16432
intro 16433
intro 16434
intro 16435
intro 16436
intro 16437
intro 16438
gen 16439
gen 16440
gen 16441
gen 16442
mp 2478 16296 16443
intro 16444
imp 6631 4360
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16450 12660
imp 12660 16450
imp 16452 89
imp 16451 16453
imp 16454 89
all 16455
imp 16456 89
imp 408 16457
imp 16458 89
imp 1448 4360
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 1417
imp 1417 16464
imp 16466 89
imp 16465 16467
imp 16468 89
all 16469
imp 16470 89
imp 269 16471
imp 16472 89
= 265 163
imp 16474 89
all 16475
imp 16476 89
* 980 818
* 5 16478
s 16479
+ 16480 1
= 16481 315
imp 16482 89
all 16483
imp 16484 89
+ 320 16479
= 142 16486
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
imp 16485 16491
imp 16492 89
imp 308 16493
imp 429 16494
all 16495
all 16496
imp 16497 464
imp 16498 89
imp 16499 89
imp 288 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 4360
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
= 12871 5
imp 16514 89
all 16515
imp 16516 89
imp 16513 16517
imp 16517 16513
imp 16519 89
imp 16518 16520
imp 16521 89
all 16522
imp 16523 89
imp 16477 16524
imp 16525 89
imp 2965 16526
imp 16473 16527
imp 16459 16528
imp 6797 4489
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16534 1392
imp 1392 16534
imp 16536 89
imp 16535 16537
imp 16538 89
all 16539
imp 16540 89
imp 1341 16541
imp 16542 89
imp 6631 4489
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 1417
imp 1417 16548
imp 16550 89
imp 16549 16551
imp 16552 89
all 16553
imp 16554 89
imp 269 16555
imp 16556 89
* 1060 980
* 5 16558
s 16559
+ 16560 1
= 16561 315
imp 16562 89
all 16563
imp 16564 89
+ 320 16559
= 142 16566
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 16565 16571
imp 16572 89
imp 308 16573
imp 429 16574
all 16575
all 16576
imp 16577 464
imp 16578 89
imp 16579 89
imp 288 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 16588 4489
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16593 1536
imp 1536 16593
imp 16595 89
imp 16594 16596
imp 16597 89
all 16598
imp 16599 89
imp 1495 16600
imp 16601 89
imp 1491 16602
imp 16557 16603
imp 16543 16604
all 16605
imp 7197 4586
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16611 1392
imp 1392 16611
imp 16613 89
imp 16612 16614
imp 16615 89
all 16616
imp 16617 89
imp 1341 16618
imp 16619 89
* 1065 607
* 5 16621
s 16622
+ 16623 1
= 16624 315
imp 16625 89
all 16626
imp 16627 89
+ 320 16622
= 142 16629
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 16628 16634
imp 16635 89
imp 308 16636
imp 429 16637
all 16638
all 16639
imp 16640 464
imp 16641 89
imp 16642 89
imp 288 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 16651 4586
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 1536
imp 1536 16656
imp 16658 89
imp 16657 16659
imp 16660 89
all 16661
imp 16662 89
imp 1495 16663
imp 16664 89
imp 1491 16665
imp 4614 16666
imp 16620 16667
all 16668
all 16669
imp 1448 6570
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 1392
imp 1392 16675
imp 16677 89
imp 16676 16678
imp 16679 89
all 16680
imp 16681 89
imp 1341 16682
imp 16683 89
imp 637 6570
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 1417
imp 1417 16689
imp 16691 89
imp 16690 16692
imp 16693 89
all 16694
imp 16695 89
imp 269 16696
imp 16697 89
imp 1526 6570
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 16703 1536
imp 1536 16703
imp 16705 89
imp 16704 16706
imp 16707 89
all 16708
imp 16709 89
imp 1495 16710
imp 16711 89
imp 1491 16712
imp 16698 16713
imp 16684 16714
all 16715
all 16716
all 16717
mp 1553 3665 3665
intro 16719
intro 16720
mp 1762 11543 16721
intro 16722
dne 16723
spec 1552 142 16724
spec 16718 127 16725
spec 16670 17 16726
spec 16606 5 16727
spec 16529 1 16728
intro 16729
intro 16730
intro 16731
intro 16732
intro 16733
intro 16734
intro 16735
gen 16736
gen 16737
gen 16738
gen 16739
gen 16740
mp 2467 16445 16741
intro 16742
imp 2951 89
all 16744
imp 16745 89
imp 2453 16746
all 16747
imp 2924 89
all 16749
imp 16750 89
ind 2453
spec 16749 51 3665
mp 2007 16753 9919
intro 16754
mp 16751 16752 16755
imp 1337 89
all 16757
imp 16758 89
spec 16757 8495 3665
s 9738
+ 16761 1
= 16762 1312
imp 16763 89
all 16764
imp 16765 89
+ 1317 9738
= 17 16767
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
imp 16766 16772
imp 16773 89
imp 16774 89
imp 1309 16775
imp 16776 89
imp 16777 89
imp 288 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 1633 16786
s 3531
+ 16788 1
= 16789 2421
imp 16790 89
all 16791
imp 16792 89
+ 2426 3531
= 17 16794
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
imp 16793 16799
imp 16800 89
imp 16801 89
imp 10376 16802
imp 16803 89
imp 16804 89
imp 288 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 637 16813
all 16814
spec 2449 17 3665
spec 16815 5 16816
spec 16787 1 16817
mp 574 16818 3665
mp 2446 16760 16819
intro 16820
mp 16759 3665 16821
intro 16822
gen 16823
mp 2452 3665 16824
intro 16825
dne 16826
intro 16827
gen 16828
mp 16748 16756 16829
gen 16830
mp 2455 16743 16831
intro 16832
= 1825 1312
imp 16834 89
all 16835
imp 16836 89
+ 1317 1823
= 17 16838
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 16837 16843
imp 16844 89
imp 16845 89
imp 1309 16846
imp 16847 89
imp 16848 89
imp 288 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
s 3434
+ 16858 1
= 16859 1678
imp 16860 89
all 16861
imp 16862 89
+ 1683 3434
= 17 16864
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 16863 16869
imp 16870 89
imp 16871 89
imp 1675 16872
imp 16873 89
imp 16874 89
imp 288 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
= 7 2108
imp 16884 89
all 16885
imp 16886 89
* 1 2108
+ 16888 5
= 309 16889
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
imp 16887 16894
imp 16895 89
imp 16896 308
imp 1672 16897
all 16898
all 16899
imp 16900 89
imp 16871 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 2237 308
imp 3499 16909
all 16910
all 16911
imp 16912 89
imp 3518 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
= 607 674
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 672 16926
imp 16927 89
imp 16928 308
imp 429 16929
all 16930
all 16931
imp 16932 89
imp 463 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
all 16941
all 16942
spec 697 5 3665
spec 16943 1 16944
spec 695 333 16945
spec 16921 2827 16946
s 3979
+ 16948 1
= 16949 3505
imp 16950 89
all 16951
imp 16952 89
+ 3510 3979
= 17 16954
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
imp 16953 16959
imp 16960 89
imp 16961 89
imp 11287 16962
imp 16963 89
imp 16964 89
imp 288 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 4657 996
all 16974
all 16975
s 4053
+ 16977 1
= 16978 4664
imp 16979 89
all 16980
imp 16981 89
+ 4669 4053
= 17 16983
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 16982 16988
imp 16989 89
imp 16990 89
imp 16976 16991
imp 16992 89
imp 16993 89
imp 288 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
= 127 281
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 279 17007
imp 17008 89
= 335 826
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 825 17014
imp 17015 89
imp 11757 17016
imp 3499 17017
all 17018
all 17019
= 127 16954
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
imp 16953 17025
imp 17026 89
imp 17027 89
imp 17020 17028
imp 17029 89
imp 17030 89
imp 17009 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
spec 17000 5 3665
spec 17034 1 3665
= 247 12231
imp 17039 89
all 17040
imp 17041 89
+ 12236 51
= 142 17043
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17042 17048
imp 17049 89
= 265 476
imp 17051 89
all 17052
imp 17053 89
= 265 839
imp 17055 89
all 17056
imp 17057 89
* 51 142
s 17059
= 7 17060
imp 17061 89
all 17062
imp 17063 89
* 1 17060
+ 17065 5
= 335 17066
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 17064 17071
imp 17072 89
imp 17073 12227
imp 17058 17074
spec 16899 0 3665
spec 17075 51 17076
spec 2012 335 3665
mp 17054 17077 17078
mp 17050 17079 3665
mp 288 3665 17080
= 5 289
imp 17082 89
* 313 335
s 17084
= 610 17085
imp 17086 89
all 17087
imp 17088 89
* 1 17085
+ 17090 608
= 309 17091
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 17089 17096
imp 17097 89
+ 313 1
= 17099 1082
imp 17100 89
all 17101
imp 17102 89
+ 11877 1
= 17104 3359
imp 17105 89
all 17106
imp 17107 89
* 11877 309
s 17109
= 7 17110
imp 17111 89
all 17112
imp 17113 89
* 1 17110
+ 17115 5
= 289 17116
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 17114 17121
imp 17122 89
* 11877 142
s 17124
= 7 17125
imp 17126 89
all 17127
imp 17128 89
* 1 17125
+ 17130 5
= 335 17131
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 17129 17136
imp 17137 89
imp 17123 17138
imp 17108 17139
imp 681 16896
imp 4657 17141
all 17142
spec 17143 6 3665
spec 17140 15211 17144
= 17104 6
imp 17146 89
all 17147
imp 17148 89
imp 11932 17149
spec 190 6 3665
spec 17150 289 17151
mp 721 17152 3665
mp 17103 17145 17153
* 333 309
s 17155
= 7 17156
imp 17157 89
all 17158
imp 17159 89
* 1 17156
+ 17161 5
= 289 17162
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 17160 17167
imp 17168 89
= 821 17110
imp 17170 89
all 17171
imp 17172 89
+ 17115 819
= 289 17174
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 17173 17179
imp 17180 89
imp 17169 17181
imp 13922 17182
* 313 289
s 17184
= 983 17185
imp 17186 89
all 17187
imp 17188 89
* 1 17185
+ 17190 981
= 430 17191
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
imp 17189 17196
imp 17197 89
imp 681 17198
imp 1139 17199
all 17200
spec 17201 5 3665
spec 17183 1 17202
mp 721 17203 3665
all 17143
imp 4790 2384
all 17206
all 17207
= 334 3359
imp 17209 89
all 17210
imp 17211 89
imp 2328 17169
imp 17212 17213
imp 17208 17214
* 183 607
s 17216
= 7 17217
imp 17218 89
all 17219
imp 17220 89
* 1 17217
+ 17222 5
= 818 17223
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 17221 17228
imp 17229 89
imp 17230 681
imp 4912 17231
all 17232
all 17233
imp 16896 681
imp 4657 17235
imp 17234 17236
all 17237
* 183 818
s 17239
= 7 17240
imp 17241 89
all 17242
imp 17243 89
* 1 17240
+ 17245 5
= 980 17246
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 17244 17251
imp 17252 89
imp 17253 2383
imp 503 17254
all 17255
all 17256
imp 2237 2383
imp 2391 17258
imp 17257 17259
all 17260
all 17261
* 183 980
s 17263
= 7 17264
imp 17265 89
all 17266
imp 17267 89
* 1 17264
+ 17269 5
= 1060 17270
imp 17271 89
all 17272
imp 17273 89
imp 17274 89
imp 17268 17275
imp 17276 89
= 818 2230
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 2228 17282
imp 17283 89
imp 17277 17284
imp 503 17285
all 17286
all 17287
= 430 2347
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
imp 2345 17293
imp 17294 89
imp 17295 17230
imp 2391 17296
imp 17288 17297
all 17298
all 17299
all 17300
* 183 1060
s 17302
= 7 17303
imp 17304 89
all 17305
imp 17306 89
* 1 17303
+ 17308 5
= 1065 17309
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
imp 17307 17314
imp 17315 89
imp 17316 2237
imp 503 17317
all 17318
all 17319
imp 2398 17253
imp 2391 17321
imp 17320 17322
all 17323
all 17324
all 17325
all 17326
= 4187 2376
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
imp 2374 17332
imp 17333 89
imp 17334 2237
imp 503 17335
all 17336
all 17337
= 1060 2230
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 2228 17343
imp 17344 89
imp 2398 17345
imp 2391 17346
imp 17338 17347
all 17348
all 17349
all 17350
all 17351
all 17352
spec 2407 335 3665
spec 17353 142 17354
spec 17327 127 17355
spec 17301 17 17356
spec 17262 839 17357
spec 17238 5 17358
spec 17215 1 17359
mp 17205 17360 3665
mp 1672 17361 3665
mp 308 17362 3665
mp 16896 17204 17363
mp 17098 17154 17364
intro 17365
= 25 430
imp 17367 89
all 17368
imp 17369 89
imp 2716 11932
imp 136 17371
spec 225 5 3665
spec 17372 289 17373
= 334 6
imp 17375 89
all 17376
imp 17377 89
imp 17378 136
spec 1949 5 3665
spec 17379 289 17380
mp 1672 17381 3665
mp 17370 17374 17382
mp 17083 17383 3665
mp 721 17366 17384
mp 622 3665 17385
intro 17386
* 17 818
s 17388
+ 17389 1
* 733 142
s 17391
= 17390 17392
imp 17393 89
all 17394
imp 17395 89
* 1 17392
+ 17397 17388
= 335 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17396 17403
imp 17404 89
subst 1704 5 289 3665 10722
* 4794 142
s 17407
= 821 17408
imp 17409 89
all 17410
imp 17411 89
* 1 17408
+ 17413 819
= 335 17414
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
imp 17412 17419
imp 17420 89
* 1082 127
s 17422
= 7 17423
imp 17424 89
all 17425
imp 17426 89
* 1 17423
+ 17428 5
= 142 17429
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
imp 17427 17434
imp 17435 89
= 4693 17423
imp 17437 89
all 17438
imp 17439 89
+ 17428 289
= 142 17441
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 17440 17446
imp 17447 89
* 3359 142
s 17449
= 1083 17450
imp 17451 89
all 17452
imp 17453 89
* 1 17450
+ 17455 430
= 335 17456
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
imp 17454 17461
imp 17462 89
= 7 17450
imp 17464 89
all 17465
imp 17466 89
+ 17455 5
= 335 17468
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 17467 17473
imp 17474 89
imp 17475 14230
imp 17463 17476
* 1084 335
s 17478
= 184 17479
imp 17480 89
all 17481
imp 17482 89
* 1 17479
+ 17484 17
= 309 17485
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
imp 17483 17490
imp 17491 89
= 7 17479
imp 17493 89
all 17494
imp 17495 89
+ 17484 5
= 309 17497
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 17496 17502
imp 17503 89
imp 17504 119
imp 17492 17505
all 17506
= 184 17156
imp 17508 89
all 17509
imp 17510 89
+ 17161 17
= 289 17512
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
imp 17511 17517
imp 17518 89
imp 17169 119
imp 17519 17520
all 17521
all 17522
= 430 2185
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 2183 17528
imp 17529 89
= 430 2321
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 2320 17535
imp 17536 89
imp 17537 119
imp 17530 17538
all 17539
all 17540
all 17541
spec 2334 127 3665
spec 17542 17 17543
spec 17523 289 17544
spec 17507 309 17545
spec 17477 1 17546
* 1082 335
s 17548
= 4693 17549
imp 17550 89
all 17551
imp 17552 89
* 1 17549
+ 17554 289
= 309 17555
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
imp 17553 17560
imp 17561 89
* 3359 309
s 17563
= 7 17564
imp 17565 89
all 17566
imp 17567 89
* 1 17564
+ 17569 5
= 289 17570
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
imp 17568 17575
imp 17576 89
imp 17577 17475
imp 5217 17578
spec 17143 289 3665
spec 17579 309 17580
mp 7672 17581 7689
mp 17562 17582 3665
mp 17448 17547 17583
= 184 2148
imp 17585 89
all 17586
imp 17587 89
* 1 2148
+ 17589 17
= 335 17590
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 17588 17595
imp 17596 89
subst 17597 5 289 3665 3665
mp 17436 17584 17598
subst 17421 309 1 17599 3665
subst 17405 289 5 17406 17600
mp 622 3665 17601
intro 17602
mp 17083 17387 17603
intro 17604
dne 17605
intro 17606
intro 17607
gen 17608
gen 17609
mp 1675 3665 17610
mp 16871 17611 3665
intro 17612
mp 16874 17081 17613
intro 17614
mp 16877 17038 17615
intro 17616
mp 17036 17037 17617
intro 17618
intro 17619
mp 16900 3665 3665
intro 17621
intro 17622
mp 16902 3665 17623
intro 17624
dne 17625
mp 16900 17620 17626
intro 17627
mp 16871 3665 3665
intro 17629
intro 17630
mp 16902 3665 17631
intro 17632
dne 17633
mp 16871 17628 17634
intro 17635
mp 16903 17636 3665
mp 17002 3665 17637
intro 17638
gen 17639
mp 16905 3665 17640
intro 17641
dne 17642
mp 16973 3665 17643
intro 17644
gen 17645
mp 16908 16947 17646
intro 17647
dne 17648
intro 17649
mp 463 3665 3665
intro 17651
intro 17652
mp 564 3665 17653
intro 17654
dne 17655
mp 463 17650 17656
intro 17657
mp 563 3665 3665
intro 17659
intro 17660
mp 564 3665 17661
intro 17662
dne 17663
mp 563 17658 17664
intro 17665
mp 565 3665 3665
intro 17667
intro 17668
mp 567 3665 17669
intro 17670
dne 17671
mp 565 17666 17672
intro 17673
mp 567 3665 12177
intro 17675
dne 17676
mp 288 17674 17677
intro 17678
mp 568 17679 3665
mp 16883 3665 17680
intro 17681
gen 17682
mp 570 3665 17683
intro 17684
dne 17685
mp 16857 3665 17686
intro 17687
gen 17688
mp 573 3665 17689
intro 17690
dne 17691
intro 17692
gen 17693
gen 17694
gen 17695
mp 2450 16833 17696
intro 17697
* 333 289
s 17699
= 7 17700
imp 17701 89
all 17702
imp 17703 89
* 1 17700
+ 17705 5
= 430 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17704 17711
imp 17712 89
imp 17713 89
all 17714
imp 2383 89
all 17716
imp 17717 89
= 818 301
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 299 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
all 17728
spec 2080 309 3665
spec 17729 335 17730
spec 17718 5 17731
= 184 17700
imp 17733 89
all 17734
imp 17735 89
+ 17705 17
= 430 17737
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
imp 17736 17742
imp 17743 89
* 364 430
s 17745
= 7 17746
imp 17747 89
all 17748
imp 17749 89
* 1 17746
+ 17751 5
= 607 17752
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
imp 17750 17757
imp 17758 89
* 364 309
s 17760
= 184 17761
imp 17762 89
all 17763
imp 17764 89
* 1 17761
+ 17766 17
= 289 17767
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
imp 17765 17772
imp 17773 89
= 7 17761
imp 17775 89
all 17776
imp 17777 89
+ 17766 5
= 289 17779
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
imp 17778 17784
imp 17785 89
imp 17786 119
imp 17774 17787
* 336 289
s 17789
= 184 17790
imp 17791 89
all 17792
imp 17793 89
* 1 17790
+ 17795 17
= 430 17796
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
imp 17794 17801
imp 17802 89
= 7 17790
imp 17804 89
all 17805
imp 17806 89
+ 17795 5
= 430 17808
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
imp 17807 17813
imp 17814 89
imp 17815 119
imp 17803 17816
all 17817
* 333 430
s 17819
= 184 17820
imp 17821 89
all 17822
imp 17823 89
* 1 17820
+ 17825 17
= 607 17826
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
imp 17824 17831
imp 17832 89
= 7 17820
imp 17834 89
all 17835
imp 17836 89
+ 17825 5
= 607 17838
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
imp 17837 17843
imp 17844 89
imp 17845 119
imp 17833 17846
all 17847
all 17848
= 818 2185
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
imp 2183 17854
imp 17855 89
= 818 2321
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
imp 2320 17861
imp 17862 89
imp 17863 119
imp 17856 17864
all 17865
all 17866
all 17867
spec 2334 335 3665
spec 17868 142 17869
spec 17849 17 17870
spec 17818 1 17871
spec 17788 5 17872
= 334 142
imp 17874 89
all 17875
imp 17876 89
= 769 335
imp 17878 89
all 17879
imp 17880 89
imp 17759 17786
imp 17881 17882
imp 429 17231
all 17884
spec 17885 17 3665
spec 17883 1 17886
mp 17877 17887 3665
mp 17713 17888 3665
mp 11876 17873 17889
mp 12065 17890 3665
subst 17759 1 5 17891 3665
mp 17744 3665 17892
intro 17893
gen 17894
mp 17715 17732 17895
intro 17896
dne 17897
intro 17898
intro 17899
intro 17900
gen 17901
gen 17902
gen 17903
gen 17904
gen 17905
gen 17906
gen 17907
mp 2408 17698 17908
intro 17909
imp 1637 1488
imp 269 17911
all 17912
+ 335 17
+ 17914 1
= 17915 5
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
imp 17913 17920
imp 17921 89
imp 17922 89
imp 269 17923
imp 17924 89
imp 17925 89
all 17926
+ 309 127
+ 17928 1
= 17929 5
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
imp 2036 17934
imp 17935 89
imp 17936 89
imp 269 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
spec 2046 128 3665
spec 17942 5 17943
imp 2383 308
imp 293 17945
all 17946
all 17947
imp 17948 89
imp 1290 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 681 2354
imp 429 17958
all 17959
all 17960
imp 17961 89
all 17962
= 8 335
imp 17964 89
all 17965
imp 17966 89
imp 17967 1488
imp 269 17968
all 17969
imp 2383 2354
imp 293 17971
all 17972
all 17973
imp 17974 89
all 17975
imp 17976 89
imp 14105 17977
imp 17970 17978
imp 269 17979
= 11915 5
imp 17981 89
all 17982
imp 17983 89
imp 17230 2354
imp 503 17985
all 17986
all 17987
imp 17988 89
all 17989
imp 17990 89
imp 17984 17991
imp 2036 17992
imp 269 17993
all 17994
= 980 2230
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
imp 2228 18000
imp 18001 89
imp 18002 2354
imp 503 18003
all 18004
all 18005
imp 18006 89
all 18007
imp 18008 89
imp 11928 18009
imp 2036 18010
imp 269 18011
all 18012
all 18013
spec 2367 142 3665
spec 18014 127 18015
spec 17995 17 18016
spec 17980 1 18017
mp 269 18018 3665
mp 17913 18019 3665
= 9612 17914
imp 18021 89
all 18022
imp 18023 89
= 10813 17928
imp 18025 89
all 18026
imp 18027 89
imp 17933 14105
imp 18028 18029
= 11915 17
imp 18031 89
all 18032
imp 18033 89
imp 123 17984
imp 18034 18035
all 18036
spec 140 142 3665
spec 18037 10877 18038
spec 18030 1 18039
= 10877 10877
spec 18022 5 3665
refl 10877
law 18043
mp 18041 18042 18044
intro 18045
mp 18024 18040 18046
mp 17919 18047 3665
mp 15792 18020 18048
imp 17230 308
imp 721 18050
all 18051
all 18052
imp 18053 89
imp 3390 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
* 336 127
s 18063
= 769 18064
imp 18065 89
all 18066
imp 18067 89
* 1 18064
+ 18069 142
= 5 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18068 18075
imp 18076 89
= 142 16889
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
imp 16887 18082
imp 18083 89
= 127 16889
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 16887 18089
imp 18090 89
imp 18084 18091
imp 293 18092
all 18093
all 18094
imp 18095 89
imp 18077 18096
imp 18097 89
imp 18098 89
all 18099
imp 17967 729
imp 269 18101
all 18102
imp 7928 389
imp 269 18104
all 18105
* 476 142
s 18107
= 184 18108
imp 18109 89
all 18110
imp 18111 89
* 1 18108
+ 18113 17
= 5 18114
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
imp 18112 18119
imp 18120 89
= 335 2230
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 2228 18126
imp 18127 89
imp 18128 2244
imp 721 18129
all 18130
all 18131
imp 18132 89
imp 18121 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 2033 18138
imp 18106 18139
imp 408 18140
imp 2033 702
imp 269 18142
all 18143
= 5 12058
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 12057 18149
imp 18150 89
= 309 674
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 672 18156
imp 18157 89
= 127 674
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
imp 672 18163
imp 18164 89
imp 18158 18165
imp 503 18166
all 18167
all 18168
imp 18169 89
imp 18151 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 1637 18175
imp 18144 18176
imp 2103 18177
all 18178
spec 2260 1 3665
spec 2259 5 18180
spec 18179 127 18181
spec 18141 17 18182
mp 1341 18183 3665
mp 18103 18184 3665
= 17929 17
imp 18186 89
all 18187
imp 18188 89
= 128 17928
imp 18190 89
all 18191
imp 18192 89
+ 289 142
= 143 18194
imp 18195 89
all 18196
imp 18197 89
+ 18194 1
= 18199 5
imp 18200 89
all 18201
imp 18202 89
imp 18203 2339
imp 18198 18204
imp 123 15792
imp 15720 18206
all 18207
spec 140 17 3665
spec 18208 17914 18209
spec 18205 5 18210
+ 17 335
= 18212 17914
spec 18191 335 3665
spec 10825 335 10826
mp 18213 18214 18215
intro 18216
mp 18193 18211 18217
mp 18189 18218 3665
mp 132 18185 18219
= 4661 841
imp 18221 89
all 18222
imp 18223 89
+ 846 309
= 17 18225
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
imp 18224 18230
imp 18231 89
imp 17253 308
imp 817 18233
all 18234
all 18235
imp 18236 89
imp 18232 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
spec 18243 1 3665
imp 2383 18091
imp 293 18247
all 18248
all 18249
imp 18250 89
imp 18077 18251
imp 18252 89
spec 18057 17 3665
mp 18077 3665 3665
= 335 17162
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
imp 17160 18260
imp 18261 89
= 142 17162
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
imp 17160 18267
imp 18268 89
imp 18262 18269
imp 11923 18270
= 335 674
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
imp 672 18276
imp 18277 89
imp 18158 18278
imp 817 18279
all 18280
spec 18281 5 3665
spec 18271 1 18282
mp 293 18283 3665
* 333 607
s 18285
= 7 18286
imp 18287 89
all 18288
imp 18289 89
* 1 18286
+ 18291 5
= 818 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 18290 18297
imp 18298 89
imp 18299 18262
imp 11923 18300
imp 17253 18158
imp 817 18302
all 18303
spec 18304 5 3665
spec 18301 1 18305
mp 293 18306 3665
mp 2383 18307 3665
mp 18084 18284 18308
intro 18309
intro 18310
gen 18311
gen 18312
mp 18250 18255 18313
intro 18314
mp 18253 18254 18315
intro 18316
mp 18059 18246 18317
intro 18318
intro 18319
mp 18095 3665 3665
intro 18321
intro 18322
mp 18097 3665 18323
intro 18324
dne 18325
mp 18095 18320 18326
intro 18327
intro 18255
intro 18329
mp 18097 3665 18330
intro 18331
dne 18332
mp 18077 18328 18333
intro 18334
mp 18098 18335 3665
mp 18245 3665 18336
intro 18337
gen 18338
mp 18100 18220 18339
intro 18340
dne 18341
mp 18062 3665 18342
intro 18343
gen 18344
mp 17963 18049 18345
intro 18346
dne 18347
intro 18348
mp 17919 3665 3665
intro 18350
intro 18351
mp 17921 3665 18352
intro 18353
dne 18354
mp 17919 18349 18355
intro 18356
mp 17913 3665 3665
intro 18358
intro 18359
mp 17921 3665 18360
intro 18361
dne 18362
mp 17913 18357 18363
intro 18364
mp 17922 3665 3665
intro 18366
intro 18367
mp 17924 3665 18368
intro 18369
dne 18370
mp 17922 18365 18371
intro 18372
mp 17924 3665 7920
intro 18374
dne 18375
mp 269 18373 18376
intro 18377
mp 17925 18378 3665
mp 17957 3665 18379
intro 18380
gen 18381
mp 17927 17944 18382
intro 18383
dne 18384
gen 18385
gen 18386
gen 18387
gen 18388
mp 698 17910 18389
intro 18390
imp 681 18091
imp 2758 18392
all 18393
all 18394
imp 18395 89
all 18396
imp 18397 89
imp 2033 18398
all 18399
spec 18399 5 3665
mp 13092 18401 13118
intro 18402
= 184 364
imp 18404 89
all 18405
imp 18406 89
imp 18407 18392
all 18408
all 18409
imp 18410 89
all 18411
imp 18412 89
imp 2146 18413
imp 18399 18414
all 18415
= 2 17
imp 18417 89
all 18418
imp 18419 89
imp 1976 2355
all 18421
all 18422
imp 18423 89
all 18424
imp 18425 89
imp 18420 18426
ind 18399
= 0 301
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 299 18433
imp 18434 89
imp 16896 18435
imp 1976 18436
all 18437
all 18438
spec 18424 0 3665
= 184 17
imp 18441 89
all 18442
imp 18443 89
spec 196 5 3665
= 334 0
imp 18446 89
all 18447
imp 18448 89
imp 112 11932
imp 18449 18450
spec 11945 0 11946
spec 18451 5 18452
mp 1976 18453 3665
spec 112 5 3665
mp 18420 18454 18455
mp 18444 18445 18456
intro 18457
dne 18458
intro 18459
intro 18460
gen 18461
gen 18462
mp 18439 18440 18463
intro 18464
intro 18465
mp 18427 18428 18466
mp 2033 3665 3665
= 184 336
imp 18469 89
all 18470
imp 18471 89
imp 2383 2244
imp 18472 18473
all 18474
all 18475
imp 18476 89
all 18477
imp 18478 89
imp 17169 89
all 18480
imp 681 89
all 18482
imp 18483 89
= 607 301
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
imp 299 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
all 18494
spec 2080 335 3665
spec 18495 142 18496
spec 18484 5 18497
imp 17230 18165
imp 2412 18499
all 18500
all 18501
imp 18502 89
all 18503
imp 18504 89
* 364 335
s 18506
= 184 18507
imp 18508 89
all 18509
imp 18510 89
* 1 18507
+ 18512 17
= 5 18513
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
imp 18511 18518
imp 18519 89
imp 18278 18165
imp 429 18521
all 18522
all 18523
imp 18524 89
imp 18520 18525
imp 18526 89
imp 18527 89
all 18528
imp 17967 1661
imp 269 18530
all 18531
* 336 309
s 18533
= 184 18534
imp 18535 89
all 18536
imp 18537 89
* 1 18534
+ 18539 17
= 5 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
imp 18538 18545
imp 18546 89
= 309 2376
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
imp 2374 18552
imp 18553 89
= 127 2376
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
imp 2374 18559
imp 18560 89
imp 18554 18561
imp 293 18562
all 18563
all 18564
imp 18565 89
imp 18547 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 17967 18571
imp 18532 18572
imp 3855 18573
imp 2033 4251
imp 269 18575
all 18576
= 5 17737
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 17736 18582
imp 18583 89
= 289 17223
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 17221 18589
imp 18590 89
= 127 17223
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
imp 17221 18596
imp 18597 89
imp 18591 18598
imp 503 18599
all 18600
all 18601
imp 18602 89
imp 18584 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 7928 18608
imp 18577 18609
imp 1118 18610
all 18611
= 430 2230
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
imp 2228 18617
imp 18618 89
imp 18619 2244
imp 503 18620
all 18621
all 18622
imp 18623 89
imp 2222 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 2033 18629
imp 2215 18630
imp 408 18631
all 18632
all 18633
spec 2260 5 3665
spec 18634 127 18635
spec 18612 17 18636
spec 18574 1 18637
mp 2103 18638 3665
= 8 289
imp 18640 89
all 18641
imp 18642 89
imp 18643 1661
imp 269 18644
spec 18645 1 3665
mp 269 18646 3665
= 143 309
imp 18648 89
all 18649
imp 18650 89
imp 15792 123
imp 8143 18652
spec 140 1 3665
spec 139 127 18654
spec 18653 335 18655
mp 1637 18656 3665
mp 18651 18657 3665
mp 7928 18647 18658
intro 18659
intro 18660
gen 18661
mp 2106 18639 18662
= 11915 142
imp 18664 89
all 18665
imp 18666 89
imp 11928 123
imp 17370 18668
spec 139 309 18654
spec 18669 127 18670
* 364 289
s 18672
= 7 18673
imp 18674 89
all 18675
imp 18676 89
* 1 18673
+ 18678 5
= 430 18679
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 18677 18684
imp 18685 89
= 8 430
imp 18687 89
all 18688
imp 18689 89
imp 18686 18690
= 8 607
imp 18692 89
all 18693
imp 18694 89
imp 2383 18695
all 18696
= 8 818
imp 18698 89
all 18699
imp 18700 89
imp 17725 18701
all 18702
all 18703
spec 2265 309 3665
spec 18704 335 18705
spec 18697 17 18706
spec 18691 1 18707
mp 17169 18708 3665
mp 18643 18671 18709
mp 18667 18710 3665
mp 1637 18663 18711
imp 17253 18561
imp 1306 18713
all 18714
all 18715
imp 18716 89
all 18717
imp 18718 89
spec 18717 1 3665
= 5 335
imp 18721 89
= 334 289
imp 18723 89
all 18724
imp 18725 89
= 309 17838
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
imp 17837 18731
imp 18732 89
= 142 17838
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
imp 17837 18738
imp 18739 89
imp 18733 18740
imp 18726 18741
= 335 17223
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 17221 18747
imp 18748 89
imp 18591 18749
imp 721 18750
all 18751
spec 18752 5 3665
spec 18742 1 18753
mp 429 18754 3665
* 333 818
s 18756
= 7 18757
imp 18758 89
all 18759
imp 18760 89
* 1 18757
+ 18762 5
= 980 18763
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
imp 18761 18768
imp 18769 89
imp 18770 18733
imp 18726 18771
imp 17277 18591
imp 721 18773
all 18774
spec 18775 5 3665
spec 18772 1 18776
mp 429 18777 3665
mp 17230 18778 3665
mp 18278 18755 18779
intro 18780
spec 17372 335 17373
spec 17379 335 17380
mp 2412 18783 3665
mp 13198 18782 18784
mp 18722 18785 3665
mp 429 18781 18786
mp 18165 3665 18787
intro 18788
* 6 430
s 18790
= 184 18791
imp 18792 89
all 18793
imp 18794 89
* 1 18791
+ 18796 17
= 142 18797
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
imp 18795 18802
imp 18803 89
subst 1704 5 335 3665 10722
* 476 607
s 18806
= 7 18807
imp 18808 89
all 18809
imp 18810 89
* 1 18807
+ 18812 5
= 818 18813
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
imp 18811 18818
imp 18819 89
* 839 430
s 18821
= 7 18822
imp 18823 89
all 18824
imp 18825 89
* 1 18822
+ 18827 5
= 142 18828
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
imp 18826 18833
imp 18834 89
= 769 18807
imp 18836 89
all 18837
imp 18838 89
+ 18812 142
= 818 18840
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
imp 18839 18845
imp 18846 89
* 839 818
s 18848
= 838 18849
imp 18850 89
all 18851
imp 18852 89
* 1 18849
+ 18854 335
= 980 18855
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 18853 18860
imp 18861 89
= 7 18849
imp 18863 89
all 18864
imp 18865 89
+ 18854 5
= 980 18867
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
imp 18866 18872
imp 18873 89
imp 18874 11309
imp 18862 18875
* 1082 980
s 18877
= 184 18878
imp 18879 89
all 18880
imp 18881 89
* 1 18878
+ 18883 17
= 1060 18884
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
imp 18882 18889
imp 18890 89
= 7 18878
imp 18892 89
all 18893
imp 18894 89
+ 18883 5
= 1060 18896
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
imp 18895 18901
imp 18902 89
imp 18903 119
imp 18891 18904
all 18905
* 333 1060
s 18907
= 184 18908
imp 18909 89
all 18910
imp 18911 89
* 1 18908
+ 18913 17
= 1065 18914
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 18912 18919
imp 18920 89
= 7 18908
imp 18922 89
all 18923
imp 18924 89
+ 18913 5
= 1065 18926
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
imp 18925 18931
imp 18932 89
imp 18933 119
imp 18921 18934
all 18935
all 18936
= 4187 2185
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 2183 18942
imp 18943 89
= 4187 2321
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 2320 18949
imp 18950 89
imp 18951 119
imp 18944 18952
all 18953
all 18954
all 18955
spec 2334 607 3665
spec 18956 430 18957
spec 18937 335 18958
spec 18906 127 18959
spec 18876 1 18960
mp 18847 18961 3665
mp 18820 18962 3665
subst 18835 127 1 18963 3665
intro 18964
* 6 818
s 18966
= 184 18967
imp 18968 89
all 18969
imp 18970 89
* 1 18967
+ 18972 17
= 980 18973
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 18971 18978
imp 18979 89
subst 7964 335 5 18805 7966
subst 18980 5 335 18981 3665
mp 18820 18965 18982
subst 18804 335 5 18805 18983
mp 18165 3665 18984
intro 18985
mp 18722 18789 18986
intro 18987
dne 18988
intro 18989
intro 18990
gen 18991
gen 18992
mp 18502 18720 18993
intro 18994
intro 18995
mp 18524 3665 3665
intro 18997
intro 18998
mp 18526 3665 18999
intro 19000
dne 19001
mp 18524 18996 19002
intro 19003
mp 18520 3665 3665
intro 19005
intro 19006
mp 18526 3665 19007
intro 19008
dne 19009
mp 18520 19004 19010
intro 19011
mp 18527 19012 3665
mp 18719 3665 19013
intro 19014
gen 19015
mp 18529 18712 19016
intro 19017
dne 19018
mp 18505 3665 19019
intro 19020
gen 19021
mp 18481 18498 19022
intro 19023
dne 19024
mp 18479 3665 19025
intro 19026
gen 19027
mp 18397 18468 19028
intro 19029
dne 19030
intro 19031
= 25 183
imp 19033 89
all 19034
imp 19035 89
imp 201 123
imp 19036 19037
spec 139 208 18654
spec 19038 17 19039
spec 117 1 3665
mp 117 19040 19041
mp 2146 19042 3665
mp 2033 19032 19043
intro 19044
intro 19045
gen 19046
mp 18416 18467 19047
mp 18400 18403 19048
intro 19049
intro 19050
intro 19051
gen 19052
gen 19053
gen 19054
gen 19055
mp 2368 18391 19056
intro 19057
+ 2193 5
= 19059 335
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 2320 19064
imp 19065 89
+ 2193 17
= 19067 335
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
imp 2183 19072
imp 19073 89
= 334 18507
imp 19075 89
all 19076
imp 19077 89
* 18507 1
+ 19079 127
= 19080 309
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 19078 19085
imp 19086 89
= 7 18507
imp 19088 89
all 19089
imp 19090 89
+ 19079 5
= 19092 309
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
imp 19091 19097
imp 19098 89
imp 19099 2715
imp 19087 19100
* 18534 1
+ 19102 17
= 19103 289
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
imp 18538 19108
imp 19109 89
= 7 18534
imp 19111 89
all 19112
imp 19113 89
+ 19102 5
= 19115 289
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
imp 19114 19120
imp 19121 89
imp 19122 119
imp 19110 19123
all 19124
= 2291 430
imp 19126 89
all 19127
imp 19128 89
imp 19129 89
imp 2290 19130
imp 19131 89
= 2049 430
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
imp 499 19137
imp 19138 89
imp 19139 119
imp 19132 19140
all 19141
all 19142
spec 2310 142 3665
spec 19143 294 19144
spec 19125 5 19145
spec 19101 1 19146
+ 18512 5
= 309 19148
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
imp 19091 19153
imp 19154 89
imp 19155 19099
* 2224 1
+ 19157 5
= 19158 289
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
imp 2228 19163
imp 19164 89
imp 2237 19165
all 19166
= 430 301
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
imp 299 19172
imp 19173 89
= 2063 430
imp 19175 89
all 19176
imp 19177 89
imp 19178 89
imp 299 19179
imp 19180 89
imp 19174 19181
all 19182
all 19183
spec 2315 142 3665
spec 19184 127 19185
spec 19167 17 19186
spec 19156 5 19187
mp 2192 19188 3665
mp 19074 19147 19189
spec 19156 1 19187
mp 2328 19191 3665
mp 19066 19190 19192
intro 19193
intro 19194
gen 19195
gen 19196
gen 19197
gen 19198
gen 19199
mp 2335 19058 19200
intro 19201
mp 299 3665 3665
intro 19203
intro 19204
mp 307 3665 19205
intro 19206
dne 19207
mp 299 3665 19208
mp 305 3665 3665
intro 19210
intro 19211
mp 307 3665 19212
intro 19213
dne 19214
spec 19069 1 3665
* 2151 5
+ 19217 17
= 19218 1
subst 1662 142 301 3665 14233
= 19218 42
= 2193 2184
spec 66 295 3665
spec 19222 1 19223
refl 2063
law 19225
subst 19221 2062 300 19224 19226
subst 19219 301 142 19220 19227
mp 2064 19216 19228
intro 19229
mp 19071 3665 19230
intro 19231
gen 19232
mp 304 19215 19233
intro 19234
dne 19235
mp 2067 19209 19236
intro 19237
intro 19238
gen 19239
gen 19240
gen 19241
gen 19242
mp 2316 19202 19243
intro 19244
imp 2277 89
all 19246
+ 365 17
= 2274 19248
= 9541 10824
= 142 127
imp 19250 19251
spec 14225 17 14226
spec 19252 365 19253
+ 11734 142
= 19255 1
= 309 1
* 336 1
+ 19258 127
+ 11734 127
= 19259 19260
= 334 336
imp 19262 89
all 19263
imp 19264 89
= 769 476
imp 19266 89
all 19267
imp 19268 89
+ 337 127
= 19270 309
+ 19258 142
= 19272 309
imp 19273 219
imp 19271 19274
imp 19269 19275
= 838 839
imp 19277 89
all 19278
imp 19279 89
+ 477 142
= 19281 289
+ 479 335
= 19283 289
imp 19284 219
imp 19282 19285
imp 19280 19286
all 19287
= 4661 1082
imp 19289 89
all 19290
imp 19291 89
+ 840 335
= 19293 430
+ 3721 17
= 19295 430
imp 19296 219
imp 19294 19297
imp 19292 19298
all 19299
all 19300
= 769 3359
imp 19302 89
all 19303
imp 19304 89
+ 1143 127
= 19306 607
+ 3857 17
= 19308 607
imp 19309 219
imp 19307 19310
imp 19305 19311
all 19312
all 19313
all 19314
all 14156
spec 2285 335 3665
spec 19316 142 19317
spec 19315 17 19318
spec 19301 127 19319
spec 19288 1 19320
spec 19276 5 19321
mp 19265 19322 3665
mp 2277 19323 3665
mp 2275 19324 3665
mp 123 12347 19325
= 838 476
imp 19327 89
all 19328
imp 19329 89
= 19255 309
= 19259 309
imp 19332 2033
imp 19331 19333
imp 19330 19334
= 4661 839
imp 19336 89
all 19337
imp 19338 89
+ 477 335
= 19340 289
+ 479 142
= 19342 289
imp 19343 219
imp 19341 19344
imp 19339 19345
all 19346
= 4693 1082
imp 19348 89
all 19349
imp 19350 89
+ 840 309
= 19352 430
imp 19353 19297
imp 19351 19354
all 19355
all 19356
spec 19315 127 19318
spec 19357 17 19358
spec 19347 5 19359
spec 19335 1 19360
mp 2273 19361 3665
mp 2275 19362 3665
mp 2277 19363 3665
mp 219 19326 19364
subst 1704 5 1 19365 10722
subst 1616 1 5 19366 10541
refl 19248
law 19368
subst 19261 5 1 19367 19369
= 1 19270
refl 2276
law 19372
subst 19371 2276 335 3665 19373
subst 19257 2276 19248 19370 19374
subst 19256 335 19248 19375 3665
mp 19249 19254 19376
mp 11308 3665 19377
intro 19378
gen 19379
mp 19247 3665 19380
intro 19381
dne 19382
mp 37 3665 19383
intro 19384
gen 19385
mp 2294 3665 19386
intro 19387
dne 19388
intro 19389
mp 2302 3665 3665
intro 19391
intro 19392
mp 2304 3665 19393
intro 19394
dne 19395
mp 2302 19390 19396
intro 19397
mp 499 3665 3665
intro 19399
intro 19400
mp 2304 3665 19401
intro 19402
dne 19403
mp 499 19398 19404
intro 19405
mp 2305 19406 3665
intro 19407
mp 2295 3665 3665
intro 19409
intro 19410
mp 2297 3665 19411
intro 19412
dne 19413
mp 2295 19408 19414
intro 19415
intro 16228
intro 19417
mp 2297 3665 19418
intro 19419
dne 19420
mp 2290 19416 19421
intro 19422
mp 2298 19423 3665
intro 19424
intro 19425
gen 19426
gen 19427
gen 19428
gen 19429
mp 2311 19245 19430
intro 19431
s 19255
+ 19433 1
= 19434 19255
imp 19435 89
all 19436
imp 19437 89
spec 196 2274 3665
+ 19270 1
= 19440 19255
imp 19441 89
all 19442
imp 19443 89
= 19434 19270
imp 19445 89
all 19446
imp 19447 89
+ 12103 335
s 19449
+ 19450 1
* 476 17
+ 19452 142
= 19451 19453
imp 19454 89
all 19455
imp 19456 89
+ 19453 1
= 19458 5
imp 19459 89
all 19460
imp 19461 89
= 19451 5
imp 19463 89
all 19464
imp 19465 89
imp 19462 19466
imp 19457 19467
* 839 142
+ 19469 309
s 19470
+ 19471 1
= 19472 17
imp 19473 89
all 19474
imp 19475 89
= 19472 5
imp 19477 89
all 19478
imp 19479 89
imp 123 19480
imp 19476 19481
all 19482
s 2274
spec 140 19484 3665
spec 19483 2276 19485
spec 19468 2274 19486
+ 11734 336
+ 19488 1
= 19489 19270
imp 19490 89
all 19491
imp 19492 89
= 19434 19488
imp 19494 89
all 19495
imp 19496 89
+ 12103 476
= 19451 19498
imp 19499 89
all 19500
imp 19501 89
+ 19498 1
= 19503 5
imp 19504 89
all 19505
imp 19506 89
imp 19507 19466
imp 19502 19508
+ 365 364
spec 19483 19510 19485
spec 19509 2276 19511
+ 11734 364
+ 19513 1
= 19514 19488
imp 19515 89
all 19516
imp 19517 89
= 19434 19513
imp 19519 89
all 19520
imp 19521 89
+ 12103 336
= 19451 19523
imp 19524 89
all 19525
imp 19526 89
+ 19523 1
= 19528 5
imp 19529 89
all 19530
imp 19531 89
imp 19532 19466
imp 19527 19533
+ 365 333
spec 19483 19535 19485
spec 19534 19510 19536
= 19484 19535
= 19433 1
imp 19539 19466
spec 125 19484 3665
spec 19540 19535 19541
= 1 19513
addS 365 127
law 19544
refl 19535
law 19546
subst 19543 19535 19484 19545 19547
mp 19538 19542 19548
mp 19522 19537 19549
+ 11734 1
= 19551 11734
imp 19552 89
all 19553
imp 19554 89
+ 12103 1
= 19556 12103
imp 19557 89
all 19558
imp 19559 89
+ 12103 5
= 19528 19561
imp 19562 89
all 19563
imp 19564 89
imp 14289 19565
imp 19560 19566
+ 19469 1
= 19568 19469
imp 19569 89
all 19570
imp 19571 89
+ 19469 17
+ 19573 1
+ 19469 5
= 19574 19575
imp 19576 89
all 19577
imp 19578 89
imp 123 19579
imp 19572 19580
all 19581
+ 17548 1
= 19583 127
imp 19584 89
all 19585
imp 19586 89
+ 17548 17
+ 19588 1
= 19589 150
imp 19590 89
all 19591
imp 19592 89
imp 123 19593
imp 19587 19594
all 19595
all 19596
spec 159 365 3665
spec 19597 365 19598
spec 19582 333 19599
spec 19567 364 19600
spec 107 365 3665
mp 19555 19601 19602
mp 2273 19603 3665
mp 19518 19550 19604
mp 19497 19512 19605
+ 337 1
= 19607 19270
imp 19608 89
all 19609
imp 19610 89
= 19489 337
imp 19612 89
all 19613
imp 19614 89
= 19503 19452
imp 19616 89
all 19617
imp 19618 89
+ 19452 1
= 19620 5
imp 19621 89
all 19622
imp 19623 89
imp 19624 19507
imp 19619 19625
+ 19469 839
+ 19627 1
= 19628 17
imp 19629 89
all 19630
imp 19631 89
= 19628 5
imp 19633 89
all 19634
imp 19635 89
imp 123 19636
imp 19632 19637
all 19638
spec 140 19510 3665
spec 19639 367 19640
spec 19626 2276 19641
* 336 183
+ 19643 1
= 19644 337
imp 19645 89
all 19646
imp 19647 89
= 19489 19643
imp 19649 89
all 19650
imp 19651 89
* 476 333
= 19503 19653
imp 19654 89
all 19655
imp 19656 89
+ 19653 1
= 19658 5
imp 19659 89
all 19660
imp 19661 89
imp 19662 19507
imp 19657 19663
* 364 6
spec 19639 19665 19640
spec 19664 367 19666
= 19510 19665
= 19488 1
imp 19669 19507
spec 125 19510 3665
spec 19670 19665 19671
= 1 19643
mulS 364 5
law 19674
refl 19665
law 19676
subst 19673 19665 19510 19675 19677
mp 19668 19672 19678
mp 19652 19667 19679
= 19658 477
imp 19681 89
all 19682
imp 19683 89
imp 11932 19684
imp 12102 19685
= 4693 839
imp 19687 89
all 19688
imp 19689 89
* 839 17
+ 19691 1
= 19692 840
imp 19693 89
all 19694
imp 19695 89
imp 123 19696
imp 19690 19697
all 19698
= 1083 127
imp 19700 89
all 19701
imp 19702 89
* 1082 17
+ 19704 1
= 19705 163
imp 19706 89
all 19707
imp 19708 89
imp 123 19709
imp 19703 19710
all 19711
all 19712
spec 172 364 3665
spec 19713 364 19714
spec 19699 6 19715
spec 19686 1 19716
mp 12098 19717 12136
mp 201 19718 3665
mp 19648 19680 19719
mp 19615 19642 19720
= 2276 2276
spec 19609 17 3665
mp 19722 19723 19373
intro 19724
mp 19611 19721 19725
mp 19493 19606 19726
mp 19448 19487 19727
= 2276 2274
= 19270 1
imp 19730 19462
spec 125 2276 3665
spec 19731 2274 19732
= 1 19255
refl 2274
law 19735
subst 19734 2274 335 3665 19736
subst 19730 335 2274 19737 3665
mp 19729 19733 19738
mp 19444 19728 19739
mp 19438 19439 19740
intro 19741
imp 219 89
spec 2268 1 3665
spec 2267 5 19744
mp 19743 19745 3665
mp 201 19742 19746
intro 19747
dne 19748
intro 19749
intro 19750
intro 19751
gen 19752
gen 19753
gen 19754
gen 19755
gen 19756
gen 19757
mp 2286 19432 19758
intro 19759
imp 1616 89
spec 224 5 7929
mp 219 19762 15941
imp 2715 136
spec 125 5 3665
spec 19764 1 19765
subst 1616 1 5 3665 10541
mp 119 19766 19767
mp 123 3665 19768
intro 19769
mp 19761 19763 19770
intro 19771
gen 19772
gen 19773
mp 2269 19760 19774
intro 19775
+ 5 300
= 19777 142
spec 8141 300 3665
* 5 2151
+ 17 19780
= 19781 1
spec 8484 300 8485
subst 19782 301 142 19220 19783
mp 19778 19779 19784
intro 19785
mp 8143 3665 19786
intro 19787
gen 19788
mp 304 19215 19789
intro 19790
dne 19791
intro 19792
gen 19793
gen 19794
gen 19795
gen 19796
mp 2266 19776 19797
intro 19798
s 14180
* 19800 1
* 18507 17
s 19802
= 19801 19803
imp 19804 89
all 19805
imp 19806 89
imp 412 19807
all 19808
imp 19809 89
all 19810
imp 219 702
imp 269 19812
all 19813
* 6 309
s 19815
* 19816 1
* 17156 17
s 19818
= 19817 19819
imp 19820 89
all 19821
imp 19822 89
imp 2146 19823
all 19824
imp 19825 89
all 19826
imp 19827 89
imp 19814 19828
imp 2103 19829
spec 2165 17 3665
spec 19830 5 19831
mp 408 19832 3665
mp 2215 19833 3665
+ 18512 127
= 5 19835
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
imp 19078 19840
imp 19841 89
imp 681 18165
imp 429 19843
all 19844
all 19845
imp 19846 89
imp 19842 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
s 19217
* 2150 335
+ 19854 17
* 19853 19855
+ 335 19856
= 19857 2185
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
imp 2183 19862
imp 19863 89
* 18534 127
s 19865
* 18533 289
+ 19867 142
* 19866 19868
+ 289 19869
= 19870 2230
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 2228 19875
imp 19876 89
imp 2237 19877
imp 503 19878
all 19879
all 19880
imp 19881 89
imp 19864 19882
imp 19883 89
s 2062
* 294 142
+ 19886 5
* 19885 19887
+ 142 19888
spec 19850 19889 3665
= 25 2150
imp 19891 89
all 19892
imp 19893 89
imp 136 17378
spec 190 5 3665
spec 19895 294 19896
= 143 2150
imp 19898 89
all 19899
imp 19900 89
imp 15792 136
imp 14097 19902
= 143 17
imp 19904 89
all 19905
imp 19906 89
imp 123 2339
imp 19907 19908
all 19909
spec 140 5 3665
spec 19910 127 19911
spec 19903 294 19912
mp 13112 19913 3665
+ 17059 1
= 19915 2150
imp 19916 89
all 19917
imp 19918 89
= 143 17059
imp 19920 89
all 19921
imp 19922 89
* 51 335
= 9612 19924
imp 19925 89
all 19926
imp 19927 89
+ 19924 1
= 19929 5
imp 19930 89
all 19931
imp 19932 89
imp 19933 15792
imp 19928 19934
= 10813 17
imp 19936 89
all 19937
imp 19938 89
imp 123 14105
imp 19939 19940
all 19941
spec 140 127 3665
spec 19942 12230 19943
spec 19935 294 19944
= 127 12230
spec 15812 12230 15813
= 1 17059
spec 56 127 3665
refl 12230
law 19950
subst 19948 12230 127 19949 19951
mp 19946 19947 19952
mp 19923 19945 19953
= 143 142
imp 19955 89
all 19956
imp 19957 89
= 19929 365
imp 19959 89
all 19960
imp 19961 89
imp 15792 19962
imp 14055 19963
= 265 336
imp 19965 89
all 19966
imp 19967 89
+ 9009 1
= 19969 337
imp 19970 89
all 19971
imp 19972 89
imp 123 19973
imp 19968 19974
all 19975
= 19969 163
imp 19977 89
all 19978
imp 19979 89
imp 123 19980
imp 408 19981
all 19982
all 19983
spec 172 51 3665
spec 19984 183 19985
spec 19976 127 19986
spec 19964 127 19987
spec 2012 17 3665
mp 14051 19988 19989
spec 107 127 3665
mp 19958 19990 19991
mp 19919 19954 19992
mp 19901 19914 19993
mp 19894 19897 19994
mp 2183 3665 19995
* 1 19887
+ 19997 142
* 19998 295
+ 19999 5
= 19889 20000
spec 19859 19998 3665
s 2193
* 20003 19855
+ 335 20004
* 1 19855
+ 20006 335
* 20007 2151
+ 20008 17
= 20005 20009
s 19079
* 18506 309
+ 20012 5
* 20011 20013
+ 309 20014
* 1 20013
+ 20016 309
* 20017 18507
+ 20018 5
= 20015 20019
all 20020
s 19102
* 18533 17
+ 20023 5
* 20022 20024
+ 17 20025
* 1 20024
+ 20027 17
* 20028 18534
+ 20029 5
= 20026 20030
all 20031
all 20032
spec 2178 294 3665
spec 20033 142 20034
spec 20021 5 20035
spec 20010 1 20036
mp 20001 20002 20037
intro 20038
mp 19861 19996 20039
intro 20040
mp 19864 3665 20041
= 19157 19869
imp 20043 89
all 20044
imp 20045 89
* 17700 1
= 20047 5
imp 20048 89
all 20049
imp 20050 89
+ 430 5
= 20052 17737
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
imp 17736 20057
imp 20058 89
imp 20051 20059
imp 17744 20060
+ 20012 127
* 19803 20062
= 184 17746
imp 20064 89
all 20065
imp 20066 89
+ 17751 17
= 607 20068
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
imp 20067 20073
imp 20074 89
* 17746 1
= 20076 5
imp 20077 89
all 20078
imp 20079 89
+ 607 5
= 20081 20068
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20067 20086
imp 20087 89
imp 20080 20088
imp 20075 20089
all 20090
= 184 18286
imp 20092 89
all 20093
imp 20094 89
+ 18291 17
= 818 20096
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
imp 20095 20101
imp 20102 89
* 18286 1
= 20104 5
imp 20105 89
all 20106
imp 20107 89
+ 818 5
= 20109 20096
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
imp 20095 20114
imp 20115 89
imp 20108 20116
imp 20103 20117
all 20118
all 20119
= 980 2185
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
imp 2183 20125
imp 20126 89
+ 980 5
= 20128 2185
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
imp 2183 20133
imp 20134 89
imp 2197 20135
imp 20127 20136
all 20137
all 20138
all 20139
spec 2211 309 3665
spec 20140 335 20141
spec 20120 5 20142
spec 20091 1 20143
spec 20061 20063 20144
mp 2237 20145 3665
= 19157 19866
imp 20147 89
all 20148
imp 20149 89
* 476 289
s 20151
* 20152 142
s 20153
= 20047 20154
imp 20155 89
all 20156
imp 20157 89
* 20154 5
= 20047 20159
imp 20160 89
all 20161
imp 20162 89
imp 20158 20163
= 20076 17
imp 20165 89
all 20166
imp 20167 89
= 20076 69
imp 20169 89
all 20170
imp 20171 89
imp 20168 20172
all 20173
spec 2028 19800 3665
spec 20174 19803 20175
spec 20164 20062 20176
* 6 289
s 20178
* 20179 1
= 20180 20154
imp 20181 89
all 20182
imp 20183 89
imp 7762 20184
spec 20185 5 3665
mp 503 20186 3665
mp 20150 20177 20187
mp 20046 20146 20188
intro 20189
intro 20190
gen 20191
gen 20192
mp 19881 20042 20193
intro 20194
mp 19884 19890 20195
intro 20196
mp 19852 3665 20197
intro 20198
gen 20199
mp 19811 19834 20200
intro 20201
dne 20202
intro 20203
intro 20204
intro 20205
gen 20206
gen 20207
gen 20208
gen 20209
mp 2261 19799 20210
intro 20211
mp 2183 3665 3665
intro 20213
intro 20214
mp 2191 3665 20215
intro 20216
dne 20217
mp 2183 3665 20218
mp 2189 3665 3665
intro 20220
intro 20221
mp 2191 3665 20222
intro 20223
dne 20224
+ 309 17
= 20226 19835
imp 20227 89
all 20228
imp 20229 89
= 19079 17
imp 20231 89
all 20232
+ 289 127
+ 18539 142
= 20234 20235
imp 20236 89
all 20237
imp 20238 89
* 8 18507
+ 20240 127
= 20226 20241
spec 20237 8 3665
* 18 18534
+ 20244 142
= 10824 20245
* 5 18507
+ 20247 127
refl 309
law 20249
subst 16384 309 20248 3665 20250
* 17 18534
+ 20252 142
+ 20253 1
= 20254 20245
* 18534 5
= 1 20256
refl 19079
law 20258
subst 20257 19079 17 3665 20259
subst 390 17 19079 20260 11318
+ 20253 20256
= 20262 1
* 1 9389
* 5 9389
+ 1977 127
+ 20265 20266
+ 5 20267
+ 5320 20268
+ 20264 20269
+ 1 20270
= 1 20245
= 20245 1
+ 20265 1977
+ 5 20274
+ 5320 20275
+ 20264 20276
+ 1 20277
+ 20278 127
* 5 12717
* 17 12717
+ 20281 9565
+ 17 20282
+ 310 20283
+ 20280 20284
+ 5 20285
+ 20286 142
= 20287 1
+ 20277 127
+ 1 20289
+ 20285 142
+ 5 20291
= 20292 8
= 20291 1
+ 20276 127
+ 20264 20295
+ 20284 142
+ 20280 20297
+ 20280 1
= 20298 20299
= 20297 1
+ 20275 127
+ 5320 20302
+ 20283 142
+ 310 20304
= 20305 9526
= 20304 1
+ 20274 127
+ 5 20308
+ 20282 142
+ 17 20310
= 20311 25
+ 20282 1
+ 20281 9603
= 20313 20314
* 309 289
* 127 20316
+ 20317 5
+ 20318 1
+ 20317 8
= 20319 20320
all 20321
spec 23 20265 3665
spec 20322 1977 20323
spec 20315 127 20324
refl 20309
law 20326
subst 20312 20308 20267 20325 20327
+ 20283 1
+ 17 20313
= 20329 20330
+ 127 8
= 174 20332
all 20333
spec 23 5 3665
spec 20334 20274 20335
spec 20331 127 20336
subst 20307 20309 20268 20328 20337
refl 20303
law 20339
subst 20306 20302 20268 20338 20340
+ 20284 1
+ 310 20329
= 20342 20343
+ 9757 1
+ 5098 8
= 20345 20346
all 20347
spec 23 5320 3665
spec 20348 20275 20349
spec 20344 127 20350
subst 20301 20303 20269 20341 20351
refl 20296
law 20353
subst 20300 20295 20269 20352 20354
+ 20285 1
+ 20280 20342
= 20356 20357
* 17 20316
+ 20359 5
+ 20360 1
+ 20359 8
= 20361 20362
all 20363
spec 23 20264 3665
spec 20364 20276 20365
spec 20358 127 20366
subst 20294 20296 20270 20355 20367
refl 20290
law 20369
subst 20293 20289 20270 20368 20370
+ 20286 1
+ 5 20356
= 20372 20373
spec 23 1 3665
spec 22 20277 20375
spec 20374 127 20376
subst 20288 20290 20271 20371 20377
= 20245 9541
= 20244 1
+ 9389 335
+ 51 20381
* 13 20382
+ 12717 309
+ 51 20384
* 15645 20385
= 20386 1
+ 20264 5320
+ 1 20388
+ 20389 20275
+ 20280 310
+ 5 20391
+ 20392 20283
= 20393 1
+ 20388 20275
+ 1 20395
+ 20391 20283
+ 5 20397
= 20398 8
+ 20391 1
+ 20280 9526
= 20400 20401
spec 20364 5320 20365
spec 20402 20275 20403
refl 20396
law 20405
subst 20399 20395 20277 20404 20406
+ 20392 1
+ 5 20400
= 20408 20409
spec 22 20388 20375
spec 20410 20275 20411
subst 20394 20396 20278 20407 20412
* 1 20382
* 5 20382
+ 20414 20415
* 5 20385
* 17 20385
+ 20417 20418
= 20419 1
+ 20389 20415
+ 20392 20418
= 20422 20408
= 20418 1
* 5 20381
+ 8487 20425
* 17 20384
+ 8489 20427
= 20428 1
+ 5 20425
+ 17 20427
= 20431 25
+ 12717 1
* 17 20433
+ 20281 70
= 20434 20435
spec 8515 9389 8516
spec 20436 335 20437
refl 20430
law 20439
subst 20432 20425 20274 20438 20440
+ 1 20427
= 20428 20442
refl 20426
law 20444
subst 20443 8487 5 8504 20445
subst 20429 20430 20275 20441 20446
spec 8511 20381 8517
subst 20424 20426 20275 20447 20448
refl 20421
law 20450
subst 20423 20415 20275 20449 20451
+ 1 20418
= 20419 20453
= 20417 1
* 1 20381
+ 52 20456
* 5 20384
+ 8487 20458
= 20459 1
+ 1 20456
+ 5 20458
= 20462 8
* 5 20433
+ 20280 59
= 20464 20465
spec 74 1 3665
spec 73 9389 20467
spec 20466 335 20468
refl 20461
law 20470
subst 20463 20456 20388 20469 20471
+ 1 20458
= 20459 20473
spec 53 1 3665
refl 20457
law 20476
subst 20474 52 1 20475 20477
subst 20460 20461 20389 20472 20478
= 8479 8488
spec 73 51 20467
spec 20480 20381 20481
subst 20455 20457 20389 20479 20482
refl 20416
law 20484
subst 20454 20414 20389 20483 20485
subst 20420 20421 20390 20452 20486
* 15645 1
+ 59 70
= 20488 20489
spec 80 1 3665
spec 79 5 20491
spec 20490 20382 20492
subst 20387 20416 20390 20487 20493
subst 20387 20390 20278 20413 20494
* 13 18507
* 15645 18534
= 20497 20488
= 18534 1
+ 20381 51
+ 20384 51
= 20501 1
+ 51 335
+ 9389 20503
+ 12717 265
+ 51 20433
= 20505 20506
+ 20316 8
+ 20316 1
+ 5 20509
= 20508 20510
all 20511
spec 34 9389 3665
spec 20512 51 20513
spec 20507 335 20514
+ 9389 10867
+ 309 51
+ 12717 20517
= 20518 20433
spec 15306 51 15307
refl 20516
law 20521
subst 20519 10867 20503 20520 20522
+ 20384 1
+ 12717 10813
= 20524 20525
+ 20316 5
+ 20527 1
= 20528 20508
all 20529
spec 23 9389 3665
spec 20530 335 20531
spec 20526 51 20532
subst 20502 20516 20504 20523 20533
subst 20502 20504 20382 20515 20534
s 20381
= 1 20501
+ 20381 0
s 20538
+ 20384 0
s 20540
= 20541 208
add0 20381
law 20543
refl 20539
law 20545
subst 20542 20538 20381 20544 20546
addS 20381 0
law 20548
subst 20502 20539 20536 20547 20549
refl 20500
law 20551
subst 20537 20500 20536 20550 20552
= 18534 208
= 18533 1
* 10853 335
* 20503 309
= 20557 1
+ 335 9389
spec 15306 9389 15307
+ 19924 9389
* 51 309
+ 20562 12717
+ 1 12717
= 20563 20564
spec 56 335 3665
refl 20561
law 20567
subst 20565 19924 335 20566 20568
* 20503 1
+ 55 577
= 20570 20571
* 8480 1
+ 55 59
= 20573 20574
all 20575
spec 80 51 3665
spec 20576 142 20577
spec 20572 335 20578
subst 20558 20561 20559 20569 20579
subst 20558 20559 20381 20560 20580
= 18533 5321
= 336 1
= 1 10867
= 10867 1
+ 142 0
s 20586
= 10452 208
add0 142
law 20589
refl 20587
law 20591
subst 20588 20586 142 20590 20592
addS 142 0
law 20594
subst 20585 20587 364 20593 20595
refl 10865
law 20597
subst 20584 10865 364 20596 20598
subst 20583 10865 10853 10870 20599
refl 18506
law 20601
subst 20582 364 10853 20600 20602
subst 20555 20556 20381 20581 20603
refl 18507
law 20605
subst 20554 18506 20381 20604 20606
subst 20499 20536 20500 20553 20607
subst 20499 20500 20382 20535 20608
refl 20496
law 20610
subst 20498 18507 20382 20609 20611
= 20244 18539
refl 20240
law 20614
subst 20613 8 13 15667 20615
subst 20380 20496 20383 20612 20616
subst 20380 20383 20278 20495 20617
refl 20241
law 20619
subst 20379 20240 20278 20618 20620
subst 20273 20279 20271 20378 20621
subst 20272 20241 20271 20622 20620
+ 20268 20389
+ 9565 142
+ 20281 20625
+ 17 20626
+ 20627 20392
= 20628 1
+ 5320 20267
+ 20264 20630
+ 1 20631
+ 5 20632
+ 310 20626
+ 20280 20634
+ 5 20635
+ 17 20636
= 20637 1
+ 5 20631
+ 1 20639
+ 17 20635
+ 5 20641
= 20642 8
= 20641 1
+ 5 20630
+ 20264 20645
+ 17 20634
+ 20280 20647
= 20648 20299
+ 17 9526
+ 310 25
= 20650 20651
+ 5 128
= 20332 20653
all 20654
spec 34 5 3665
spec 20655 5320 20656
spec 20652 20267 20657
refl 20646
law 20659
subst 20649 20645 20269 20658 20660
+ 17 20299
+ 20280 25
= 20662 20663
spec 20655 20264 20656
spec 20664 20630 20665
subst 20644 20646 20270 20661 20666
refl 20640
law 20668
subst 20643 20639 20270 20667 20669
spec 20655 1 20656
spec 32 20631 20671
subst 20638 20640 20271 20670 20672
+ 20267 20389
+ 5 20674
+ 20626 20392
+ 17 20676
= 20677 25
= 20676 1
+ 5320 20266
+ 20264 20680
+ 1 20681
+ 20265 20682
+ 310 20625
+ 20280 20684
+ 5 20685
+ 20281 20686
= 20687 1
+ 20265 20681
+ 1 20689
+ 20281 20685
+ 5 20691
= 20692 8
= 20691 1
+ 20265 20680
+ 20264 20695
+ 20281 20684
+ 20280 20697
= 20698 20299
+ 20281 9526
+ 20281 1
+ 310 20701
= 20700 20702
+ 20317 1
+ 5 20704
= 20320 20705
all 20706
spec 34 20265 3665
spec 20707 5320 20708
spec 20703 20266 20709
refl 20696
law 20711
subst 20699 20695 20630 20710 20712
+ 20281 20299
+ 20280 20701
= 20714 20715
spec 20707 20264 20708
spec 20716 20680 20717
subst 20694 20696 20631 20713 20718
refl 20690
law 20720
subst 20693 20689 20631 20719 20721
+ 20281 8
+ 5 20701
= 20723 20724
spec 20707 1 20708
spec 20725 20681 20726
subst 20688 20690 20632 20722 20727
+ 20266 20389
+ 20265 20729
+ 20625 20392
+ 20281 20731
= 20732 20701
= 20731 1
+ 20264 9486
+ 1 20735
+ 1977 20736
+ 20280 9488
+ 5 20738
+ 9565 20739
= 20740 1
+ 1977 20735
+ 1 20742
+ 9565 20738
+ 5 20744
= 20745 8
= 20744 1
+ 1977 9486
+ 20264 20748
+ 9565 9488
+ 20280 20750
= 20751 20299
+ 9565 9526
+ 310 9603
= 20753 20754
+ 3531 8
+ 3531 1
+ 5 20757
= 20756 20758
all 20759
spec 34 1977 3665
spec 20760 5320 20761
spec 20755 127 20762
refl 20749
law 20764
subst 20752 20748 20680 20763 20765
+ 9565 20299
+ 20280 9603
= 20767 20768
spec 20760 20264 20761
spec 20769 9486 20770
subst 20747 20749 20681 20766 20771
refl 20743
law 20773
subst 20746 20742 20681 20772 20774
+ 9565 8
+ 5 9603
= 20776 20777
spec 20760 1 20761
spec 20778 20735 20779
subst 20741 20743 20682 20775 20780
+ 127 20389
+ 1977 20782
+ 142 20392
+ 9565 20784
= 20785 9603
= 20784 1
+ 127 20388
+ 1 20788
+ 142 20391
+ 5 20790
= 20791 8
= 20790 1
+ 20264 9540
+ 142 310
+ 20280 20795
= 20796 20299
refl 20794
law 20798
subst 20797 9540 9486 9544 20799
+ 142 20299
+ 20280 143
= 20801 20802
+ 335 8
+ 5 9612
= 20804 20805
all 20806
spec 34 127 3665
spec 20807 20264 20808
spec 20803 5320 20809
subst 20793 20794 20735 20800 20810
refl 20789
law 20812
subst 20792 20788 20735 20811 20813
spec 20807 1 20808
spec 10860 20388 20815
subst 20787 20789 20736 20814 20816
refl 20783
law 20818
subst 20786 20782 20736 20817 20819
+ 20625 1
+ 9565 143
= 20821 20822
+ 9808 1
= 20824 20756
all 20825
spec 23 1977 3665
spec 20826 127 20827
spec 20823 20389 20828
subst 20734 20783 20737 20820 20829
subst 20734 20737 20682 20781 20830
refl 20730
law 20832
subst 20733 20729 20682 20831 20833
+ 20626 1
+ 20281 20821
= 20835 20836
spec 20322 20266 20323
spec 20837 20389 20838
subst 20679 20730 20683 20834 20839
subst 20679 20683 20632 20728 20840
refl 20675
law 20842
subst 20678 20674 20632 20841 20843
+ 20627 1
+ 17 20835
= 20845 20846
spec 20334 20267 20335
spec 20847 20389 20848
subst 20629 20675 20633 20844 20849
subst 20629 20633 20271 20673 20850
+ 20268 19079
+ 20627 20256
= 20853 20845
= 20256 1
* 20382 1
* 20385 5
= 20857 1
* 20381 1
+ 55 20859
* 20384 5
+ 274 20861
= 20862 1
+ 1 20859
+ 5 20861
= 20865 8
= 20861 1
+ 12914 577
* 12717 5
+ 20869 1860
= 20870 1
+ 20264 577
+ 20280 1860
= 20873 20299
refl 20872
law 20875
subst 20874 577 5320 5324 20876
= 20870 15961
= 20869 1
* 142 5320
* 335 310
= 20881 1
* 9720 335
* 1977 1
* 5 577
= 20884 20885
spec 85 142 9449
spec 20886 335 20887
* 1374 335
* 575 309
= 20890 5321
spec 9791 1 9792
refl 20889
law 20893
subst 20891 1374 9720 20892 20894
= 1 20890
spec 13062 1 13063
spec 10745 335 20897
subst 20896 20889 20880 20898 20894
subst 20882 20889 20883 20895 20899
subst 20882 20883 20264 20888 20900
* 335 1860
= 20902 577
refl 12915
law 20904
subst 20903 577 5320 5324 20905
* 12717 1
* 335 1123
= 20907 20908
spec 13062 335 13063
spec 20909 1 20910
subst 20879 12915 20880 20906 20911
subst 20879 20880 20264 20901 20912
refl 20868
law 20914
subst 20878 12914 20264 20913 20915
subst 20871 20872 20388 20877 20916
* 20384 1
+ 20907 1123
= 20918 20919
* 20527 1
* 20316 1
+ 20922 59
= 20921 20923
all 20924
spec 80 9389 3665
spec 20925 335 20926
spec 20920 1 20927
subst 20867 20868 20388 20917 20928
refl 20864
law 20930
subst 20866 20859 20388 20929 20931
+ 1 20861
= 20862 20933
refl 20860
law 20935
subst 20934 55 1 9888 20936
subst 20863 20864 20389 20932 20937
* 20385 1
+ 55 20918
= 20939 20940
spec 20576 20381 20577
spec 20941 1 20942
subst 20858 20860 20389 20938 20943
= 20256 64
subst 20945 18507 20382 20609 20259
subst 20855 20856 20389 20944 20946
refl 20852
law 20948
subst 20854 19079 20389 20947 20949
+ 1 20256
= 20262 20951
= 20253 1
= 20253 9541
= 20252 1
= 20252 70
refl 20247
law 20957
subst 20956 18507 20382 20609 20958
subst 20955 20415 20275 20449 20959
refl 20248
law 20961
subst 20954 20247 20275 20960 20962
subst 20953 20302 20268 20338 20963
+ 20248 19079
refl 20965
law 20966
subst 20952 20248 20268 20964 20967
subst 20263 20852 20624 20950 20968
subst 20263 20624 20271 20851 20969
subst 20263 20271 20241 20623 20970
subst 20255 19079 17 20261 20971
subst 20246 20248 309 20251 20972
mp 20242 20243 20973
intro 20974
mp 20239 3665 20975
intro 20976
gen 20977
mp 20233 3665 20978
intro 20979
dne 20980
mp 20230 3665 20981
intro 20982
gen 20983
mp 2188 20225 20984
intro 20985
dne 20986
mp 2202 20219 20987
intro 20988
intro 20989
intro 20990
gen 20991
gen 20992
gen 20993
gen 20994
gen 20995
mp 2212 20212 20996
intro 20997
* 450 2700
+ 127 20999
= 21000 1
* 1 9435
* 127 127
* 17 21003
* 1 21004
+ 17 2832
+ 5 21006
+ 21005 21007
+ 12966 21008
+ 21002 21009
+ 64 21010
* 5 2700
+ 21012 127
* 21013 364
+ 21014 17
= 1 21015
= 21015 1
+ 21005 21006
+ 12966 21018
+ 21002 21019
+ 64 21020
+ 21021 5
* 5 2827
* 142 142
* 127 21024
* 5 21025
+ 127 9379
+ 21026 21027
+ 12879 21028
+ 21023 21029
+ 9576 21030
+ 21031 17
= 21032 1
+ 21020 5
+ 64 21034
+ 21030 17
+ 9576 21036
+ 9576 1
= 21037 21038
= 21036 1
+ 21019 5
+ 21002 21041
+ 21029 17
+ 21023 21043
+ 21023 1
= 21044 21045
= 21043 1
+ 21018 5
+ 12966 21048
+ 21028 17
+ 12879 21050
+ 12879 1
= 21051 21052
= 21050 1
+ 21006 5
+ 21005 21055
+ 21027 17
+ 21026 21057
+ 21026 1
= 21058 21059
= 21057 1
+ 5 2832
+ 17 21062
+ 127 25
+ 17 128
= 21064 21065
spec 10861 5 10862
spec 21066 2832 21067
+ 2832 5
+ 17 21069
+ 9379 17
+ 127 21071
= 21072 128
spec 9429 5 9430
refl 21070
law 21075
subst 21073 21069 21062 21074 21076
+ 21027 1
+ 127 9427
= 21078 21079
spec 10880 2832 10881
spec 21080 5 21081
subst 21061 21070 21063 21077 21082
subst 21061 21063 21007 21068 21083
refl 21056
law 21085
subst 21060 21055 21007 21084 21086
+ 21028 1
+ 21026 21078
= 21088 21089
* 335 335
* 142 21091
* 17 21092
+ 21093 5
+ 21094 1
+ 21093 8
= 21095 21096
all 21097
spec 23 21005 3665
spec 21098 21006 21099
spec 21090 5 21100
subst 21054 21056 21008 21087 21101
refl 21049
law 21103
subst 21053 21048 21008 21102 21104
+ 21029 1
+ 12879 21088
= 21106 21107
* 17 9389
+ 21109 5
+ 21110 1
+ 21109 8
= 21111 21112
all 21113
spec 23 12966 3665
spec 21114 21018 21115
spec 21108 5 21116
subst 21047 21049 21009 21105 21117
refl 21042
law 21119
subst 21046 21041 21009 21118 21120
+ 21030 1
+ 21023 21106
= 21122 21123
* 17 2416
+ 21125 5
+ 21126 1
+ 21125 8
= 21127 21128
all 21129
spec 23 21002 3665
spec 21130 21019 21131
spec 21124 5 21132
subst 21040 21042 21010 21121 21133
refl 21035
law 21135
subst 21039 21034 21010 21134 21136
+ 21031 1
+ 9576 21122
= 21138 21139
+ 21069 1
+ 2832 8
= 21141 21142
all 21143
spec 23 64 3665
spec 21144 21020 21145
spec 21140 5 21146
subst 21033 21035 21011 21137 21147
= 21015 42
= 21014 1
+ 12966 17
+ 64 21151
* 21152 10799
+ 12879 127
+ 9576 21154
* 21155 10853
= 21156 1
+ 64 21002
+ 21158 21019
+ 9576 21023
+ 21160 1
+ 9576 21045
= 21161 21162
spec 21144 21002 21145
spec 21163 21019 21164
* 64 10799
* 21151 10799
+ 21166 21167
* 9576 10853
* 21154 10853
+ 21169 21170
= 21171 1
+ 21158 21167
+ 21160 21170
= 21174 21161
= 21170 1
+ 12966 21005
+ 21177 21006
+ 12879 21026
+ 21179 1
+ 12879 21059
= 21180 21181
spec 21114 21005 21115
spec 21182 21006 21183
* 12966 10799
* 17 10799
+ 21185 21186
* 12879 10853
* 127 10853
+ 21188 21189
= 21190 1
+ 21177 21186
+ 21179 21189
= 21193 21180
= 21189 1
+ 8489 2832
* 127 51
+ 21197 9379
= 21198 9428
refl 21196
law 21200
subst 21199 8489 17 12425 21201
* 127 265
+ 21197 397
= 21203 21204
spec 9533 51 9534
spec 21205 127 21206
subst 21195 21196 21006 21202 21207
refl 21192
law 21209
subst 21194 21186 21006 21208 21210
+ 1 21189
= 21190 21212
= 21188 1
* 12966 51
* 12966 127
+ 21215 21216
* 12879 51
* 12879 142
+ 21218 21219
= 21220 1
+ 12966 21216
+ 12879 21219
= 21223 21052
= 21219 1
* 2832 127
* 1 21226
* 9379 142
* 5 21228
= 21229 59
spec 13016 127 13017
refl 21227
law 21232
subst 21230 21226 21004 21231 21233
* 12879 1
* 5 13014
= 21235 21236
spec 85 2832 9449
spec 21237 127 21238
subst 21225 21227 21005 21234 21239
refl 21222
law 21241
subst 21224 21216 21005 21240 21242
+ 1 21219
= 21220 21244
spec 53 12966 3665
refl 21217
law 21247
subst 21245 21215 12966 21246 21248
subst 21221 21222 21177 21243 21249
* 12879 265
+ 21218 21235
= 21251 21252
* 21109 8
* 21109 5
* 21109 1
+ 21255 21256
= 21254 21257
all 21258
spec 74 12966 3665
spec 21259 51 21260
spec 21253 127 21261
subst 21214 21217 21177 21250 21262
refl 21187
law 21264
subst 21213 21185 21177 21263 21265
subst 21191 21192 21178 21211 21266
* 21154 1
+ 21235 397
= 21268 21269
* 21110 1
+ 21256 59
= 21271 21272
all 21273
spec 80 12966 3665
spec 21274 17 21275
spec 21270 10799 21276
subst 21176 21187 21178 21267 21277
subst 21176 21178 21019 21184 21278
refl 21173
law 21280
subst 21175 21167 21019 21279 21281
+ 1 21170
= 21171 21283
= 21169 1
* 64 51
* 64 127
+ 21286 21287
* 9576 51
* 9576 142
+ 21289 21290
= 21291 1
+ 64 21287
+ 9576 21290
= 21294 21038
* 9576 1
* 5 70
= 21296 21297
spec 85 5 9449
spec 21298 127 21299
refl 21293
law 21301
subst 21295 21287 21002 21300 21302
+ 1 21290
= 21291 21304
spec 53 64 3665
refl 21288
law 21307
subst 21305 21286 64 21306 21308
subst 21292 21293 21158 21303 21309
* 9576 265
+ 21289 21296
= 21311 21312
* 2832 8
* 2832 5
+ 21315 9578
= 21314 21316
all 21317
spec 74 64 3665
spec 21318 51 21319
spec 21313 127 21320
subst 21285 21288 21158 21310 21321
refl 21168
law 21323
subst 21284 21166 21158 21322 21324
subst 21172 21173 21159 21282 21325
* 21155 1
+ 21296 21268
= 21327 21328
* 21069 1
+ 9578 59
= 21330 21331
all 21332
spec 80 64 3665
spec 21333 21151 21334
spec 21329 10799 21335
subst 21157 21168 21159 21326 21336
subst 21157 21159 21021 21165 21337
* 21152 333
* 21155 364
= 21340 21327
= 364 1
spec 9542 51 9543
= 1 10865
= 10865 1
= 20587 208
refl 10832
law 21347
subst 21346 10573 127 13603 21348
addS 127 0
law 21350
subst 21345 10832 333 21349 21351
refl 10828
law 21353
subst 21344 10828 333 21352 21354
subst 21342 10828 10799 21343 21355
refl 21339
law 21357
subst 21341 333 10799 21356 21358
* 1 364
= 21014 21360
= 21013 1
+ 64 12966
+ 21363 17
+ 9576 12879
+ 21365 1
+ 9576 21052
= 21366 21367
spec 21144 12966 21145
spec 21368 17 21369
= 21013 10824
= 21012 1
* 1 21062
* 5 25
+ 9576 59
= 21374 21375
spec 73 5 20467
spec 21376 2832 21377
= 21012 59
= 2700 1
= 2700 42
refl 2168
law 21382
subst 21381 413 2832 9723 21383
subst 21380 21069 21062 21074 21384
refl 2171
law 21386
subst 21379 2168 21062 21385 21387
subst 21372 21373 21363 21378 21388
refl 2172
law 21390
subst 21371 2171 21363 21389 21391
subst 21362 21364 21152 21370 21392
refl 2173
law 21394
subst 21361 2172 21152 21393 21395
subst 21150 21339 21153 21359 21396
subst 21150 21153 21021 21338 21397
refl 2174
law 21399
subst 21149 2173 21021 21398 21400
subst 21017 21022 21011 21148 21401
subst 21016 2174 21011 21402 21400
+ 21005 21062
+ 12966 21404
+ 21002 21405
+ 64 21406
+ 17 21407
+ 17 9379
+ 21026 21409
+ 12879 21410
+ 21023 21411
+ 9576 21412
+ 127 21413
= 21414 1
+ 17 21406
+ 64 21416
+ 127 21412
+ 9576 21418
= 21419 21038
= 21418 1
+ 17 21405
+ 21002 21422
+ 127 21411
+ 21023 21424
= 21425 21045
= 21424 1
+ 17 21404
+ 12966 21428
+ 127 21410
+ 12879 21430
= 21431 21052
= 21430 1
+ 21005 21063
+ 127 21409
+ 21026 21435
= 21436 21059
refl 21434
law 21438
subst 21437 21063 21007 21068 21439
+ 127 21059
+ 21026 128
= 21441 21442
spec 10861 21005 10862
spec 21443 21062 21444
subst 21433 21434 21008 21440 21445
refl 21429
law 21447
subst 21432 21428 21008 21446 21448
+ 127 21052
+ 12879 128
= 21450 21451
spec 10861 12966 10862
spec 21452 21404 21453
subst 21427 21429 21009 21449 21454
refl 21423
law 21456
subst 21426 21422 21009 21455 21457
+ 127 21045
+ 21023 128
= 21459 21460
spec 10861 21002 10862
spec 21461 21405 21462
subst 21421 21423 21010 21458 21463
refl 21417
law 21465
subst 21420 21416 21010 21464 21466
+ 127 21038
+ 9576 128
= 21468 21469
spec 10861 64 10862
spec 21470 21406 21471
subst 21415 21417 21011 21467 21472
= 21000 128
= 20999 1
+ 1 2952
+ 51 21476
* 21477 21062
+ 5 10731
+ 51 21479
* 21480 21409
= 21481 1
+ 21002 21177
+ 64 21483
+ 21062 21484
+ 21023 21179
+ 9576 21486
+ 21409 21487
= 21488 1
+ 21005 2832
+ 12966 21490
+ 21002 21491
+ 64 21492
+ 5 21493
+ 21026 9379
+ 12879 21495
+ 21023 21496
+ 9576 21497
+ 17 21498
= 21499 1
+ 5 21492
+ 64 21501
+ 17 21497
+ 9576 21503
= 21504 21038
= 21503 1
+ 5 21491
+ 21002 21507
+ 17 21496
+ 21023 21509
= 21510 21045
= 21509 1
+ 5 21490
+ 12966 21513
+ 17 21495
+ 12879 21515
= 21516 21052
+ 17 21059
+ 21026 25
= 21518 21519
spec 20655 21005 20656
spec 21520 2832 21521
refl 21514
law 21523
subst 21517 21513 21404 21522 21524
+ 17 21052
+ 12879 25
= 21526 21527
spec 20655 12966 20656
spec 21528 21490 21529
subst 21512 21514 21405 21525 21530
refl 21508
law 21532
subst 21511 21507 21405 21531 21533
+ 17 21045
+ 21023 25
= 21535 21536
spec 20655 21002 20656
spec 21537 21491 21538
subst 21506 21508 21406 21534 21539
refl 21502
law 21541
subst 21505 21501 21406 21540 21542
+ 17 21038
+ 9576 25
= 21544 21545
spec 20655 64 20656
spec 21546 21492 21547
subst 21500 21502 21407 21543 21548
+ 2832 21484
+ 5 21550
+ 9379 21487
+ 17 21552
= 21553 25
= 21552 1
+ 2832 21483
+ 64 21556
+ 9379 21486
+ 9576 21558
= 21559 21038
= 21558 1
+ 2832 21177
+ 21002 21562
+ 9379 21179
+ 21023 21564
= 21565 21045
= 21564 1
+ 2832 21005
+ 12966 21568
+ 9379 21026
+ 12879 21570
= 21571 21052
spec 9429 21005 9430
refl 21569
law 21574
subst 21572 21568 21490 21573 21575
+ 9379 21052
+ 12879 9427
= 21577 21578
+ 9389 8
+ 9389 1
+ 5 21581
= 21580 21582
all 21583
spec 34 2832 3665
spec 21584 12966 21585
spec 21579 21005 21586
subst 21567 21569 21491 21576 21587
refl 21563
law 21589
subst 21566 21562 21491 21588 21590
+ 9379 21045
+ 21023 9427
= 21592 21593
spec 21584 21002 21585
spec 21594 21177 21595
subst 21561 21563 21492 21591 21596
refl 21557
law 21598
subst 21560 21556 21492 21597 21599
+ 9379 21038
+ 9576 9427
= 21601 21602
spec 21584 64 21585
spec 21603 21483 21604
subst 21555 21557 21493 21600 21605
refl 21551
law 21607
subst 21554 21550 21493 21606 21608
+ 21409 1
+ 17 9427
= 21610 21611
spec 20334 2832 20335
spec 21612 21484 21613
subst 21489 21551 21494 21609 21614
subst 21489 21494 21407 21549 21615
* 51 21062
* 21476 21062
+ 21617 21618
* 51 21409
* 21479 21409
+ 21620 21621
= 21622 1
+ 21062 21618
+ 21409 21621
= 21625 21610
= 21621 1
+ 21002 21005
+ 21363 21628
+ 21023 21026
+ 21365 21630
= 21631 1
+ 12966 21628
+ 64 21633
+ 12879 21630
+ 9576 21635
= 21636 21038
+ 12879 21045
+ 21023 21052
= 21638 21639
+ 21109 1
+ 5 21641
= 21112 21642
all 21643
spec 34 12966 3665
spec 21644 21002 21645
spec 21640 21005 21646
refl 21634
law 21648
subst 21637 21633 21483 21647 21649
spec 21368 21628 21369
subst 21632 21634 21484 21650 21651
* 2952 21062
+ 21373 21653
* 5 21409
* 10731 21409
+ 21655 21656
= 21657 1
+ 21363 21653
+ 21365 21656
= 21660 21366
= 21656 1
* 2952 5
* 2952 2832
+ 21663 21664
* 10731 17
* 10731 9379
+ 21666 21667
= 21668 1
+ 21002 21664
+ 21023 21667
= 21671 21045
= 21667 1
* 127 2832
* 1 21674
* 142 9379
* 5 21676
= 21677 59
= 21676 1
* 413 127
* 2699 142
= 21681 9720
refl 21680
law 21683
subst 21682 413 2832 9723 21684
= 1 21681
* 142 397
= 12954 21687
spec 10746 17 10747
spec 21688 127 21689
subst 21686 21680 21674 21690 21684
subst 21679 21680 21226 21685 21691
subst 21679 21226 21004 21231 21692
refl 21675
law 21694
subst 21678 21674 21004 21693 21695
spec 10734 2832 10735
subst 21673 21675 21005 21696 21697
refl 21670
law 21699
subst 21672 21664 21005 21698 21700
+ 1 21667
= 21668 21702
= 21666 1
* 1 163
* 5 161
= 21706 59
refl 21705
law 21708
subst 21707 163 9435 12895 21709
spec 10734 5 10735
subst 21704 21705 21002 21710 21711
refl 21665
law 21713
subst 21703 21663 21002 21712 21714
subst 21669 21670 21628 21701 21715
* 10731 25
+ 21666 10732
= 21717 21718
* 2822 8
* 2822 5
* 2822 1
+ 21721 21722
= 21720 21723
all 21724
spec 74 2952 3665
spec 21725 5 21726
spec 21719 2832 21727
subst 21662 21665 21628 21716 21728
refl 21659
law 21730
subst 21661 21653 21628 21729 21731
+ 1 21656
= 21657 21733
refl 21654
law 21735
subst 21734 21373 21363 21378 21736
subst 21658 21659 21629 21732 21737
* 21479 1
+ 59 10732
= 21739 21740
spec 79 2952 20491
spec 21741 21062 21742
subst 21627 21654 21629 21738 21743
subst 21627 21629 21484 21652 21744
refl 21624
law 21746
subst 21626 21618 21484 21745 21747
+ 1 21621
= 21622 21749
= 21620 1
* 51 2832
+ 274 21752
* 51 9379
+ 9009 21754
= 21755 1
+ 5 21752
+ 17 21754
= 21758 25
spec 56 2832 3665
refl 21757
law 21761
subst 21759 21752 2832 21760 21762
+ 1 21754
= 21755 21764
spec 56 5 3665
refl 21753
law 21767
subst 21765 274 5 21766 21768
subst 21756 21757 21062 21763 21769
* 51 25
+ 9009 55
= 21771 21772
* 51 8
+ 274 55
= 21774 21775
all 21776
spec 74 51 3665
spec 21777 5 21778
spec 21773 2832 21779
subst 21751 21753 21062 21770 21780
refl 21619
law 21782
subst 21750 21617 21062 21781 21783
subst 21623 21624 21485 21748 21784
* 21480 1
+ 55 21739
= 21786 21787
spec 20576 21476 20577
spec 21788 21062 21789
subst 21482 21619 21485 21785 21790
subst 21482 21485 21407 21616 21791
* 21477 2168
* 21480 2700
= 21794 21786
refl 21793
law 21796
subst 21795 2168 21062 21385 21797
* 1 2700
= 20999 21799
= 450 1
+ 21476 51
+ 21479 51
= 21803 1
+ 51 2952
+ 1 21805
+ 5 265
+ 51 8
= 21807 21808
spec 34 1 3665
spec 33 51 21810
spec 21809 2952 21811
+ 2952 51
+ 1 21813
+ 10731 51
+ 5 21815
= 21816 8
+ 10731 1
+ 1 10731
= 21818 21819
spec 15 2952 3665
spec 21820 51 21821
refl 21814
law 21823
subst 21817 21813 21805 21822 21824
+ 21479 1
+ 5 21818
= 21826 21827
spec 22 2952 20375
spec 21828 51 21829
subst 21804 21814 21806 21825 21830
subst 21804 21806 21477 21812 21831
s 21476
= 1 21803
+ 21476 0
s 21835
+ 21479 0
s 21837
= 21838 208
add0 21476
law 21840
refl 21836
law 21842
subst 21839 21835 21476 21841 21843
addS 21476 0
law 21845
subst 21804 21836 21833 21844 21846
refl 21802
law 21848
subst 21834 21802 21833 21847 21849
= 450 208
= 365 1
* 10799 1
* 10853 5
= 21854 1
+ 55 397
+ 274 1372
= 21857 1
+ 1 397
+ 5 1372
= 21860 8
refl 21859
law 21862
subst 21861 397 2952 10738 21863
+ 1 1372
= 21857 21865
refl 21856
law 21867
subst 21866 55 1 9888 21868
subst 21858 21859 21476 21864 21869
* 10853 1
+ 55 1374
= 21871 21872
spec 20576 127 20577
spec 21873 1 21874
subst 21855 21856 21476 21870 21875
= 365 64
refl 2048
law 21878
subst 21877 333 10799 21356 21879
subst 21852 21853 21476 21876 21880
refl 2167
law 21882
subst 21851 2048 21476 21881 21883
subst 21801 21833 21802 21850 21884
subst 21801 21802 21477 21832 21885
refl 2169
law 21887
subst 21800 2167 21477 21886 21888
subst 21475 21793 21478 21798 21889
subst 21475 21478 21407 21792 21890
refl 2170
law 21892
subst 21474 2169 21407 21891 21893
subst 21001 21408 21011 21473 21894
subst 21001 21011 2174 21403 21895
gen 21896
gen 21897
gen 21898
gen 21899
mp 2179 20998 21900
intro 21901
imp 2146 19807
all 21903
imp 21904 89
all 21905
imp 21906 89
imp 219 21907
all 21908
spec 21908 1 3665
spec 107 1 3665
mp 107 21910 21911
intro 21912
imp 499 19807
all 21914
imp 21915 89
all 21916
imp 21917 89
imp 1885 21918
imp 21908 21919
all 21920
= 7 0
imp 21922 89
all 21923
imp 21924 89
imp 21925 2157
all 21926
imp 21927 89
all 21928
imp 21929 89
imp 112 21930
ind 21908
s 14115
* 21933 1
* 295 0
s 21935
= 21934 21936
imp 21937 89
all 21938
imp 21939 89
imp 21925 21940
all 21941
spec 21928 0 3665
spec 196 1 3665
imp 112 201
imp 1976 21945
spec 13221 0 13222
spec 21946 1 21947
mp 21925 21948 3665
mp 112 21949 14327
mp 195 21944 21950
intro 21951
dne 21952
intro 21953
gen 21954
mp 21942 21943 21955
intro 21956
intro 21957
mp 21931 21932 21958
spec 19038 5 19039
mp 117 21960 19041
mp 1885 21961 3665
mp 219 3665 21962
* 18534 17
s 21964
= 19817 21965
imp 21966 89
all 21967
imp 21968 89
imp 13206 21969
all 21970
imp 21971 89
all 21972
imp 21973 89
* 2111 5
= 21975 20011
imp 21976 89
all 21977
imp 21978 89
imp 21979 89
all 21980
* 2224 5
= 21982 20022
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 412 21989
imp 19958 21990
imp 18532 21991
imp 3855 21992
imp 7928 4251
imp 269 21994
all 21995
* 668 5
s 20047
= 21997 21998
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 1885 22005
imp 8143 22006
imp 21996 22007
imp 1118 22008
all 22009
imp 1637 1056
imp 269 22011
all 22012
* 2370 5
* 17820 1
s 22015
= 22014 22016
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
imp 1885 22023
imp 1919 22024
imp 22013 22025
imp 4125 22026
all 22027
all 22028
spec 2127 127 3665
spec 22029 17 22030
spec 22010 17 22031
spec 21993 5 22032
mp 2103 22033 3665
mp 2106 22034 3665
spec 107 17 3665
mp 13096 22035 22036
mp 2391 22037 3665
* 20152 17
s 22039
= 20180 22040
imp 22041 89
all 22042
imp 22043 89
imp 3692 22044
all 22045
imp 22046 89
all 22047
imp 22048 89
* 18791 1
* 18822 17
s 22051
= 22050 22052
imp 22053 89
all 22054
imp 22055 89
imp 3773 22056
all 22057
imp 22058 89
all 22059
imp 22060 89
* 142 22040
+ 22062 17
* 20152 22063
s 22064
= 20180 22065
imp 22066 89
all 22067
imp 22068 89
imp 3692 22069
all 22070
* 17 20011
+ 22072 1
spec 22059 22073 3665
* 2370 1
= 22075 5
imp 22076 89
all 22077
imp 22078 89
s 20256
* 19866 22080
* 127 22080
+ 22082 5
* 18534 22083
s 22084
= 1 22065
* 20152 1
s 22087
* 142 22088
+ 22089 1
* 20152 22090
s 22091
* 20154 22088
= 22092 22093
* 18822 1
s 22095
* 5 22096
+ 22097 1
* 18822 22098
s 22099
* 18822 5
s 22101
* 22102 22096
= 22100 22103
all 22104
spec 2138 18534 3665
spec 22105 127 22106
spec 22094 5 22107
refl 22085
law 22109
subst 22086 22085 22081 22108 22110
imp 1263 89
* 20154 22040
= 20180 22113
imp 22114 89
all 22115
imp 22116 89
* 18822 335
s 22118
= 22075 22119
imp 22120 89
all 22121
imp 22122 89
* 22119 5
= 22075 22124
imp 22125 89
all 22126
imp 22127 89
imp 22123 22128
= 20104 17
imp 22130 89
all 22131
imp 22132 89
= 20104 69
imp 22134 89
all 22135
imp 22136 89
imp 22133 22137
all 22138
* 208 309
s 22140
spec 2028 22141 3665
spec 22139 19866 22142
spec 22129 22080 22143
= 22050 22119
imp 22145 89
all 22146
imp 22147 89
imp 7762 22148
spec 22149 1 3665
spec 224 142 7929
spec 1948 142 13207
mp 3692 22152 3665
mp 17967 22151 22153
mp 22112 22154 3665
mp 2708 22150 22155
mp 20184 22144 22156
mp 22117 3665 22157
intro 22158
* 18822 127
s 22160
* 22119 22161
= 22050 22162
imp 22163 89
all 22164
imp 22165 89
subst 1616 1 142 3665 10541
* 476 430
s 22168
* 22169 1
= 22170 5
imp 22171 89
all 22172
imp 22173 89
* 22080 19866
= 1 22113
* 20154 1
* 1 20154
= 22177 22178
spec 66 19866 3665
spec 22179 22080 22180
refl 22081
law 22182
subst 22176 22081 22175 22181 22183
* 17790 1
= 22185 22040
imp 22186 89
all 22187
imp 22188 89
= 22170 22161
imp 22190 89
all 22191
imp 22192 89
* 22161 5
= 22170 22194
imp 22195 89
all 22196
imp 22197 89
imp 22193 22198
* 839 607
s 22200
* 22201 1
= 22202 17
imp 22203 89
all 22204
imp 22205 89
= 22202 69
imp 22207 89
all 22208
imp 22209 89
imp 22206 22210
all 22211
spec 2028 17761 3665
spec 22212 22080 22213
spec 22199 19866 22214
* 17761 17
= 22216 22080
spec 22187 17 3665
mp 22217 22218 3665
intro 22219
mp 22189 22215 22220
subst 22174 22175 22081 22184 22221
subst 22166 142 1 22167 22222
mp 22117 3665 22223
intro 22224
mp 22112 22159 22225
intro 22226
dne 22227
subst 22079 22081 22085 22111 22228
intro 22229
gen 22230
mp 22071 22074 22231
intro 22232
mp 22061 3665 22233
intro 22234
gen 22235
mp 21978 3665 22236
intro 22237
dne 22238
mp 22049 3665 22239
intro 22240
gen 22241
mp 21981 22038 22242
intro 22243
dne 22244
mp 21974 3665 22245
intro 22246
gen 22247
mp 21906 21963 22248
intro 22249
dne 22250
intro 22251
intro 22252
gen 22253
mp 21921 21959 22254
mp 21909 21913 22255
intro 22256
intro 22257
gen 22258
gen 22259
mp 2166 21902 22260
intro 22261
s 163
* 17 22263
+ 22264 5
* 127 22265
s 22266
= 22267 1
* 17 17
* 5 22269
* 1 22270
+ 8495 9576
+ 22271 22272
+ 51 22273
s 413
* 22275 22263
= 1 22276
= 22276 1
+ 51 9576
+ 51 8495
* 22279 22280
+ 51 2832
+ 51 9435
* 22282 22283
= 22284 1
+ 22271 9576
+ 22280 22286
* 5 21004
+ 22288 2832
+ 22283 22289
= 22290 1
+ 8495 22286
+ 51 22292
+ 9435 22289
+ 51 22294
= 22295 265
+ 22288 1
+ 9435 22297
+ 9435 1
+ 22288 22299
= 22298 22300
+ 2827 8
+ 2827 1
+ 5 22303
= 22302 22304
all 22305
spec 34 8495 3665
spec 22306 22271 22307
spec 22301 9576 22308
refl 22293
law 22310
subst 22296 22292 22273 22309 22311
+ 22283 1
+ 51 22299
= 22313 22314
+ 8480 1
= 22316 21808
all 22317
spec 23 51 3665
spec 22318 8495 22319
spec 22315 22286 22320
subst 22291 22293 22274 22312 22321
* 51 22280
* 9576 22280
+ 22323 22324
* 51 22283
* 2832 22283
+ 22326 22327
= 22328 1
+ 22280 22324
+ 22283 22327
= 22331 22313
= 22327 1
+ 9576 22271
+ 2832 1
+ 1 2832
= 22335 22336
spec 15 9576 3665
spec 22337 22271 22338
* 9576 8495
+ 21289 22340
* 2832 51
* 2832 9435
+ 22342 22343
= 22344 1
+ 9576 22340
+ 2832 22343
= 22347 22335
= 22343 1
* 1 22269
* 5 22350
* 5 21003
* 17 22352
= 22353 1
* 64 22269
spec 21298 22269 21299
* 59 22269
* 69 21003
* 1 21003
= 22358 22359
refl 22357
law 22361
subst 22360 59 64 8498 22362
= 1 22358
spec 9581 1 9582
spec 84 22269 22365
subst 22364 22357 22351 22366 22362
subst 22354 22357 22355 22363 22367
subst 22354 22355 22271 22356 22368
* 17 8495
* 5 22370
* 127 9435
* 17 22372
= 22373 70
= 22372 1
* 8495 17
spec 9500 17 9501
* 70 17
* 163 127
= 22379 2952
refl 22378
law 22381
subst 22380 70 8495 9476 22382
= 1 22379
spec 9512 17 9518
subst 22384 22378 22370 22385 22382
subst 22375 22378 22376 22383 22386
subst 22375 22376 22350 22377 22387
refl 22371
law 22389
subst 22374 22370 22350 22388 22390
spec 9580 8495 9583
subst 22349 22371 22351 22391 22392
subst 22349 22351 22271 22369 22393
refl 22346
law 22395
subst 22348 22340 22271 22394 22396
+ 1 22343
= 22344 22398
spec 53 9576 3665
refl 22341
law 22401
subst 22399 21289 9576 22400 22402
subst 22345 22346 22334 22397 22403
* 2832 265
+ 22342 9578
= 22405 22406
* 9379 8
+ 12881 13014
= 22408 22409
all 22410
spec 74 9576 3665
spec 22411 51 22412
spec 22407 8495 22413
subst 22333 22341 22334 22404 22414
subst 22333 22334 22286 22339 22415
refl 22330
law 22417
subst 22332 22324 22286 22416 22418
+ 1 22327
= 22328 22420
= 22326 1
* 51 8495
+ 8997 22423
* 51 9435
+ 8997 22425
= 22426 1
+ 51 22423
+ 51 22425
= 22429 265
spec 56 8495 3665
refl 22428
law 22432
subst 22430 22423 8495 22431 22433
+ 1 22425
= 22426 22435
refl 22424
law 22437
subst 22436 8997 51 8998 22438
subst 22427 22428 22280 22434 22439
* 51 265
+ 8997 55
= 22441 22442
spec 21777 51 21778
spec 22443 8495 22444
subst 22422 22424 22280 22440 22445
refl 22325
law 22447
subst 22421 22323 22280 22446 22448
subst 22329 22330 22287 22419 22449
* 22282 1
+ 55 9578
= 22451 22452
spec 20576 9576 20577
spec 22453 22280 22454
subst 22285 22325 22287 22450 22455
subst 22285 22287 22274 22322 22456
* 22279 2129
* 22282 22263
= 22459 22451
= 22263 1
+ 8495 51
+ 1 9435
= 22299 22463
spec 15 8495 3665
spec 22464 51 22465
s 8495
+ 9435 51
= 1 22468
= 22468 1
+ 8495 0
s 22471
+ 9435 0
s 22473
= 22474 208
add0 8495
law 22476
refl 22472
law 22478
subst 22475 22471 8495 22477 22479
addS 8495 0
law 22481
subst 22470 22472 22467 22480 22482
refl 22462
law 22484
subst 22469 22462 22467 22483 22485
= 22263 208
refl 2129
law 22488
subst 22487 70 8495 9476 22489
subst 22461 22467 22462 22486 22490
subst 22461 22462 22280 22466 22491
refl 22458
law 22493
subst 22460 2129 22280 22492 22494
* 1 22263
= 22276 22496
= 22275 1
+ 9576 51
spec 22337 51 22338
s 9576
+ 2832 51
= 1 22502
= 22502 1
+ 9576 0
s 22505
+ 2832 0
s 22507
= 22508 208
add0 9576
law 22510
refl 22506
law 22512
subst 22509 22505 9576 22511 22513
addS 9576 0
law 22515
subst 22504 22506 22501 22514 22516
refl 22499
law 22518
subst 22503 22499 22501 22517 22519
= 22275 208
refl 2134
law 22522
subst 22521 69 9576 9588 22523
subst 22498 22501 22499 22520 22524
subst 22498 22499 22279 22500 22525
refl 2135
law 22527
subst 22497 2134 22279 22526 22528
subst 22278 22458 22281 22495 22529
subst 22278 22281 22274 22457 22530
subst 22277 2135 22274 22531 22528
+ 22273 51
+ 9435 2832
+ 22288 22534
+ 22535 51
= 22536 1
+ 51 22272
+ 22271 22538
+ 22288 265
+ 51 22297
= 22540 22541
* 17 21025
+ 22543 8
+ 22543 1
+ 5 22545
= 22544 22546
all 22547
spec 34 22271 3665
spec 22548 51 22549
spec 22542 22272 22550
+ 22272 51
+ 22271 22552
+ 22534 51
+ 22288 22554
= 22555 22297
= 22554 1
+ 8495 22279
+ 9435 265
= 22559 22314
spec 22306 51 22307
spec 22560 9576 22561
+ 8495 22499
+ 9435 22502
= 22564 22299
refl 22563
law 22566
subst 22565 22499 22279 22500 22567
+ 22534 1
+ 9435 22335
= 22569 22570
+ 2827 5
+ 22572 1
= 22573 22302
all 22574
spec 23 8495 3665
spec 22575 9576 22576
spec 22571 51 22577
subst 22557 22563 22558 22568 22578
subst 22557 22558 22538 22562 22579
refl 22553
law 22581
subst 22556 22552 22538 22580 22582
+ 22535 1
+ 22288 22569
= 22584 22585
+ 22543 5
+ 22587 1
= 22588 22544
all 22589
spec 23 22271 3665
spec 22590 22272 22591
spec 22586 51 22592
subst 22537 22553 22539 22583 22593
subst 22537 22539 22274 22551 22594
s 22273
= 1 22536
+ 22273 0
s 22598
+ 22535 0
s 22600
= 22601 208
add0 22273
law 22603
refl 22599
law 22605
subst 22602 22598 22273 22604 22606
addS 22273 0
law 22608
subst 22537 22599 22596 22607 22609
refl 22533
law 22611
subst 22597 22533 22596 22610 22612
= 22267 208
= 22266 1
* 1 9576
+ 22616 5
+ 1 22617
* 17 22618
* 5 2832
+ 22620 17
+ 5 22621
* 127 22622
= 22623 1
* 17 22617
+ 70 22625
* 127 22621
+ 163 22627
= 22628 1
+ 8495 22625
+ 9435 22627
= 22631 22299
= 22627 1
* 17 22616
+ 22634 69
* 127 22620
+ 22636 413
= 22637 1
+ 22271 69
+ 22288 413
= 22640 22297
refl 22639
law 22642
subst 22641 69 9576 9588 22643
+ 1 413
= 22637 22645
= 22636 1
* 17 9576
* 1 22648
* 5 21674
= 22650 59
= 21674 1
* 9576 17
spec 9580 17 9583
* 69 17
= 21680 2952
refl 22655
law 22657
subst 22656 69 9576 9588 22658
= 1 21680
spec 9594 17 9595
subst 22660 22655 22648 22661 22658
subst 22652 22655 22653 22659 22662
subst 22652 22653 22270 22654 22663
refl 22649
law 22665
subst 22651 22648 22270 22664 22666
* 8495 9576
spec 9500 9576 9501
* 70 9576
* 163 2832
= 22671 12966
refl 22670
law 22673
subst 22672 70 8495 9476 22674
= 1 22671
spec 9512 9576 9518
subst 22676 22670 22634 22677 22674
subst 22647 22670 22668 22675 22678
subst 22647 22668 22649 22669 22679
subst 22647 22649 22271 22667 22680
refl 22635
law 22682
subst 22646 22634 22271 22681 22683
subst 22638 22639 22286 22644 22684
+ 22620 1
* 127 22686
+ 22636 397
= 22687 22688
spec 9533 22616 9534
spec 22689 5 22690
subst 22633 22635 22286 22685 22691
refl 22630
law 22693
subst 22632 22625 22286 22692 22694
+ 1 22627
= 22628 22696
refl 22626
law 22698
subst 22697 70 8495 9476 22699
subst 22629 22630 22292 22695 22700
spec 9533 1 9534
spec 8514 22617 22702
subst 22624 22626 22292 22701 22703
subst 22624 22292 22273 22309 22704
= 22266 397
= 22265 1
+ 22617 1
+ 22621 5
= 22709 1
+ 22616 13
+ 22620 8
+ 5 22686
= 22712 22713
* 17 9379
+ 22715 8
+ 22715 1
+ 5 22717
= 22716 22718
all 22719
spec 34 22616 3665
spec 22720 1 22721
spec 22714 5 22722
+ 22616 8
+ 22620 18
= 22725 22686
refl 22724
law 22727
subst 22726 8 13 15667 22728
+ 22621 1
+ 22620 25
= 22730 22731
+ 22715 5
+ 22733 1
= 22734 22716
all 22735
spec 23 22616 3665
spec 22736 5 22737
spec 22732 1 22738
subst 22710 22724 22711 22729 22739
subst 22710 22711 22618 22723 22740
= 22265 13
= 22264 1
* 5 22280
* 17 22283
= 22745 1
+ 5 22616
spec 8484 22616 8485
* 5 8495
+ 8487 22749
* 17 9435
+ 8489 22751
= 22752 1
+ 5 22749
+ 17 22751
= 22755 25
= 22751 1
* 64 17
spec 21298 17 21299
* 59 17
* 69 127
= 22761 2952
refl 22760
law 22763
subst 22762 59 64 8498 22764
= 1 22761
spec 84 17 22365
subst 22766 22760 22749 22767 22764
subst 22757 22760 22758 22765 22768
subst 22757 22758 22616 22759 22769
refl 22754
law 22771
subst 22756 22749 22616 22770 22772
+ 1 22751
= 22752 22774
refl 22750
law 22776
subst 22775 8487 5 8504 22777
subst 22753 22754 22747 22773 22778
spec 8511 8495 8517
subst 22746 22750 22747 22779 22780
subst 22746 22747 22617 22748 22781
= 22264 70
refl 2130
law 22784
subst 22783 2129 22280 22492 22785
subst 22743 22744 22617 22782 22786
refl 2131
law 22788
subst 22742 2130 22617 22787 22789
subst 22707 22708 22618 22741 22790
refl 2132
law 22792
subst 22706 2131 22618 22791 22793
subst 22615 22619 22273 22705 22794
refl 2133
law 22796
subst 22614 2132 22273 22795 22797
subst 22268 22596 22533 22613 22798
subst 22268 22533 22274 22595 22799
subst 22268 22274 2135 22532 22800
gen 22801
gen 22802
gen 22803
mp 2139 22262 22804
intro 22805
* 17156 5
* 17761 1
s 22808
= 22807 22809
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
all 22814
imp 22815 89
= 58 335
imp 22817 89
all 22818
spec 18531 208 3665
spec 2012 1 3665
mp 2012 22820 22821
spec 13214 127 13223
+ 208 5
= 22824 17
spec 2144 5 3665
+ 6 17
= 22827 1
+ 51 13
+ 183 5
= 1 22830
= 22830 1
+ 10797 5
= 22833 1
+ 51 18
= 22835 265
refl 21808
law 22837
subst 22836 8 13 15667 22838
+ 10797 1
+ 51 25
= 22840 22841
spec 22318 5 22319
spec 22842 1 22843
subst 22834 21808 22829 22839 22844
= 22830 13
= 183 1
spec 8484 51 8485
= 1 10823
= 10823 1
= 10831 208
refl 8532
law 22852
subst 22851 8531 5 14782 22853
addS 5 0
law 22855
subst 22850 8532 6 22854 22856
refl 8526
law 22858
subst 22849 8526 6 22857 22859
subst 22847 8526 8480 22848 22860
refl 7
law 22862
subst 22846 6 8480 22861 22863
subst 22832 22316 22829 22845 22864
subst 22831 7 22829 22865 22863
+ 265 5
spec 22318 1 22319
spec 22317 5 22868
= 22827 42
refl 22824
law 22871
subst 22870 208 265 8545 22872
subst 22828 22867 22829 22869 22873
subst 22828 22829 7 22866 22874
subst 22828 7 17 3665 22875
mp 22825 22826 22876
intro 22877
mp 2146 22823 22878
mp 8120 22879 3665
mp 412 22822 22880
* 18673 5
s 22185
= 22882 22883
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
all 22888
imp 22889 89
* 17156 1
* 17155 17155
* 17155 22892
s 22893
= 22891 22894
imp 22895 89
all 22896
= 265 17155
imp 22898 89
all 22899
imp 22900 89
spec 2091 2107 3665
= 265 365
imp 22903 89
all 22904
imp 22905 89
imp 269 22906
imp 14055 22907
spec 2016 183 3665
spec 22908 335 22909
mp 14051 22910 19989
mp 1118 22911 3665
mp 22901 22902 22912
* 336 430
s 22914
* 22915 5
s 22170
= 22916 22917
imp 22918 89
all 22919
imp 22920 89
imp 22921 89
all 22922
imp 22923 89
* 364 17
* 364 18672
* 22925 22926
+ 22927 5
* 18673 22928
= 22929 22883
imp 22930 89
all 22931
imp 22932 89
* 333 17155
* 1826 22934
+ 22935 1
spec 22922 22936 3665
* 17156 22936
* 17761 22935
s 22939
= 22938 22940
spec 22931 22935 3665
= 22929 1
* 17156 22935
+ 22944 22891
* 18673 22927
+ 22946 22882
= 22947 1
+ 22944 22894
* 18672 18672
* 18672 22950
s 22951
+ 22946 22952
= 22953 1
* 2223 22935
s 22955
+ 22944 22956
* 17699 22927
s 22958
+ 22946 22959
= 22960 1
+ 17156 2223
* 22962 22935
s 22963
+ 18673 17699
* 22965 22927
s 22966
* 1 22927
s 22968
= 22967 22969
= 1 17790
= 17790 1
+ 333 183
* 22973 309
s 22974
+ 364 333
* 22976 289
s 22977
= 22978 1
+ 17155 2223
s 22980
= 1 22965
+ 18673 1
+ 18672 1
s 22984
= 22983 22985
spec 11 17155 3665
spec 22986 2223 22987
refl 22962
law 22989
subst 22982 22962 22981 22988 22990
= 22978 208
* 22976 1
+ 367 2048
= 22993 22994
+ 336 5
* 22996 1
+ 19258 59
= 22997 22998
all 22999
spec 80 333 3665
spec 23000 183 23001
spec 22995 309 23002
refl 22975
law 23004
subst 22992 22974 22980 23003 23005
subst 22979 22981 22962 22991 23006
s 10627
= 17790 23008
+ 333 17
s 23010
= 1 22976
addS 333 17
law 23013
refl 22973
law 23015
subst 23012 22973 23011 23014 23016
= 336 208
+ 364 127
= 1 23019
refl 23010
law 23021
subst 23020 23010 142 3665 23022
refl 364
law 23024
subst 23018 142 23010 23023 23025
subst 20583 23011 22973 23017 23026
refl 17761
law 23028
subst 23009 364 22973 23027 23029
subst 22972 22975 22962 23007 23030
subst 22971 17761 22962 23031 23029
refl 22964
law 23033
subst 22970 22962 17761 23032 23034
+ 22944 22955
s 23036
+ 22946 22958
s 23038
= 23039 208
= 1 22966
* 22965 1
* 18673 1
* 17699 1
+ 23043 23044
= 23042 23045
+ 22915 5
* 23047 1
* 22915 1
+ 23049 59
= 23048 23050
all 23051
spec 80 17156 3665
spec 23052 2223 23053
spec 23046 22935 23054
refl 22963
law 23056
subst 23041 22963 23036 23055 23057
refl 23037
law 23059
subst 23040 23036 22963 23058 23060
addS 22944 22955
law 23062
subst 22961 23037 22964 23061 23063
subst 22961 22964 22940 23035 23064
+ 22946 208
= 22953 23066
= 1 22958
= 22958 1
* 183 1826
* 309 22934
* 23070 23071
* 289 22926
* 1 23073
= 23074 22951
* 333 22925
= 1 23076
= 23076 1
* 333 14127
* 333 17
* 364 23080
= 23081 367
refl 23079
law 23083
subst 23082 14127 309 3665 23084
+ 22620 9435
+ 9576 23086
+ 5 23087
= 1 23081
= 23081 1
+ 5 9576
* 10799 23091
* 10853 21006
= 23093 1
+ 23091 23086
+ 21006 1
+ 17 22335
= 23096 23097
spec 20334 9576 20335
spec 23098 23086 23099
* 51 23091
* 127 23091
+ 23101 23102
* 51 21006
* 142 21006
+ 23104 23105
= 23106 1
+ 23091 23102
+ 21006 23105
= 23109 23096
= 23105 1
+ 9435 22620
+ 1 2827
= 22303 23113
spec 15 9435 3665
spec 23114 22620 23115
* 127 9576
+ 163 23117
* 142 2832
+ 161 23119
= 23120 1
+ 9435 23117
+ 2827 23119
= 23123 22303
= 23119 1
* 5 413
* 17 2699
= 23127 70
refl 23126
law 23129
subst 23128 413 2832 9723 23130
* 9435 17
spec 12890 17 12891
* 163 17
* 161 127
= 23135 2952
refl 23134
law 23137
subst 23136 163 9435 12895 23138
= 1 23135
spec 12901 17 12902
subst 23140 23134 23117 23141 23138
subst 23125 23134 23132 23139 23142
subst 23125 23132 23126 23133 23143
subst 23125 23126 22620 23131 23144
refl 23122
law 23146
subst 23124 23117 22620 23145 23147
+ 1 23119
= 23120 23149
refl 23118
law 23151
subst 23150 163 9435 12895 23152
subst 23121 23122 23112 23148 23153
* 142 25
+ 161 1374
= 23155 23156
* 335 8
+ 575 577
= 23158 23159
all 23160
spec 74 127 3665
spec 23161 5 23162
spec 23157 9576 23163
subst 23111 23118 23112 23154 23164
subst 23111 23112 23086 23116 23165
refl 23108
law 23167
subst 23110 23102 23086 23166 23168
+ 1 23105
= 23106 23170
= 23104 1
* 51 9576
+ 274 23173
+ 9009 21752
= 23175 1
+ 5 23173
+ 17 21752
= 23178 25
spec 56 9576 3665
refl 23177
law 23181
subst 23179 23173 9576 23180 23182
+ 1 21752
= 23175 23184
refl 23174
law 23186
subst 23185 274 5 21766 23187
subst 23176 23177 23091 23183 23188
spec 21773 9576 21779
subst 23172 23174 23091 23189 23190
refl 23103
law 23192
subst 23171 23101 23091 23191 23193
subst 23107 23108 23095 23169 23194
spec 21873 23091 21874
subst 23094 23103 23095 23195 23196
subst 23094 23095 23088 23100 23197
* 10799 14127
* 10853 23080
= 23200 21871
= 23080 1
* 10797 5
* 10799 17
= 23204 1
+ 274 69
+ 9009 413
= 23207 1
+ 5 69
+ 17 413
= 23210 25
refl 23209
law 23212
subst 23211 69 9576 9588 23213
= 23207 22645
refl 23206
law 23216
subst 23215 274 5 21766 23217
subst 23208 23209 23091 23214 23218
= 21853 21856
spec 20576 17 20577
spec 23220 5 23221
subst 23205 23206 23091 23219 23222
= 23080 8495
refl 14127
law 23225
subst 23224 183 10797 10843 23226
subst 23202 23203 23091 23223 23227
refl 23199
law 23229
subst 23201 14127 23091 23228 23230
* 1 23080
= 23081 23232
subst 23233 333 10799 21356 23084
subst 23090 23199 23092 23231 23234
subst 23090 23092 23088 23198 23235
subst 23089 23079 23088 23236 23084
+ 5 9435
* 10797 23238
+ 17 2827
* 10799 23240
= 23241 1
+ 9576 22620
+ 23238 23243
+ 2832 22715
+ 23240 23245
= 23246 1
+ 9435 23243
+ 5 23248
+ 2827 23245
+ 17 23250
= 23251 25
= 23250 1
+ 9576 23112
+ 2827 22715
+ 2832 23255
= 23256 22335
refl 23254
law 23258
subst 23257 23112 23086 23116 23259
+ 2827 22335
+ 2832 22303
= 23261 23262
+ 2416 8
+ 5 9627
= 23264 23265
all 23266
spec 34 9435 3665
spec 23267 9576 23268
spec 23263 22620 23269
subst 23253 23254 23087 23260 23270
refl 23249
law 23272
subst 23252 23248 23087 23271 23273
+ 23240 1
+ 17 22303
= 23275 23276
spec 20334 9435 20335
spec 23277 23243 23278
subst 23247 23249 23088 23274 23279
* 51 23238
* 17 23238
+ 23281 23282
* 51 23240
* 127 23240
+ 23284 23285
= 23286 1
+ 23238 23282
+ 23240 23285
= 23289 23275
= 23285 1
+ 69 22751
* 127 2827
+ 413 23293
= 23294 1
+ 9576 22751
+ 2832 23293
= 23297 22335
= 23293 1
* 9576 127
spec 9580 127 9583
* 413 142
= 23302 9720
refl 22761
law 23304
subst 23303 69 9576 9588 23305
= 1 23302
spec 9594 127 9595
subst 23307 22761 22751 23308 23305
subst 23299 22761 23300 23306 23309
subst 23299 23300 22620 23301 23310
refl 23296
law 23312
subst 23298 22751 22620 23311 23313
+ 1 23293
= 23294 23315
refl 23292
law 23317
subst 23316 69 9576 9588 23318
subst 23295 23296 23243 23314 23319
* 127 25
+ 413 397
= 23321 23322
spec 9533 5 9534
spec 23323 9435 23324
subst 23291 23292 23243 23320 23325
refl 23288
law 23327
subst 23290 23282 23243 23326 23328
+ 1 23285
= 23286 23330
= 23284 1
+ 274 22425
* 51 2827
+ 9009 23334
= 23335 1
+ 5 22425
+ 17 23334
= 23338 25
spec 56 9435 3665
refl 23337
law 23341
subst 23339 22425 9435 23340 23342
+ 1 23334
= 23335 23344
refl 23333
law 23346
subst 23345 274 5 21766 23347
subst 23336 23337 23238 23343 23348
spec 21773 9435 21779
subst 23332 23333 23238 23349 23350
refl 23283
law 23352
subst 23331 23281 23238 23351 23353
subst 23287 23288 23244 23329 23354
spec 23220 23238 23221
subst 23242 23283 23244 23355 23356
subst 23242 23244 23088 23280 23357
* 10797 1826
* 10799 22925
= 23360 21853
= 22925 1
* 10799 5
* 10853 17
= 23364 1
+ 274 163
+ 9009 161
= 23367 1
+ 5 163
+ 17 161
= 23370 25
refl 23369
law 23372
subst 23371 163 9435 12895 23373
+ 1 161
= 23367 23375
refl 23366
law 23377
subst 23376 274 5 21766 23378
subst 23368 23369 23238 23374 23379
spec 21873 5 21874
subst 23365 23366 23238 23380 23381
= 22925 8495
refl 1826
law 23384
subst 23383 333 10799 21356 23385
subst 23362 23363 23238 23382 23386
refl 23359
law 23388
subst 23361 1826 23238 23387 23389
* 1 22925
= 23076 23391
refl 23070
law 23393
subst 23392 183 10797 10843 23394
subst 23078 23359 23239 23390 23395
subst 23078 23239 23088 23358 23396
subst 23078 23088 23079 23237 23397
subst 23078 23079 17155 23085 23398
subst 23077 23070 17155 23399 23394
* 18672 1
= 23401 22951
= 1 23073
= 23073 1
* 309 333
* 23405 17155
* 289 364
* 23407 18672
* 1 18672
= 23408 23409
spec 14867 333 14868
refl 23406
law 23412
subst 23410 23405 17155 23411 23413
= 1 23408
* 23407 1
* 289 367
= 23416 23417
spec 14890 333 14891
spec 23418 17155 23419
subst 23415 23406 23071 23420 23413
subst 23404 23406 22892 23414 23421
refl 23071
law 23423
subst 23403 23071 22892 23422 23424
refl 22893
law 23426
subst 23402 22892 23071 23425 23427
subst 23075 17155 23070 23400 23428
* 22925 1
* 17699 23430
* 23076 640
= 23431 23432
* 17745 59
* 365 805
= 23434 23435
all 23436
* 11734 59
* 337 70
= 23438 23439
all 23440
all 23441
spec 2098 183 3665
spec 23442 309 23443
spec 23437 1826 23444
spec 23433 22934 23445
subst 23069 23072 22893 23429 23446
refl 22955
law 23448
subst 23068 22955 22893 23447 23449
refl 22949
law 23451
subst 23067 22893 22955 23450 23452
subst 22954 22957 22940 23065 23453
+ 22946 1
= 22947 23455
refl 22945
law 23457
subst 23456 22891 22894 3665 23458
subst 22948 22949 22940 23454 23459
+ 22927 1
* 18673 23461
+ 22946 23043
= 23462 23463
* 22915 8
+ 22916 23049
= 23465 23466
all 23467
spec 74 17156 3665
spec 23468 22935 23469
spec 23464 1 23470
subst 22943 22945 22940 23460 23471
mp 22941 22942 23472
intro 23473
mp 22933 22937 23474
intro 23475
mp 22924 3665 23476
intro 23477
gen 23478
mp 22897 22913 23479
intro 23480
dne 23481
mp 22890 3665 23482
intro 23483
gen 23484
mp 22819 22881 23485
intro 23486
dne 23487
mp 22816 3665 23488
intro 23489
gen 23490
mp 1884 3665 23491
intro 23492
dne 23493
intro 23494
intro 23495
intro 23496
intro 23497
gen 23498
gen 23499
gen 23500
gen 23501
mp 2128 22806 23502
intro 23503
* 2699 69
= 23505 1
* 127 83
* 127 69
* 142 23508
= 23509 1
* 127 21297
* 161 163
= 1 23512
spec 12901 70 12902
refl 2094
law 23515
subst 23513 2094 23511 23514 23516
= 23509 1374
= 23508 1
* 17 163
= 1 23520
= 23520 1
= 23520 70
refl 21297
law 23524
subst 23523 70 8495 9476 23525
subst 23522 22749 22616 22770 23526
subst 23521 21297 22616 23527 23525
* 17 64
= 23117 1
* 1 69
= 23126 59
refl 23531
law 23533
subst 23532 69 9576 9588 23534
* 8495 5
spec 9500 5 9501
* 70 5
= 23134 8495
refl 23538
law 23540
subst 23539 70 8495 9476 23541
= 1 23134
spec 9512 5 9518
subst 23543 23538 23529 23544 23541
subst 23530 23538 23536 23542 23545
subst 23530 23536 23531 23537 23546
subst 23530 23531 22616 23535 23547
= 23508 397
refl 83
law 23550
subst 23549 59 64 8498 23551
subst 23519 23529 22616 23548 23552
subst 23519 22616 21297 23528 23553
refl 23507
law 23555
subst 23518 83 21297 23554 23556
subst 23510 23511 2094 23517 23557
spec 21688 59 21689
subst 23506 23507 2094 23558 23559
gen 23560
gen 23561
gen 23562
gen 23563
mp 2099 23504 23564
intro 23565
* 17 22269
s 23567
= 14130 23568
imp 23569 89
all 23570
imp 23571 89
s 59
* 6 23573
= 23574 2086
spec 23570 23573 3665
s 64
* 208 23577
* 1 1
* 1 23579
s 23580
= 23578 23581
* 6 5
s 23583
* 733 23584
= 23585 1
+ 23579 23580
+ 23579 23587
+ 23579 23588
+ 1 23589
+ 1 23590
+ 1 23591
+ 51 23592
+ 51 23593
* 208 208
* 208 23595
s 23596
* 6 6
* 6 23598
s 23599
= 1 23600
= 23600 1
+ 23593 51
+ 2084 2085
+ 2084 23604
+ 2084 23605
+ 5 23606
+ 5 23607
+ 5 23608
+ 51 23609
+ 23610 51
= 23611 1
+ 23592 51
+ 51 23613
+ 23609 51
+ 51 23615
= 23616 265
= 23615 1
+ 51 23591
+ 1 23619
spec 21809 23591 21811
+ 23591 51
+ 1 23622
+ 23608 51
+ 5 23624
= 23625 8
= 23624 1
+ 51 23590
+ 1 23628
spec 21809 23590 21811
+ 23590 51
+ 1 23631
+ 23607 51
+ 5 23633
= 23634 8
= 23633 1
+ 51 23589
+ 1 23637
spec 21809 23589 21811
+ 23589 51
+ 1 23640
+ 23606 51
+ 5 23642
= 23643 8
= 23642 1
+ 51 23588
+ 23579 23646
+ 2084 265
+ 2084 1
+ 51 23649
= 23648 23650
+ 22269 8
+ 22269 1
+ 5 23653
= 23652 23654
all 23655
spec 34 23579 3665
spec 23656 51 23657
spec 23651 23588 23658
+ 23588 51
+ 23579 23660
+ 23605 51
+ 2084 23662
= 23663 23649
= 23662 1
+ 51 23587
+ 23579 23666
spec 23651 23587 23658
+ 23587 51
+ 23579 23669
+ 23604 51
+ 2084 23671
= 23672 23649
= 23671 1
+ 51 23580
+ 23579 23675
spec 23651 23580 23658
+ 23580 51
+ 23579 23678
+ 2085 51
+ 2084 23680
= 23681 23649
+ 2085 1
+ 1 2085
= 23683 23684
spec 15 23580 3665
spec 23685 51 23686
refl 23679
law 23688
subst 23682 23678 23675 23687 23689
+ 23604 1
+ 2084 23683
= 23691 23692
+ 22269 5
+ 23694 1
= 23695 23652
all 23696
spec 23 23579 3665
spec 23697 23580 23698
spec 23693 51 23699
subst 23674 23679 23676 23690 23700
subst 23674 23676 23666 23677 23701
refl 23670
law 23703
subst 23673 23669 23666 23702 23704
+ 23605 1
+ 2084 23691
= 23706 23707
spec 23697 23587 23698
spec 23708 51 23709
subst 23665 23670 23667 23705 23710
subst 23665 23667 23646 23668 23711
refl 23661
law 23713
subst 23664 23660 23646 23712 23714
+ 23606 1
+ 2084 23706
= 23716 23717
spec 23697 23588 23698
spec 23718 51 23719
subst 23645 23661 23647 23715 23720
subst 23645 23647 23637 23659 23721
refl 23641
law 23723
subst 23644 23640 23637 23722 23724
+ 23607 1
+ 5 23716
= 23726 23727
spec 22 23589 20375
spec 23728 51 23729
subst 23636 23641 23638 23725 23730
subst 23636 23638 23628 23639 23731
refl 23632
law 23733
subst 23635 23631 23628 23732 23734
+ 23608 1
+ 5 23726
= 23736 23737
spec 22 23590 20375
spec 23738 51 23739
subst 23627 23632 23629 23735 23740
subst 23627 23629 23619 23630 23741
refl 23623
law 23743
subst 23626 23622 23619 23742 23744
+ 23609 1
+ 5 23736
= 23746 23747
spec 22 23591 20375
spec 23748 51 23749
subst 23618 23623 23620 23745 23750
subst 23618 23620 23593 23621 23751
refl 23614
law 23753
subst 23617 23613 23593 23752 23754
+ 23610 1
+ 51 23746
= 23756 23757
spec 22318 23592 22319
spec 23758 51 23759
subst 23612 23614 23594 23755 23760
s 23593
= 1 23611
+ 23593 0
s 23764
+ 23610 0
s 23766
= 23767 208
add0 23593
law 23769
refl 23765
law 23771
subst 23768 23764 23593 23770 23772
addS 23593 0
law 23774
subst 23612 23765 23762 23773 23775
refl 23603
law 23777
subst 23763 23603 23762 23776 23778
= 23600 208
= 23599 1
+ 1 23579
+ 1 23782
+ 51 23783
* 265 23784
+ 5 2084
+ 5 23786
+ 51 23787
* 8480 23788
= 23789 1
+ 1 23588
+ 23784 23791
+ 5 23605
+ 23788 23793
= 23794 1
+ 23783 23791
+ 51 23796
+ 23787 23793
+ 51 23798
= 23799 265
= 23798 1
+ 23782 23791
+ 1 23802
+ 23786 23793
+ 5 23804
= 23805 8
= 23804 1
+ 23579 23791
+ 1 23808
+ 2084 23793
+ 5 23810
= 23811 8
+ 2084 8
+ 5 23649
= 23813 23814
spec 23656 1 23657
spec 23815 23588 23816
refl 23809
law 23818
subst 23812 23808 23590 23817 23819
+ 23786 1
= 23821 23814
spec 22 23579 20375
spec 23822 23791 23823
subst 23807 23809 23591 23820 23824
refl 23803
law 23826
subst 23806 23802 23591 23825 23827
+ 23787 1
+ 5 23821
= 23829 23830
spec 22 23782 20375
spec 23831 23791 23832
subst 23801 23803 23592 23828 23833
refl 23797
law 23835
subst 23800 23796 23592 23834 23836
+ 23788 1
+ 51 23829
= 23838 23839
spec 22318 23783 22319
spec 23840 23791 23841
subst 23795 23797 23593 23837 23842
* 51 23784
* 1 23784
+ 23844 23845
* 51 23788
* 5 23788
+ 23847 23848
= 23849 1
+ 23784 23845
+ 23788 23848
= 23852 23838
= 23848 1
* 1 23783
+ 52 23855
* 5 23787
+ 8487 23857
= 23858 1
+ 1 23855
+ 5 23857
= 23861 8
= 23857 1
* 1 23782
+ 23579 23864
* 5 23786
+ 2084 23866
= 23867 23649
* 5 8
+ 2084 59
= 23869 23870
spec 73 1 20467
spec 23871 23579 23872
refl 23865
law 23874
subst 23868 23864 23587 23873 23875
spec 23871 23782 23872
subst 23863 23865 23588 23876 23877
refl 23860
law 23879
subst 23862 23855 23588 23878 23880
+ 1 23857
= 23858 23882
refl 23856
law 23884
subst 23883 52 1 20475 23885
subst 23859 23860 23791 23881 23886
spec 20480 23783 20481
subst 23854 23856 23791 23887 23888
refl 23851
law 23890
subst 23853 23845 23791 23889 23891
+ 1 23848
= 23849 23893
= 23847 1
* 51 23783
+ 8997 23896
* 51 23787
+ 8997 23898
= 23899 1
+ 51 23896
+ 51 23898
= 23902 265
= 23898 1
* 51 23782
+ 55 23905
* 51 23786
+ 274 23907
= 23908 1
+ 1 23905
+ 5 23907
= 23911 8
= 23907 1
* 51 23579
+ 55 23914
* 51 2084
+ 274 23916
= 23917 1
+ 1 23914
+ 5 23916
= 23920 8
spec 56 23579 3665
refl 23919
law 23923
subst 23921 23914 23579 23922 23924
+ 1 23916
= 23917 23926
refl 23915
law 23928
subst 23927 55 1 9888 23929
subst 23918 23919 23782 23925 23930
spec 21777 1 21778
spec 21776 23579 23932
subst 23913 23915 23782 23931 23933
refl 23910
law 23935
subst 23912 23905 23782 23934 23936
+ 1 23907
= 23908 23938
refl 23906
law 23940
subst 23939 55 1 9888 23941
subst 23909 23910 23783 23937 23942
spec 21776 23782 23932
subst 23904 23906 23783 23943 23944
refl 23901
law 23946
subst 23903 23896 23783 23945 23947
+ 1 23898
= 23899 23949
refl 23897
law 23951
subst 23950 8997 51 8998 23952
subst 23900 23901 23784 23948 23953
spec 22443 23783 22444
subst 23895 23897 23784 23954 23955
refl 23846
law 23957
subst 23894 23844 23784 23956 23958
subst 23850 23851 23792 23892 23959
spec 20576 1 20577
spec 20575 23784 23961
subst 23790 23846 23792 23960 23962
subst 23790 23792 23593 23843 23963
* 265 23595
* 8480 23598
= 23966 20573
= 23598 1
* 265 265
* 8480 8480
= 23970 1
+ 265 23782
spec 22317 23782 22868
* 1 265
+ 22441 23974
* 51 8480
* 5 8480
+ 23976 23977
= 23978 1
+ 265 23974
+ 8480 23977
= 23981 22316
= 23977 1
+ 52 23579
+ 8487 2084
+ 1 2084
= 23985 23986
refl 23984
law 23988
subst 23987 52 1 20475 23989
spec 20480 1 20481
subst 23983 23984 23782 23990 23991
refl 23980
law 23993
subst 23982 23974 23782 23992 23994
+ 1 23977
= 23978 23996
= 23976 1
+ 8997 274
= 23999 1
+ 51 55
+ 51 274
= 24002 265
refl 24001
law 24004
subst 24003 55 1 9888 24005
+ 1 274
= 23999 24007
refl 22442
law 24009
subst 24008 8997 51 8998 24010
subst 24000 24001 265 24006 24011
spec 22443 1 22444
subst 23998 22442 265 24012 24013
refl 23975
law 24015
subst 23997 22441 265 24014 24016
subst 23979 23980 23972 23995 24017
spec 20575 265 23961
subst 23971 23975 23972 24018 24019
subst 23971 23972 23784 23973 24020
* 265 208
* 8480 6
= 24023 20573
refl 24022
law 24025
subst 24024 208 265 8545 24026
* 1 6
= 23598 24028
refl 23595
law 24030
subst 24029 208 265 8545 24031
subst 23968 24022 23969 24027 24032
subst 23968 23969 23784 24021 24033
refl 23965
law 24035
subst 23967 23595 23784 24034 24036
* 1 23598
= 23599 24038
refl 23596
law 24040
subst 24039 208 265 8545 24041
subst 23781 23965 23785 24037 24042
subst 23781 23785 23593 23964 24043
refl 23597
law 24045
subst 23780 23596 23593 24044 24046
subst 23602 23762 23603 23779 24047
subst 23602 23603 23594 23761 24048
subst 23601 23597 23594 24049 24046
+ 51 265
+ 51 23782
* 24051 24052
+ 51 8480
+ 51 23786
* 24054 24055
= 24056 1
+ 1 23791
+ 51 24058
+ 24052 24059
+ 5 23793
+ 51 24061
+ 24055 24062
= 24063 1
+ 23782 24059
+ 51 24065
+ 23786 24062
+ 51 24067
= 24068 265
= 24067 1
+ 23579 24059
+ 1 24071
+ 2084 24062
+ 5 24073
= 24074 8
= 24073 1
+ 23579 24058
+ 51 24077
+ 2084 24061
+ 51 24079
= 24080 265
= 24079 1
spec 23815 23791 23816
subst 24082 23809 23591 23820 24083
refl 24078
law 24085
subst 24081 24077 23591 24084 24086
spec 23651 24058 23658
subst 24076 24078 23619 24087 24088
refl 24072
law 24090
subst 24075 24071 23619 24089 24091
spec 23822 24059 23823
subst 24070 24072 23620 24092 24093
subst 24070 23620 23593 23621 24094
refl 24066
law 24096
subst 24069 24065 23593 24095 24097
+ 24055 1
+ 51 23821
= 24099 24100
spec 22318 23782 22319
spec 24101 24059 24102
subst 24064 24066 23594 24098 24103
* 51 24052
* 265 24052
+ 24105 24106
* 51 24055
* 8480 24055
+ 24108 24109
= 24110 1
+ 24052 24106
+ 24055 24109
= 24113 24099
= 24109 1
+ 1 23587
+ 24052 24116
+ 5 23604
+ 24055 24118
= 24119 1
+ 23782 24116
+ 51 24121
+ 23786 24118
+ 51 24123
= 24124 265
= 24123 1
+ 23579 24116
+ 1 24127
+ 2084 24118
+ 5 24129
= 24130 8
spec 23815 23587 23816
refl 24128
law 24133
subst 24131 24127 23791 24132 24134
spec 23822 24116 23823
subst 24126 24128 24058 24135 24136
refl 24122
law 24138
subst 24125 24121 24058 24137 24139
spec 24101 24116 24102
subst 24120 24122 24059 24140 24141
* 1 24052
+ 24105 24143
* 5 24055
+ 24108 24145
= 24146 1
+ 24052 24143
+ 24055 24145
= 24149 24099
= 24145 1
+ 52 23864
+ 8487 23866
= 24153 1
+ 1 23864
+ 5 23866
= 24156 8
refl 24155
law 24158
subst 24157 23864 23587 23873 24159
+ 1 23866
= 24153 24161
refl 24152
law 24163
subst 24162 52 1 20475 24164
subst 24154 24155 24116 24160 24165
spec 20480 23782 20481
subst 24151 24152 24116 24166 24167
refl 24148
law 24169
subst 24150 24143 24116 24168 24170
+ 1 24145
= 24146 24172
= 24108 1
+ 8997 23905
+ 8997 23907
= 24176 1
+ 51 23905
+ 51 23907
= 24179 265
refl 24178
law 24181
subst 24180 23905 23782 23934 24182
= 24176 23938
refl 24175
law 24185
subst 24184 8997 51 8998 24186
subst 24177 24178 24052 24183 24187
spec 22443 23782 22444
subst 24174 24175 24052 24188 24189
refl 24144
law 24191
subst 24173 24105 24052 24190 24192
subst 24147 24148 24117 24171 24193
spec 20575 24052 23961
subst 24115 24144 24117 24194 24195
subst 24115 24117 24059 24142 24196
refl 24112
law 24198
subst 24114 24106 24059 24197 24199
+ 1 24109
= 24110 24201
refl 24107
law 24203
subst 24202 24105 24052 24190 24204
subst 24111 24112 24060 24200 24205
* 24054 1
+ 55 20573
= 24207 24208
spec 20576 265 20577
spec 24209 24052 24210
subst 24057 24107 24060 24206 24211
subst 24057 24060 23594 24104 24212
* 208 1
s 24214
* 24051 24215
* 24054 23584
= 24217 24207
= 23584 1
+ 23782 51
+ 23786 51
= 24221 1
+ 51 23579
+ 1 24223
spec 21809 23579 21811
+ 23579 51
+ 1 24226
+ 2084 51
+ 5 24228
= 24229 8
= 23649 23986
spec 15 23579 3665
spec 24231 51 24232
refl 24227
law 24234
subst 24230 24226 24223 24233 24235
spec 23822 51 23823
subst 24222 24227 24224 24236 24237
subst 24222 24224 24052 24225 24238
s 23782
= 1 24221
+ 23782 0
s 24242
+ 23786 0
s 24244
= 24245 208
add0 23782
law 24247
refl 24243
law 24249
subst 24246 24242 23782 24248 24250
addS 23782 0
law 24252
subst 24222 24243 24240 24251 24253
refl 24220
law 24255
subst 24241 24220 24240 24254 24256
= 23584 208
= 23583 1
* 265 1
* 8480 5
= 24261 1
+ 55 23579
+ 274 2084
= 24264 23986
refl 24263
law 24266
subst 24265 55 1 9888 24267
spec 20575 1 23961
subst 24262 24263 23782 24268 24269
= 23583 64
refl 24214
law 24272
subst 24271 208 265 8545 24273
subst 24259 24260 23782 24270 24274
refl 24215
law 24276
subst 24258 24214 23782 24275 24277
subst 24219 24240 24220 24257 24278
subst 24219 24220 24052 24239 24279
refl 24216
law 24281
subst 24218 24215 24052 24280 24282
* 1 23584
= 23585 24284
s 208
= 733 1
+ 265 51
+ 8480 51
= 24289 1
+ 51 8523
+ 51 8526
= 24292 265
refl 24291
law 24294
subst 24293 8523 265 8525 24295
spec 22317 51 22868
subst 24290 24291 24051 24296 24297
s 265
= 1 24289
+ 265 0
s 24301
+ 8480 0
s 24303
= 24304 208
add0 265
law 24306
refl 24302
law 24308
subst 24305 24301 265 24307 24309
addS 265 0
law 24311
subst 24290 24302 24299 24310 24312
refl 24288
law 24314
subst 24300 24288 24299 24313 24315
= 733 208
refl 24286
law 24318
subst 24317 208 265 8545 24319
subst 24287 24299 24288 24316 24320
subst 24287 24288 24051 24298 24321
* 24286 24215
refl 24323
law 24324
subst 24285 24286 24051 24322 24325
subst 23586 24216 24053 24283 24326
subst 23586 24053 23594 24213 24327
subst 23586 23594 23597 24050 24328
subst 23582 208 5 16189 24329
mp 23575 23576 24330
intro 24331
mp 23572 3665 24332
intro 24333
gen 24334
mp 211 16182 24335
intro 24336
dne 24337
intro 24338
gen 24339
mp 2092 23566 24340
intro 24341
spec 213 1 3665
mp 207 24343 14394
intro 24344
gen 24345
mp 2083 24342 24346
intro 24347
imp 2070 89
all 24349
= 19059 17
imp 24351 89
all 24352
imp 24353 89
imp 24354 89
imp 2320 24355
imp 24356 89
imp 24357 89
all 24358
imp 24359 89
* 208 5
spec 2060 24361 3665
spec 24360 17 24362
imp 2328 89
all 24364
imp 24365 89
spec 24364 1 3665
imp 19066 2328
* 2108 1
+ 24369 5
= 24370 309
imp 24371 89
all 24372
imp 24373 89
imp 24374 89
imp 16887 24375
imp 24376 89
imp 24377 16896
all 24378
= 2063 289
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
imp 299 24384
imp 24385 89
= 289 301
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 299 24391
imp 24392 89
imp 24386 24393
all 24394
all 24395
spec 2074 127 3665
spec 24396 17 24397
spec 24379 5 24398
spec 24368 1 24399
mp 2070 24400 3665
mp 308 24367 24401
intro 24402
mp 24366 3665 24403
intro 24404
gen 24405
mp 24350 24363 24406
intro 24407
dne 24408
gen 24409
gen 24410
gen 24411
mp 2081 24348 24412
intro 24413
mp 2069 3665 19205
intro 24415
dne 24416
mp 299 3665 24417
mp 2067 3665 3665
intro 24419
intro 24420
mp 2069 3665 24421
intro 24422
dne 24423
spec 2187 1 3665
= 1 19218
subst 24426 2063 142 3665 19226
subst 14106 2063 301 19227 24427
mp 302 24425 24428
intro 24429
mp 2189 3665 24430
intro 24431
gen 24432
mp 2066 24424 24433
intro 24434
dne 24435
mp 305 24418 24436
intro 24437
intro 24438
gen 24439
gen 24440
gen 24441
gen 24442
mp 2075 24414 24443
intro 24444
= 2049 183
imp 24446 89
all 24447
imp 24448 89
imp 24449 89
imp 499 24450
imp 24451 89
imp 24452 89
all 24453
imp 24454 89
imp 2059 24455
all 24456
= 16190 0
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
imp 273 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
ind 2059
+ 58 0
= 24469 0
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
imp 2012 24474
imp 24475 89
spec 24465 0 3665
mp 2012 3665 22821
* 208 0
+ 24479 0
= 24480 0
spec 24471 0 3665
* 6 0
+ 24483 0
= 24484 1
mul0 208
law 24486
add0 24479
law 24488
subst 24485 24479 0 24487 24489
mp 24481 24482 24490
intro 24491
mp 24473 24478 24492
intro 24493
mp 24476 24477 24494
intro 24495
mp 24467 24468 24496
+ 367 5
= 24498 333
imp 24499 89
all 24500
imp 24501 89
imp 24502 89
imp 13206 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
mp 2053 3665 3665
intro 24509
intro 24510
mp 2055 3665 24511
intro 24512
dne 24513
+ 19258 5
= 24515 364
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
imp 3692 24520
imp 24521 89
imp 24522 89
all 24523
imp 24524 89
= 6 333
imp 24526 89
= 17099 364
imp 24528 89
all 24529
imp 24530 89
+ 367 183
= 24532 333
imp 24533 89
all 24534
imp 24535 89
imp 24536 89
imp 24531 24537
imp 24538 89
spec 24523 6 3665
imp 22847 89
= 17104 5
imp 24542 89
all 24543
imp 24544 89
imp 24541 24545
imp 11932 24546
spec 225 6 3665
spec 24547 333 24548
mp 18407 24549 3665
mp 24527 24550 3665
mp 24531 3665 24551
+ 2048 6
= 24553 183
spec 24534 1 3665
+ 365 183
= 24556 1
s 2049
s 19248
= 24559 208
refl 24558
law 24561
subst 24560 2049 17 3665 24562
addS 2048 5
law 24564
subst 24557 24558 183 24563 24565
mp 24554 24555 24566
intro 24567
mp 24536 24552 24568
intro 24569
mp 24539 24540 24570
intro 24571
mp 24525 3665 24572
intro 24573
+ 367 0
= 24575 333
imp 24576 89
all 24577
imp 24578 89
imp 24579 89
imp 14055 24580
imp 24581 89
spec 24523 0 3665
spec 2012 127 3665
mp 14055 3665 24584
* 333 208
+ 24586 0
= 24587 183
spec 24577 208 3665
+ 19665 0
= 24590 1
+ 2048 333
= 19510 1
+ 64 1
+ 64 183
= 24594 24595
= 1 183
refl 6
law 24598
subst 24597 6 333 3665 24599
refl 333
law 24601
subst 3293 333 6 24600 24602
+ 58 6
refl 24604
law 24605
subst 24596 6 333 24603 24606
subst 24593 24553 183 24566 24607
mulS 333 1
law 24609
add0 24586
law 24611
subst 24591 24586 24592 24610 24612
subst 24591 24592 183 24608 24613
mp 24588 24589 24614
intro 24615
mp 24579 24585 24616
intro 24617
mp 24582 24583 24618
intro 24619
mp 24525 3665 24620
intro 24621
mp 24527 24574 24622
intro 24623
dne 24624
mp 24525 3665 24625
intro 24626
gen 24627
mp 2052 24514 24628
intro 24629
dne 24630
intro 24631
mp 2055 3665 19401
intro 24633
dne 24634
mp 499 24632 24635
mp 24508 3665 24636
intro 24637
gen 24638
mp 2058 3665 24639
intro 24640
dne 24641
intro 24642
gen 24643
mp 24457 24497 24644
gen 24645
mp 2061 24445 24646
intro 24647
= 8 333
imp 24649 89
all 24650
imp 24651 89
imp 24652 1488
imp 269 24653
all 24654
imp 24655 2037
imp 24656 89
imp 24657 89
imp 269 24658
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
imp 2045 24663
all 24664
imp 2481 1488
imp 269 24666
all 24667
imp 24668 215
imp 24669 89
imp 24670 89
imp 269 24671
imp 24672 89
imp 24673 89
all 24674
imp 24675 89
ind 2045
imp 2481 255
imp 269 24678
all 24679
imp 117 89
imp 24680 24681
imp 24682 89
imp 24683 89
imp 2012 24684
imp 24685 89
spec 24674 208 3665
= 265 0
imp 24688 89
all 24689
imp 24690 89
spec 196 0 3665
spec 14060 1 14061
spec 14059 0 24693
mp 269 24694 3665
mp 2481 24695 3665
mp 24691 24692 24696
intro 24697
dne 24698
intro 24699
intro 24700
gen 24701
mp 24680 3665 24702
mp 117 24703 19041
intro 24704
mp 24683 24478 24705
intro 24706
mp 24686 24687 24707
intro 24708
mp 24676 24677 24709
= 8 364
imp 24711 89
all 24712
imp 24713 89
imp 24714 1488
imp 269 24715
all 24716
imp 2339 89
imp 24717 24718
imp 24719 89
imp 24720 89
imp 269 24721
imp 24722 89
imp 24723 89
all 24724
imp 24725 89
* 5 183
= 265 24727
imp 24728 89
all 24729
imp 24730 89
* 17 333
= 59 24732
imp 24733 89
all 24734
imp 24735 89
imp 24652 24736
imp 269 24737
all 24738
= 128 24727
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
imp 24739 24744
imp 24745 89
imp 24746 89
imp 24731 24747
imp 24748 89
spec 24724 24028 3665
spec 2016 1 3665
spec 2015 6 24751
mp 269 24752 3665
spec 2012 5 3665
mp 14414 24753 24754
mp 24731 3665 24755
imp 24597 89
= 70 163
imp 24758 89
all 24759
imp 24760 89
imp 16062 24761
spec 2027 5 12530
spec 24762 183 24763
imp 1637 729
imp 269 24765
spec 24766 1 3665
mp 269 24767 3665
spec 1948 17 13207
spec 224 183 7929
mp 24652 24770 3665
mp 24757 24771 3665
mp 499 24769 24772
mp 2033 24768 24773
mp 1488 24764 24774
mp 24736 3665 24775
intro 24776
= 64 24727
spec 24734 5 3665
= 8495 24732
subst 1616 1 183 3665 10541
* 1 333
= 2048 24782
spec 66 183 3665
spec 24783 5 24784
subst 24780 183 1 24781 24785
mp 24778 24779 24786
intro 24787
mp 24736 3665 24788
intro 24789
mp 24757 24777 24790
intro 24791
dne 24792
intro 24793
intro 24794
gen 24795
mp 24739 3665 24796
= 8 24727
imp 24798 89
all 24799
imp 24800 89
spec 18208 1 18209
spec 19909 24028 24802
mp 136 24803 3665
spec 1967 1 3665
spec 1966 6 24805
mp 14414 24806 24754
mp 24801 24804 24807
mp 24743 24797 24808
intro 24809
mp 24746 24756 24810
intro 24811
mp 24749 24750 24812
intro 24813
intro 24814
mp 136 3665 3665
intro 24816
intro 24817
mp 2038 3665 24818
intro 24819
dne 24820
mp 136 24815 24821
intro 24822
mp 2036 3665 3665
intro 24824
intro 24825
mp 2038 3665 24826
intro 24827
dne 24828
mp 2036 24823 24829
intro 24830
mp 2039 3665 3665
intro 24832
intro 24833
mp 2041 3665 24834
intro 24835
dne 24836
mp 2039 24831 24837
intro 24838
mp 2041 3665 7920
intro 24840
dne 24841
mp 269 24839 24842
intro 24843
mp 2042 24844 3665
mp 24726 3665 24845
intro 24846
gen 24847
mp 2044 3665 24848
intro 24849
dne 24850
intro 24851
gen 24852
mp 24665 24710 24853
gen 24854
mp 2047 24648 24855
intro 24856
= 1374 413
imp 24858 89
all 24859
imp 24860 89
* 127 64
= 24862 69
spec 24859 64 3665
* 142 9576
= 24865 1
* 397 5
* 1372 17
= 24868 8495
refl 24867
law 24870
subst 24869 397 17 3665 24871
= 1 24868
spec 9515 5 10748
subst 24873 24867 24862 24874 24871
subst 24866 24867 69 24872 24875
mp 24863 24864 24876
intro 24877
mp 24861 3665 24878
intro 24879
gen 24880
mp 2020 3665 24881
intro 24882
dne 24883
intro 24884
gen 24885
gen 24886
gen 24887
mp 2029 24857 24888
intro 24889
+ 8997 1
= 24891 69
imp 24892 89
all 24893
imp 24894 89
= 265 8997
imp 24896 89
all 24897
imp 24898 89
= 24891 5
imp 24900 89
all 24901
imp 24902 89
imp 24903 269
imp 24899 24904
spec 14060 8997 14061
spec 24905 59 24906
= 51 8997
= 51 1
imp 24909 269
spec 125 51 3665
spec 24910 8997 24911
= 1 8997
refl 8997
law 24914
subst 24913 8997 51 8998 24915
mp 24908 24912 24916
mp 24899 24907 24917
= 24891 163
imp 24919 89
all 24920
imp 24921 89
imp 269 24922
imp 408 24923
= 19969 1372
imp 24925 89
all 24926
imp 24927 89
imp 123 24928
imp 2103 24929
all 24930
spec 19984 5 19985
spec 24931 51 24932
spec 24924 1 24933
mp 1341 24934 3665
mp 269 24935 3665
mp 24895 24918 24936
intro 24937
intro 24938
gen 24939
gen 24940
mp 2017 24890 24941
intro 24942
gen 14420
mp 2013 24943 24944
intro 24945
= 51 281
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
imp 279 24951
imp 24952 89
= 51 301
imp 24954 89
all 24955
imp 24956 89
imp 24957 89
imp 299 24958
imp 24959 89
s 10731
+ 24961 1
= 24962 315
imp 24963 89
all 24964
imp 24965 89
+ 320 10731
= 51 24967
imp 24968 89
all 24969
imp 24970 89
imp 24971 89
imp 24966 24972
imp 24973 89
imp 24960 24974
imp 1976 24975
all 24976
all 24977
imp 24953 89
imp 24978 24979
imp 24980 89
imp 24981 89
imp 24953 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
spec 2005 51 3665
s 8997
= 247 24989
imp 24990 89
all 24991
imp 24992 89
* 1 24989
+ 24994 51
= 51 24995
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
imp 24993 25000
imp 25001 89
* 183 51
s 25003
= 7 25004
imp 25005 89
all 25006
imp 25007 89
* 1 25004
+ 25009 5
= 51 25010
imp 25011 89
all 25012
imp 25013 89
imp 25014 89
imp 25008 25015
imp 25016 89
s 9435
+ 25018 1
* 313 51
s 25020
= 25019 25021
imp 25022 89
all 25023
imp 25024 89
* 1 25021
+ 25026 9435
= 51 25027
imp 25028 89
all 25029
imp 25030 89
imp 25031 89
imp 25025 25032
imp 25033 89
imp 25017 25034
imp 1976 25035
all 25036
all 25037
imp 25002 89
imp 25038 25039
imp 25040 89
imp 25041 89
imp 25002 25042
imp 25043 89
spec 24985 51 3665
+ 246 0
= 25046 24989
spec 24991 0 3665
= 25046 1
+ 51 51
= 1 24989
= 24989 1
= 1 25050
= 25050 1
+ 51 0
s 25055
= 25056 208
add0 51
law 25058
refl 25056
law 25060
subst 25057 25055 51 25059 25061
addS 51 0
law 25063
subst 25054 25056 246 25062 25064
refl 25050
law 25066
subst 25053 25050 246 25065 25067
= 24989 208
refl 24989
law 25070
subst 25069 8997 51 8998 25071
subst 25052 246 25050 25068 25072
subst 25051 24989 25050 25073 25071
+ 25050 0
add0 25050
law 25076
= 25046 8529
refl 25046
law 25079
subst 25078 246 25050 25068 25080
subst 25049 25075 25050 25077 25081
subst 25049 25050 24989 25074 25082
mp 25047 25048 25083
intro 25084
mp 24993 3665 25085
* 0 24989
+ 25087 51
= 51 25088
spec 24997 0 3665
= 1 25088
= 25088 1
+ 0 51
spec 3 51 3665
= 25088 8523
= 25087 1
* 0 25050
spec 49 25050 3665
= 25087 48
refl 25087
law 25100
subst 25099 24989 25050 25073 25101
subst 25096 25097 0 25098 25102
refl 25088
law 25104
subst 25095 25087 0 25103 25105
subst 25092 25093 51 25094 25106
subst 25091 25088 51 25107 25105
mp 25089 25090 25108
intro 25109
mp 24999 25086 25110
intro 25111
mp 25002 3665 25112
mp 25038 3665 18463
mp 25002 25114 25112
intro 25115
mp 25041 25113 25116
intro 25117
mp 25044 25045 25118
intro 25119
mp 24987 24988 25120
intro 25121
gen 25122
mp 2008 24946 25123
intro 25124
= 13553 17
imp 25126 89
all 25127
imp 25128 89
= 128 163
imp 25130 89
all 25131
imp 25132 89
= 143 161
imp 25134 89
all 25135
imp 25136 89
= 162 5
imp 25138 89
all 25139
imp 25140 89
imp 25141 2339
imp 25137 25142
spec 18208 70 18209
spec 25143 5 25144
= 143 1372
imp 25146 89
all 25147
imp 25148 89
imp 269 25149
spec 1967 17 3665
spec 25150 1 25151
mp 269 25152 14332
mp 25133 25145 25153
imp 14766 25141
spec 125 70 3665
spec 25155 5 25156
mp 1414 25157 3665
mp 25129 25154 25158
intro 25159
= 163 397
subst 25161 1 0 3665 12512
subst 14766 9853 0 13606 25162
subst 2715 70 0 25163 14779
mp 403 3665 25164
intro 25165
mp 207 25160 25166
mp 132 3665 25167
intro 25168
gen 25169
mp 1416 3665 25170
intro 25171
dne 25172
intro 25173
intro 25174
gen 25175
gen 25176
mp 1972 25125 25177
intro 25178
+ 8489 1
= 25180 69
imp 25181 89
all 25182
imp 25183 89
= 25 8489
imp 25185 89
all 25186
imp 25187 89
= 128 21197
imp 25189 89
all 25190
imp 25191 89
+ 21197 1
= 25193 5
imp 25194 89
all 25195
imp 25196 89
imp 25197 136
imp 25192 25198
spec 19910 8487 19911
spec 25199 59 25200
= 5 8487
spec 19764 8487 19765
= 1 8489
refl 8487
law 25205
subst 25204 8487 5 8504 25206
mp 25202 25203 25207
mp 25188 25201 25208
= 25193 163
imp 25210 89
all 25211
imp 25212 89
imp 269 25213
imp 13096 25214
= 162 1372
imp 25216 89
all 25217
imp 25218 89
imp 123 25219
imp 19958 25220
all 25221
= 13654 163
imp 25223 89
all 25224
imp 25225 89
imp 123 25226
imp 14101 25227
all 25228
all 25229
spec 172 5 3665
spec 25230 5 25231
spec 25222 51 25232
spec 25215 1 25233
mp 13092 25234 13118
mp 269 25235 3665
mp 25184 25209 25236
intro 25237
gen 25238
gen 25239
mp 1968 25179 25240
intro 25241
= 414 309
imp 25243 89
imp 412 25244
imp 25245 89
imp 25246 89
all 25247
imp 25248 89
imp 408 25249
imp 25250 89
imp 404 25251
imp 25252 89
imp 25253 16446
imp 14552 25254
imp 396 25255
all 25256
all 25257
all 25258
imp 1413 89
imp 2146 25260
imp 269 25261
imp 25259 25262
imp 1915 25263
imp 425 16530
imp 401 25265
imp 396 25266
all 25267
all 25268
all 25269
imp 1461 89
imp 1885 25271
imp 269 25272
imp 25270 25273
imp 8660 25274
all 25275
imp 425 4587
imp 401 25277
imp 396 25278
all 25279
all 25280
all 25281
imp 8692 89
imp 1885 25283
imp 269 25284
imp 25282 25285
imp 8687 25286
all 25287
all 25288
spec 1898 127 3665
spec 25289 17 25290
spec 25276 5 25291
spec 25264 1 25292
intro 25293
intro 25294
intro 25295
intro 25296
intro 25297
intro 25298
intro 25299
gen 25300
gen 25301
gen 25302
gen 25303
mp 1961 25242 25304
intro 25305
+ 10823 1
= 25307 8526
imp 25308 89
all 25309
imp 25310 89
= 10878 18
imp 25312 89
all 25313
imp 25314 89
imp 25315 19907
all 25316
spec 181 5 3665
spec 25317 1 25318
spec 179 51 25319
= 184 8526
imp 25321 89
all 25322
imp 25323 89
= 25307 183
imp 25325 89
all 25326
imp 25327 89
+ 10828 1
= 25329 333
imp 25330 89
all 25331
imp 25332 89
= 25329 5
imp 25334 89
all 25335
imp 25336 89
imp 11932 25337
imp 25333 25338
+ 10865 1
= 25340 17
imp 25341 89
all 25342
imp 25343 89
= 25340 5
imp 25345 89
all 25346
imp 25347 89
imp 123 25348
imp 25344 25349
all 25350
spec 140 8526 3665
spec 25351 6 25352
spec 25339 8523 25353
= 8526 6
imp 22850 25337
spec 125 8526 3665
spec 25356 6 25357
subst 24597 6 8480 22861 24599
subst 22850 8480 6 25359 22848
mp 25355 25358 25360
mp 25328 25354 25361
= 7 8526
imp 25363 89
all 25364
imp 25365 89
imp 201 11932
imp 14114 25367
spec 11945 208 11946
spec 25368 8523 25369
mp 188 25370 3665
= 208 8523
imp 8522 201
spec 125 208 3665
spec 25373 8523 25374
subst 8527 8523 265 8525 8543
subst 8522 265 8523 25376 8545
mp 25372 25375 25377
mp 25366 25371 25378
mp 25324 25362 25379
mp 25311 25320 25380
intro 25381
gen 25382
gen 25383
mp 1950 25306 25384
intro 25385
imp 1461 1417
imp 1417 1461
imp 25388 89
imp 25387 25389
imp 25390 89
all 25391
imp 25392 89
imp 269 25393
imp 25394 89
imp 25395 89
all 25396
imp 25397 89
imp 1890 25398
imp 269 25399
imp 4388 89
all 25401
imp 25402 89
imp 1558 25403
imp 269 25404
all 25405
mp 1434 3665 3665
intro 25407
intro 25408
mp 1765 3665 25409
intro 25410
dne 25411
spec 1433 17 25412
spec 25406 5 25413
spec 25400 1 25414
intro 25415
intro 25416
intro 25417
intro 25418
intro 25419
intro 25420
intro 25421
gen 25422
gen 25423
gen 25424
mp 1947 25386 25425
intro 25426
mp 543 3665 3665
intro 25428
intro 25429
mp 665 3665 25430
intro 25431
dne 25432
spec 542 1 25433
intro 25434
intro 25435
intro 25436
intro 25437
intro 25438
intro 25439
intro 25440
gen 25441
mp 1937 25427 25442
intro 25443
imp 132 89
= 236 235
= 235 12859
imp 25447 13272
imp 8120 25448
= 12859 236
imp 25450 2714
imp 19907 25451
all 25452
spec 241 5 3665
spec 25453 17 25454
spec 25449 1 25455
imp 24718 1637
spec 221 17 3665
spec 25457 5 25458
mp 25445 25459 3665
mp 1919 25456 25460
* 127 6
= 1 25462
refl 235
law 25464
subst 25463 235 236 3665 25465
mp 25446 25461 25466
subst 1704 5 17 25467 10722
mp 37 3665 25468
intro 25469
= 12859 235
imp 25471 11308
imp 147 25472
* 142 208
= 25474 236
imp 25475 13872
imp 15720 25476
all 25477
spec 241 17 3665
spec 25478 5 25479
spec 25473 1 25480
mp 132 25481 3665
mp 237 25482 3665
mp 37 3665 25483
intro 25484
mp 25445 25470 25485
intro 25486
dne 25487
intro 25488
gen 25489
gen 25490
gen 25491
mp 245 25444 25492
intro 25493
= 24028 0
= 142 143
= 1 20586
refl 10573
law 25498
subst 25497 10573 127 13603 25499
subst 25496 0 1 12380 25500
subst 11309 128 17 3665 25501
intro 25502
= 24594 0
= 21038 0
imp 25505 206
spec 233 64 3665
spec 25506 1 25507
+ 9576 5
= 25509 1
= 1 24727
mulS 1 5
law 25512
refl 24028
law 25514
subst 25511 24028 24594 25513 25515
subst 25510 24028 0 3665 25516
mp 25504 25508 25517
mp 206 25503 25518
intro 25519
+ 25462 24028
+ 25462 0
= 25521 25522
+ 1 24727
= 25524 8529
= 24727 0
imp 25525 25526
+ 1 24732
= 25528 13
= 24732 5
imp 25529 25530
all 25531
spec 46 24028 3665
spec 25532 0 25533
spec 25527 25462 25534
* 142 183
+ 25536 24727
= 25537 1
* 128 6
* 10877 183
= 25540 1
* 127 183
= 25542 1
+ 25536 0
= 1 25544
add0 25462
law 25546
refl 25522
law 25548
subst 25545 25522 25462 25547 25549
= 1 25536
refl 25462
law 25552
subst 25551 25462 8476 3665 25553
subst 25543 25462 25522 25550 25554
* 1 183
= 25540 25556
refl 25539
law 25558
subst 25557 128 17 3665 25559
subst 25541 8476 25522 25555 25560
+ 9435 127
+ 64 25562
+ 1 25563
= 1 25540
* 10824 8480
+ 5 142
* 25567 10797
= 25568 1
+ 1 64
+ 25570 25562
+ 23091 1
+ 5 21038
= 25572 25573
spec 22 64 20375
spec 25574 25562 25575
* 1 8480
* 127 8480
+ 25577 25578
* 5 10797
* 142 10797
+ 25580 25581
= 25582 1
+ 25570 25578
+ 23091 25581
= 25585 25572
= 25581 1
+ 127 9435
spec 9542 9435 9543
+ 21197 163
+ 12456 161
= 25591 1
+ 127 163
+ 142 161
= 25594 143
refl 25593
law 25596
subst 25595 163 9435 12895 25597
= 25591 23375
spec 53 127 3665
refl 25590
law 25601
subst 25599 21197 127 25600 25602
subst 25592 25593 25588 25598 25603
* 142 265
+ 12456 1374
= 25605 25606
spec 23161 51 23162
spec 25607 5 25608
subst 25587 25590 25588 25604 25609
subst 25587 25588 25562 25589 25610
refl 25584
law 25612
subst 25586 25578 25562 25611 25613
+ 1 25581
= 25582 25615
= 25580 1
+ 52 64
+ 8487 9576
+ 1 9576
= 25619 25620
refl 25618
law 25622
subst 25621 52 1 20475 25623
spec 20480 5 20481
subst 25617 25618 25570 25624 25625
refl 25579
law 25627
subst 25616 25577 25570 25626 25628
subst 25583 25584 25571 25614 25629
* 25567 1
+ 59 1374
= 25631 25632
spec 79 127 20491
spec 25633 8480 25634
subst 25569 25579 25571 25630 25635
subst 25569 25571 25564 25576 25636
* 10824 6
* 25567 183
= 25639 25631
refl 25638
law 25641
subst 25640 6 8480 22861 25642
spec 9542 1 9543
subst 25557 128 10824 25644 25559
subst 25541 25638 25566 25643 25645
subst 25541 25566 25564 25637 25646
subst 25565 25539 25564 25647 25559
+ 25562 25570
+ 2827 142
+ 25650 23091
= 25651 1
+ 64 127
+ 1 25653
+ 9435 25654
+ 9576 142
+ 5 25656
+ 2827 25657
= 25658 1
+ 9435 25653
+ 1 25660
+ 2827 25656
+ 5 25662
= 25663 8
+ 2827 21038
+ 9576 22303
= 25665 25666
spec 23267 64 23268
spec 25667 127 25668
refl 25661
law 25670
subst 25664 25660 25563 25669 25671
spec 23267 1 23268
spec 22305 25653 25673
subst 25659 25661 25564 25672 25674
+ 127 25570
+ 9435 25676
+ 142 23091
+ 2827 25678
= 25679 22303
= 25678 1
+ 127 64
+ 1 25682
+ 142 9576
+ 5 25684
= 25685 8
spec 9542 64 9543
refl 25683
law 25688
subst 25686 25682 25653 25687 25689
spec 10860 64 20815
subst 25681 25683 25654 25690 25691
refl 25677
law 25693
subst 25680 25676 25654 25692 25694
+ 25650 1
+ 2827 143
= 25696 25697
+ 2416 5
+ 25699 1
= 25700 23264
all 25701
spec 23 9435 3665
spec 25702 127 25703
spec 25698 25570 25704
subst 25652 25677 25655 25695 25705
subst 25652 25655 25564 25675 25706
+ 25562 24028
+ 25650 24727
= 25709 25696
= 24727 1
= 24727 59
subst 25712 6 8480 22861 25515
subst 25711 25577 25570 25626 25713
refl 25708
law 25715
subst 25710 24028 25570 25714 25716
= 25537 25524
= 25536 1
= 25536 1374
subst 25720 6 8480 22861 25553
subst 25719 25578 25562 25611 25721
refl 25521
law 25723
subst 25718 25462 25562 25722 25724
subst 25538 25708 25649 25717 25725
subst 25538 25649 25564 25707 25726
subst 25538 25564 25539 25648 25727
subst 25538 25539 25522 25561 25728
mp 25523 25535 25729
mp 25495 25520 25730
mp 11308 3665 25731
intro 25732
gen 25733
mp 131 3665 25734
intro 25735
dne 25736
intro 25737
intro 25738
gen 25739
gen 25740
gen 25741
mp 242 25494 25742
intro 25743
+ 5 208
= 25745 0
= 208 0
imp 25746 25747
imp 232 25748
all 25749
= 8529 0
imp 25751 14374
ind 232
mp 25752 25753 14389
= 9 0
nz 8
law 25756
s 18
= 25758 1
+ 17 6
= 1 25760
addS 5 1
law 25762
refl 25745
law 25764
subst 25761 25745 9 25763 25765
subst 25759 25745 0 3665 25766
mp 25755 25757 25767
intro 25768
dne 25769
intro 25770
intro 25771
gen 25772
mp 25750 25754 25773
gen 25774
mp 234 25744 25775
intro 25776
spec 11945 1 11946
spec 13220 5 25778
spec 17372 1 17373
mp 123 25780 3665
mp 202 25781 3665
mp 201 25779 25782
mp 219 25783 3665
mp 18444 18445 25784
intro 25785
dne 25786
intro 25787
intro 25788
gen 25789
gen 25790
mp 230 25777 25791
intro 25792
mp 207 24343 3665
= 769 127
imp 25795 89
all 25796
imp 25797 89
spec 25796 1 3665
+ 364 5
= 25800 1
= 1 148
refl 150
law 25803
subst 25802 150 17 3665 25804
subst 390 17 150 25805 11318
= 25800 143
+ 51 10824
+ 127 208
+ 142 6
= 1 25810
= 25810 1
+ 142 8480
= 25813 1
+ 51 10877
= 25815 265
refl 10856
law 25817
subst 25816 128 10824 25644 25818
+ 142 265
+ 51 143
= 25820 25821
spec 20807 51 20808
spec 25822 1 25823
subst 25814 10856 25808 25819 25824
= 25810 143
refl 25809
law 25827
subst 25826 208 265 8545 25828
subst 25812 10855 25808 25825 25829
subst 25811 25809 25808 25830 25828
+ 10799 1
+ 10853 5
= 25833 1
+ 10853 1
= 25835 25821
spec 22318 127 22319
spec 25836 1 25837
subst 25834 10856 25808 25819 25838
= 25800 13
refl 334
law 25841
subst 25840 333 10799 21356 25842
subst 25801 25832 25808 25839 25843
subst 25801 25808 25809 25831 25844
subst 25807 208 5 16189 25845
subst 25801 150 17 25806 25846
mp 13215 25799 25847
intro 25848
mp 25798 3665 25849
intro 25850
gen 25851
mp 211 25794 25852
intro 25853
dne 25854
mp 13218 3665 25855
intro 25856
= 127 128
subst 25858 0 1 12380 10579
subst 1638 25 5 3665 25859
mp 37 3665 25860
intro 25861
dne 25862
mp 13218 3665 25863
intro 25864
mp 207 25857 25865
intro 25866
dne 25867
mp 13218 3665 25868
intro 25869
gen 25870
mp 122 3665 25871
intro 25872
dne 25873
intro 25874
intro 25875
gen 25876
gen 25877
mp 226 25793 25878
intro 25879
imp 201 89
= 8 183
imp 25882 89
all 25883
imp 25884 89
imp 25881 25885
all 25886
imp 221 25887
all 25888
imp 112 89
imp 25890 2481
all 25891
ind 221
mp 112 3665 14327
intro 25894
dne 25895
intro 25896
gen 25897
mp 25892 25893 25898
spec 190 1 3665
spec 189 17 25900
spec 25457 1 3665
imp 2339 14081
spec 190 17 3665
spec 25903 1 25904
mp 136 25905 3665
subst 11942 208 5 16189 25906
mp 13218 3665 25907
intro 25908
mp 2037 25902 25909
mp 2033 25901 25910
subst 24714 208 5 16189 25911
mp 13127 3665 25912
intro 25913
gen 25914
mp 211 25794 25915
intro 25916
dne 25917
mp 25885 3665 25918
intro 25919
spec 112 6 3665
subst 24652 0 1 12380 25921
mp 25885 3665 25922
intro 25923
mp 207 25920 25924
intro 25925
dne 25926
intro 25927
gen 25928
intro 25929
gen 25930
mp 25889 25899 25931
mp 222 25880 25932
intro 25933
imp 25747 89
= 6 208
imp 25936 89
all 25937
imp 25938 89
imp 25935 25939
imp 213 25940
all 25941
imp 14374 89
= 0 208
imp 25944 89
all 25945
imp 25946 89
imp 25943 25947
ind 213
mp 14374 3665 13244
intro 25950
dne 25951
intro 25952
mp 25948 25949 25953
= 208 208
spec 25937 1 3665
refl 208
law 25957
mp 25955 25956 25958
intro 25959
intro 25960
intro 25961
gen 25962
mp 25942 25954 25963
mp 214 25934 25964
intro 25965
mp 201 25779 3665
spec 125 1 3665
spec 124 5 25968
subst 1704 5 1 3665 10722
mp 1616 25969 25970
mp 219 25967 25971
mp 18444 18445 25972
intro 25973
intro 25974
gen 25975
gen 25976
mp 205 25966 25977
intro 25978
nz 1
law 25980
= 25745 8531
+ 1 6
= 25983 8529
= 6 0
imp 25984 25985
+ 1 183
= 25987 13
= 183 5
imp 25988 25989
all 25990
spec 46 208 3665
spec 25991 0 25992
spec 25986 5 25993
= 25760 1
= 1 10572
refl 8531
law 25997
subst 25996 8531 5 14782 25998
subst 22832 5 8531 25999 3665
+ 17 8480
= 26001 1
+ 17 265
= 26003 22841
spec 20655 51 20656
spec 26004 1 26005
subst 26002 21808 22829 22839 26006
= 25760 25
subst 26008 208 265 8545 25765
subst 25995 21807 22829 26007 26009
subst 25995 22829 7 22866 26010
subst 25995 7 8531 26000 26011
mp 25982 25994 26012
mp 25747 25981 26013
mp 89 3665 26014
intro 26015
gen 26016
mp 194 3665 26017
intro 26018
dne 26019
intro 26020
gen 26021
mp 197 25979 26022
intro 26023
spec 14112 1 3665
+ 333 5
= 26026 208
= 1 150
refl 25
law 26029
subst 26028 25 5 3665 26030
subst 1704 5 25 26031 10722
= 26026 1
+ 51 42
s 25
s 150
= 1 26036
= 26036 1
+ 42 51
+ 15202 51
= 26040 1
+ 1 10797
spec 21809 17 21811
+ 1 10823
+ 5 10828
= 26045 8
refl 26044
law 26047
subst 26046 10823 10797 10827 26048
+ 15202 1
= 26050 20653
spec 22 17 20375
spec 26051 51 26052
subst 26041 26044 26042 26049 26053
subst 26041 26042 26034 26043 26054
s 42
= 1 26040
+ 42 0
s 26058
+ 15202 0
s 26060
= 26061 208
add0 42
law 26063
refl 26059
law 26065
subst 26062 26058 42 26064 26066
addS 42 0
law 26068
subst 26041 26059 26056 26067 26069
refl 26039
law 26071
subst 26057 26039 26056 26070 26072
= 26036 208
refl 26035
law 26075
subst 26074 25 42 15237 26076
subst 26038 26056 26039 26073 26077
subst 26038 26039 26034 26055 26078
subst 26037 26035 26034 26079 26076
+ 10799 5
= 26081 1
+ 51 150
= 26083 265
refl 22841
law 26085
subst 26084 25 42 15237 26086
= 25832 10856
spec 22318 17 22319
spec 26088 1 26089
subst 26082 22841 26034 26087 26090
= 26026 13
refl 184
law 26093
subst 26092 183 10797 10843 26094
subst 26033 22840 26034 26091 26095
subst 26033 26034 26035 26080 26096
subst 26027 25 5 26032 26097
mp 185 26025 26098
intro 26099
mp 14114 3665 26100
intro 26101
gen 26102
mp 122 3665 26103
intro 26104
dne 26105
intro 26106
gen 26107
gen 26108
mp 191 26024 26109
intro 26110
spec 145 1 3665
+ 128 5
= 26113 18
= 10878 128
= 10877 127
imp 26115 26116
= 17915 8
= 17914 5
imp 26118 26119
all 26120
spec 40 128 3665
spec 26121 17 26122
spec 26117 5 26123
+ 10877 17
= 26125 1
+ 1 15202
+ 148 5
= 1 26128
= 26128 1
+ 10792 5
= 26131 1
+ 5 10824
spec 32 127 20671
+ 17 10877
= 26135 25
refl 20653
law 26137
subst 26136 128 10824 25644 26138
+ 10792 1
+ 17 143
= 26140 26141
spec 20334 127 20335
spec 26142 1 26143
subst 26132 20653 26133 26139 26144
subst 26132 26133 26127 26134 26145
= 26128 13
refl 174
law 26148
subst 26147 150 15202 15519 26149
subst 26130 26050 26127 26146 26150
subst 26129 174 26127 26151 26149
+ 10824 5
+ 25567 17
= 26154 1
+ 1 150
+ 5 148
= 26157 8
refl 26156
law 26159
subst 26158 150 15202 15519 26160
+ 25567 1
= 26162 10859
spec 22 127 20375
spec 26163 5 26164
subst 26155 26156 26127 26161 26165
= 26125 42
refl 26113
law 26168
subst 26167 128 10824 25644 26169
subst 26126 26153 26127 26166 26170
subst 26126 26127 174 26152 26171
subst 26126 174 18 3665 26172
mp 26114 26124 26173
mp 129 26112 26174
intro 26175
mp 147 3665 26176
intro 26177
gen 26178
mp 177 3665 26179
intro 26180
dne 26181
intro 26182
gen 26183
gen 26184
gen 26185
mp 182 26111 26186
intro 26187
+ 3005 1
= 26189 161
imp 26190 89
all 26191
imp 26192 89
+ 1567 1
= 26194 3005
imp 26195 89
all 26196
imp 26197 89
+ 9435 1374
+ 3005 26199
= 26200 161
spec 26196 26199 3665
+ 2827 64
+ 1567 26203
= 26204 2952
= 1 20226
refl 2198
law 26207
subst 26206 2198 142 3665 26208
subst 1662 142 2198 26209 14233
* 20226 5
+ 2827 26211
+ 1567 26212
* 20226 1
= 26213 26214
= 1 10877
refl 128
law 26217
subst 26216 128 17 3665 26218
subst 390 17 128 26219 11318
= 26213 1
+ 9435 2416
+ 5320 26222
+ 64 26223
* 2198 128
* 20226 10877
= 1 26226
= 26226 1
+ 5 335
* 26229 10824
+ 17 309
* 26231 25567
= 26232 1
+ 64 9435
+ 5320 2416
+ 26234 26235
+ 9576 2827
+ 310 1823
+ 26237 26238
= 26239 1
+ 9435 26235
+ 64 26241
+ 2827 26238
+ 9576 26243
= 26244 21038
+ 2827 9526
+ 310 22303
= 26246 26247
spec 23267 5320 23268
spec 26248 2416 26249
refl 26242
law 26251
subst 26245 26241 26223 26250 26252
+ 26237 1
= 26254 25666
spec 21144 9435 21145
spec 26255 26235 26256
subst 26240 26242 26224 26253 26257
* 5 10824
* 335 10824
+ 26259 26260
* 17 25567
* 309 25567
+ 26262 26263
= 26264 1
+ 26234 26260
+ 26237 26263
= 26267 26254
= 26263 1
+ 577 3005
+ 1860 1567
= 26271 1
+ 5320 3005
+ 310 1567
= 26274 9526
spec 5322 127 5323
refl 26273
law 26277
subst 26275 3005 2416 26276 26278
+ 1 1567
= 26271 26280
refl 26270
law 26282
subst 26281 577 5320 5324 26283
subst 26272 26273 26235 26279 26284
* 309 8
+ 1860 1123
= 26286 26287
spec 15992 1 15993
spec 26288 127 26289
subst 26269 26270 26235 26285 26290
refl 26266
law 26292
subst 26268 26260 26235 26291 26293
+ 1 26263
= 26264 26295
= 26262 1
+ 59 9435
+ 69 2827
= 26299 23113
refl 26298
law 26301
subst 26300 59 64 8498 26302
spec 8515 1 8516
spec 72 127 26304
subst 26297 26298 26234 26303 26305
refl 26261
law 26307
subst 26296 26259 26234 26306 26308
subst 26265 26266 26236 26294 26309
* 26231 1
+ 70 1123
= 26311 26312
* 150 1
+ 397 59
= 26314 26315
all 26316
spec 80 5 3665
spec 26317 335 26318
spec 26313 10824 26319
subst 26233 26261 26236 26310 26320
subst 26233 26236 26224 26258 26321
* 26229 128
* 26231 10877
= 26324 26311
refl 26323
law 26326
subst 26325 128 10824 25644 26327
* 1 10877
= 26226 26329
spec 15306 5 15307
refl 26225
law 26332
subst 26330 2198 26229 26331 26333
subst 26228 26323 26230 26328 26334
subst 26228 26230 26224 26322 26335
subst 26227 26225 26224 26336 26333
+ 5320 9435
+ 64 26338
+ 2416 26339
+ 310 2827
+ 9576 26341
+ 1823 26342
= 26343 1
+ 2416 26338
+ 64 26345
+ 1823 26341
+ 9576 26347
= 26348 21038
= 26347 1
+ 2416 9435
+ 5320 26351
+ 1823 2827
+ 310 26353
= 26354 9526
+ 1823 1
+ 1 1823
= 26356 26357
spec 15 2416 3665
spec 26358 9435 26359
refl 26352
law 26361
subst 26355 26351 26222 26360 26362
+ 1823 9526
+ 310 26356
= 26364 26365
+ 3434 8
+ 3434 1
+ 5 26368
= 26367 26369
all 26370
spec 34 2416 3665
spec 26371 5320 26372
spec 26366 9435 26373
subst 26350 26352 26223 26363 26374
refl 26346
law 26376
subst 26349 26345 26223 26375 26377
+ 1823 21038
+ 9576 26356
= 26379 26380
spec 26371 64 26372
spec 26381 26338 26382
subst 26344 26346 26224 26378 26383
* 2198 1
+ 9435 26385
+ 2416 26386
+ 1823 26212
= 26388 26356
= 26212 1
+ 64 5320
+ 9435 26391
+ 9576 310
+ 2827 26393
= 26394 1
+ 9435 5320
+ 64 26396
+ 2827 310
+ 9576 26398
= 26399 21038
spec 23114 5320 23115
refl 26397
law 26402
subst 26400 26396 26338 26401 26403
spec 25667 5320 25668
subst 26395 26397 26339 26404 26405
= 26212 22303
= 26211 1
* 26229 1
* 26231 5
= 26410 1
+ 59 577
+ 69 1860
= 26413 1
+ 64 577
+ 9576 1860
= 26416 21038
refl 26415
law 26418
subst 26417 577 5320 5324 26419
= 26413 15961
refl 26412
law 26422
subst 26421 59 64 8498 26423
subst 26414 26415 26391 26420 26424
spec 26313 1 26319
subst 26411 26412 26391 26425 26426
= 26211 64
refl 26385
law 26429
subst 26428 2198 26229 26331 26430
subst 26408 26409 26391 26427 26431
refl 26386
law 26433
subst 26407 26385 26391 26432 26434
subst 26390 26392 26339 26406 26435
refl 26387
law 26437
subst 26389 26386 26339 26436 26438
+ 1 26212
= 26213 26440
+ 3005 26386
refl 26442
law 26443
subst 26441 3005 2416 26276 26444
subst 26221 26387 26340 26439 26445
subst 26221 26340 26224 26384 26446
subst 26221 26224 26225 26337 26447
subst 26215 128 17 26220 26448
subst 26205 2198 142 26210 26449
mp 26201 26202 26450
intro 26451
mp 26198 3665 26452
intro 26453
gen 26454
mp 131 3665 26455
intro 26456
dne 26457
mp 26193 3665 26458
intro 26459
gen 26460
mp 146 3665 26461
intro 26462
dne 26463
intro 26464
intro 26465
gen 26466
gen 26467
gen 26468
gen 26469
mp 173 26188 26470
intro 26471
+ 10789 1
= 26473 148
imp 26474 89
all 26475
imp 26476 89
+ 3008 1
= 26478 10789
imp 26479 89
all 26480
imp 26481 89
+ 10789 8
= 26483 148
spec 26480 8 3665
+ 3008 18
= 26486 10824
+ 20226 1
= 26486 26488
= 26486 1
+ 5 10850
+ 1 26491
+ 2198 128
+ 20226 10877
= 1 26494
= 26494 1
+ 26229 10824
+ 26231 25567
= 26498 1
+ 1 10850
+ 5 26500
spec 32 10850 20671
+ 335 10824
+ 5 26503
+ 309 25567
+ 17 26505
= 26506 25
= 26505 1
+ 1 10789
+ 5 3008
= 26510 8
spec 15306 127 15307
refl 26509
law 26513
subst 26511 10789 10850 26512 26514
+ 289 8
+ 5 11915
= 26516 26517
all 26518
spec 34 335 3665
spec 26519 1 26520
spec 10815 127 26521
subst 26508 26509 26500 26515 26522
refl 26504
law 26524
subst 26507 26503 26500 26523 26525
+ 26231 1
+ 17 10813
= 26527 26528
spec 20334 335 20335
spec 26529 10824 26530
subst 26499 26504 26501 26526 26531
subst 26499 26501 26492 26502 26532
+ 26229 128
+ 26231 10877
= 26535 26527
refl 26534
law 26537
subst 26536 128 10824 25644 26538
+ 1 10877
= 26494 26540
refl 26493
law 26542
subst 26541 2198 26229 26331 26543
subst 26496 26534 26497 26539 26544
subst 26496 26497 26492 26533 26545
subst 26495 26493 26492 26546 26543
+ 10850 13
+ 142 309
+ 26549 15645
= 26550 1
+ 1 26229
+ 127 26552
+ 5 26231
+ 142 26554
= 26555 1
+ 127 26229
+ 1 26557
+ 142 26231
+ 5 26559
= 26560 8
+ 142 25
= 26562 26141
spec 20807 5 20808
spec 26563 335 26564
refl 26558
law 26566
subst 26561 26557 26491 26565 26567
spec 10860 26229 20815
subst 26556 26558 26492 26568 26569
+ 335 13
+ 127 26571
+ 309 15645
+ 142 26573
= 26574 143
= 26573 1
+ 1 2198
+ 5 20226
= 26578 8
refl 26577
law 26580
subst 26579 2198 26229 26331 26581
spec 10815 5 26521
subst 26576 26577 26552 26582 26583
refl 26572
law 26585
subst 26575 26571 26552 26584 26586
+ 26549 1
+ 142 10813
= 26588 26589
= 15712 20804
all 26591
spec 23 127 3665
spec 26592 335 26593
spec 26590 13 26594
subst 26551 26572 26553 26587 26595
subst 26551 26553 26492 26570 26596
+ 10850 8
+ 26549 18
= 26599 26588
refl 26598
law 26601
subst 26600 8 13 15667 26602
+ 1 18
= 26486 26604
refl 26483
law 26606
subst 26605 10789 10850 26512 26607
subst 26490 26598 26548 26603 26608
subst 26490 26548 26492 26597 26609
subst 26490 26492 26493 26547 26610
subst 26489 128 17 26220 26611
subst 26487 2198 142 26210 26612
mp 26484 26485 26613
intro 26614
mp 26482 3665 26615
intro 26616
gen 26617
mp 131 3665 26618
intro 26619
dne 26620
mp 26477 3665 26621
intro 26622
gen 26623
mp 146 3665 26624
intro 26625
dne 26626
intro 26627
intro 26628
gen 26629
gen 26630
gen 26631
gen 26632
mp 160 26472 26633
intro 26634
= 10858 17
spec 14099 8 3665
+ 335 18
= 26638 1
= 26638 13
= 1 17914
subst 26641 10877 127 3665 18044
refl 127
law 26643
subst 1263 127 10877 26642 26644
+ 1 25567
+ 17914 5
= 1 26647
= 26647 1
+ 18212 5
= 26650 1
+ 5 9541
spec 32 142 20671
+ 17 2198
= 26654 25
spec 9614 1 9615
refl 10859
law 26657
subst 26655 143 9541 26656 26658
+ 18212 1
+ 17 9612
= 26660 26661
spec 20334 142 20335
spec 26662 1 26663
subst 26651 10859 26652 26659 26664
subst 26651 26652 26646 26653 26665
= 26647 13
spec 9614 5 9615
refl 10878
law 26669
subst 26667 10877 25567 26668 26670
subst 26649 26162 26646 26666 26671
subst 26648 10878 26646 26672 26670
+ 142 13
+ 335 15645
= 26675 1
+ 5 17914
= 26677 8
refl 26540
law 26679
subst 26678 10877 25567 26668 26680
spec 10816 1 10817
spec 20806 5 26682
subst 26676 26540 26646 26681 26683
= 26638 9612
refl 10858
law 26686
subst 26685 8 13 15667 26687
subst 26639 26674 26646 26684 26688
subst 26639 26646 10878 26673 26689
subst 26640 10877 127 26645 26690
subst 26639 128 17 26220 26691
mp 26636 26637 26692
intro 26693
mp 14101 3665 26694
intro 26695
gen 26696
mp 131 3665 26697
intro 26698
dne 26699
mp 19907 3665 26700
intro 26701
gen 26702
mp 131 3665 26703
intro 26704
dne 26705
intro 26706
intro 26707
gen 26708
gen 26709
gen 26710
mp 141 26635 26711
intro 26712
= 8531 1
spec 121 0 3665
= 10572 1
subst 26716 5 1 3665 14782
mp 26714 26715 26717
intro 26718
intro 26719
gen 26720
gen 26721
mp 126 26713 26722
intro 26723
= 8523 208
spec 115 51 3665
subst 258 208 265 8545 25958
subst 8528 265 208 26727 8525
mp 26725 26726 26728
intro 26729
gen 26730
mp 118 26724 26731
intro 26732
spec 110 1 3665
mp 3 26734 13799
intro 26735
gen 26736
mp 113 26733 26737
intro 26738
= 8529 1
spec 105 0 3665
mp 26740 26741 8535
intro 26742
gen 26743
mp 108 26739 26744
intro 26745
= 8407 0
spec 100 0 3665
mp 26747 26748 8411
intro 26749
gen 26750
mp 103 26746 26751
intro 26752
spec 95 1 3665
mp 56 26754 9888
intro 26755
gen 26756
mp 98 26753 26757
intro 26758
spec 90 51 3665
mp 53 26760 20475
intro 26761
gen 26762
mp 93 26759 26763
intro 26764
* 69 208
* 17 236
= 26766 26767
imp 84 26768
all 26769
* 59 0
* 5 8407
= 26771 26772
ind 84
* 69 0
= 26775 1
= 9853 70
refl 8408
law 26778
subst 26777 0 8407 8414 26779
= 1 9853
mul0 5
law 26782
subst 26781 8408 0 26783 26779
subst 5262 8408 26772 26780 26784
mul0 59
law 26786
subst 26776 0 26772 26785 26787
mp 26773 26774 26788
* 413 6
= 26790 1
+ 82 69
* 413 5
+ 26793 413
= 26794 1
+ 83 69
+ 23508 413
= 26797 1
* 17 8472
* 127 8473
= 26800 397
mulS 5 1
law 26802
subst 8477 236 8472 26803 8547
refl 26799
law 26805
subst 26801 8472 236 26804 26806
= 1 26800
* 127 2494
+ 23508 397
= 26809 26810
spec 9533 59 9534
spec 26811 5 26812
subst 26808 26799 26796 26813 26806
subst 26798 26799 26767 26807 26814
= 26794 22645
refl 26792
law 26817
subst 26816 82 83 3665 26818
subst 26795 26796 26767 26815 26819
mulS 69 1
law 26821
subst 26791 26792 26767 26820 26822
intro 26823
gen 26824
mp 26770 26789 26825
gen 26826
gen 26827
mp 87 26765 26828
intro 26829
* 15677 5
= 26831 1
* 1 18
* 5 15677
= 26834 1
+ 8495 64
+ 9435 9576
= 26837 1
+ 70 64
+ 163 9576
= 26840 13553
spec 66 1 3665
spec 65 5 26842
refl 26839
law 26844
subst 26841 64 59 26843 26845
= 26837 25620
spec 65 17 26842
refl 26836
law 26849
subst 26847 8495 70 26848 26850
subst 26838 26839 77 26846 26851
* 5 128
+ 9435 59
= 26853 26854
spec 73 17 20467
spec 26855 5 26856
subst 26835 26836 77 26852 26857
* 15677 1
* 1 15677
= 26859 26860
spec 66 18 3665
spec 26861 1 26862
subst 26832 26833 77 26858 26863
gen 26864
gen 26865
gen 26866
mp 81 26830 26867
intro 26868
* 17 25745
+ 69 235
= 26870 26871
imp 72 26872
all 26873
* 5 8529
+ 59 8408
= 26875 26876
ind 72
* 17 8531
= 26879 1
= 69 1
+ 59 0
+ 69 0
= 26883 2494
refl 26882
law 26885
subst 26884 0 8408 26784 26886
= 1 26883
add0 59
law 26889
subst 26888 26882 59 26890 26886
subst 26881 26882 26876 26887 26891
= 26879 70
refl 26875
law 26894
subst 26893 8529 1 8535 26895
subst 26880 59 26876 26892 26896
mp 26877 26878 26897
* 127 25760
= 26899 1
* 17 9
* 127 25758
= 26902 1
+ 68 17
* 127 18
+ 26905 127
= 26906 1
+ 71 17
+ 413 163
+ 26909 127
= 26910 1
+ 70 17
+ 69 26912
+ 163 127
+ 413 26914
= 26915 414
mulS 17 1
law 26917
subst 25463 235 26912 26918 25465
refl 26913
law 26920
subst 26916 26912 235 26919 26921
+ 26909 1
+ 413 13553
= 26923 26924
+ 13853 1
+ 2699 8
= 26926 26927
all 26928
spec 23 69 3665
spec 26929 70 26930
spec 26925 17 26931
subst 26911 26913 26871 26922 26932
= 26906 10824
refl 26904
law 26935
subst 26934 68 71 3665 26936
subst 26907 26908 26871 26933 26937
mulS 17 8
law 26939
subst 26903 26904 26871 26938 26940
= 26899 397
refl 26870
law 26943
subst 26942 25745 9 25763 26944
subst 26900 26901 26871 26941 26945
intro 26946
gen 26947
mp 26874 26898 26948
gen 26949
gen 26950
mp 75 26869 26951
intro 26952
= 236 24361
imp 65 26954
all 26955
= 8407 48
ind 65
= 8408 1
subst 12400 48 0 12398 12402
subst 26959 0 48 26960 8411
mp 26957 26958 26961
* 6 17
= 1 26963
spec 62 1 3665
spec 61 5 26965
refl 24361
law 26967
subst 26964 24361 8475 26966 26968
subst 8551 59 64 3665 8553
subst 8474 8475 24361 26969 26970
subst 8478 8472 24361 26971 26803
intro 26972
gen 26973
mp 26956 26962 26974
gen 26975
mp 67 26953 26976
intro 26977
* 6 208
+ 236 208
= 26979 26980
imp 61 26981
all 26982
+ 8407 0
= 24479 26984
ind 61
= 24483 1
+ 8408 0
= 1 26988
add0 8407
law 26990
refl 26984
law 26992
subst 26989 26984 8407 26991 26993
subst 5262 8407 26984 26994 8414
subst 26987 0 26984 26995 24487
mp 26985 26986 26996
* 183 6
= 26998 1
+ 14127 183
= 27000 1
+ 60 6
+ 69 5
+ 27003 183
= 27004 1
+ 60 5
s 27006
+ 27003 17
s 27008
= 27009 1
+ 8472 1
s 27011
+ 8473 5
s 27013
= 27014 1
+ 8472 208
+ 8473 6
= 27017 25983
refl 27016
law 27019
subst 27018 8472 236 26804 27020
= 1 27017
addS 8472 1
law 27023
subst 27022 27016 27012 27024 27020
subst 27015 27016 26980 27021 27025
= 27009 208
+ 27003 1
+ 2494 5
= 27028 27029
+ 2168 1
+ 414 5
= 27031 27032
all 27033
spec 29 59 3665
spec 27034 1 27035
spec 27030 5 27036
refl 27007
law 27038
subst 27027 27006 27011 27037 27039
subst 27010 27012 26980 27026 27040
addS 60 5
law 27042
subst 27005 27007 26980 27041 27043
= 27000 25987
subst 27045 58 60 3665 24606
subst 27001 27002 26980 27044 27046
mulS 6 1
law 27048
subst 26999 24604 26980 27047 27049
intro 27050
gen 27051
mp 26983 26997 27052
gen 27053
mp 63 26978 27054
intro 27055
* 51 208
= 27057 208
imp 56 27058
all 27059
* 51 0
= 27061 0
ind 56
mul0 51
law 27064
mp 27062 27063 27065
* 51 6
= 27067 1
+ 55 51
+ 274 51
= 27070 1
+ 55 0
s 27072
+ 274 0
s 27074
= 27075 1
s 55
= 275 208
refl 27077
law 27079
subst 27078 55 1 3665 27080
= 27075 208
add0 55
law 27083
refl 27073
law 27085
subst 27082 27072 55 27084 27086
subst 27076 27077 208 27081 27087
addS 55 0
law 27089
subst 27071 27073 208 27088 27090
mulS 51 1
law 27092
subst 27068 27069 208 27091 27093
intro 27094
gen 27095
mp 27060 27066 27096
mp 57 27056 27097
intro 27098
= 8487 1
+ 8407 1
+ 8408 5
= 27102 1
= 27102 13
refl 27101
law 27105
subst 27104 8407 0 8411 27106
subst 27103 2 1 13799 27107
mulS 1 0
law 27109
subst 27100 27101 1 27108 27110
gen 27111
mp 54 27099 27112
intro 27113
* 0 208
= 27115 0
imp 49 27116
all 27117
* 0 0
= 27119 0
ind 49
mul0 0
law 27122
mp 27120 27121 27123
* 0 6
= 27125 1
+ 48 0
+ 12399 0
= 27128 1
add0 48
law 27130
subst 27129 48 0 3665 27131
mulS 0 1
law 27133
subst 27126 27127 0 27132 27134
intro 27135
gen 27136
mp 27118 27124 27137
mp 50 27114 27138
intro 27139
= 128 25
imp 27141 11308
= 143 8
imp 27143 13872
all 27144
spec 40 17 3665
spec 27145 5 27146
spec 27142 1 27147
= 150 1
= 15202 1
spec 14 5 8524
subst 27150 13 8 27151 3665
subst 27149 42 8 27152 15237
mp 36 27148 27153
intro 27154
gen 27155
gen 27156
gen 27157
mp 47 27140 27158
intro 27159
+ 17 208
= 27161 25745
imp 27162 37
imp 38 27163
all 27164
= 8531 8529
imp 27166 119
ind 38
subst 26716 8529 1 8535 3665
subst 2715 8531 1 27169 25999
intro 27170
mp 27167 27168 27171
= 26035 9
inj 25 8
law 27174
+ 127 6
= 27176 1
subst 27177 25745 9 25763 3665
= 1 27176
addS 17 1
law 27180
refl 27161
law 27182
subst 27179 27161 26035 27181 27183
subst 26038 27161 9 27178 27184
mp 27173 27175 27185
mp 36 3665 27186
intro 27187
intro 27188
gen 27189
mp 27165 27172 27190
gen 27191
gen 27192
mp 41 27160 27193
intro 27194
+ 127 18
= 27196 1
+ 15677 5
= 27198 1
+ 15645 1
+ 15765 1
= 27201 21065
spec 20334 17 20335
spec 27202 1 27203
= 27198 13
spec 10825 5 10826
refl 19
law 27207
subst 27205 18 15645 27206 27208
subst 27199 27200 31 27204 27209
= 1 27198
+ 15677 1
= 27212 21064
spec 10880 5 10881
spec 27213 1 27214
subst 27211 19 20 27215 27208
subst 27197 19 31 27210 27216
gen 27217
gen 27218
gen 27219
mp 35 27195 27220
intro 27221
+ 17 13
+ 150 17
= 1 27224
spec 10880 1 10881
spec 20333 5 27226
refl 26
law 27228
subst 27225 26 27223 27227 27229
= 27196 128
refl 20
law 27232
subst 27231 8 13 15667 27233
subst 27197 27223 26 27230 27234
subst 27199 20 26 27235 27215
gen 27236
gen 27237
gen 27238
mp 30 27222 27239
intro 27240
+ 18 208
+ 17 25745
= 27242 27243
imp 21 27244
all 27245
+ 8 0
+ 5 8529
= 27247 27248
ind 21
+ 18 0
= 27251 1
= 18 25
= 1 8531
refl 8529
law 27255
subst 27254 8529 1 8535 27256
refl 8
law 27258
subst 27253 1 8529 27257 27259
add0 8
law 27261
subst 27252 8 27248 27260 27262
mp 27249 27250 27263
+ 15677 6
= 27265 1
s 19
s 27198
= 27268 1
s 20
s 27196
= 27271 1
+ 17 9
+ 127 25758
= 27274 128
refl 27273
law 27276
subst 27275 9 25745 25766 27277
= 1 27274
addS 17 8
law 27280
subst 27279 27273 27270 27281 27277
subst 27272 27273 27243 27278 27282
= 27268 208
refl 27267
law 27285
subst 27284 19 20 3665 27286
subst 27269 27270 27243 27283 27287
addS 18 1
law 27289
subst 27266 27267 27243 27288 27290
intro 27291
gen 27292
mp 27246 27264 27293
gen 27294
gen 27295
mp 24 27241 27296
intro 27297
= 25745 22824
imp 14 27299
all 27300
= 8529 2
ind 14
= 1 15702
refl 2
law 27305
subst 27304 2 1 13799 27306
subst 26714 1 2 27307 8535
mp 27302 27303 27308
s 13
= 1 22827
spec 11 1 3665
spec 10 5 27312
subst 27311 22824 27310 27313 22872
= 25758 208
refl 9
law 27316
subst 27315 8 13 3665 27317
subst 25759 27310 22824 27314 27318
subst 25995 9 22824 27319 25763
intro 27320
gen 27321
mp 27301 27309 27322
gen 27323
mp 16 27298 27324
intro 27325
+ 6 208
s 25745
= 27327 27328
imp 10 27329
all 27330
+ 208 0
= 27332 8530
ind 10
+ 6 0
= 27335 1
subst 25936 1 8529 27257 25958
add0 208
law 27338
subst 27336 208 8530 27337 27339
mp 27333 27334 27340
+ 183 6
= 27342 1
s 7
s 22830
= 27345 1
s 9
s 25758
= 27348 208
refl 27347
law 27350
subst 27349 9 25745 25766 27351
= 27345 208
refl 27344
law 27354
subst 27353 7 9 3665 27355
subst 27346 27347 27328 27352 27356
addS 6 1
law 27358
subst 27343 27344 27328 27357 27359
intro 27360
gen 27361
mp 27331 27341 27362
gen 27363
mp 12 27326 27364
intro 27365
+ 0 208
= 27367 208
imp 3 27368
all 27369
+ 0 0
= 27371 0
ind 3
add0 0
law 27374
mp 27372 27373 27375
+ 0 6
= 27377 1
s 2
s 15702
= 27380 208
refl 27379
law 27382
subst 27381 2 1 3665 27383
addS 0 1
law 27385
subst 27378 27379 208 27384 27386
intro 27387
gen 27388
mp 27370 27376 27389
mp 4 27366 27390"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
