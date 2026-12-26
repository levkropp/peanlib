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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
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
* 5 3
v n3
= 27 28
imp 29 7
all 30
imp 31 7
imp 32 7
+ 1 3
* 1 11
s 35
= 34 36
imp 37 7
all 38
imp 39 7
v n2
* 3 36
+ 42 0
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
s 41
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 51 28
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 11
= 5 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n8
= 12 75
imp 76 7
all 77
imp 78 7
= 12 28
imp 80 7
all 81
imp 82 7
imp 83 18
imp 79 84
all 85
s 58
+ 87 3
s 51
* 89 28
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 58
= 5 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 86 104
imp 86 7
= 59 91
imp 107 7
all 108
imp 109 7
+ 96 11
= 5 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 110 116
imp 117 7
imp 106 118
imp 119 7
imp 105 120
imp 121 7
imp 74 122
imp 57 123
all 124
all 125
s 5
+ 127 3
s 13
* 129 11
s 130
= 128 131
imp 132 7
all 133
imp 134 7
* 3 131
+ 136 5
= 41 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
imp 144 7
imp 126 145
imp 146 7
imp 147 7
imp 50 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
s 3
= 157 28
* 75 53
= 52 159
imp 160 7
all 161
imp 162 7
v n9
* 164 75
= 12 165
imp 166 7
all 167
imp 168 7
imp 169 84
all 170
imp 171 104
imp 171 7
imp 173 118
imp 174 7
imp 172 175
imp 176 7
imp 74 177
imp 163 178
all 179
all 180
* 28 5
s 182
+ 183 3
v n6
* 185 13
s 186
* 187 11
s 188
= 184 189
imp 190 7
all 191
imp 192 7
* 3 189
+ 194 182
= 41 195
imp 196 7
all 197
imp 198 7
imp 199 7
imp 193 200
imp 201 7
imp 202 7
imp 181 203
imp 204 7
imp 205 7
imp 50 206
imp 207 7
imp 208 7
all 209
imp 210 7
imp 211 7
all 212
imp 213 7
imp 158 214
imp 156 215
imp 33 216
imp 26 217
all 218
all 219
all 220
all 221
* 41 3
= 223 11
imp 224 7
all 225
imp 226 7
= 52 185
imp 228 7
all 229
imp 230 7
imp 231 123
all 232
all 233
s 28
+ 235 3
* 127 11
s 237
= 236 238
imp 239 7
all 240
imp 241 7
* 3 238
+ 243 28
= 41 244
imp 245 7
all 246
imp 247 7
imp 248 7
imp 242 249
imp 250 7
imp 251 7
imp 234 252
imp 253 7
imp 254 7
imp 50 255
imp 256 7
imp 257 7
all 258
imp 259 7
imp 260 7
all 261
imp 262 7
imp 231 178
all 264
all 265
imp 266 252
imp 267 7
imp 268 7
imp 50 269
imp 270 7
imp 271 7
all 272
imp 273 7
imp 274 7
all 275
imp 276 7
imp 263 277
all 278
all 279
imp 227 280
all 281
all 282
= 12 53
imp 284 7
all 285
imp 286 7
imp 287 84
all 288
imp 289 104
imp 289 7
imp 291 118
imp 292 7
imp 290 293
imp 294 7
imp 74 295
imp 231 296
all 297
all 298
imp 299 252
imp 300 7
imp 301 7
imp 50 302
imp 303 7
imp 304 7
all 305
imp 306 7
imp 307 7
all 308
imp 309 7
* 13 53
= 52 311
imp 312 7
all 313
imp 314 7
imp 315 123
all 316
all 317
* 28 13
s 319
* 320 11
s 321
= 184 322
imp 323 7
all 324
imp 325 7
* 3 322
+ 327 182
= 41 328
imp 329 7
all 330
imp 331 7
imp 332 7
imp 326 333
imp 334 7
imp 335 7
imp 318 336
imp 337 7
imp 338 7
imp 50 339
imp 340 7
imp 341 7
all 342
imp 343 7
imp 344 7
all 345
imp 346 7
all 347
imp 310 348
all 349
all 350
= 4 58
imp 352 7
all 353
imp 354 7
= 12 51
imp 356 7
all 357
imp 358 7
= 3 58
imp 19 360
imp 359 361
all 362
imp 363 7
imp 355 364
imp 365 7
= 4 36
imp 367 7
all 368
imp 369 7
+ 42 1
= 41 371
imp 372 7
all 373
imp 374 7
imp 375 7
imp 370 376
imp 377 7
s 75
* 11 379
s 380
+ 381 3
= 382 91
imp 383 7
all 384
imp 385 7
+ 96 380
= 5 387
imp 388 7
all 389
imp 390 7
imp 391 7
imp 386 392
imp 393 7
imp 74 394
imp 57 395
all 396
all 397
imp 398 145
imp 399 7
imp 400 7
imp 378 401
imp 402 7
imp 403 7
all 404
imp 405 7
imp 406 7
all 407
imp 408 7
s 53
= 52 410
imp 411 7
all 412
imp 413 7
imp 414 395
all 415
all 416
s 129
* 418 11
s 419
= 236 420
imp 421 7
all 422
imp 423 7
* 3 420
+ 425 28
= 41 426
imp 427 7
all 428
imp 429 7
imp 430 7
imp 424 431
imp 432 7
imp 433 7
imp 417 434
imp 435 7
imp 436 7
imp 378 437
imp 438 7
imp 439 7
all 440
imp 441 7
imp 442 7
all 443
imp 444 7
= 52 13
imp 446 7
all 447
imp 448 7
= 12 185
imp 450 7
all 451
imp 452 7
imp 453 84
all 454
imp 455 104
imp 455 7
imp 457 118
imp 458 7
imp 456 459
imp 460 7
imp 74 461
imp 449 462
all 463
all 464
* 5 185
s 466
+ 467 3
* 235 11
s 469
= 468 470
imp 471 7
all 472
imp 473 7
* 3 470
+ 475 466
= 41 476
imp 477 7
all 478
imp 479 7
imp 480 7
imp 474 481
imp 482 7
imp 483 7
imp 465 484
imp 485 7
imp 486 7
imp 50 487
imp 488 7
imp 489 7
all 490
imp 491 7
imp 492 7
all 493
imp 494 7
imp 445 495
imp 409 496
all 497
all 498
all 499
imp 366 500
all 501
imp 351 502
imp 283 503
imp 222 504"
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
* 51 5
s 348
= 347 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 51
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 174 0
imp 363 89
all 364
imp 365 89
v n6
* 5 367
s 368
+ 369 1
s 173
* 371 117
s 372
= 370 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 368
= 132 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 297 386
imp 366 387
all 388
all 389
+ 251 1
= 391 349
imp 392 89
all 393
imp 394 89
+ 354 117
= 17 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 395 401
imp 402 89
imp 403 89
imp 390 404
imp 405 89
imp 406 89
imp 362 407
imp 408 89
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
= 1 51
imp 415 416
all 417
all 418
+ 51 1
= 420 6
imp 421 89
all 422
imp 423 89
all 424
= 269 17
imp 426 89
all 427
imp 428 89
imp 429 89
imp 268 430
imp 431 89
imp 432 89
all 433
imp 434 89
all 435
all 436
imp 306 297
all 438
all 439
all 440
all 441
imp 297 89
all 443
imp 444 89
all 445
all 446
all 447
s 367
= 174 449
imp 450 89
all 451
imp 452 89
v n7
* 5 454
s 455
+ 456 1
= 457 373
imp 458 89
all 459
imp 460 89
+ 378 455
= 132 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 461 467
imp 468 89
imp 297 469
imp 453 470
all 471
all 472
s 228
* 474 5
s 475
= 391 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 117
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 473 490
imp 491 89
imp 492 89
imp 362 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
= 174 454
imp 502 89
all 503
imp 504 89
v n8
* 5 506
s 507
+ 508 1
= 509 373
imp 510 89
all 511
imp 512 89
+ 378 507
= 132 514
imp 515 89
all 516
imp 517 89
imp 518 89
imp 513 519
imp 520 89
imp 297 521
imp 505 522
all 523
all 524
* 231 5
s 526
= 391 527
imp 528 89
all 529
imp 530 89
* 1 527
+ 532 117
= 17 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
imp 540 89
imp 525 541
imp 542 89
imp 543 89
imp 362 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
* 1 117
= 5 553
imp 554 89
imp 552 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 501 560
all 561
all 562
all 563
= 229 527
imp 565 89
all 566
imp 567 89
+ 532 132
= 17 569
imp 570 89
all 571
imp 572 89
imp 573 89
imp 568 574
imp 575 89
imp 576 89
imp 525 577
imp 578 89
imp 579 89
imp 362 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 552 109
imp 588 589
all 590
all 591
all 592
all 593
= 420 17
imp 595 89
all 596
imp 597 89
= 420 5
imp 599 89
all 600
imp 601 89
= 420 69
imp 603 89
all 604
imp 605 89
imp 602 606
imp 598 607
all 608
all 609
* 117 1
= 611 17
imp 612 89
all 613
imp 614 89
= 611 69
imp 616 89
all 617
imp 618 89
imp 615 619
all 620
all 621
all 622
imp 178 113
all 624
all 625
= 25 69
imp 627 89
all 628
imp 629 89
imp 602 630
all 631
all 632
= 8 117
imp 634 89
all 635
imp 636 89
= 59 17
imp 638 89
all 639
imp 640 89
imp 637 641
imp 602 642
all 643
imp 126 89
imp 644 645
imp 646 89
imp 647 89
imp 602 648
imp 649 89
imp 650 89
all 651
imp 652 89
all 653
all 654
imp 602 202
all 656
* 5 5
* 5 658
s 659
= 58 660
imp 661 89
all 662
imp 663 89
imp 602 664
all 665
* 117 17
* 667 59
* 153 70
= 668 669
all 670
all 671
all 672
all 673
= 420 132
imp 675 89
all 676
imp 677 89
= 8 132
imp 679 89
all 680
imp 681 89
= 59 230
imp 683 89
all 684
imp 685 89
imp 682 686
imp 602 687
all 688
= 25 117
imp 690 89
all 691
imp 692 89
* 173 230
s 694
* 695 5
* 251 230
s 697
* 698 1
s 699
= 696 700
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 224 707
imp 693 708
imp 689 709
imp 678 710
all 711
all 712
all 713
all 714
s 70
* 5 716
+ 717 1
* 17 718
s 719
s 69
* 721 716
= 720 722
all 723
all 724
all 725
= 59 117
imp 727 89
all 728
imp 729 89
imp 209 730
imp 602 731
all 732
= 7 117
imp 734 89
all 735
imp 736 89
* 6 132
s 738
* 739 1
* 313 17
s 741
= 740 742
imp 743 89
all 744
imp 745 89
imp 737 746
all 747
imp 748 89
all 749
imp 750 89
imp 733 751
imp 598 752
all 753
all 754
s 256
+ 667 5
* 756 757
+ 17 758
* 1 757
+ 760 17
* 761 251
+ 762 5
= 759 763
all 764
all 765
all 766
all 767
* 313 1
= 769 5
imp 770 89
all 771
imp 772 89
+ 230 5
= 774 319
imp 775 89
all 776
imp 777 89
imp 778 89
imp 317 779
imp 780 89
imp 773 781
imp 326 782
all 783
all 784
all 785
all 786
all 787
= 420 117
imp 789 89
all 790
imp 791 89
= 59 132
imp 793 89
all 794
imp 795 89
imp 637 796
imp 602 797
all 798
= 5 319
imp 800 89
all 801
imp 802 89
imp 803 89
imp 317 804
imp 805 89
= 174 230
imp 807 89
all 808
imp 809 89
* 173 367
s 811
= 7 812
imp 813 89
all 814
imp 815 89
* 1 812
+ 817 5
= 454 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 816 823
imp 824 89
= 117 818
imp 826 89
all 827
imp 828 89
imp 829 89
imp 816 830
imp 831 89
imp 825 832
imp 810 833
all 834
all 835
imp 836 89
imp 806 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 637 842
imp 799 843
imp 792 844
all 845
all 846
all 847
all 848
imp 297 682
all 850
all 851
all 852
all 853
= 133 5
imp 855 89
all 856
imp 857 89
* 173 132
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 117 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
imp 825 873
imp 810 874
all 875
all 876
imp 877 89
all 878
imp 879 89
imp 858 880
imp 644 881
imp 602 882
all 883
all 884
all 885
all 886
s 236
= 391 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 117
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
= 174 367
imp 902 89
all 903
imp 904 89
* 173 454
s 906
= 7 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 5
= 506 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
imp 920 297
imp 905 921
all 922
all 923
imp 924 89
imp 901 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
all 933
all 934
all 935
all 936
* 173 506
s 938
= 7 939
imp 940 89
all 941
imp 942 89
v n9
* 1 939
+ 945 5
= 944 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 943 951
imp 952 89
imp 953 825
imp 810 954
all 955
all 956
= 174 117
imp 958 89
all 959
imp 960 89
= 230 866
imp 962 89
all 963
imp 964 89
imp 965 89
imp 864 966
imp 967 89
imp 968 825
imp 961 969
imp 957 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
imp 905 470
all 979
all 980
imp 901 89
imp 981 982
imp 983 89
imp 984 89
imp 362 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
* 117 230
s 994
+ 995 1
= 996 476
imp 997 89
all 998
imp 999 89
+ 481 994
= 17 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 1000 1006
imp 1007 89
imp 1008 89
imp 473 1009
imp 1010 89
imp 1011 89
imp 362 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 993 1020
all 1021
all 1022
all 1023
* 5 230
s 1025
+ 1026 1
= 1027 373
imp 1028 89
all 1029
imp 1030 89
+ 378 1025
= 132 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 297 1039
imp 366 1040
all 1041
all 1042
imp 362 89
imp 1043 1044
imp 1045 89
imp 1046 89
imp 362 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
all 1055
= 174 51
imp 1057 89
all 1058
imp 1059 89
imp 1060 1040
all 1061
all 1062
* 346 5
s 1064
= 391 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 117
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
imp 1078 89
imp 1063 1079
imp 1080 89
imp 1081 89
imp 362 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
all 1090
= 347 132
imp 1092 89
all 1093
imp 1094 89
imp 416 89
= 1 132
imp 1096 1097
imp 686 1098
all 1099
imp 1100 89
imp 1095 1101
imp 1102 89
* 132 1
= 1104 117
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
= 420 349
imp 1110 89
all 1111
imp 1112 89
+ 354 0
= 17 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1113 1119
imp 1120 89
= 59 506
imp 1122 89
all 1123
imp 1124 89
imp 730 416
imp 1125 1126
all 1127
s 6
+ 1129 1
= 1130 373
imp 1131 89
all 1132
imp 1133 89
+ 378 6
= 132 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1134 1140
imp 1141 89
imp 1128 1142
imp 1128 89
= 7 373
imp 1145 89
all 1146
imp 1147 89
+ 378 5
= 132 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
imp 1144 1156
imp 1157 89
imp 1143 1158
imp 1159 89
imp 297 1160
imp 505 1161
all 1162
all 1163
imp 1164 577
imp 1165 89
imp 1166 89
imp 1121 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
= 198 117
* 506 454
= 174 1177
imp 1178 89
all 1179
imp 1180 89
* 944 506
= 59 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 1126
all 1187
imp 1188 1142
imp 1188 89
imp 1190 1156
imp 1191 89
imp 1189 1192
imp 1193 89
imp 297 1194
imp 1181 1195
all 1196
all 1197
* 117 132
s 1199
+ 1200 1
* 367 230
s 1202
* 1203 5
s 1204
= 1201 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 1199
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 89
imp 1198 1219
imp 1220 89
imp 1221 89
imp 1121 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1176 1230
imp 1175 1231
imp 1109 1232
imp 1103 1233
all 1234
all 1235
all 1236
all 1237
= 70 5
imp 1239 89
all 1240
imp 1241 89
imp 905 1161
all 1243
all 1244
imp 1245 982
imp 1246 89
imp 1247 89
imp 1121 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 905 1195
all 1257
all 1258
imp 1259 982
imp 1260 89
imp 1261 89
imp 1121 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1256 1270
all 1271
all 1272
imp 1242 1273
all 1274
all 1275
= 59 454
imp 1277 89
all 1278
imp 1279 89
imp 1280 1126
all 1281
imp 1282 1142
imp 1282 89
imp 1284 1156
imp 1285 89
imp 1283 1286
imp 1287 89
imp 297 1288
imp 905 1289
all 1290
all 1291
imp 1292 982
imp 1293 89
imp 1294 89
imp 1121 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
* 230 454
= 174 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 1161
all 1309
all 1310
* 995 5
s 1312
= 1201 1313
imp 1314 89
all 1315
imp 1316 89
* 1 1313
+ 1318 1199
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1317 1324
imp 1325 89
imp 1326 89
imp 1311 1327
imp 1328 89
imp 1329 89
imp 1121 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
all 1338
imp 1303 1339
all 1340
all 1341
imp 1342 1234
imp 1276 1343
imp 1238 1344
all 1345
all 1346
all 1347
all 1348
imp 197 113
imp 1242 1350
all 1351
all 1352
= 48 5
imp 1354 89
all 1355
imp 1356 89
imp 1357 196
all 1358
imp 641 109
imp 1242 1360
all 1361
all 1362
= 59 51
imp 1364 89
all 1365
imp 1366 89
imp 1367 416
all 1368
= 347 5
imp 1370 89
all 1371
imp 1372 89
= 1 5
imp 1096 1374
imp 641 1375
all 1376
imp 1377 89
imp 1373 1378
imp 1379 89
imp 1367 89
imp 1380 1381
all 1382
imp 796 1126
all 1384
imp 453 1161
all 1386
all 1387
s 251
+ 1389 1
= 1390 476
imp 1391 89
all 1392
imp 1393 89
+ 481 251
= 17 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 1402 89
imp 1388 1403
imp 1404 89
imp 1405 89
imp 1121 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1385 1414
imp 1256 1415
all 1416
all 1417
all 1418
= 59 367
imp 1420 89
all 1421
imp 1422 89
imp 1423 1126
all 1424
imp 1425 1142
imp 1425 89
imp 1427 1156
imp 1428 89
imp 1426 1429
imp 1430 89
imp 297 1431
imp 366 1432
all 1433
all 1434
imp 1121 89
imp 1435 1436
imp 1437 89
imp 1438 89
imp 1121 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
all 1447
imp 641 416
imp 1367 1449
all 1450
imp 89 89
imp 1451 1452
imp 1452 1451
imp 1454 89
imp 1453 1455
imp 1456 89
all 1457
imp 1342 1274
imp 1276 1459
imp 1238 1460
all 1461
all 1462
imp 1342 1340
imp 1276 1464
imp 1238 1465
all 1466
all 1467
= 347 6
imp 1469 89
all 1470
imp 1471 89
= 59 173
imp 1473 89
all 1474
imp 1475 89
= 1 6
imp 1096 1477
imp 1476 1478
all 1479
imp 1480 89
imp 1472 1481
imp 1482 89
s 506
* 5 1484
s 1485
+ 1486 1
= 1487 373
imp 1488 89
all 1489
imp 1490 89
+ 378 1485
= 132 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 297 1499
imp 505 1500
all 1501
all 1502
imp 1503 577
imp 1504 89
imp 1505 89
imp 362 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
s 454
= 174 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 1500
all 1520
all 1521
s 231
* 1523 5
s 1524
= 391 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 117
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1538 89
imp 1522 1539
imp 1540 89
imp 1541 89
imp 362 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 810 1432
all 1551
all 1552
* 132 367
s 1554
+ 1555 1
* 251 5
s 1557
= 1556 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 1554
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
imp 1571 89
imp 1553 1572
imp 1573 89
imp 1574 89
imp 1121 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1550 1583
imp 1514 1584
all 1585
all 1586
all 1587
imp 1483 1588
imp 1342 1589
imp 1276 1590
imp 1238 1591
all 1592
hyp
spec 1592 1 1594
mp 1238 1595 1594
mp 1276 1596 1594
mp 1342 1597 1594
gen 1598
intro 1599
intro 1600
intro 1601
intro 1602
= 229 1525
imp 1604 89
all 1605
imp 1606 89
+ 1530 132
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 1615 89
imp 1522 1616
imp 1617 89
imp 1618 89
imp 362 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
s 1515
= 174 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 1500
all 1633
all 1634
s 1523
* 1636 5
s 1637
= 391 1638
imp 1639 89
all 1640
imp 1641 89
* 1 1638
+ 1643 117
= 17 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1642 1649
imp 1650 89
imp 1651 89
imp 1635 1652
imp 1653 89
imp 1654 89
imp 362 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 1583
imp 1627 1664
all 1665
all 1666
imp 1587 1667
all 1668
* 5 1515
s 1670
+ 1671 1
= 1672 373
imp 1673 89
all 1674
imp 1675 89
+ 378 1670
= 132 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 297 1684
imp 366 1685
all 1686
all 1687
= 229 349
imp 1689 89
all 1690
imp 1691 89
+ 354 132
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 89
imp 1688 1701
imp 1702 89
imp 1703 89
imp 362 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1060 1685
all 1713
all 1714
imp 1715 1079
imp 1716 89
imp 1717 89
imp 362 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
* 132 230
s 1727
+ 1728 1
= 1729 1558
imp 1730 89
all 1731
imp 1732 89
+ 1563 1727
= 17 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1733 1739
imp 1740 89
imp 1741 89
imp 1553 1742
imp 1743 89
imp 1744 89
imp 1121 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1726 1753
imp 1712 1754
all 1755
all 1756
ind 1587
= 5 51
= 1 173
* 5 17
* 17 117
= 1 1762
= 553 117
= 1 17
refl 5
law 1766
subst 1765 5 51 1594 1767
spec 56 17 1594
subst 1764 51 5 1768 1769
refl 1761
law 1771
subst 1763 1761 17 1770 1772
+ 449 1
= 1774 1558
imp 1775 89
all 1776
imp 1777 89
+ 1563 367
= 17 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1778 1784
imp 1785 89
imp 1786 89
imp 1553 1787
imp 1788 89
imp 1789 89
imp 1121 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
refl 1
law 1799
subst 1374 1 173 1594 1800
* 173 51
* 251 51
= 1803 1
+ 51 17
= 1 251
= 251 1
+ 17 51
+ 1 117
= 118 1809
spec 15 17 1594
spec 1810 51 1811
+ 117 51
= 1 1813
= 1813 1
+ 17 0
s 1816
+ 117 0
s 1818
= 1819 198
add0 17
law 1821
refl 1817
law 1823
subst 1820 1816 17 1822 1824
addS 17 0
law 1826
subst 1815 1817 173 1825 1827
refl 1808
law 1829
subst 1814 1808 173 1828 1830
subst 1807 1808 1805 1812 1831
refl 173
law 1833
subst 1806 173 1805 1832 1834
* 1805 51
+ 51 117
* 1837 51
= 1838 1
* 51 51
* 17 51
+ 1840 1841
* 117 51
+ 1840 1843
= 1844 1
+ 51 1841
+ 51 1843
= 1847 420
spec 53 17 1594
refl 1846
law 1850
subst 1848 1841 17 1849 1851
+ 1 1843
= 1844 1853
spec 56 51 1594
refl 1842
law 1856
subst 1854 1840 51 1855 1857
subst 1845 1846 1805 1852 1858
* 1837 1
+ 55 611
= 1860 1861
+ 51 5
* 1863 1
+ 55 59
= 1864 1865
all 1866
spec 80 51 1594
spec 1867 17 1868
spec 1862 51 1869
subst 1839 1842 1805 1859 1870
= 1803 52
refl 1802
law 1873
subst 1872 173 1805 1832 1874
subst 1804 1836 1805 1871 1875
subst 1804 1805 173 1835 1876
* 1484 51
= 174 1878
imp 1879 89
all 1880
imp 1881 89
s 944
* 1883 51
= 59 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 1126
all 1889
imp 1890 1142
imp 1890 89
imp 1892 1156
imp 1893 89
imp 1891 1894
imp 1895 89
imp 297 1896
imp 1882 1897
all 1898
all 1899
* 449 51
s 1901
* 1902 5
s 1903
= 391 1904
imp 1905 89
all 1906
imp 1907 89
* 1 1904
+ 1909 117
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
imp 1917 89
imp 1900 1918
imp 1919 89
imp 1920 89
imp 1121 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
= 173 173
imp 1367 1126
all 1931
imp 1932 1142
imp 1932 89
imp 1934 1156
imp 1935 89
imp 1933 1936
imp 1937 89
imp 297 1938
imp 1060 1939
all 1940
all 1941
= 347 1065
imp 1943 89
all 1944
imp 1945 89
+ 1070 51
= 17 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 1954 89
imp 1942 1955
imp 1956 89
imp 1957 89
imp 1121 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
= 256 51
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
= 347 251
imp 1972 89
all 1973
imp 1974 89
= 59 228
imp 1976 89
all 1977
imp 1978 89
imp 1096 1806
imp 1979 1980
all 1981
imp 1982 89
imp 1975 1983
imp 1984 89
= 347 228
imp 1986 89
all 1987
imp 1988 89
= 59 231
imp 1990 89
all 1991
imp 1992 89
= 1 228
imp 1096 1994
imp 1993 1995
all 1996
imp 1997 89
imp 1989 1998
imp 1999 89
= 239 51
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
= 198 251
s 1843
+ 2007 1
= 2008 1904
imp 2009 89
all 2010
imp 2011 89
+ 1909 1843
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 2020 89
imp 1900 2021
imp 2022 89
imp 2023 89
imp 1121 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2006 2032
imp 1966 2033
imp 2005 2034
imp 2000 2035
imp 1342 2036
imp 1276 2037
imp 1238 2038
= 347 231
imp 2040 89
all 2041
imp 2042 89
= 59 449
imp 2044 89
all 2045
imp 2046 89
= 1 231
imp 1096 2048
imp 2047 2049
all 2050
imp 2051 89
imp 2043 2052
imp 2053 89
* 231 1
= 2055 51
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
= 229 1065
imp 2061 89
all 2062
imp 2063 89
+ 1070 132
= 17 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 2072 89
imp 1942 2073
imp 2074 89
imp 2075 89
imp 1121 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
= 198 228
= 174 1884
imp 2086 89
all 2087
imp 2088 89
v n10
s 2090
* 2091 51
= 59 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 1126
all 2097
imp 2098 1142
imp 2098 89
imp 2100 1156
imp 2101 89
imp 2099 2102
imp 2103 89
imp 297 2104
imp 2089 2105
all 2106
all 2107
* 1515 51
s 2109
* 2110 5
s 2111
= 1201 2112
imp 2113 89
all 2114
imp 2115 89
* 1 2112
+ 2117 1199
= 17 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2116 2123
imp 2124 89
imp 2125 89
imp 2108 2126
imp 2127 89
imp 2128 89
imp 1121 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2085 2137
imp 2084 2138
imp 2060 2139
imp 2054 2140
imp 1342 2141
imp 1276 2142
imp 1238 2143
all 2144
= 347 449
imp 2146 89
all 2147
imp 2148 89
= 59 1515
imp 2150 89
all 2151
imp 2152 89
= 1 449
imp 1096 2154
imp 2153 2155
all 2156
imp 2157 89
imp 2149 2158
imp 2159 89
* 449 1
= 2161 117
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
= 198 231
* 2091 454
= 174 2168
imp 2169 89
all 2170
imp 2171 89
v n11
s 2173
* 2174 506
= 59 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 1126
all 2180
imp 2181 1142
imp 2181 89
imp 2183 1156
imp 2184 89
imp 2182 2185
imp 2186 89
imp 297 2187
imp 2172 2188
all 2189
all 2190
* 1484 230
s 2192
* 2193 5
s 2194
= 1201 2195
imp 2196 89
all 2197
imp 2198 89
* 1 2195
+ 2200 1199
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
imp 2208 89
imp 2191 2209
imp 2210 89
imp 2211 89
imp 1121 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2167 2220
imp 1175 2221
imp 2166 2222
imp 2160 2223
imp 1342 2224
imp 1276 2225
imp 1238 2226
all 2227
all 2228
spec 1348 173 1594
spec 2229 51 2230
spec 2145 51 2231
spec 2039 17 2232
mp 1238 2233 1594
mp 1276 2234 1594
mp 1342 2235 1594
mp 1985 2236 1594
spec 1382 173 1594
mp 1985 2238 1594
mp 1971 2237 2239
= 59 0
imp 2241 89
all 2242
imp 2243 89
imp 2244 416
imp 1367 2245
all 2246
imp 366 1939
all 2248
all 2249
imp 2250 1436
imp 2251 89
imp 2252 89
imp 1121 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2250 404
imp 2262 89
imp 2263 89
imp 1121 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
= 1390 1065
imp 2273 89
all 2274
imp 2275 89
+ 1070 251
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2276 2282
imp 2283 89
imp 2284 89
imp 1942 2285
imp 2286 89
imp 2287 89
imp 1121 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2247 2296
imp 2272 2297
imp 905 1939
all 2299
all 2300
imp 2301 982
imp 2302 89
imp 2303 89
imp 1121 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 453 1939
all 2313
all 2314
imp 2315 1403
imp 2316 89
imp 2317 89
imp 1121 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 1932 2326
imp 2312 2327
all 2328
spec 1418 51 1594
spec 2329 0 2330
spec 2298 0 2331
spec 1447 51 1594
mp 2261 2332 2333
imp 2247 1452
imp 1452 2247
imp 2336 89
imp 2335 2337
spec 1457 0 1594
mp 2336 1594 1594
intro 2340
intro 2341
mp 2338 2339 2342
intro 2343
dne 2344
intro 1594
mp 1452 2345 2346
mp 2247 2334 2347
mp 1966 2240 2348
mp 1930 2349 1834
subst 1929 1841 17 1849 2350
subst 1798 1802 173 1877 2351
subst 1798 173 1 1801 2352
subst 1303 17 1761 1773 2353
intro 2354
+ 1523 1
= 2356 1065
imp 2357 89
all 2358
imp 2359 89
+ 1070 231
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2360 2366
imp 2367 89
imp 2368 89
imp 1715 2369
imp 2370 89
imp 2371 89
imp 362 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 1060 1500
all 2381
all 2382
imp 2383 2073
imp 2384 89
imp 2385 89
imp 362 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2383 1079
imp 2395 89
imp 2396 89
imp 362 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 109
imp 2394 2406
* 5 1883
s 2408
+ 2409 1
= 2410 373
imp 2411 89
all 2412
imp 2413 89
+ 378 2408
= 132 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
imp 297 2422
imp 1060 2423
all 2424
all 2425
imp 2426 2073
imp 2427 89
imp 2428 89
imp 362 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2426 1079
imp 2438 89
imp 2439 89
imp 362 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 109
imp 2437 2449
all 2450
* 5 2091
s 2452
+ 2453 1
= 2454 373
imp 2455 89
all 2456
imp 2457 89
+ 378 2452
= 132 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2458 2464
imp 2465 89
imp 297 2466
imp 505 2467
all 2468
all 2469
imp 2470 577
imp 2471 89
imp 2472 89
imp 362 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2470 541
imp 2482 89
imp 2483 89
imp 362 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 109
imp 2481 2493
all 2494
all 2495
spec 593 173 1594
spec 2496 51 2497
spec 2451 1 2498
spec 2407 173 2499
mp 1726 2500 1594
spec 1090 173 1594
mp 2380 2501 2502
mp 1760 2355 2503
intro 2504
imp 366 1500
all 2506
all 2507
imp 2508 404
imp 2509 89
imp 2510 89
imp 362 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 416
spec 418 173 1594
spec 2520 5 2521
mp 1712 2522 1594
mp 1759 2505 2523
intro 2524
intro 2525
gen 2526
gen 2527
mp 1757 1758 2528
= 174 506
imp 2530 89
all 2531
imp 2532 89
imp 2533 2423
all 2534
all 2535
* 449 5
s 2537
= 391 2538
imp 2539 89
all 2540
imp 2541 89
* 1 2538
+ 2543 117
= 17 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2542 2549
imp 2550 89
imp 2551 89
imp 2536 2552
imp 2553 89
imp 2554 89
imp 362 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
* 1 228
= 17 2564
imp 2565 89
imp 2563 2566
imp 2567 89
imp 2568 89
all 2569
= 174 1484
imp 2571 89
all 2572
imp 2573 89
imp 2574 2423
all 2575
all 2576
s 449
* 2578 5
s 2579
= 391 2580
imp 2581 89
all 2582
imp 2583 89
* 1 2580
+ 2585 117
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2593 89
imp 2577 2594
imp 2595 89
imp 2596 89
imp 362 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
= 174 944
imp 2606 89
all 2607
imp 2608 89
imp 2609 2467
all 2610
all 2611
* 1515 5
s 2613
= 391 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 117
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
imp 2627 89
imp 2612 2628
imp 2629 89
imp 2630 89
imp 362 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
* 1 231
= 5 2640
imp 2641 89
imp 2639 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2605 2647
imp 453 2467
all 2649
all 2650
imp 2651 490
imp 2652 89
imp 2653 89
imp 362 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
* 5 2174
s 2663
+ 2664 1
= 2665 373
imp 2666 89
all 2667
imp 2668 89
+ 378 2663
= 132 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 297 2677
imp 505 2678
all 2679
all 2680
imp 2681 541
imp 2682 89
imp 2683 89
imp 362 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
* 1 449
= 5 2693
imp 2694 89
imp 2692 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2662 2700
all 2701
spec 563 251 1594
spec 2702 17 2703
spec 2648 5 2704
mp 1627 2705 1594
s 1304
+ 2707 1
= 2708 888
imp 2709 89
all 2710
imp 2711 89
+ 893 1304
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2720 89
imp 1292 2721
imp 2722 89
imp 2723 89
imp 1121 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
* 117 454
s 2733
+ 2734 1
= 2735 527
imp 2736 89
all 2737
imp 2738 89
+ 532 2733
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2739 2745
imp 2746 89
imp 2747 89
imp 1164 2748
imp 2749 89
imp 2750 89
imp 1121 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
* 228 17
= 5 2760
imp 1164 541
imp 2762 89
imp 2763 89
imp 1121 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
* 1 132
* 228 2773
* 17 132
= 1 994
= 994 1
* 2564 132
* 5 231
* 2779 230
= 2780 1
* 132 132
* 1 2782
+ 2773 2783
* 231 1025
= 1 2785
= 2785 1
+ 51 132
* 2788 2773
+ 51 230
* 2790 1025
= 2791 1
* 51 2773
* 132 2773
+ 2793 2794
* 51 1025
* 230 1025
+ 2796 2797
= 2798 1
+ 2773 2794
+ 1025 2797
+ 1025 1
= 2801 2802
= 2797 1
* 2773 132
* 1025 1
* 230 1
* 5 2807
= 2806 2808
spec 86 1 1594
spec 85 132 2810
spec 2809 132 2811
* 1104 132
* 230 5
* 2814 230
* 1 230
= 2815 2816
= 2807 2816
spec 66 132 1594
spec 2818 1 2819
refl 2813
law 2821
subst 2817 1104 2773 2820 2822
= 1 2815
* 2814 1
* 230 59
= 2825 2826
* 367 5
* 2828 1
* 367 59
= 2829 2830
all 2831
spec 86 132 1594
spec 2832 1 2833
spec 2827 132 2834
subst 2824 2813 2794 2835 2822
subst 2804 2813 2805 2823 2836
subst 2804 2805 2783 2812 2837
refl 2800
law 2839
subst 2803 2794 2783 2838 2840
+ 1 2797
= 2798 2842
spec 56 2773 1594
refl 2795
law 2845
subst 2843 2793 2773 2844 2846
subst 2799 2800 2784 2841 2847
* 2790 1
+ 55 2807
= 2849 2850
spec 1867 132 1868
spec 2851 2773 2852
subst 2792 2795 2784 2848 2853
* 1 1025
= 2785 2855
= 231 1
+ 132 51
+ 230 1
+ 1 230
= 2859 2860
spec 15 132 1594
spec 2861 51 2862
+ 230 51
= 1 2864
= 2864 1
+ 132 0
s 2867
+ 230 0
s 2869
= 2870 198
add0 132
law 2872
refl 2868
law 2874
subst 2871 2867 132 2873 2875
addS 132 0
law 2877
subst 2866 2868 228 2876 2878
refl 2858
law 2880
subst 2865 2858 228 2879 2881
subst 2857 2858 2788 2863 2882
refl 2774
law 2884
subst 2856 228 2788 2883 2885
subst 2787 2789 2784 2854 2886
subst 2786 2774 2784 2887 2885
+ 1 2773
* 2889 132
+ 5 1025
* 2891 230
= 2892 1
+ 2773 2805
* 1025 230
+ 1025 2895
= 2896 2802
refl 2894
law 2898
subst 2897 2805 2783 2812 2899
* 2891 1
+ 59 2806
= 2901 2902
spec 80 1 1594
spec 79 2773 2904
spec 2903 132 2905
subst 2893 2894 2784 2900 2906
= 2780 2816
= 2779 1
* 1 2788
* 5 2790
= 2911 1
+ 52 2773
* 5 51
+ 2914 1025
+ 1 1025
= 2915 2916
spec 53 1 1594
refl 2913
law 2919
subst 2917 52 1 2918 2920
* 5 420
+ 2914 59
= 2922 2923
spec 74 1 1594
spec 73 51 2925
spec 2924 132 2926
subst 2912 2913 2889 2921 2927
= 2779 59
refl 2564
law 2930
subst 2929 228 2788 2883 2931
subst 2909 2910 2889 2928 2932
refl 2778
law 2934
subst 2908 2564 2889 2933 2935
subst 2781 2890 2784 2907 2936
subst 2781 2784 2774 2888 2937
= 994 2816
refl 2775
law 2940
subst 2939 17 2564 1594 2941
subst 2777 2778 2774 2938 2942
subst 2776 2775 2774 2943 2941
* 132 506
* 1484 2945
s 2946
+ 2947 1
= 2948 1558
imp 2949 89
all 2950
imp 2951 89
+ 1563 2946
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 89
imp 1553 2961
imp 2962 89
imp 2963 89
imp 1121 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
subst 1765 5 2760 1594 1767
* 1883 454
= 174 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 1161
all 2979
all 2980
* 1515 2733
s 2982
+ 2983 1
* 1515 230
s 2985
* 2986 5
s 2987
= 2984 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 2982
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
imp 3001 89
imp 2981 3002
imp 3003 89
imp 3004 89
imp 1121 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
* 2091 506
= 174 3014
imp 3015 89
all 3016
imp 3017 89
= 59 944
imp 3019 89
all 3020
imp 3021 89
imp 3022 1126
all 3023
imp 3024 1142
imp 3024 89
imp 3026 1156
imp 3027 89
imp 3025 3028
imp 3029 89
imp 297 3030
imp 3018 3031
all 3032
all 3033
* 1484 367
s 3035
* 3036 5
s 3037
= 391 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 117
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 89
imp 3034 3052
imp 3053 89
imp 3054 89
imp 1121 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
* 2174 944
= 59 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 1126
all 3069
imp 3070 1142
imp 3070 89
imp 3072 1156
imp 3073 89
imp 3071 3074
imp 3075 89
imp 297 3076
imp 3018 3077
all 3078
all 3079
imp 3080 3052
imp 3081 89
imp 3082 89
imp 1121 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3063 3091
= 59 2090
imp 3093 89
all 3094
imp 3095 89
imp 3096 1126
all 3097
imp 3098 1142
imp 3098 89
imp 3100 1156
imp 3101 89
imp 3099 3102
imp 3103 89
imp 297 3104
imp 905 3105
all 3106
all 3107
imp 3108 982
imp 3109 89
imp 3110 89
imp 1121 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
v n12
s 3120
* 3121 2090
= 59 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 1126
all 3127
imp 3128 1142
imp 3128 89
imp 3130 1156
imp 3131 89
imp 3129 3132
imp 3133 89
imp 297 3134
imp 905 3135
all 3136
all 3137
imp 3138 982
imp 3139 89
imp 3140 89
imp 1121 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3119 3149
all 3150
= 2055 117
imp 3152 89
all 3153
imp 3154 89
= 2161 5
imp 3156 89
all 3157
imp 3158 89
v n13
s 3160
* 3161 506
= 59 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 1126
all 3167
imp 3168 1142
imp 3168 89
imp 3170 1156
imp 3171 89
imp 3169 3172
imp 3173 89
imp 297 3174
imp 905 3175
all 3176
all 3177
imp 3178 982
imp 3179 89
imp 3180 89
imp 1121 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 1256 3189
all 3190
all 3191
imp 3159 3192
imp 1342 3193
imp 1276 3194
imp 1238 3195
spec 1462 228 1594
spec 3196 17 3197
mp 1238 3198 1594
mp 1276 3199 1594
mp 1342 3200 1594
= 239 17
spec 3153 1 1594
= 526 1
= 1 117
refl 17
law 3206
subst 3205 17 2564 1594 3207
= 1 2779
subst 3209 2564 2889 2933 2931
* 2788 1
* 2790 5
= 3212 1
+ 55 1104
+ 348 2814
= 3215 1
+ 1 1104
+ 5 2814
= 3218 8
refl 3217
law 3220
subst 3219 1104 2773 2820 3221
+ 1 2814
= 3215 3223
spec 56 1 1594
refl 3214
law 3226
subst 3224 55 1 3225 3227
subst 3216 3217 2889 3222 3228
spec 2851 1 2852
subst 3213 3214 2889 3229 3230
= 526 64
refl 239
law 3233
subst 3232 228 2788 2883 3234
subst 3204 3211 2889 3231 3235
subst 3204 2889 2564 3210 3236
subst 3204 2564 17 3208 3237
mp 3202 3203 3238
intro 3239
mp 3155 3201 3240
spec 3151 2760 3241
spec 3092 2774 3242
* 230 506
= 174 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 3031
all 3249
all 3250
* 117 2945
s 3252
+ 3253 1
* 117 367
s 3255
* 3256 5
s 3257
= 3254 3258
imp 3259 89
all 3260
imp 3261 89
* 1 3258
+ 3263 3252
= 17 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3262 3269
imp 3270 89
imp 3271 89
imp 3251 3272
imp 3273 89
imp 3274 89
imp 1121 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 2533 3031
all 3284
all 3285
imp 3286 2552
imp 3287 89
imp 3288 89
imp 1121 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
* 230 944
= 174 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 3105
all 3303
all 3304
* 2734 5
s 3306
= 1201 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 1199
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 89
imp 3305 3321
imp 3322 89
imp 3323 89
imp 1121 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
all 3332
imp 3297 3333
imp 1342 3334
imp 1276 3335
imp 1238 3336
spec 1467 17 1594
spec 3337 2773 3338
mp 1238 3339 1594
mp 1276 3340 1594
mp 1342 3341 1594
mp 2759 3342 1594
spec 3283 228 3343
mp 3013 3243 3344
subst 2972 2760 5 2973 3345
subst 2772 2774 2775 2944 3346
intro 3347
= 17 1
* 17 228
* 117 231
= 3351 1
+ 17 2775
* 231 117
= 1 3354
= 3354 1
* 2788 17
* 2790 117
= 3358 1
* 51 17
+ 3360 151
* 51 117
* 230 117
+ 3362 3363
= 3364 1
+ 17 151
+ 117 3363
= 3367 118
spec 2818 17 2819
refl 3366
law 3370
subst 3368 151 2775 3369 3371
+ 1 3363
= 3364 3373
refl 3361
law 3375
subst 3374 3360 17 1769 3376
subst 3365 3366 3353 3372 3377
spec 2851 17 2852
subst 3359 3361 3353 3378 3379
= 3354 553
refl 2760
law 3382
subst 3381 228 2788 2883 3383
subst 3356 3357 3353 3380 3384
subst 3355 2760 3353 3385 3383
* 17 2788
* 117 2790
= 3388 1
+ 1841 2775
+ 1843 994
+ 1 994
= 3391 3392
refl 3390
law 3394
subst 3393 1841 17 1849 3395
* 117 420
+ 1843 611
= 3397 3398
* 132 8
* 132 5
+ 3401 1104
= 3400 3402
all 3403
spec 74 17 1594
spec 3404 51 3405
spec 3399 132 3406
subst 3389 3390 3353 3396 3407
= 3351 611
refl 3350
law 3410
subst 3409 228 2788 2883 3411
subst 3352 3387 3353 3408 3412
subst 3352 3353 2760 3386 3413
s 1484
= 174 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 2423
all 3420
all 3421
* 230 1515
s 3423
+ 3424 1
s 2578
* 3426 5
s 3427
= 3425 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 3423
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 89
imp 3422 3442
imp 3443 89
imp 3444 89
imp 362 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
= 229 3428
imp 3454 89
all 3455
imp 3456 89
+ 3433 132
= 17 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
imp 3465 89
imp 3422 3466
imp 3467 89
imp 3468 89
imp 362 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
s 1883
= 174 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 2467
all 3483
all 3484
+ 231 1
s 1628
* 3487 5
s 3488
= 3486 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 230
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3502 89
imp 3485 3503
imp 3504 89
imp 3505 89
imp 362 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
= 391 3489
imp 3515 89
all 3516
imp 3517 89
+ 3494 117
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 89
imp 3485 3527
imp 3528 89
imp 3529 89
imp 362 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 3349
imp 3514 3539
s 2091
= 174 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 2678
all 3546
all 3547
s 3415
* 3549 5
s 3550
= 229 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 132
= 17 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
imp 3564 89
imp 3548 3565
imp 3566 89
imp 3567 89
imp 362 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
= 391 3551
imp 3577 89
all 3578
imp 3579 89
+ 3556 117
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
imp 3588 89
imp 3548 3589
imp 3590 89
imp 3591 89
imp 362 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 109
imp 3576 3601
all 3602
* 5 3121
s 3604
+ 3605 1
= 3606 373
imp 3607 89
all 3608
imp 3609 89
+ 378 3604
= 132 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3610 3616
imp 3617 89
imp 297 3618
imp 505 3619
all 3620
all 3621
imp 3622 577
imp 3623 89
imp 3624 89
imp 362 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3622 541
imp 3634 89
imp 3635 89
imp 362 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 109
imp 3633 3645
all 3646
all 3647
spec 593 228 1594
spec 3648 1389 3649
spec 3603 5 3650
spec 3540 3350 3651
mp 3477 3652 1594
= 3486 2580
imp 3654 89
all 3655
imp 3656 89
+ 2585 230
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3665 89
imp 2577 3666
imp 3667 89
imp 3668 89
imp 362 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
= 174 1883
imp 3678 89
all 3679
imp 3680 89
imp 3681 2467
all 3682
all 3683
* 1628 5
s 3685
= 391 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 117
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 89
imp 3684 3700
imp 3701 89
imp 3702 89
imp 362 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
* 117 1484
s 3712
+ 3713 1
= 3714 3489
imp 3715 89
all 3716
imp 3717 89
+ 3494 3712
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 3485 3727
imp 3728 89
imp 3729 89
imp 362 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3711 3738
imp 905 2678
all 3740
all 3741
imp 3742 982
imp 3743 89
imp 3744 89
imp 362 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 453 2678
all 3754
all 3755
* 117 1883
s 3757
+ 3758 1
= 3759 476
imp 3760 89
all 3761
imp 3762 89
+ 481 3757
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 3771 89
imp 3756 3772
imp 3773 89
imp 3774 89
imp 362 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3753 3783
all 3784
spec 1023 228 1594
spec 3785 251 3786
spec 3739 17 3787
mp 3677 3788 1594
mp 3453 3653 3789
subst 3349 3350 2760 3414 3790
mp 2761 3348 3791
intro 3792
= 229 2614
imp 3794 89
all 3795
imp 3796 89
+ 2619 132
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
imp 3805 89
imp 2612 3806
imp 3807 89
imp 3808 89
imp 362 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
s 2945
+ 3818 1
= 3819 1558
imp 3820 89
all 3821
imp 3822 89
+ 1563 2945
= 17 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3823 3829
imp 3830 89
imp 3831 89
imp 1553 3832
imp 3833 89
imp 3834 89
imp 1121 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3711 3843
imp 3817 3844
= 174 2090
imp 3846 89
all 3847
imp 3848 89
imp 3849 2678
all 3850
all 3851
* 1484 5
s 3853
= 229 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 132
= 17 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
imp 3867 89
imp 3852 3868
imp 3869 89
imp 3870 89
imp 362 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
= 174 2091
imp 3880 89
all 3881
imp 3882 89
imp 3883 2678
all 3884
all 3885
* 3415 5
s 3887
= 391 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 117
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
imp 3901 89
imp 3886 3902
imp 3903 89
imp 3904 89
imp 362 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
* 132 944
s 3914
+ 3915 1
= 3916 1558
imp 3917 89
all 3918
imp 3919 89
+ 1563 3914
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
imp 3928 89
imp 1553 3929
imp 3930 89
imp 3931 89
imp 1121 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3913 3940
imp 3879 3941
all 3942
spec 3943 1 1594
spec 3845 17 3944
mp 2563 3945 1594
mp 3677 3946 1594
mp 2759 3793 3947
intro 3948
mp 2565 1594 1594
intro 3950
intro 3951
mp 2567 1594 3952
intro 3953
dne 3954
mp 2565 3949 3955
intro 3956
mp 2563 1594 1594
intro 3958
intro 3959
mp 2567 1594 3960
intro 3961
dne 3962
mp 2563 3957 3963
intro 3964
mp 2568 3965 1594
mp 2732 1594 3966
intro 3967
gen 3968
mp 2570 2706 3969
intro 3970
dne 3971
intro 3972
intro 3973
gen 3974
gen 3975
intro 3976
gen 3977
mp 1669 2529 3978
intro 3979
intro 3980
intro 3981
intro 3982
gen 3983
mp 1593 1603 3984
intro 3985
= 1201 3258
imp 3987 89
all 3988
imp 3989 89
+ 3263 1199
= 17 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3990 3996
imp 3997 89
imp 3998 89
imp 3251 3999
imp 4000 89
imp 4001 89
imp 1121 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
all 4010
imp 2772 4011
spec 1341 5 1594
spec 4012 1 4013
intro 4014
intro 4015
intro 4016
gen 4017
gen 4018
mp 1468 3986 4019
intro 4020
= 611 5
imp 4022 89
all 4023
imp 4024 89
* 2090 506
= 59 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 1126
all 4031
imp 4032 1142
imp 4032 89
imp 4034 1156
imp 4035 89
imp 4033 4036
imp 4037 89
imp 297 4038
imp 905 4039
all 4040
all 4041
imp 4042 982
imp 4043 89
imp 4044 89
imp 1121 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 1256 4053
all 4054
all 4055
imp 4025 4056
spec 1275 5 1594
spec 4057 1 4058
intro 4059
intro 4060
intro 4061
gen 4062
gen 4063
mp 1463 4021 4064
intro 4065
intro 2346
mp 1453 1594 4067
spec 1368 1 1594
mp 1367 4069 1594
intro 4070
intro 4071
gen 4072
intro 4073
mp 1454 4068 4074
intro 4075
gen 4076
mp 1458 4066 4077
intro 4078
= 0 1114
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 1113 4084
imp 4085 89
= 0 290
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 288 4091
imp 4092 89
imp 686 1126
all 4094
= 0 1135
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 1134 4100
imp 4101 89
imp 4095 4102
imp 4095 89
= 0 1149
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 1148 4109
imp 4110 89
imp 4104 4111
imp 4112 89
imp 4103 4113
imp 4114 89
imp 4093 4115
imp 366 4116
all 4117
all 4118
imp 4086 89
imp 4119 4120
imp 4121 89
imp 4122 89
imp 4086 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
spec 1445 0 1594
* 51 0
s 4130
= 420 4131
imp 4132 89
all 4133
imp 4134 89
* 1 4131
+ 4136 0
= 0 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4135 4142
imp 4143 89
* 173 0
s 4145
= 7 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 5
= 0 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
* 371 0
s 4160
= 1130 4161
imp 4162 89
all 4163
imp 4164 89
* 1 4161
+ 4166 6
= 0 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4165 4172
imp 4173 89
imp 1385 4174
imp 1385 89
= 7 4161
imp 4177 89
all 4178
imp 4179 89
+ 4166 5
= 0 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4180 4186
imp 4187 89
imp 4176 4188
imp 4189 89
imp 4175 4190
imp 4191 89
imp 4159 4192
imp 366 4193
all 4194
all 4195
imp 4144 89
imp 4196 4197
imp 4198 89
imp 4199 89
imp 4144 4200
imp 4201 89
spec 4126 0 1594
+ 51 0
= 4204 4131
spec 4133 0 1594
= 4204 1
= 1 4131
= 4131 198
mul0 51
law 4210
refl 4131
law 4212
subst 4209 4130 0 4211 4213
subst 4208 4131 51 4214 4213
add0 51
law 4216
subst 4207 51 4131 4215 4217
mp 4205 4206 4218
intro 4219
mp 4135 1594 4220
* 0 4131
+ 4222 0
= 0 4223
spec 4139 0 1594
= 1 4223
= 4223 1
+ 0 0
add0 0
law 4229
+ 1 0
= 4223 4231
= 4222 1
* 0 51
spec 49 51 1594
= 4222 48
refl 4222
law 4237
subst 4236 4131 51 4214 4238
subst 4233 4234 0 4235 4239
refl 4223
law 4241
subst 4232 4222 0 4240 4242
subst 4227 4228 0 4230 4243
subst 4226 4223 0 4244 4242
mp 4224 4225 4245
intro 4246
mp 4141 4221 4247
intro 4248
mp 4144 1594 4249
= 174 17
imp 4251 89
all 4252
imp 4253 89
spec 186 5 1594
= 2 17
imp 4256 89
all 4257
imp 4258 89
= 391 0
imp 4260 89
all 4261
imp 4262 89
= 391 5
imp 4264 89
all 4265
imp 4266 89
imp 102 4267
imp 4263 4268
= 229 17
imp 4270 89
all 4271
imp 4272 89
= 229 5
imp 4274 89
all 4275
imp 4276 89
imp 113 4277
imp 4273 4278
all 4279
spec 130 6 1594
spec 4280 0 4281
spec 4269 5 4282
mp 366 4283 1594
spec 102 5 1594
mp 4259 4284 4285
mp 4254 4255 4286
intro 4287
dne 4288
intro 4289
intro 4290
gen 4291
gen 4292
mp 4196 1594 4293
mp 4144 4294 4249
intro 4295
mp 4199 4250 4296
intro 4297
mp 4202 4203 4298
intro 4299
mp 4128 4129 4300
intro 4301
gen 4302
mp 1448 4079 4303
intro 4304
imp 1519 3031
all 4306
all 4307
+ 474 1
= 4309 1525
imp 4310 89
all 4311
imp 4312 89
+ 1530 228
= 17 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4313 4319
imp 4320 89
imp 4321 89
imp 4308 4322
imp 4323 89
imp 4324 89
imp 1121 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 2574 3105
all 4334
all 4335
= 2356 2580
imp 4337 89
all 4338
imp 4339 89
+ 2585 231
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4340 4346
imp 4347 89
imp 4348 89
imp 4336 4349
imp 4350 89
imp 4351 89
imp 1121 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
= 7 695
imp 4361 89
all 4362
imp 4363 89
* 1 695
+ 4365 5
= 367 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4364 4371
imp 4372 89
imp 4373 297
imp 2574 4374
all 4375
all 4376
imp 4377 89
imp 4348 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 825 297
imp 3681 4386
all 4387
all 4388
imp 4389 89
imp 3699 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
= 944 913
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 911 4403
imp 4404 89
imp 4405 297
imp 905 4406
all 4407
all 4408
imp 4409 89
imp 901 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
all 4418
all 4419
spec 936 5 1594
spec 4420 1 4421
spec 934 251 4422
spec 4398 173 4423
= 59 2173
imp 4425 89
all 4426
imp 4427 89
imp 4428 1126
all 4429
imp 4430 1142
imp 4430 89
imp 4432 1156
imp 4433 89
imp 4431 4434
imp 4435 89
imp 297 4436
imp 3681 4437
all 4438
all 4439
+ 2578 1
= 4441 3686
imp 4442 89
all 4443
imp 4444 89
+ 3691 449
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 4440 4454
imp 4455 89
imp 4456 89
imp 1121 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
= 59 3120
imp 4466 89
all 4467
imp 4468 89
imp 4469 1126
all 4470
imp 4471 1142
imp 4471 89
imp 4473 1156
imp 4474 89
imp 4472 4475
imp 4476 89
imp 297 4477
imp 3883 4478
all 4479
all 4480
+ 1628 1
= 4482 3888
imp 4483 89
all 4484
imp 4485 89
+ 3893 1515
= 17 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4494 89
imp 4481 4495
imp 4496 89
imp 4497 89
imp 1121 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 1280 416
imp 1125 4507
all 4508
imp 4509 4348
imp 4509 89
imp 4511 3665
imp 4512 89
imp 4510 4513
imp 4514 89
= 117 1114
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 1113 4520
imp 4521 89
= 230 290
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 288 4527
imp 4528 89
= 230 1135
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 1134 4534
imp 4535 89
imp 4430 4536
= 230 1149
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 1148 4542
imp 4543 89
imp 4432 4544
imp 4545 89
imp 4537 4546
imp 4547 89
imp 4529 4548
imp 3681 4549
all 4550
all 4551
= 117 4446
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4445 4557
imp 4558 89
imp 4559 89
imp 4552 4560
imp 4561 89
imp 4562 89
imp 4522 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
spec 4504 5 1594
spec 4566 1 1594
s 3362
= 420 4571
imp 4572 89
all 4573
imp 4574 89
* 1 4571
+ 4576 0
= 132 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4575 4582
imp 4583 89
= 420 449
imp 4585 89
all 4586
imp 4587 89
= 420 1515
imp 4589 89
all 4590
imp 4591 89
* 51 132
s 4593
= 7 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 5
= 230 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
s 3360
= 7 4608
imp 4609 89
all 4610
imp 4611 89
* 1 4608
+ 4613 5
= 117 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4607 4621
imp 4592 4622
spec 4376 0 1594
spec 4623 0 4624
spec 424 230 1594
mp 4588 4625 4626
mp 4584 4627 1594
mp 1121 1594 4628
= 5 454
imp 4630 89
* 371 230
s 4632
= 1130 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 6
= 367 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
+ 371 1
= 4647 1484
imp 4648 89
all 4649
imp 4650 89
= 1390 1883
imp 4652 89
all 4653
imp 4654 89
* 1389 367
s 4656
= 7 4657
imp 4658 89
all 4659
imp 4660 89
* 1 4657
+ 4662 5
= 454 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4661 4668
imp 4669 89
* 1389 132
s 4671
= 7 4672
imp 4673 89
all 4674
imp 4675 89
* 1 4672
+ 4677 5
= 230 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4676 4683
imp 4684 89
imp 4670 4685
imp 4655 4686
imp 920 4373
imp 3883 4688
all 4689
spec 4690 6 1594
spec 4687 198 4691
= 1390 6
imp 4693 89
all 4694
imp 4695 89
imp 4267 4696
spec 180 6 1594
spec 4697 454 4698
mp 2533 4699 1594
mp 4651 4692 4700
imp 3098 4646
= 7 4633
imp 4703 89
all 4704
imp 4705 89
+ 4638 5
= 367 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
imp 3100 4714
imp 4715 89
imp 4702 4716
= 391 944
imp 4718 89
all 4719
imp 4720 89
* 251 367
s 4722
= 7 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 5
= 454 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
imp 796 416
imp 4428 4737
all 4738
= 1130 4657
imp 4740 89
all 4741
imp 4742 89
+ 4662 6
= 454 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 4739 4751
imp 4739 89
imp 4753 4670
imp 4754 89
imp 4752 4755
imp 4756 89
imp 4736 4757
imp 4721 4758
* 371 454
s 4760
= 1130 4761
imp 4762 89
all 4763
imp 4764 89
* 1 4761
+ 4766 6
= 506 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4765 4772
imp 4773 89
imp 4471 4774
= 7 4761
imp 4776 89
all 4777
imp 4778 89
+ 4766 5
= 506 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4473 4787
imp 4788 89
imp 4775 4789
imp 4790 89
imp 920 4791
imp 3849 4792
all 4793
spec 4794 5 1594
spec 4759 1 4795
mp 2533 4796 1594
all 4690
= 174 2174
imp 4799 89
all 4800
imp 4801 89
imp 4802 954
all 4803
all 4804
= 391 1883
imp 4806 89
all 4807
imp 4808 89
imp 338 4736
imp 4809 4810
imp 4805 4811
= 174 3121
imp 4813 89
all 4814
imp 4815 89
* 173 944
s 4817
= 7 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 5
= 2090 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
imp 4831 920
imp 4816 4832
all 4833
all 4834
imp 4373 920
imp 3883 4836
imp 4835 4837
all 4838
* 173 2090
s 4840
= 7 4841
imp 4842 89
all 4843
imp 4844 89
* 1 4841
+ 4846 5
= 2173 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4845 4852
imp 4853 89
imp 4854 953
imp 810 4855
all 4856
all 4857
imp 825 953
imp 961 4859
imp 4858 4860
all 4861
all 4862
* 173 2173
s 4864
= 7 4865
imp 4866 89
all 4867
imp 4868 89
* 1 4865
+ 4870 5
= 3120 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4869 4876
imp 4877 89
= 2090 818
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 816 4883
imp 4884 89
imp 4878 4885
imp 810 4886
all 4887
all 4888
= 506 866
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 864 4894
imp 4895 89
imp 4896 4831
imp 961 4897
imp 4889 4898
all 4899
all 4900
all 4901
* 173 3120
s 4903
= 7 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 5
= 3160 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
imp 4917 825
imp 810 4918
all 4919
all 4920
imp 968 4854
imp 961 4922
imp 4921 4923
all 4924
all 4925
all 4926
all 4927
v n14
= 4929 946
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 943 4934
imp 4935 89
imp 4936 825
imp 810 4937
all 4938
all 4939
= 3120 818
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 816 4945
imp 4946 89
imp 968 4947
imp 961 4948
imp 4940 4949
all 4950
all 4951
all 4952
all 4953
all 4954
spec 977 230 1594
spec 4955 132 4956
spec 4928 117 4957
spec 4902 17 4958
spec 4863 1515 4959
spec 4839 5 4960
spec 4812 1 4961
mp 4798 4962 1594
mp 2574 4963 1594
mp 297 4964 1594
mp 4373 4797 4965
mp 4702 1594 1594
intro 4967
intro 4968
mp 4717 4966 4969
intro 4970
dne 4971
mp 3098 4972 1594
mp 4646 4701 4973
intro 4974
mp 3099 1594 4975
spec 4687 1 4691
mp 4651 4977 4700
mp 4715 1594 1594
intro 4979
intro 4980
mp 4717 4966 4981
intro 4982
dne 4983
mp 3100 4984 1594
mp 4714 4978 4985
intro 4986
mp 3101 4976 4987
intro 4988
intro 4989
= 25 506
imp 4991 89
all 4992
imp 4993 89
imp 3349 89
imp 4995 4267
imp 126 4996
spec 215 5 1594
spec 4997 454 4998
= 391 6
imp 5000 89
all 5001
imp 5002 89
imp 5003 126
spec 625 5 1594
spec 5004 454 5005
mp 2574 5006 1594
mp 4994 4999 5007
mp 4631 5008 1594
mp 2533 4990 5009
mp 3104 1594 5010
intro 5011
imp 4428 1449
all 5013
* 1129 132
s 5015
= 4647 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 173
= 230 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5014 5029
imp 5014 89
= 174 5016
imp 5032 89
all 5033
imp 5034 89
+ 5021 17
= 230 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5035 5041
imp 5042 89
imp 5031 5043
imp 5044 89
imp 5030 5045
imp 5046 89
subst 1765 5 454 1594 1767
imp 3096 416
imp 4428 5049
all 5050
* 3478 132
s 5052
= 1130 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 6
= 230 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
imp 5051 5066
imp 5051 89
= 7 5053
imp 5069 89
all 5070
imp 5071 89
+ 5058 5
= 230 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
imp 5068 5080
imp 5081 89
imp 5067 5082
imp 5083 89
* 1484 117
s 5085
= 7 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 5
= 132 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
+ 1515 1
= 5100 5086
imp 5101 89
all 5102
imp 5103 89
+ 5091 454
= 132 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5104 5110
imp 5111 89
+ 1484 1
* 1883 132
s 5114
= 5113 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 506
= 230 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
= 7 5115
imp 5129 89
all 5130
imp 5131 89
+ 5120 5
= 230 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
= 454 1
imp 5140 5141
imp 5128 5142
* 2091 230
s 5144
= 174 5145
imp 5146 89
all 5147
imp 5148 89
* 1 5145
+ 5150 17
= 367 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5149 5156
imp 5157 89
= 7 5145
imp 5159 89
all 5160
imp 5161 89
+ 5150 5
= 367 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
imp 5170 109
imp 5158 5171
all 5172
= 174 4723
imp 5174 89
all 5175
imp 5176 89
+ 4728 17
= 454 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
imp 4736 109
imp 5185 5186
all 5187
all 5188
= 506 319
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 317 5194
imp 5195 89
= 506 331
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 330 5201
imp 5202 89
imp 5203 109
imp 5196 5204
all 5205
all 5206
all 5207
spec 344 117 1594
spec 5208 17 5209
spec 5189 454 5210
spec 5173 367 5211
spec 5143 1 5212
= 5100 2193
imp 5214 89
all 5215
imp 5216 89
* 1 2193
+ 5218 454
= 367 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
= 5113 1484
imp 5227 89
all 5228
imp 5229 89
+ 1883 1
= 5231 1883
imp 5232 89
all 5233
imp 5234 89
* 1883 367
s 5236
= 7 5237
imp 5238 89
all 5239
imp 5240 89
* 1 5237
+ 5242 5
= 454 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5241 5248
imp 5249 89
imp 5250 5140
imp 5235 5251
spec 4690 454 1594
spec 5252 367 5253
spec 97 1515 1594
mp 5230 5254 5255
mp 5226 5256 1594
mp 5112 5213 5257
= 174 739
imp 5259 89
all 5260
imp 5261 89
* 1 739
+ 5263 17
= 230 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
subst 5271 5 454 1594 1594
mp 5099 5258 5272
subst 5084 367 1 5273 1594
subst 5047 454 5 5048 5274
mp 3104 1594 5275
intro 5276
mp 4631 5012 5277
intro 5278
dne 5279
intro 5280
intro 5281
gen 5282
gen 5283
mp 4336 1594 5284
mp 4348 5285 1594
intro 5286
mp 4351 4629 5287
intro 5288
mp 4354 4570 5289
intro 5290
mp 4568 4569 5291
intro 5292
intro 5293
mp 4510 1594 2346
mp 4509 1594 1594
intro 5296
dne 5297
intro 5298
mp 4512 5295 5299
intro 5300
mp 4515 5294 5301
intro 5302
mp 4377 1594 1594
intro 5304
intro 5305
mp 4379 1594 5306
intro 5307
dne 5308
mp 4377 5303 5309
intro 5310
mp 4348 1594 1594
intro 5312
intro 5313
mp 4379 1594 5314
intro 5315
dne 5316
mp 4348 5311 5317
intro 5318
mp 4380 5319 1594
mp 4506 1594 5320
intro 5321
gen 5322
mp 4382 1594 5323
intro 5324
dne 5325
mp 4465 1594 5326
intro 5327
gen 5328
mp 4385 4424 5329
intro 5330
dne 5331
intro 5332
mp 901 1594 1594
intro 5334
intro 5335
mp 1246 1594 5336
intro 5337
dne 5338
mp 901 5333 5339
intro 5340
mp 1245 1594 1594
intro 5342
intro 5343
mp 1246 1594 5344
intro 5345
dne 5346
mp 1245 5341 5347
intro 5348
mp 1247 1594 1594
intro 5350
intro 5351
mp 1249 1594 5352
intro 5353
dne 5354
mp 1247 5349 5355
intro 5356
mp 1121 1594 1594
intro 5358
intro 5359
mp 1249 1594 5360
intro 5361
dne 5362
mp 1121 5357 5363
intro 5364
mp 1250 5365 1594
mp 4360 1594 5366
intro 5367
gen 5368
mp 1252 1594 5369
intro 5370
dne 5371
mp 4333 1594 5372
intro 5373
gen 5374
mp 1255 1594 5375
intro 5376
dne 5377
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
mp 1419 4305 5383
intro 5384
= 51 1
imp 5386 89
imp 1373 5387
spec 194 51 1594
spec 5388 1 5389
mp 1373 1594 1594
intro 5391
intro 5392
mp 1379 1594 5393
intro 5394
dne 5395
mp 1373 5390 5396
subst 1374 1 51 1594 1800
mp 5386 5397 5398
intro 5399
mp 416 5400 4070
intro 5401
intro 5402
gen 5403
mp 1383 5385 5404
intro 5405
spec 1362 1 1594
spec 1361 51 5407
mp 1367 5408 1594
spec 92 1 1594
mp 92 5409 5410
intro 5411
gen 5412
mp 1369 5406 5413
intro 5414
= 5 0
imp 5416 89
imp 637 3349
imp 126 5418
spec 219 5 1594
spec 5419 1 5420
imp 197 126
imp 4025 5422
spec 1352 5 1594
spec 5423 1 5424
mp 1242 5425 1594
mp 197 5426 1594
mp 113 5421 5427
spec 1352 1 1594
spec 1351 5 5429
mp 641 5430 1594
mp 5417 5431 1594
mp 209 5428 5432
mp 109 1594 5433
intro 5434
subst 1765 5 0 1594 1767
subst 109 0 5 5436 1594
intro 5437
= 48 17
imp 5439 89
all 5440
imp 5441 89
spec 1358 5 1594
subst 730 1 0 1594 1594
mp 5442 5443 5444
mp 5416 5438 5445
subst 1374 1 5 5446 1800
mp 109 1594 5447
intro 5448
mp 197 5435 5449
intro 5450
dne 5451
mp 109 1594 5452
intro 5453
subst 1374 1 0 1594 1800
subst 3349 0 1 5455 1594
intro 5456
spec 1358 1 1594
subst 641 5 0 1594 1594
mp 1357 5458 5459
mp 196 5457 5460
mp 109 1594 5461
intro 5462
mp 5417 5454 5463
intro 5464
dne 5465
intro 5466
intro 5467
gen 5468
gen 5469
mp 1363 5415 5470
intro 5471
spec 49 1 1594
* 0 5
= 1 5474
refl 48
law 5476
subst 5475 48 5 1594 5477
subst 3349 48 0 5473 5478
mp 5416 1594 5479
intro 5480
gen 5481
mp 1356 1594 5482
intro 5483
dne 5484
intro 5485
gen 5486
mp 1359 5472 5487
intro 5488
+ 153 1
= 5490 17
imp 5491 89
all 5492
imp 5493 89
= 118 153
imp 5495 89
all 5496
imp 5497 89
= 133 151
imp 5499 89
all 5500
imp 5501 89
= 152 5
imp 5503 89
all 5504
imp 5505 89
imp 5506 858
imp 5502 5507
= 2859 17
imp 5509 89
all 5510
imp 5511 89
= 2859 5
imp 5513 89
all 5514
imp 5515 89
imp 113 5516
imp 5512 5517
all 5518
spec 130 17 1594
spec 5519 70 5520
spec 5508 5 5521
= 133 3401
imp 5523 89
all 5524
imp 5525 89
imp 602 5526
spec 632 17 1594
spec 5527 1 5528
= 0 1
imp 5530 89
imp 5531 602
imp 102 5532
spec 215 0 1594
spec 5533 1 5534
spec 102 1 1594
mp 102 5535 5536
refl 0
law 5538
subst 196 0 1 1594 5539
mp 196 1594 5540
intro 5541
mp 5531 5537 5542
mp 602 5529 5543
mp 5498 5522 5544
= 153 1
imp 5546 5506
spec 115 70 1594
spec 5547 5 5548
mp 1239 5549 1594
mp 5494 5545 5550
intro 5551
* 17 0
mul0 17
law 5554
= 153 611
refl 70
law 5557
subst 5556 1 0 1594 5558
subst 5546 5553 0 5555 5559
= 1 153
subst 5561 70 5 1594 5558
subst 3349 70 0 5560 5562
mp 5416 1594 5563
intro 5564
mp 197 5552 5565
mp 122 1594 5566
intro 5567
gen 5568
mp 1241 1594 5569
intro 5570
dne 5571
intro 5572
intro 5573
gen 5574
gen 5575
mp 1353 5489 5576
intro 5577
= 347 230
imp 5579 89
all 5580
imp 5581 89
= 1 230
imp 1096 5583
imp 1423 5584
all 5585
imp 5586 89
imp 5582 5587
imp 5588 89
= 2807 132
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
= 3486 2538
imp 5595 89
all 5596
imp 5597 89
+ 2543 230
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 89
imp 3286 5607
imp 5608 89
imp 5609 89
imp 1121 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
= 198 132
= 174 1182
imp 5620 89
all 5621
imp 5622 89
* 2090 944
= 59 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 1126
all 5629
imp 5630 1142
imp 5630 89
imp 5632 1156
imp 5633 89
imp 5631 5634
imp 5635 89
imp 297 5636
imp 5623 5637
all 5638
all 5639
* 454 367
s 5641
* 5642 5
s 5643
= 996 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 994
= 17 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
imp 5657 89
imp 5640 5658
imp 5659 89
imp 5660 89
imp 1121 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5619 5669
imp 5618 5670
imp 5594 5671
imp 5589 5672
= 347 367
imp 5674 89
all 5675
imp 5676 89
= 1 367
imp 1096 5678
imp 1280 5679
all 5680
imp 5681 89
imp 5677 5682
imp 5683 89
* 367 1
= 5685 230
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 2609 3105
all 5691
all 5692
imp 5693 3806
imp 5694 89
imp 5695 89
imp 1121 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
= 198 230
= 174 5624
imp 5706 89
all 5707
imp 5708 89
* 2173 2090
= 59 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 1126
all 5715
imp 5716 1142
imp 5716 89
imp 5718 1156
imp 5719 89
imp 5717 5720
imp 5721 89
imp 297 5722
imp 5709 5723
all 5724
all 5725
s 1177
* 5727 5
s 5728
= 1201 5729
imp 5730 89
all 5731
imp 5732 89
* 1 5729
+ 5734 1199
= 17 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5733 5740
imp 5741 89
imp 5742 89
imp 5726 5743
imp 5744 89
imp 5745 89
imp 1121 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5705 5754
imp 5704 5755
imp 5690 5756
imp 5684 5757
all 5758
= 347 454
imp 5760 89
all 5761
imp 5762 89
= 1 454
imp 1096 5764
imp 1125 5765
all 5766
imp 5767 89
imp 5763 5768
imp 5769 89
* 454 1
= 5771 117
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
= 198 367
* 2173 454
= 174 5778
imp 5779 89
all 5780
imp 5781 89
* 3120 506
= 59 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 1126
all 5788
imp 5789 1142
imp 5789 89
imp 5791 1156
imp 5792 89
imp 5790 5793
imp 5794 89
imp 297 5795
imp 5782 5796
all 5797
all 5798
* 944 230
s 5800
* 5801 5
s 5802
= 1201 5803
imp 5804 89
all 5805
imp 5806 89
* 1 5803
+ 5808 1199
= 17 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5807 5814
imp 5815 89
imp 5816 89
imp 5799 5817
imp 5818 89
imp 5819 89
imp 1121 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5777 5828
imp 1175 5829
imp 5776 5830
imp 5770 5831
all 5832
all 5833
spec 1237 117 1594
spec 5834 17 5835
spec 5759 5 5836
spec 5673 1 5837
intro 5838
intro 5839
intro 5840
gen 5841
gen 5842
gen 5843
gen 5844
mp 1349 5578 5845
intro 5846
imp 1060 387
all 5848
all 5849
imp 5850 1079
imp 5851 89
imp 5852 89
imp 362 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
= 1201 1065
imp 5862 89
all 5863
imp 5864 89
+ 1070 1199
= 17 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5865 5871
imp 5872 89
imp 5873 89
imp 5850 5874
imp 5875 89
imp 5876 89
imp 362 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 415 5885
spec 1023 1 1594
spec 1022 0 5887
spec 5886 51 5888
spec 1055 1 1594
mp 1055 5889 5890
subst 5861 55 1 3225 5891
gen 5892
mp 1091 5847 5893
intro 5894
= 51 355
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 353 5900
imp 5901 89
= 51 290
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 288 5907
imp 5908 89
* 5 132
s 5910
+ 5911 1
= 5912 373
imp 5913 89
all 5914
imp 5915 89
+ 378 5910
= 51 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5909 5924
imp 366 5925
all 5926
all 5927
imp 5902 89
imp 5928 5929
imp 5930 89
imp 5931 89
imp 5902 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
spec 1053 51 1594
s 1840
= 347 5939
imp 5940 89
all 5941
imp 5942 89
* 1 5939
+ 5944 51
= 51 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5943 5950
imp 5951 89
s 1802
= 7 5953
imp 5954 89
all 5955
imp 5956 89
* 1 5953
+ 5958 5
= 51 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5957 5964
imp 5965 89
* 5 117
s 5967
+ 5968 1
* 371 51
s 5970
= 5969 5971
imp 5972 89
all 5973
imp 5974 89
* 1 5971
+ 5976 5967
= 51 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5975 5982
imp 5983 89
imp 5966 5984
imp 366 5985
all 5986
all 5987
imp 5952 89
imp 5988 5989
imp 5990 89
imp 5991 89
imp 5952 5992
imp 5993 89
spec 5935 51 1594
+ 346 0
= 5996 5939
spec 5941 0 1594
= 5996 1
+ 51 51
= 1 5939
= 5939 1
= 1 6000
= 6000 1
s 4204
= 6005 198
refl 6005
law 6007
subst 6006 4204 51 4217 6008
addS 51 0
law 6010
subst 6004 6005 346 6009 6011
refl 6000
law 6013
subst 6003 6000 346 6012 6014
= 5939 198
refl 5939
law 6017
subst 6016 1840 51 1855 6018
subst 6002 346 6000 6015 6019
subst 6001 5939 6000 6020 6018
+ 6000 0
add0 6000
law 6023
= 5996 4231
refl 5996
law 6026
subst 6025 346 6000 6015 6027
subst 5999 6022 6000 6024 6028
subst 5999 6000 5939 6021 6029
mp 5997 5998 6030
intro 6031
mp 5943 1594 6032
* 0 5939
+ 6034 51
= 51 6035
spec 5947 0 1594
= 1 6035
= 6035 1
+ 0 51
spec 3 51 1594
+ 1 51
= 6035 6042
= 6034 1
* 0 6000
spec 49 6000 1594
= 6034 48
refl 6034
law 6048
subst 6047 5939 6000 6020 6049
subst 6044 6045 0 6046 6050
refl 6035
law 6052
subst 6043 6034 0 6051 6053
subst 6039 6040 51 6041 6054
subst 6038 6035 51 6055 6053
mp 6036 6037 6056
intro 6057
mp 5949 6033 6058
intro 6059
mp 5952 1594 6060
mp 5988 1594 4293
mp 5952 6062 6060
intro 6063
mp 5991 6061 6064
intro 6065
mp 5994 5995 6066
intro 6067
mp 5937 5938 6068
intro 6069
gen 6070
mp 1056 5895 6071
intro 6072
imp 1519 522
all 6074
all 6075
= 1556 1525
imp 6077 89
all 6078
imp 6079 89
+ 1530 1554
= 17 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 6088 89
imp 6076 6089
imp 6090 89
imp 6091 89
imp 362 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
* 5 944
s 6101
+ 6102 1
= 6103 373
imp 6104 89
all 6105
imp 6106 89
+ 378 6101
= 132 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6107 6113
imp 6114 89
imp 297 6115
imp 2574 6116
all 6117
all 6118
= 2708 2580
imp 6120 89
all 6121
imp 6122 89
+ 2585 1304
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
imp 6131 89
imp 6119 6132
imp 6133 89
imp 6134 89
imp 362 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6131 4378
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
spec 4398 2775 4423
* 5 2090
s 6152
+ 6153 1
= 6154 373
imp 6155 89
all 6156
imp 6157 89
+ 378 6152
= 132 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 297 6166
imp 3681 6167
all 6168
all 6169
* 367 506
s 6171
+ 6172 1
= 6173 3686
imp 6174 89
all 6175
imp 6176 89
+ 3691 6171
= 17 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6177 6183
imp 6184 89
imp 6185 89
imp 6170 6186
imp 6187 89
imp 6188 89
imp 362 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
* 5 2173
s 6198
+ 6199 1
= 6200 373
imp 6201 89
all 6202
imp 6203 89
+ 378 6198
= 132 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6204 6210
imp 6211 89
imp 297 6212
imp 3883 6213
all 6214
all 6215
* 454 944
s 6217
+ 6218 1
= 6219 3888
imp 6220 89
all 6221
imp 6222 89
+ 3893 6217
= 17 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6223 6229
imp 6230 89
imp 6231 89
imp 6216 6232
imp 6233 89
imp 6234 89
imp 362 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
= 117 355
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 353 6248
imp 6249 89
= 230 6159
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6158 6255
imp 6256 89
imp 4529 6257
imp 3681 6258
all 6259
all 6260
= 117 6178
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6177 6266
imp 6267 89
imp 6268 89
imp 6261 6269
imp 6270 89
imp 6271 89
imp 6250 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
spec 6241 5 1594
spec 6275 1 1594
= 347 4571
imp 6280 89
all 6281
imp 6282 89
+ 4576 51
= 132 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6283 6289
imp 6290 89
spec 4623 51 4624
mp 4588 6292 4626
mp 6291 6293 1594
mp 362 1594 6294
= 6103 4633
imp 6296 89
all 6297
imp 6298 89
+ 4638 6101
= 367 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6299 6305
imp 6306 89
* 1 506
spec 4687 6308 4691
mp 4651 6309 4700
= 6154 4657
imp 6311 89
all 6312
imp 6313 89
+ 4662 6152
= 454 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6314 6320
imp 6321 89
imp 4736 6322
imp 4721 6323
= 6200 4761
imp 6325 89
all 6326
imp 6327 89
+ 4766 6198
= 506 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 920 6336
imp 3849 6337
all 6338
spec 6339 5 1594
spec 6324 1 6340
mp 2533 6341 1594
mp 4373 6342 4965
mp 6307 6310 6343
intro 6344
mp 2533 6345 5009
mp 6115 1594 6346
intro 6347
* 17 2090
s 6349
+ 6350 1
= 6351 5016
imp 6352 89
all 6353
imp 6354 89
+ 5021 6349
= 230 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
= 6154 5053
imp 6364 89
all 6365
imp 6366 89
+ 5058 6152
= 230 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6367 6373
imp 6374 89
subst 6375 367 1 5273 1594
subst 6363 454 5 5048 6376
mp 6115 1594 6377
intro 6378
mp 4631 6348 6379
intro 6380
dne 6381
intro 6382
intro 6383
gen 6384
gen 6385
mp 6119 1594 6386
mp 6131 6387 1594
intro 6388
mp 6134 6295 6389
intro 6390
mp 6137 6279 6391
intro 6392
mp 6277 6278 6393
intro 6394
intro 6395
mp 6144 1594 5306
intro 6397
dne 6398
mp 4377 6396 6399
intro 6400
mp 6131 1594 1594
intro 6402
intro 6403
mp 6144 1594 6404
intro 6405
dne 6406
mp 6131 6401 6407
intro 6408
mp 6145 6409 1594
mp 6243 1594 6410
intro 6411
gen 6412
mp 6147 1594 6413
intro 6414
dne 6415
mp 6197 1594 6416
intro 6417
gen 6418
mp 6150 6151 6419
intro 6420
dne 6421
intro 6422
mp 983 1594 5336
intro 6424
dne 6425
mp 901 6423 6426
intro 6427
mp 981 1594 1594
intro 6429
intro 6430
mp 983 1594 6431
intro 6432
dne 6433
mp 981 6428 6434
intro 6435
mp 984 1594 1594
intro 6437
intro 6438
mp 986 1594 6439
intro 6440
dne 6441
mp 984 6436 6442
intro 6443
mp 362 1594 1594
intro 6445
intro 6446
mp 986 1594 6447
intro 6448
dne 6449
mp 362 6444 6450
intro 6451
mp 987 6452 1594
mp 6143 1594 6453
intro 6454
gen 6455
mp 989 1594 6456
intro 6457
dne 6458
mp 6100 1594 6459
intro 6460
gen 6461
mp 992 1594 6462
intro 6463
dne 6464
intro 6465
gen 6466
gen 6467
gen 6468
mp 1024 6073 6469
intro 6470
* 251 454
s 6472
= 7 6473
imp 6474 89
all 6475
imp 6476 89
* 1 6473
+ 6478 5
= 506 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6477 6484
imp 6485 89
imp 6486 89
all 6487
imp 953 89
all 6489
imp 6490 89
= 2090 290
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 288 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
all 6501
spec 447 367 1594
spec 6502 230 6503
spec 6491 5 6504
= 174 6473
imp 6506 89
all 6507
imp 6508 89
+ 6478 17
= 506 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6509 6515
imp 6516 89
* 228 506
s 6518
= 7 6519
imp 6520 89
all 6521
imp 6522 89
* 1 6519
+ 6524 5
= 944 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6523 6530
imp 6531 89
= 174 698
imp 6533 89
all 6534
imp 6535 89
* 1 698
+ 6537 17
= 367 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
= 7 698
imp 6546 89
all 6547
imp 6548 89
+ 6537 5
= 367 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
* 228 367
s 6558
= 174 6559
imp 6560 89
all 6561
imp 6562 89
* 1 6559
+ 6564 17
= 454 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6563 6570
imp 6571 89
= 7 6559
imp 6573 89
all 6574
imp 6575 89
+ 6564 5
= 454 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6576 6582
imp 6583 89
imp 6584 109
imp 6572 6585
* 231 454
s 6587
= 174 6588
imp 6589 89
all 6590
imp 6591 89
* 1 6588
+ 6593 17
= 506 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6592 6599
imp 6600 89
= 7 6588
imp 6602 89
all 6603
imp 6604 89
+ 6593 5
= 506 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 109
imp 6601 6614
all 6615
* 251 506
s 6617
= 174 6618
imp 6619 89
all 6620
imp 6621 89
* 1 6618
+ 6623 17
= 944 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6622 6629
imp 6630 89
= 7 6618
imp 6632 89
all 6633
imp 6634 89
+ 6623 5
= 944 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6643 109
imp 6631 6644
all 6645
all 6646
= 2090 319
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 317 6652
imp 6653 89
= 2090 331
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 330 6659
imp 6660 89
imp 6661 109
imp 6654 6662
all 6663
all 6664
all 6665
spec 344 230 1594
spec 6666 132 6667
spec 6647 17 6668
spec 6616 1 6669
spec 6586 5 6670
= 391 132
imp 6672 89
all 6673
imp 6674 89
= 229 230
imp 6676 89
all 6677
imp 6678 89
imp 6532 6584
imp 6679 6680
imp 905 4832
all 6682
spec 6683 17 1594
spec 6681 1 6684
mp 6675 6685 1594
mp 6486 6686 1594
mp 6557 6671 6687
mp 6545 6688 1594
subst 6532 1 5 6689 1594
mp 6517 1594 6690
intro 6691
gen 6692
mp 6488 6505 6693
intro 6694
dne 6695
intro 6696
intro 6697
intro 6698
gen 6699
gen 6700
gen 6701
gen 6702
gen 6703
gen 6704
gen 6705
mp 978 6471 6706
intro 6707
imp 682 641
imp 602 6709
all 6710
+ 230 17
+ 6712 1
= 6713 5
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
imp 6720 89
imp 602 6721
imp 6722 89
imp 6723 89
all 6724
+ 367 117
+ 6726 1
= 6727 5
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 644 6732
imp 6733 89
imp 6734 89
imp 602 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
spec 654 118 1594
spec 6740 5 6741
imp 953 297
imp 505 6743
all 6744
all 6745
imp 6746 89
imp 576 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 920 873
imp 905 6756
all 6757
all 6758
imp 6759 89
all 6760
= 8 230
imp 6762 89
all 6763
imp 6764 89
imp 6765 641
imp 602 6766
all 6767
+ 367 1
= 6769 5
imp 6770 89
all 6771
imp 6772 89
imp 953 873
imp 505 6774
all 6775
all 6776
imp 6777 89
all 6778
imp 6779 89
imp 6773 6780
imp 6768 6781
imp 602 6782
+ 454 1
= 6784 5
imp 6785 89
all 6786
imp 6787 89
imp 4831 873
imp 810 6789
all 6790
all 6791
imp 6792 89
all 6793
imp 6794 89
imp 6788 6795
imp 644 6796
imp 602 6797
all 6798
+ 506 1
= 6800 5
imp 6801 89
all 6802
imp 6803 89
= 2173 818
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 816 6809
imp 6810 89
imp 6811 873
imp 810 6812
all 6813
all 6814
imp 6815 89
all 6816
imp 6817 89
imp 6804 6818
imp 644 6819
imp 602 6820
all 6821
all 6822
spec 886 132 1594
spec 6823 117 6824
spec 6799 17 6825
spec 6783 1 6826
mp 602 6827 1594
mp 6711 6828 1594
= 2859 6712
imp 6830 89
all 6831
imp 6832 89
= 6769 6726
imp 6834 89
all 6835
imp 6836 89
imp 6731 6773
imp 6837 6838
= 6784 17
imp 6840 89
all 6841
imp 6842 89
imp 113 6788
imp 6843 6844
all 6845
+ 132 5
spec 130 132 1594
spec 6846 6847 6848
spec 6839 1 6849
= 6847 6847
spec 6831 5 1594
refl 6847
law 6853
mp 6851 6852 6854
intro 6855
mp 6833 6850 6856
mp 6717 6857 1594
mp 5516 6829 6858
imp 4831 297
imp 2533 6860
all 6861
all 6862
imp 6863 89
imp 5606 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
s 3354
= 229 6873
imp 6874 89
all 6875
imp 6876 89
* 1 6873
+ 6878 132
= 5 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6877 6884
imp 6885 89
= 132 4366
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 4364 6891
imp 6892 89
= 117 4366
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 4364 6898
imp 6899 89
imp 6893 6900
imp 505 6901
all 6902
all 6903
imp 6904 89
imp 6886 6905
imp 6906 89
imp 6907 89
all 6908
imp 6765 730
imp 602 6910
all 6911
= 8 367
imp 6913 89
all 6914
imp 6915 89
imp 6916 796
imp 602 6917
all 6918
* 449 132
s 6920
= 174 6921
imp 6922 89
all 6923
imp 6924 89
* 1 6921
+ 6926 17
= 5 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6925 6932
imp 6933 89
= 230 818
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 816 6939
imp 6940 89
imp 6941 832
imp 2533 6942
all 6943
all 6944
imp 6945 89
imp 6934 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 637 6951
imp 6919 6952
imp 792 6953
imp 637 686
imp 602 6955
all 6956
= 5 6538
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6536 6962
imp 6963 89
= 367 913
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 911 6969
imp 6970 89
= 117 913
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 911 6976
imp 6977 89
imp 6971 6978
imp 810 6979
all 6980
all 6981
imp 6982 89
imp 6964 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 682 6988
imp 6957 6989
imp 678 6990
all 6991
spec 848 1 1594
spec 847 5 6993
spec 6992 117 6994
spec 6954 17 6995
mp 598 6996 1594
mp 6912 6997 1594
= 6727 17
imp 6999 89
all 7000
imp 7001 89
= 118 6726
imp 7003 89
all 7004
imp 7005 89
+ 454 132
= 133 7007
imp 7008 89
all 7009
imp 7010 89
+ 7007 1
= 7012 5
imp 7013 89
all 7014
imp 7015 89
imp 7016 858
imp 7011 7017
spec 5519 6712 5520
spec 7018 5 7019
+ 17 230
= 7021 6712
spec 7004 230 1594
spec 1810 230 1811
mp 7022 7023 7024
intro 7025
mp 7006 7020 7026
mp 7002 7027 1594
mp 122 6998 7028
= 1774 2614
imp 7030 89
all 7031
imp 7032 89
+ 2619 367
= 17 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
imp 4854 297
imp 2609 7042
all 7043
all 7044
imp 7045 89
imp 7041 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
spec 7052 1 1594
imp 953 6900
imp 505 7056
all 7057
all 7058
imp 7059 89
imp 6886 7060
imp 7061 89
spec 6867 17 1594
mp 6886 1594 1594
= 391 506
imp 7065 89
all 7066
imp 7067 89
= 230 4729
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 4727 7073
imp 7074 89
= 132 4729
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 4727 7080
imp 7081 89
imp 7075 7082
imp 7068 7083
= 230 913
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 911 7089
imp 7090 89
imp 6971 7091
imp 2609 7092
all 7093
spec 7094 5 1594
spec 7084 1 7095
mp 505 7096 1594
* 251 944
s 7098
= 7 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 5
= 2090 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
imp 7112 7075
imp 7068 7113
imp 4854 6971
imp 2609 7115
all 7116
spec 7117 5 1594
spec 7114 1 7118
mp 505 7119 1594
mp 953 7120 1594
mp 6893 7097 7121
intro 7122
intro 7123
gen 7124
gen 7125
mp 7059 7064 7126
intro 7127
mp 7062 7063 7128
intro 7129
mp 6869 7055 7130
intro 7131
intro 7132
mp 6904 1594 1594
intro 7134
intro 7135
mp 6906 1594 7136
intro 7137
dne 7138
mp 6904 7133 7139
intro 7140
intro 7064
intro 7142
mp 6906 1594 7143
intro 7144
dne 7145
mp 6886 7141 7146
intro 7147
mp 6907 7148 1594
mp 7054 1594 7149
intro 7150
gen 7151
mp 6909 7029 7152
intro 7153
dne 7154
mp 6872 1594 7155
intro 7156
gen 7157
mp 6761 6859 7158
intro 7159
dne 7160
intro 7161
mp 6717 1594 1594
intro 7163
intro 7164
mp 6719 1594 7165
intro 7166
dne 7167
mp 6717 7162 7168
intro 7169
mp 6711 1594 1594
intro 7171
intro 7172
mp 6719 1594 7173
intro 7174
dne 7175
mp 6711 7170 7176
intro 7177
mp 6720 1594 1594
intro 7179
intro 7180
mp 6722 1594 7181
intro 7182
dne 7183
mp 6720 7178 7184
intro 7185
mp 602 1594 1594
intro 7187
intro 7188
mp 6722 1594 7189
intro 7190
dne 7191
mp 602 7186 7192
intro 7193
mp 6723 7194 1594
mp 6755 1594 7195
intro 7196
gen 7197
mp 6725 6742 7198
intro 7199
dne 7200
gen 7201
gen 7202
gen 7203
gen 7204
mp 937 6708 7205
intro 7206
= 174 132
imp 7208 89
all 7209
imp 7210 89
imp 920 6900
imp 7211 7212
all 7213
all 7214
imp 7215 89
all 7216
imp 7217 89
imp 637 7218
all 7219
= 25 17
imp 7221 89
all 7222
imp 7223 89
spec 7219 5 1594
spec 97 5 1594
mp 7224 7225 7226
intro 7227
= 174 228
imp 7229 89
all 7230
imp 7231 89
imp 7232 7212
all 7233
all 7234
imp 7235 89
all 7236
imp 7237 89
imp 737 7238
imp 7219 7239
all 7240
imp 366 874
all 7242
all 7243
imp 7244 89
all 7245
imp 7246 89
imp 4259 7247
ind 7219
imp 4373 4093
imp 366 7250
all 7251
all 7252
spec 7245 0 1594
mp 7253 7254 4293
intro 7255
intro 7256
mp 7248 7249 7257
mp 637 1594 1594
= 174 231
imp 7260 89
all 7261
imp 7262 89
imp 953 832
imp 7263 7264
all 7265
all 7266
imp 7267 89
all 7268
imp 7269 89
imp 4736 89
all 7271
imp 920 89
all 7273
imp 7274 89
= 944 290
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 288 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
all 7285
spec 447 230 1594
spec 7286 132 7287
spec 7275 5 7288
imp 4831 6978
imp 453 7290
all 7291
all 7292
imp 7293 89
all 7294
imp 7295 89
* 228 230
s 7297
= 174 7298
imp 7299 89
all 7300
imp 7301 89
* 1 7298
+ 7303 17
= 5 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7302 7309
imp 7310 89
imp 7091 6978
imp 905 7312
all 7313
all 7314
imp 7315 89
imp 7311 7316
imp 7317 89
imp 7318 89
all 7319
= 420 230
imp 7321 89
all 7322
imp 7323 89
imp 6765 1423
imp 602 7325
all 7326
* 231 367
s 7328
= 174 7329
imp 7330 89
all 7331
imp 7332 89
* 1 7329
+ 7334 17
= 5 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7333 7340
imp 7341 89
= 367 946
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 943 7347
imp 7348 89
= 117 946
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 943 7354
imp 7355 89
imp 7349 7356
imp 505 7357
all 7358
all 7359
imp 7360 89
imp 7342 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 6765 7366
imp 7327 7367
imp 7324 7368
= 420 367
imp 7370 89
all 7371
imp 7372 89
imp 637 1280
imp 602 7374
all 7375
= 5 6510
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 6509 7381
imp 7382 89
= 454 4824
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 4822 7388
imp 7389 89
= 117 4824
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 4822 7395
imp 7396 89
imp 7390 7397
imp 810 7398
all 7399
all 7400
imp 7401 89
imp 7383 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 6916 7407
imp 7376 7408
imp 7373 7409
all 7410
= 506 818
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 816 7416
imp 7417 89
imp 7418 832
imp 810 7419
all 7420
all 7421
imp 7422 89
imp 806 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 637 7428
imp 799 7429
imp 792 7430
all 7431
all 7432
spec 848 5 1594
spec 7433 117 7434
spec 7411 17 7435
spec 7369 1 7436
mp 678 7437 1594
= 8 454
imp 7439 89
all 7440
imp 7441 89
imp 7442 1423
imp 602 7443
spec 7444 1 1594
mp 602 7445 1594
= 133 367
imp 7447 89
all 7448
imp 7449 89
= 25 230
imp 7451 89
all 7452
imp 7453 89
imp 5516 113
imp 7454 7455
spec 130 1 1594
spec 129 117 7457
spec 7456 230 7458
mp 682 7459 1594
mp 7450 7460 1594
mp 6916 7446 7461
intro 7462
intro 7463
gen 7464
mp 689 7438 7465
= 6784 132
imp 7467 89
all 7468
imp 7469 89
imp 6804 113
imp 4994 7471
spec 129 367 7457
spec 7472 117 7473
* 228 454
s 7475
= 7 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 5
= 506 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
= 8 506
imp 7490 89
all 7491
imp 7492 89
imp 7489 7493
= 8 944
imp 7495 89
all 7496
imp 7497 89
imp 953 7498
all 7499
= 8 2090
imp 7501 89
all 7502
imp 7503 89
imp 6498 7504
all 7505
all 7506
spec 853 367 1594
spec 7507 230 7508
spec 7500 17 7509
spec 7494 1 7510
mp 4736 7511 1594
mp 7442 7474 7512
mp 7470 7513 1594
mp 682 7466 7514
imp 4854 7356
imp 1519 7516
all 7517
all 7518
imp 7519 89
all 7520
imp 7521 89
spec 7520 1 1594
= 5 230
imp 7524 89
= 391 454
imp 7526 89
all 7527
imp 7528 89
= 367 6636
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 6635 7534
imp 7535 89
= 132 6636
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 6635 7541
imp 7542 89
imp 7536 7543
imp 7529 7544
= 230 4824
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 4822 7550
imp 7551 89
imp 7390 7552
imp 2533 7553
all 7554
spec 7555 5 1594
spec 7545 1 7556
mp 905 7557 1594
* 251 2090
s 7559
= 7 7560
imp 7561 89
all 7562
imp 7563 89
* 1 7560
+ 7565 5
= 2173 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7564 7571
imp 7572 89
imp 7573 7536
imp 7529 7574
imp 4878 7390
imp 2533 7576
all 7577
spec 7578 5 1594
spec 7575 1 7579
mp 905 7580 1594
mp 4831 7581 1594
mp 7091 7558 7582
intro 7583
= 25 367
imp 7585 89
all 7586
imp 7587 89
spec 4997 230 4998
spec 5004 230 5005
mp 453 7590 1594
mp 7588 7589 7591
mp 7525 7592 1594
mp 905 7584 7593
mp 6978 1594 7594
intro 7595
* 6 506
s 7597
= 174 7598
imp 7599 89
all 7600
imp 7601 89
* 1 7598
+ 7603 17
= 132 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7602 7609
imp 7610 89
subst 1765 5 230 1594 1767
* 449 944
s 7613
= 7 7614
imp 7615 89
all 7616
imp 7617 89
* 1 7614
+ 7619 5
= 2090 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7618 7625
imp 7626 89
* 1515 506
s 7628
= 7 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 5
= 132 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
= 229 7614
imp 7643 89
all 7644
imp 7645 89
+ 7619 132
= 2090 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7646 7652
imp 7653 89
* 1515 2090
s 7655
= 3486 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 230
= 2173 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
= 7 7656
imp 7670 89
all 7671
imp 7672 89
+ 7661 5
= 2173 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
= 132 1
imp 7681 7682
imp 7669 7683
* 1484 2173
s 7685
= 174 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 17
= 3120 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
= 7 7686
imp 7700 89
all 7701
imp 7702 89
+ 7691 5
= 3120 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7703 7709
imp 7710 89
imp 7711 109
imp 7699 7712
all 7713
* 251 3120
s 7715
= 174 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 17
= 3160 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
= 7 7716
imp 7730 89
all 7731
imp 7732 89
+ 7721 5
= 3160 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7733 7739
imp 7740 89
imp 7741 109
imp 7729 7742
all 7743
all 7744
= 4929 319
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 317 7750
imp 7751 89
= 4929 331
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 330 7757
imp 7758 89
imp 7759 109
imp 7752 7760
all 7761
all 7762
all 7763
spec 344 944 1594
spec 7764 506 7765
spec 7745 230 7766
spec 7714 117 7767
spec 7684 1 7768
mp 7654 7769 1594
mp 7627 7770 1594
subst 7642 117 1 7771 1594
intro 7772
* 6 2090
s 7774
= 174 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 17
= 2173 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
refl 230
law 7789
subst 5678 230 5 7612 7790
subst 7788 5 230 7791 1594
mp 7627 7773 7792
subst 7611 230 5 7612 7793
mp 6978 1594 7794
intro 7795
mp 7525 7596 7796
intro 7797
dne 7798
intro 7799
intro 7800
gen 7801
gen 7802
mp 7293 7523 7803
intro 7804
intro 7805
mp 7315 1594 1594
intro 7807
intro 7808
mp 7317 1594 7809
intro 7810
dne 7811
mp 7315 7806 7812
intro 7813
mp 7311 1594 1594
intro 7815
intro 7816
mp 7317 1594 7817
intro 7818
dne 7819
mp 7311 7814 7820
intro 7821
mp 7318 7822 1594
mp 7522 1594 7823
intro 7824
gen 7825
mp 7320 7515 7826
intro 7827
dne 7828
mp 7296 1594 7829
intro 7830
gen 7831
mp 7272 7289 7832
intro 7833
dne 7834
mp 7270 1594 7835
intro 7836
gen 7837
mp 7217 7259 7838
intro 7839
dne 7840
intro 7841
= 25 173
imp 7843 89
all 7844
imp 7845 89
imp 191 113
imp 7846 7847
spec 129 198 7457
spec 7848 17 7849
spec 107 1 1594
mp 107 7850 7851
mp 737 7852 1594
mp 637 7842 7853
intro 7854
intro 7855
gen 7856
mp 7241 7258 7857
mp 7220 7228 7858
intro 7859
intro 7860
intro 7861
gen 7862
gen 7863
gen 7864
gen 7865
mp 887 7207 7866
intro 7867
mp 294 1594 1594
intro 7869
intro 7870
mp 296 1594 7871
intro 7872
dne 7873
+ 5 289
= 7875 132
spec 7452 289 1594
* 5 313
+ 17 7878
= 7879 1
refl 132
law 7881
subst 5583 132 290 1594 7882
= 25 42
spec 15 5 1594
spec 7884 289 7885
subst 7880 290 132 7883 7886
mp 7876 7877 7887
intro 7888
mp 7454 1594 7889
intro 7890
gen 7891
mp 293 7874 7892
intro 7893
dne 7894
intro 7895
gen 7896
gen 7897
gen 7898
gen 7899
mp 854 7868 7900
intro 7901
= 7 132
imp 7903 89
all 7904
imp 7905 89
* 6 230
s 7907
* 7908 1
* 7298 17
s 7910
= 7909 7911
imp 7912 89
all 7913
imp 7914 89
imp 7906 7915
all 7916
imp 7917 89
all 7918
imp 209 686
imp 602 7920
all 7921
* 6 367
s 7923
* 7924 1
* 4723 17
s 7926
= 7925 7927
imp 7928 89
all 7929
imp 7930 89
imp 737 7931
all 7932
imp 7933 89
all 7934
imp 7935 89
imp 7922 7936
imp 678 7937
spec 754 17 1594
spec 7938 5 7939
mp 792 7940 1594
mp 799 7941 1594
= 391 7298
imp 7943 89
all 7944
imp 7945 89
+ 7303 117
= 5 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7946 7952
imp 7953 89
imp 920 6978
imp 905 7955
all 7956
all 7957
imp 7958 89
imp 7954 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
* 313 5
s 7965
* 312 230
+ 7967 17
* 7966 7968
+ 230 7969
= 7970 319
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 317 7975
imp 7976 89
* 7329 117
s 7978
* 7328 454
+ 7980 132
* 7979 7981
+ 454 7982
= 7983 818
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 816 7988
imp 7989 89
imp 825 7990
imp 810 7991
all 7992
all 7993
imp 7994 89
imp 7977 7995
imp 7996 89
s 298
* 283 132
+ 7999 5
* 7998 8000
+ 132 8001
spec 7962 8002 1594
= 25 312
imp 8004 89
all 8005
imp 8006 89
imp 126 5003
spec 180 5 1594
spec 8008 283 8009
= 133 312
imp 8011 89
all 8012
imp 8013 89
= 25 132
imp 8015 89
all 8016
imp 8017 89
= 118 230
imp 8019 89
all 8020
imp 8021 89
imp 5516 126
imp 8022 8023
= 133 17
imp 8025 89
all 8026
imp 8027 89
imp 113 858
imp 8028 8029
all 8030
spec 130 5 1594
spec 8031 117 8032
spec 8024 283 8033
mp 8018 8034 1594
+ 4593 1
= 8036 312
imp 8037 89
all 8038
imp 8039 89
= 133 4593
imp 8041 89
all 8042
imp 8043 89
* 51 230
= 2859 8045
imp 8046 89
all 8047
imp 8048 89
+ 8045 1
= 8050 5
imp 8051 89
all 8052
imp 8053 89
imp 8054 5516
imp 8049 8055
= 6769 17
imp 8057 89
all 8058
imp 8059 89
imp 113 6773
imp 8060 8061
all 8062
spec 130 117 1594
spec 8063 3362 8064
spec 8056 283 8065
= 117 3362
imp 7682 5516
spec 115 117 1594
spec 8068 3362 8069
= 1 4593
spec 56 117 1594
refl 3362
law 8073
subst 8071 3362 117 8072 8074
mp 8067 8070 8075
mp 8044 8066 8076
= 133 132
imp 8078 89
all 8079
imp 8080 89
= 420 251
imp 8082 89
all 8083
imp 8084 89
= 420 228
imp 8086 89
all 8087
imp 8088 89
= 8050 236
imp 8090 89
all 8091
imp 8092 89
imp 5516 8093
imp 8089 8094
= 420 231
imp 8096 89
all 8097
imp 8098 89
+ 3360 1
= 8100 526
imp 8101 89
all 8102
imp 8103 89
imp 113 8104
imp 8099 8105
all 8106
= 8100 153
imp 8108 89
all 8109
imp 8110 89
imp 113 8111
imp 792 8112
all 8113
all 8114
spec 162 51 1594
spec 8115 173 8116
spec 8107 117 8117
spec 8095 117 8118
spec 424 17 1594
mp 8085 8119 8120
spec 97 117 1594
mp 8081 8121 8122
mp 8040 8077 8123
mp 8014 8035 8124
mp 8007 8010 8125
mp 317 1594 8126
* 1 8000
+ 8128 132
* 8129 284
+ 8130 5
= 8002 8131
spec 7972 8129 1594
s 769
* 8134 7968
+ 230 8135
* 1 7968
+ 8137 230
* 8138 313
+ 8139 17
= 8136 8140
* 7298 1
s 8142
* 7297 367
+ 8144 5
* 8143 8145
+ 367 8146
* 1 8145
+ 8148 367
* 8149 7298
+ 8150 5
= 8147 8151
all 8152
* 7329 1
s 8154
* 7328 17
+ 8156 5
* 8155 8157
+ 17 8158
* 1 8157
+ 8160 17
* 8161 7329
+ 8162 5
= 8159 8163
all 8164
all 8165
spec 767 283 1594
spec 8166 132 8167
spec 8153 5 8168
spec 8141 1 8169
mp 8132 8133 8170
intro 8171
mp 7974 8127 8172
intro 8173
mp 7977 1594 8174
* 812 1
= 8176 7982
imp 8177 89
all 8178
imp 8179 89
* 6473 1
= 8181 5
imp 8182 89
all 8183
imp 8184 89
+ 506 5
= 8186 6510
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 6509 8191
imp 8192 89
imp 8185 8193
imp 6517 8194
+ 8144 117
* 7911 8196
= 174 6519
imp 8198 89
all 8199
imp 8200 89
+ 6524 17
= 944 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8201 8207
imp 8208 89
* 6519 1
= 8210 5
imp 8211 89
all 8212
imp 8213 89
+ 944 5
= 8215 8202
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8201 8220
imp 8221 89
imp 8214 8222
imp 8209 8223
all 8224
= 174 7099
imp 8226 89
all 8227
imp 8228 89
+ 7104 17
= 2090 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8229 8235
imp 8236 89
* 7099 1
= 8238 5
imp 8239 89
all 8240
imp 8241 89
+ 2090 5
= 8243 8230
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8229 8248
imp 8249 89
imp 8242 8250
imp 8237 8251
all 8252
all 8253
= 2173 319
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 317 8259
imp 8260 89
+ 2173 5
= 8262 319
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 317 8267
imp 8268 89
imp 773 8269
imp 8261 8270
all 8271
all 8272
all 8273
spec 787 367 1594
spec 8274 230 8275
spec 8254 5 8276
spec 8225 1 8277
spec 8195 8197 8278
mp 825 8279 1594
= 8176 7979
imp 8281 89
all 8282
imp 8283 89
* 449 454
s 8285
* 8286 132
s 8287
= 8181 8288
imp 8289 89
all 8290
imp 8291 89
* 8288 5
= 8181 8293
imp 8294 89
all 8295
imp 8296 89
imp 8292 8297
= 8210 17
imp 8299 89
all 8300
imp 8301 89
= 8210 69
imp 8303 89
all 8304
imp 8305 89
imp 8302 8306
all 8307
spec 622 7908 1594
spec 8308 7911 8309
spec 8298 8196 8310
= 7 367
imp 8312 89
all 8313
imp 8314 89
* 6 454
s 8316
* 8317 1
= 8318 8288
imp 8319 89
all 8320
imp 8321 89
imp 8315 8322
spec 8323 5 1594
mp 810 8324 1594
mp 8284 8311 8325
mp 8180 8280 8326
intro 8327
intro 8328
gen 8329
gen 8330
mp 7994 8175 8331
intro 8332
mp 7997 8003 8333
intro 8334
mp 7964 1594 8335
intro 8336
gen 8337
mp 7919 7942 8338
intro 8339
dne 8340
intro 8341
intro 8342
intro 8343
gen 8344
gen 8345
gen 8346
gen 8347
mp 849 7902 8348
intro 8349
mp 317 1594 1594
intro 8351
intro 8352
mp 325 1594 8353
intro 8354
dne 8355
mp 317 1594 8356
mp 323 1594 1594
intro 8358
intro 8359
mp 325 1594 8360
intro 8361
dne 8362
+ 367 17
= 8364 7947
imp 8365 89
all 8366
imp 8367 89
= 8142 17
imp 8369 89
all 8370
+ 454 117
+ 7334 132
= 8372 8373
imp 8374 89
all 8375
imp 8376 89
* 8 7298
+ 8378 117
= 8364 8379
spec 8375 8 1594
* 18 7329
+ 8382 132
= 1809 8383
* 5 7298
+ 8385 117
refl 367
law 8387
subst 5764 367 8386 1594 8388
* 17 7329
+ 8390 132
+ 8391 1
= 8392 8383
* 7329 5
= 1 8394
refl 8142
law 8396
subst 8395 8142 17 1594 8397
subst 3205 17 8142 8398 3207
+ 8391 8394
= 8400 1
* 1 1727
* 5 1727
+ 1025 117
+ 8403 8404
+ 5 8405
+ 2816 8406
+ 8402 8407
+ 1 8408
= 1 8383
= 8383 1
+ 8403 1025
+ 5 8412
+ 2816 8413
+ 8402 8414
+ 1 8415
+ 8416 117
* 230 367
* 5 8418
* 17 8418
* 17 367
+ 8420 8421
+ 17 8422
+ 368 8423
+ 8419 8424
+ 5 8425
+ 8426 132
= 8427 1
+ 8415 117
+ 1 8429
+ 8425 132
+ 5 8431
= 8432 8
= 8431 1
+ 8414 117
+ 8402 8435
+ 8424 132
+ 8419 8437
+ 8419 1
= 8438 8439
= 8437 1
+ 8413 117
+ 2816 8442
+ 8423 132
+ 368 8444
+ 368 1
= 8445 8446
= 8444 1
+ 8412 117
+ 5 8449
+ 8422 132
+ 17 8451
= 8452 25
+ 8422 1
+ 8421 1
+ 8420 8455
= 8454 8456
* 367 454
* 117 8458
+ 8459 5
+ 8460 1
+ 8459 8
= 8461 8462
all 8463
spec 23 8403 1594
spec 8464 1025 8465
spec 8457 117 8466
refl 8450
law 8468
subst 8453 8449 8405 8467 8469
+ 8423 1
+ 17 8454
= 8471 8472
+ 117 8
= 164 8474
all 8475
spec 23 5 1594
spec 8476 8412 8477
spec 8473 117 8478
subst 8448 8450 8406 8470 8479
refl 8443
law 8481
subst 8447 8442 8406 8480 8482
+ 8424 1
+ 368 8471
= 8484 8485
* 17 454
+ 8487 5
+ 8488 1
+ 8487 8
= 8489 8490
all 8491
spec 23 2816 1594
spec 8492 8413 8493
spec 8486 117 8494
subst 8441 8443 8407 8483 8495
refl 8436
law 8497
subst 8440 8435 8407 8496 8498
+ 8425 1
+ 8419 8484
= 8500 8501
* 17 8458
+ 8503 5
+ 8504 1
+ 8503 8
= 8505 8506
all 8507
spec 23 8402 1594
spec 8508 8414 8509
spec 8502 117 8510
subst 8434 8436 8408 8499 8511
refl 8430
law 8513
subst 8433 8429 8408 8512 8514
+ 8426 1
+ 5 8500
= 8516 8517
spec 23 1 1594
spec 22 8415 8519
spec 8518 117 8520
subst 8428 8430 8409 8515 8521
+ 1 132
= 8383 8523
= 8382 1
+ 1727 230
+ 51 8526
* 13 8527
+ 5 17
+ 8418 367
+ 51 8530
* 8529 8531
= 8532 1
+ 8402 2816
+ 1 8534
+ 8535 8413
+ 8419 368
+ 5 8537
+ 8538 8423
= 8539 1
+ 8534 8413
+ 1 8541
+ 8537 8423
+ 5 8543
= 8544 8
+ 8537 1
+ 8419 8446
= 8546 8547
spec 8508 2816 8509
spec 8548 8413 8549
refl 8542
law 8551
subst 8545 8541 8415 8550 8552
+ 8538 1
+ 5 8546
= 8554 8555
spec 22 8534 8519
spec 8556 8413 8557
subst 8540 8542 8416 8553 8558
* 1 8527
* 5 8527
+ 8560 8561
* 5 8531
* 17 8531
+ 8563 8564
= 8565 1
+ 8535 8561
+ 8538 8564
= 8568 8554
= 8564 1
* 5 8526
+ 2914 8571
* 17 8530
+ 1841 8573
= 8574 1
+ 5 8571
+ 17 8573
= 8577 25
+ 8418 1
* 17 8579
+ 8420 70
= 8580 8581
* 117 8
+ 153 611
= 8583 8584
all 8585
spec 74 5 1594
spec 8586 1727 8587
spec 8582 230 8588
refl 8576
law 8590
subst 8578 8571 8412 8589 8591
+ 1 8573
= 8574 8593
spec 53 5 1594
refl 8572
law 8596
subst 8594 2914 5 8595 8597
subst 8575 8576 8413 8592 8598
* 17 420
+ 1841 70
= 8600 8601
spec 8586 51 8587
spec 8602 8526 8603
subst 8570 8572 8413 8599 8604
refl 8567
law 8606
subst 8569 8561 8413 8605 8607
+ 1 8564
= 8565 8609
= 8563 1
* 1 8526
+ 52 8612
* 5 8530
+ 2914 8614
= 8615 1
+ 1 8612
+ 5 8614
= 8618 8
* 5 8579
+ 8419 59
= 8620 8621
spec 73 1727 2925
spec 8622 230 8623
refl 8617
law 8625
subst 8619 8612 8534 8624 8626
+ 1 8614
= 8615 8628
refl 8613
law 8630
subst 8629 52 1 2918 8631
subst 8616 8617 8535 8627 8632
spec 2924 8526 2926
subst 8611 8613 8535 8633 8634
refl 8562
law 8636
subst 8610 8560 8535 8635 8637
subst 8566 8567 8536 8608 8638
* 8529 1
+ 59 70
= 8640 8641
spec 79 5 2904
spec 8642 8527 8643
subst 8533 8562 8536 8639 8644
subst 8533 8536 8416 8559 8645
* 13 7298
* 8529 7329
= 8648 8640
= 7329 1
+ 8526 51
+ 8530 51
= 8652 1
+ 1727 2790
+ 8418 420
+ 51 8579
= 8655 8656
+ 8458 8
+ 8458 1
+ 5 8659
= 8658 8660
all 8661
spec 34 1727 1594
spec 8662 51 8663
spec 8657 230 8664
+ 1727 2864
+ 367 51
+ 8418 8667
= 8668 8579
+ 1 367
= 6769 8670
spec 15 230 1594
spec 8671 51 8672
refl 8666
law 8674
subst 8669 2864 2790 8673 8675
+ 8530 1
+ 8418 6769
= 8677 8678
+ 8458 5
+ 8680 1
= 8681 8658
all 8682
spec 23 1727 1594
spec 8683 230 8684
spec 8679 51 8685
subst 8653 8666 8654 8676 8686
subst 8653 8654 8527 8665 8687
s 8526
= 1 8652
+ 8526 0
s 8691
+ 8530 0
s 8693
= 8694 198
add0 8526
law 8696
refl 8692
law 8698
subst 8695 8691 8526 8697 8699
addS 8526 0
law 8701
subst 8653 8692 8689 8700 8702
refl 8651
law 8704
subst 8690 8651 8689 8703 8705
= 7329 198
= 7328 1
* 2788 230
* 2790 367
= 8710 1
+ 230 1727
spec 8671 1727 8672
+ 8045 1727
* 51 367
+ 8715 8418
+ 1 8418
= 8716 8717
spec 56 230 1594
refl 8714
law 8720
subst 8718 8045 230 8719 8721
spec 2851 230 2852
subst 8711 8714 8712 8722 8723
subst 8711 8712 8526 8713 8724
* 1 367
= 7328 8726
refl 7297
law 8728
subst 8727 228 2788 2883 8729
subst 8708 8709 8526 8725 8730
refl 7298
law 8732
subst 8707 7297 8526 8731 8733
subst 8650 8689 8651 8706 8734
subst 8650 8651 8527 8688 8735
refl 8647
law 8737
subst 8649 7298 8527 8736 8738
= 8382 7334
spec 7884 1 7885
refl 8378
law 8742
subst 8740 8 13 8741 8743
subst 8525 8647 8528 8739 8744
subst 8525 8528 8416 8646 8745
refl 8379
law 8747
subst 8524 8378 8416 8746 8748
subst 8411 8417 8409 8522 8749
subst 8410 8379 8409 8750 8748
+ 8406 8535
+ 8421 132
+ 8420 8753
+ 17 8754
+ 8755 8538
= 8756 1
+ 2816 8405
+ 8402 8758
+ 1 8759
+ 5 8760
+ 368 8754
+ 8419 8762
+ 5 8763
+ 17 8764
= 8765 1
+ 5 8759
+ 1 8767
+ 17 8763
+ 5 8769
= 8770 8
= 8769 1
+ 5 8758
+ 8402 8773
+ 17 8762
+ 8419 8775
= 8776 8439
+ 17 8446
+ 368 25
= 8778 8779
+ 5 118
= 8474 8781
all 8782
spec 34 5 1594
spec 8783 2816 8784
spec 8780 8405 8785
refl 8774
law 8787
subst 8777 8773 8407 8786 8788
+ 17 8439
+ 8419 25
= 8790 8791
spec 8783 8402 8784
spec 8792 8758 8793
subst 8772 8774 8408 8789 8794
refl 8768
law 8796
subst 8771 8767 8408 8795 8797
spec 8783 1 8784
spec 32 8759 8799
subst 8766 8768 8409 8798 8800
+ 8405 8535
+ 5 8802
+ 8754 8538
+ 17 8804
= 8805 25
= 8804 1
+ 2816 8404
+ 8402 8808
+ 1 8809
+ 8403 8810
+ 368 8753
+ 8419 8812
+ 5 8813
+ 8420 8814
= 8815 1
+ 8403 8809
+ 1 8817
+ 8420 8813
+ 5 8819
= 8820 8
= 8819 1
+ 8403 8808
+ 8402 8823
+ 8420 8812
+ 8419 8825
= 8826 8439
+ 8420 8446
+ 8420 1
+ 368 8829
= 8828 8830
+ 8459 1
+ 5 8832
= 8462 8833
all 8834
spec 34 8403 1594
spec 8835 2816 8836
spec 8831 8404 8837
refl 8824
law 8839
subst 8827 8823 8758 8838 8840
+ 8420 8439
+ 8419 8829
= 8842 8843
spec 8835 8402 8836
spec 8844 8808 8845
subst 8822 8824 8759 8841 8846
refl 8818
law 8848
subst 8821 8817 8759 8847 8849
+ 8420 8
+ 5 8829
= 8851 8852
spec 8835 1 8836
spec 8853 8809 8854
subst 8816 8818 8760 8850 8855
+ 8404 8535
+ 8403 8857
+ 8753 8538
+ 8420 8859
= 8860 8829
= 8859 1
+ 2816 117
+ 8402 8863
+ 1 8864
+ 1025 8865
+ 368 132
+ 8419 8867
+ 5 8868
+ 8421 8869
= 8870 1
+ 1025 8864
+ 1 8872
+ 8421 8868
+ 5 8874
= 8875 8
= 8874 1
+ 1025 8863
+ 8402 8878
+ 8421 8867
+ 8419 8880
= 8881 8439
+ 8421 8446
+ 368 8455
= 8883 8884
+ 2733 8
+ 2733 1
+ 5 8887
= 8886 8888
all 8889
spec 34 1025 1594
spec 8890 2816 8891
spec 8885 117 8892
refl 8879
law 8894
subst 8882 8878 8808 8893 8895
+ 8421 8439
+ 8419 8455
= 8897 8898
spec 8890 8402 8891
spec 8899 8863 8900
subst 8877 8879 8809 8896 8901
refl 8873
law 8903
subst 8876 8872 8809 8902 8904
+ 8421 8
+ 5 8455
= 8906 8907
spec 8890 1 8891
spec 8908 8864 8909
subst 8871 8873 8810 8905 8910
+ 117 8535
+ 1025 8912
+ 132 8538
+ 8421 8914
= 8915 8455
= 8914 1
+ 117 8534
+ 1 8918
+ 132 8537
+ 5 8920
= 8921 8
= 8920 1
+ 117 2816
+ 8402 8924
+ 132 368
+ 8419 8926
= 8927 8439
= 133 8523
spec 15 117 1594
spec 8929 2816 8930
refl 8925
law 8932
subst 8928 8924 8863 8931 8933
+ 132 8439
+ 8419 133
= 8935 8936
+ 230 8
+ 5 2859
= 8938 8939
all 8940
spec 34 117 1594
spec 8941 8402 8942
spec 8937 2816 8943
subst 8923 8925 8864 8934 8944
refl 8919
law 8946
subst 8922 8918 8864 8945 8947
+ 132 8
+ 5 133
= 8949 8950
spec 8941 1 8942
spec 8951 8534 8952
subst 8917 8919 8865 8948 8953
refl 8913
law 8955
subst 8916 8912 8865 8954 8956
+ 8753 1
+ 8421 133
= 8958 8959
+ 2733 5
+ 8961 1
= 8962 8886
all 8963
spec 23 1025 1594
spec 8964 117 8965
spec 8960 8535 8966
subst 8862 8913 8866 8957 8967
subst 8862 8866 8810 8911 8968
refl 8858
law 8970
subst 8861 8857 8810 8969 8971
+ 8754 1
+ 8420 8958
= 8973 8974
spec 8464 8404 8465
spec 8975 8535 8976
subst 8807 8858 8811 8972 8977
subst 8807 8811 8760 8856 8978
refl 8803
law 8980
subst 8806 8802 8760 8979 8981
+ 8755 1
+ 17 8973
= 8983 8984
spec 8476 8405 8477
spec 8985 8535 8986
subst 8757 8803 8761 8982 8987
subst 8757 8761 8409 8801 8988
+ 8406 8142
+ 8755 8394
= 8991 8983
= 8394 1
* 8527 1
* 8531 5
= 8995 1
* 8526 1
+ 55 8997
* 8530 5
+ 348 8999
= 9000 1
+ 1 8997
+ 5 8999
= 9003 8
= 8999 1
* 1727 1
+ 9006 2807
* 8418 5
+ 9008 2828
= 9009 1
+ 8402 2807
+ 8419 2828
= 9012 8439
= 5685 8726
spec 66 230 1594
spec 9014 1 9015
refl 9011
law 9017
subst 9013 2807 2816 9016 9018
+ 1 2828
= 9009 9020
= 9008 1
* 132 2816
* 230 368
= 9024 1
* 2773 230
spec 2809 230 2811
* 1104 230
* 2814 367
= 9029 8726
refl 9028
law 9031
subst 9030 1104 2773 2820 9032
= 1 9029
spec 2827 230 2834
subst 9034 9028 9023 9035 9032
subst 9025 9028 9026 9033 9036
subst 9025 9026 8402 9027 9037
* 132 2807
* 230 2828
= 9040 2807
refl 9039
law 9042
subst 9041 2807 2816 9016 9043
* 8418 1
* 230 5685
= 9045 9046
spec 2832 230 2833
spec 9047 1 9048
subst 9022 9039 9023 9044 9049
subst 9022 9023 8402 9038 9050
refl 9007
law 9052
subst 9021 9006 8402 9051 9053
subst 9010 9011 8534 9019 9054
* 8530 1
+ 9045 5685
= 9056 9057
* 8680 1
* 8458 1
+ 9060 59
= 9059 9061
all 9062
spec 80 1727 1594
spec 9063 230 9064
spec 9058 1 9065
subst 9005 9007 8534 9055 9066
refl 9002
law 9068
subst 9004 8997 8534 9067 9069
+ 1 8999
= 9000 9071
refl 8998
law 9073
subst 9072 55 1 3225 9074
subst 9001 9002 8535 9070 9075
* 8531 1
+ 55 9056
= 9077 9078
spec 1867 8526 1868
spec 9079 1 9080
subst 8996 8998 8535 9076 9081
= 8394 64
subst 9083 7298 8527 8736 8397
subst 8993 8994 8535 9082 9084
refl 8990
law 9086
subst 8992 8142 8535 9085 9087
+ 1 8394
= 8400 9089
= 8391 1
= 8391 8523
= 8390 1
= 8390 70
refl 8385
law 9095
subst 9094 7298 8527 8736 9096
subst 9093 8561 8413 8605 9097
refl 8386
law 9099
subst 9092 8385 8413 9098 9100
subst 9091 8442 8406 8480 9101
+ 8386 8142
refl 9103
law 9104
subst 9090 8386 8406 9102 9105
subst 8401 8990 8752 9088 9106
subst 8401 8752 8409 8989 9107
subst 8401 8409 8379 8751 9108
subst 8393 8142 17 8399 9109
subst 8384 8386 367 8389 9110
mp 8380 8381 9111
intro 9112
mp 8377 1594 9113
intro 9114
gen 9115
mp 8371 1594 9116
intro 9117
dne 9118
mp 8368 1594 9119
intro 9120
gen 9121
mp 322 8363 9122
intro 9123
dne 9124
mp 778 8357 9125
intro 9126
intro 9127
intro 9128
gen 9129
gen 9130
gen 9131
gen 9132
gen 9133
mp 788 8350 9134
intro 9135
* 132 117
+ 9137 17
* 888 9138
+ 117 9139
= 9140 1
* 1 5967
* 1 1762
* 117 117
* 17 9144
* 1 9145
+ 17 1762
+ 5 9147
+ 9146 9148
+ 9143 9149
+ 9142 9150
+ 64 9151
* 5 9138
+ 9153 117
* 9154 228
+ 9155 17
= 1 9156
= 9156 1
+ 9146 9147
+ 9143 9159
+ 9142 9160
+ 64 9161
+ 9162 5
* 5 2775
* 5 1199
* 117 2782
* 5 9166
+ 117 1199
+ 9167 9168
+ 9165 9169
+ 9164 9170
+ 1761 9171
+ 9172 17
= 9173 1
+ 9161 5
+ 64 9175
+ 9171 17
+ 1761 9177
+ 1761 1
= 9178 9179
= 9177 1
+ 9160 5
+ 9142 9182
+ 9170 17
+ 9164 9184
+ 9164 1
= 9185 9186
= 9184 1
+ 9159 5
+ 9143 9189
+ 9169 17
+ 9165 9191
+ 9165 1
= 9192 9193
= 9191 1
+ 9147 5
+ 9146 9196
+ 9168 17
+ 9167 9198
+ 9167 1
= 9199 9200
= 9198 1
+ 5 1762
+ 17 9203
+ 117 25
+ 17 118
= 9205 9206
all 8951
spec 34 17 1594
spec 9208 5 9209
spec 9207 1762 9210
+ 1762 5
+ 17 9212
+ 1199 17
+ 117 9214
= 9215 118
+ 1199 1
+ 1 1199
= 9217 9218
spec 15 1762 1594
spec 9219 5 9220
refl 9213
law 9222
subst 9216 9212 9203 9221 9223
+ 9168 1
+ 117 9217
= 9225 9226
+ 6847 1
= 9228 8949
all 9229
spec 23 17 1594
spec 9230 1762 9231
spec 9227 5 9232
subst 9202 9213 9204 9224 9233
subst 9202 9204 9148 9211 9234
refl 9197
law 9236
subst 9201 9196 9148 9235 9237
+ 9169 1
+ 9167 9225
= 9239 9240
* 230 230
* 132 9242
* 17 9243
+ 9244 5
+ 9245 1
+ 9244 8
= 9246 9247
all 9248
spec 23 9146 1594
spec 9249 9147 9250
spec 9241 5 9251
subst 9195 9197 9149 9238 9252
refl 9190
law 9254
subst 9194 9189 9149 9253 9255
+ 9170 1
+ 9165 9239
= 9257 9258
* 17 1727
+ 9260 5
+ 9261 1
+ 9260 8
= 9262 9263
all 9264
spec 23 9143 1594
spec 9265 9159 9266
spec 9259 5 9267
subst 9188 9190 9150 9256 9268
refl 9183
law 9270
subst 9187 9182 9150 9269 9271
+ 9171 1
+ 9164 9257
= 9273 9274
* 17 994
+ 9276 5
+ 9277 1
+ 9276 8
= 9278 9279
all 9280
spec 23 9142 1594
spec 9281 9160 9282
spec 9275 5 9283
subst 9181 9183 9151 9272 9284
refl 9176
law 9286
subst 9180 9175 9151 9285 9287
+ 9172 1
+ 1761 9273
= 9289 9290
+ 9212 1
+ 1762 8
= 9292 9293
all 9294
spec 23 64 1594
spec 9295 9161 9296
spec 9291 5 9297
subst 9174 9176 9152 9288 9298
= 9156 42
= 9155 1
+ 9143 17
+ 64 9302
* 9303 1837
+ 9165 117
+ 1761 9305
* 9306 2788
= 9307 1
+ 64 9142
+ 9309 9160
+ 1761 9164
+ 9311 1
+ 1761 9186
= 9312 9313
spec 9295 9142 9296
spec 9314 9160 9315
* 64 1837
* 9302 1837
+ 9317 9318
* 1761 2788
* 9305 2788
+ 9320 9321
= 9322 1
+ 9309 9318
+ 9311 9321
= 9325 9312
= 9321 1
+ 9143 9146
+ 9328 9147
+ 9165 9167
+ 9330 1
+ 9165 9200
= 9331 9332
spec 9265 9146 9266
spec 9333 9147 9334
* 9143 1837
* 17 1837
+ 9336 9337
* 9165 2788
* 117 2788
+ 9339 9340
= 9341 1
+ 9328 9337
+ 9330 9340
= 9344 9331
= 9340 1
+ 1841 1762
+ 1843 1199
= 9348 9218
refl 9347
law 9350
subst 9349 1841 17 1849 9351
spec 3399 117 3406
subst 9346 9347 9147 9352 9353
refl 9343
law 9355
subst 9345 9337 9147 9354 9356
+ 1 9340
= 9341 9358
= 9339 1
* 9143 51
* 9143 117
+ 9361 9362
* 9165 51
* 9165 132
+ 9364 9365
= 9366 1
+ 9143 9362
+ 9165 9365
= 9369 9193
= 9365 1
* 1762 117
* 1 9372
* 1199 132
* 5 9374
= 9375 59
* 1199 1
* 117 1104
= 9377 9378
* 3401 1
* 132 59
= 9380 9381
all 9382
spec 86 17 1594
spec 9383 117 9384
spec 9379 117 9385
refl 9373
law 9387
subst 9376 9372 9145 9386 9388
* 9165 1
* 5 9377
= 9390 9391
spec 85 1762 2810
spec 9392 117 9393
subst 9371 9373 9146 9389 9394
refl 9368
law 9396
subst 9370 9362 9146 9395 9397
+ 1 9365
= 9366 9399
spec 53 9143 1594
refl 9363
law 9402
subst 9400 9361 9143 9401 9403
subst 9367 9368 9328 9398 9404
* 9165 420
+ 9364 9390
= 9406 9407
* 9260 8
* 9260 5
* 9260 1
+ 9410 9411
= 9409 9412
all 9413
spec 74 9143 1594
spec 9414 51 9415
spec 9408 117 9416
subst 9360 9363 9328 9405 9417
refl 9338
law 9419
subst 9359 9336 9328 9418 9420
subst 9342 9343 9329 9357 9421
* 9305 1
+ 9390 611
= 9423 9424
* 9261 1
+ 9411 59
= 9426 9427
all 9428
spec 80 9143 1594
spec 9429 17 9430
spec 9425 1837 9431
subst 9327 9338 9329 9422 9432
subst 9327 9329 9160 9335 9433
refl 9324
law 9435
subst 9326 9318 9160 9434 9436
+ 1 9321
= 9322 9438
= 9320 1
* 64 51
* 64 117
+ 9441 9442
* 1761 51
* 1761 132
+ 9444 9445
= 9446 1
+ 64 9442
+ 1761 9445
= 9449 9179
* 1761 1
* 5 70
= 9451 9452
spec 85 5 2810
spec 9453 117 9454
refl 9448
law 9456
subst 9450 9442 9142 9455 9457
+ 1 9445
= 9446 9459
spec 53 64 1594
refl 9443
law 9462
subst 9460 9441 64 9461 9463
subst 9447 9448 9309 9458 9464
* 1761 420
+ 9444 9451
= 9466 9467
* 1762 8
* 1762 5
* 1762 1
+ 9470 9471
= 9469 9472
all 9473
spec 74 64 1594
spec 9474 51 9475
spec 9468 117 9476
subst 9440 9443 9309 9465 9477
refl 9319
law 9479
subst 9439 9317 9309 9478 9480
subst 9323 9324 9310 9437 9481
* 9306 1
+ 9451 9423
= 9483 9484
* 9212 1
+ 9471 59
= 9486 9487
all 9488
spec 80 64 1594
spec 9489 9302 9490
spec 9485 1837 9491
subst 9308 9319 9310 9482 9492
subst 9308 9310 9162 9316 9493
* 9303 251
* 9306 228
= 9496 9483
= 228 1
spec 8929 51 8930
= 1 2858
= 2858 1
= 2868 198
add0 117
law 9503
refl 1819
law 9505
subst 9502 1818 117 9504 9506
addS 117 0
law 9508
subst 9501 1819 251 9507 9509
refl 1813
law 9511
subst 9500 1813 251 9510 9512
subst 9498 1813 1837 9499 9513
refl 9495
law 9515
subst 9497 251 1837 9514 9516
= 9155 2564
= 9154 1
+ 64 9143
+ 9520 17
+ 1761 9165
+ 9522 1
+ 1761 9193
= 9523 9524
spec 9295 9143 9296
spec 9525 17 9526
= 9154 1809
= 9153 1
* 1 9203
* 5 25
+ 1761 59
= 9531 9532
spec 73 5 2925
spec 9533 1762 9534
= 9153 59
= 9138 1
= 9138 42
= 1104 2773
spec 66 117 1594
spec 9539 17 9540
refl 757
law 9542
subst 9538 667 1762 9541 9543
subst 9537 9212 9203 9221 9544
refl 760
law 9546
subst 9536 757 9203 9545 9547
subst 9529 9530 9520 9535 9548
refl 761
law 9550
subst 9528 760 9520 9549 9551
subst 9519 9521 9303 9527 9552
refl 762
law 9554
subst 9518 761 9303 9553 9555
subst 9301 9495 9304 9517 9556
subst 9301 9304 9162 9494 9557
refl 763
law 9559
subst 9300 762 9162 9558 9560
subst 9158 9163 9152 9299 9561
subst 9157 763 9152 9562 9560
+ 9146 9203
+ 9143 9564
+ 9142 9565
+ 64 9566
+ 17 9567
+ 17 1199
+ 9167 9569
+ 9165 9570
+ 9164 9571
+ 1761 9572
+ 117 9573
= 9574 1
+ 17 9566
+ 64 9576
+ 117 9572
+ 1761 9578
= 9579 9179
= 9578 1
+ 17 9565
+ 9142 9582
+ 117 9571
+ 9164 9584
= 9585 9186
= 9584 1
+ 17 9564
+ 9143 9588
+ 117 9570
+ 9165 9590
= 9591 9193
= 9590 1
+ 9146 9204
+ 117 9569
+ 9167 9595
= 9596 9200
refl 9594
law 9598
subst 9597 9204 9148 9211 9599
+ 117 9200
+ 9167 118
= 9601 9602
spec 9208 9146 9209
spec 9603 9203 9604
subst 9593 9594 9149 9600 9605
refl 9589
law 9607
subst 9592 9588 9149 9606 9608
+ 117 9193
+ 9165 118
= 9610 9611
spec 9208 9143 9209
spec 9612 9564 9613
subst 9587 9589 9150 9609 9614
refl 9583
law 9616
subst 9586 9582 9150 9615 9617
+ 117 9186
+ 9164 118
= 9619 9620
spec 9208 9142 9209
spec 9621 9565 9622
subst 9581 9583 9151 9618 9623
refl 9577
law 9625
subst 9580 9576 9151 9624 9626
+ 117 9179
+ 1761 118
= 9628 9629
spec 9208 64 9209
spec 9630 9566 9631
subst 9575 9577 9152 9627 9632
= 9140 118
= 9139 1
+ 1 553
+ 51 9636
* 9637 9203
+ 5 5910
+ 51 9639
* 9640 9569
= 9641 1
+ 9142 9328
+ 64 9643
+ 9203 9644
+ 9164 9330
+ 1761 9646
+ 9569 9647
= 9648 1
+ 9146 1762
+ 9143 9650
+ 9142 9651
+ 64 9652
+ 5 9653
+ 9167 1199
+ 9165 9655
+ 9164 9656
+ 1761 9657
+ 17 9658
= 9659 1
+ 5 9652
+ 64 9661
+ 17 9657
+ 1761 9663
= 9664 9179
= 9663 1
+ 5 9651
+ 9142 9667
+ 17 9656
+ 9164 9669
= 9670 9186
= 9669 1
+ 5 9650
+ 9143 9673
+ 17 9655
+ 9165 9675
= 9676 9193
+ 17 9200
+ 9167 25
= 9678 9679
spec 8783 9146 8784
spec 9680 1762 9681
refl 9674
law 9683
subst 9677 9673 9564 9682 9684
+ 17 9193
+ 9165 25
= 9686 9687
spec 8783 9143 8784
spec 9688 9650 9689
subst 9672 9674 9565 9685 9690
refl 9668
law 9692
subst 9671 9667 9565 9691 9693
+ 17 9186
+ 9164 25
= 9695 9696
spec 8783 9142 8784
spec 9697 9651 9698
subst 9666 9668 9566 9694 9699
refl 9662
law 9701
subst 9665 9661 9566 9700 9702
+ 17 9179
+ 1761 25
= 9704 9705
spec 8783 64 8784
spec 9706 9652 9707
subst 9660 9662 9567 9703 9708
+ 1762 9644
+ 5 9710
+ 1199 9647
+ 17 9712
= 9713 25
= 9712 1
+ 1762 9643
+ 64 9716
+ 1199 9646
+ 1761 9718
= 9719 9179
= 9718 1
+ 1762 9328
+ 9142 9722
+ 1199 9330
+ 9164 9724
= 9725 9186
= 9724 1
+ 1762 9146
+ 9143 9728
+ 1199 9167
+ 9165 9730
= 9731 9193
spec 9219 9146 9220
refl 9729
law 9734
subst 9732 9728 9650 9733 9735
+ 1199 9193
+ 9165 9217
= 9737 9738
+ 1727 8
+ 1727 1
+ 5 9741
= 9740 9742
all 9743
spec 34 1762 1594
spec 9744 9143 9745
spec 9739 9146 9746
subst 9727 9729 9651 9736 9747
refl 9723
law 9749
subst 9726 9722 9651 9748 9750
+ 1199 9186
+ 9164 9217
= 9752 9753
spec 9744 9142 9745
spec 9754 9328 9755
subst 9721 9723 9652 9751 9756
refl 9717
law 9758
subst 9720 9716 9652 9757 9759
+ 1199 9179
+ 1761 9217
= 9761 9762
spec 9744 64 9745
spec 9763 9643 9764
subst 9715 9717 9653 9760 9765
refl 9711
law 9767
subst 9714 9710 9653 9766 9768
+ 9569 1
+ 17 9217
= 9770 9771
spec 8476 1762 8477
spec 9772 9644 9773
subst 9649 9711 9654 9769 9774
subst 9649 9654 9567 9709 9775
* 51 9203
* 9636 9203
+ 9777 9778
* 51 9569
* 9639 9569
+ 9780 9781
= 9782 1
+ 9203 9778
+ 9569 9781
= 9785 9770
= 9781 1
+ 9142 9146
+ 9520 9788
+ 9164 9167
+ 9522 9790
= 9791 1
+ 9143 9788
+ 64 9793
+ 9165 9790
+ 1761 9795
= 9796 9179
+ 9165 9186
+ 9164 9193
= 9798 9799
+ 9260 1
+ 5 9801
= 9263 9802
all 9803
spec 34 9143 1594
spec 9804 9142 9805
spec 9800 9146 9806
refl 9794
law 9808
subst 9797 9793 9643 9807 9809
spec 9525 9788 9526
subst 9792 9794 9644 9810 9811
* 553 9203
+ 9530 9813
* 5 9569
* 5910 9569
+ 9815 9816
= 9817 1
+ 9520 9813
+ 9522 9816
= 9820 9523
= 9816 1
* 553 5
* 553 1762
+ 9823 9824
* 5910 17
* 5910 1199
+ 9826 9827
= 9828 1
+ 9142 9824
+ 9164 9827
= 9831 9186
= 9827 1
* 117 1762
* 1 9834
* 132 1199
* 5 9836
= 9837 59
= 9836 1
* 667 117
* 9137 132
= 9841 2773
refl 9840
law 9843
subst 9842 667 1762 9541 9844
= 1 9841
* 9137 1
* 132 611
= 9847 9848
all 2827
spec 86 117 1594
spec 9850 17 9851
spec 9849 117 9852
subst 9846 9840 9834 9853 9844
subst 9839 9840 9372 9845 9854
subst 9839 9372 9145 9386 9855
refl 9835
law 9857
subst 9838 9834 9145 9856 9858
* 5910 1
* 5 1104
= 9860 9861
spec 85 117 2810
spec 9862 1762 9863
subst 9833 9835 9146 9859 9864
refl 9830
law 9866
subst 9832 9824 9146 9865 9867
+ 1 9827
= 9828 9869
= 9826 1
* 1 153
* 5 151
= 9873 59
spec 9539 5 9540
refl 9872
law 9876
subst 9874 153 5967 9875 9877
spec 9862 5 9863
subst 9871 9872 9142 9878 9879
refl 9825
law 9881
subst 9870 9823 9142 9880 9882
subst 9829 9830 9788 9868 9883
* 5910 25
+ 9826 9860
= 9885 9886
* 17 230
* 9888 8
* 9888 5
* 9888 1
+ 9890 9891
= 9889 9892
all 9893
spec 74 553 1594
spec 9894 5 9895
spec 9887 1762 9896
subst 9822 9825 9788 9884 9897
refl 9819
law 9899
subst 9821 9813 9788 9898 9900
+ 1 9816
= 9817 9902
refl 9814
law 9904
subst 9903 9530 9520 9535 9905
subst 9818 9819 9789 9901 9906
* 9639 1
+ 59 9860
= 9908 9909
spec 79 553 2904
spec 9910 9203 9911
subst 9787 9814 9789 9907 9912
subst 9787 9789 9644 9812 9913
refl 9784
law 9915
subst 9786 9778 9644 9914 9916
+ 1 9781
= 9782 9918
= 9780 1
* 51 1762
+ 348 9921
* 51 1199
+ 3360 9923
= 9924 1
+ 5 9921
+ 17 9923
= 9927 25
spec 56 1762 1594
refl 9926
law 9930
subst 9928 9921 1762 9929 9931
+ 1 9923
= 9924 9933
spec 56 5 1594
refl 9922
law 9936
subst 9934 348 5 9935 9937
subst 9925 9926 9203 9932 9938
* 51 25
+ 3360 55
= 9940 9941
* 51 8
+ 348 55
= 9943 9944
all 9945
spec 74 51 1594
spec 9946 5 9947
spec 9942 1762 9948
subst 9920 9922 9203 9939 9949
refl 9779
law 9951
subst 9919 9777 9203 9950 9952
subst 9783 9784 9645 9917 9953
* 9640 1
+ 55 9908
= 9955 9956
spec 1867 9636 1868
spec 9957 9203 9958
subst 9642 9779 9645 9954 9959
subst 9642 9645 9567 9776 9960
* 9637 757
* 9640 9138
= 9963 9955
refl 9962
law 9965
subst 9964 757 9203 9545 9966
* 1 9138
= 9139 9968
= 888 1
+ 9636 51
+ 9639 51
= 9972 1
+ 51 553
+ 1 9974
+ 5 420
+ 51 8
= 9976 9977
spec 34 1 1594
spec 33 51 9979
spec 9978 553 9980
+ 553 51
+ 1 9982
+ 5910 51
+ 5 9984
= 9985 8
+ 5910 1
+ 1 5910
= 9987 9988
spec 15 553 1594
spec 9989 51 9990
refl 9983
law 9992
subst 9986 9982 9974 9991 9993
+ 9639 1
+ 5 9987
= 9995 9996
spec 22 553 8519
spec 9997 51 9998
subst 9973 9983 9975 9994 9999
subst 9973 9975 9637 9981 10000
s 9636
= 1 9972
+ 9636 0
s 10004
+ 9639 0
s 10006
= 10007 198
add0 9636
law 10009
refl 10005
law 10011
subst 10008 10004 9636 10010 10012
addS 9636 0
law 10014
subst 9973 10005 10002 10013 10015
refl 9971
law 10017
subst 10003 9971 10002 10016 10018
= 888 198
= 236 1
* 2788 5
= 10022 1
+ 348 3401
= 10024 1
+ 1 611
+ 5 3401
= 10027 8
spec 9539 1 9540
refl 10026
law 10030
subst 10028 611 553 10029 10031
+ 1 3401
= 10024 10033
refl 1861
law 10035
subst 10034 55 1 3225 10036
subst 10025 10026 9636 10032 10037
= 3211 3214
spec 1867 117 1868
spec 10039 1 10040
subst 10023 1861 9636 10038 10041
= 236 64
refl 256
law 10044
subst 10043 251 1837 9514 10045
subst 10021 1860 9636 10042 10046
refl 756
law 10048
subst 10020 256 9636 10047 10049
subst 9970 10002 9971 10019 10050
subst 9970 9971 9637 10001 10051
refl 758
law 10053
subst 9969 756 9637 10052 10054
subst 9635 9962 9638 9967 10055
subst 9635 9638 9567 9961 10056
refl 759
law 10058
subst 9634 758 9567 10057 10059
subst 9141 9568 9152 9633 10060
subst 9141 9152 763 9563 10061
gen 10062
gen 10063
gen 10064
gen 10065
mp 768 9136 10066
intro 10067
imp 737 7915
all 10069
imp 10070 89
all 10071
imp 10072 89
imp 209 10073
all 10074
spec 10074 1 1594
spec 97 1 1594
mp 97 10076 10077
intro 10078
imp 268 7915
all 10080
imp 10081 89
all 10082
imp 10083 89
imp 224 10084
imp 10074 10085
all 10086
= 7 0
imp 10088 89
all 10089
imp 10090 89
imp 10091 746
all 10092
imp 10093 89
all 10094
imp 10095 89
imp 102 10096
ind 10074
* 6 117
s 10099
* 10100 1
* 284 0
s 10102
= 10101 10103
imp 10104 89
all 10105
imp 10106 89
imp 10091 10107
all 10108
spec 10094 0 1594
spec 186 1 1594
imp 102 191
imp 366 10112
= 391 17
imp 10114 89
all 10115
imp 10116 89
imp 113 4267
imp 10117 10118
all 10119
spec 130 198 1594
spec 10120 0 10121
spec 10113 1 10122
mp 10091 10123 1594
mp 102 10124 5536
mp 185 10111 10125
intro 10126
dne 10127
intro 10128
gen 10129
mp 10109 10110 10130
intro 10131
intro 10132
mp 10097 10098 10133
spec 7848 5 7849
mp 107 10135 7851
mp 224 10136 1594
mp 209 1594 10137
= 7 228
imp 10139 89
all 10140
imp 10141 89
* 7329 17
s 10143
= 7925 10144
imp 10145 89
all 10146
imp 10147 89
imp 10142 10148
all 10149
imp 10150 89
all 10151
imp 10152 89
* 698 5
= 10154 8143
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
= 118 117
imp 10161 89
all 10162
imp 10163 89
* 812 5
= 10165 8155
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 7906 10172
imp 8081 10173
imp 7327 10174
imp 7324 10175
imp 6916 1280
imp 602 10177
all 10178
* 907 5
s 8181
= 10180 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 224 10188
imp 7454 10189
imp 10179 10190
imp 7373 10191
all 10192
= 420 454
imp 10194 89
all 10195
imp 10196 89
imp 682 1125
imp 602 10198
all 10199
* 939 5
* 6618 1
s 10202
= 10201 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 224 10210
imp 693 10211
imp 10200 10212
imp 10197 10213
all 10214
all 10215
spec 714 117 1594
spec 10216 17 10217
spec 10193 17 10218
spec 10176 5 10219
mp 678 10220 1594
mp 689 10221 1594
spec 97 17 1594
mp 10164 10222 10223
mp 961 10224 1594
= 7 231
imp 10226 89
all 10227
imp 10228 89
* 8286 17
s 10230
= 8318 10231
imp 10232 89
all 10233
imp 10234 89
imp 10229 10235
all 10236
imp 10237 89
all 10238
imp 10239 89
= 7 449
imp 10241 89
all 10242
imp 10243 89
* 7598 1
* 7629 17
s 10246
= 10245 10247
imp 10248 89
all 10249
imp 10250 89
imp 10244 10251
all 10252
imp 10253 89
all 10254
imp 10255 89
* 132 10231
+ 10257 17
* 8286 10258
s 10259
= 8318 10260
imp 10261 89
all 10262
imp 10263 89
imp 10229 10264
all 10265
* 17 8143
+ 10267 1
spec 10254 10268 1594
* 939 1
= 10270 5
imp 10271 89
all 10272
imp 10273 89
s 8394
* 7979 10275
* 117 10275
+ 10277 5
* 7329 10278
s 10279
= 1 10260
* 8286 1
s 10282
* 132 10283
+ 10284 1
* 8286 10285
s 10286
* 8288 10283
= 10287 10288
* 7629 1
s 10290
* 5 10291
+ 10292 1
* 7629 10293
s 10294
* 7629 5
s 10296
* 10297 10291
= 10295 10298
all 10299
spec 725 7329 1594
spec 10300 117 10301
spec 10289 5 10302
refl 10280
law 10304
subst 10281 10280 10276 10303 10305
imp 1097 89
* 8288 10231
= 8318 10308
imp 10309 89
all 10310
imp 10311 89
* 7629 230
s 10313
= 10270 10314
imp 10315 89
all 10316
imp 10317 89
* 10314 5
= 10270 10319
imp 10320 89
all 10321
imp 10322 89
imp 10318 10323
= 8238 17
imp 10325 89
all 10326
imp 10327 89
= 8238 69
imp 10329 89
all 10330
imp 10331 89
imp 10328 10332
all 10333
* 198 367
s 10335
spec 622 10336 1594
spec 10334 7979 10337
spec 10324 10275 10338
= 7 230
imp 10340 89
all 10341
imp 10342 89
= 10245 10314
imp 10344 89
all 10345
imp 10346 89
imp 8315 10347
spec 10348 1 1594
spec 215 1 1594
spec 214 132 10350
spec 625 1 1594
spec 624 132 10352
mp 10229 10353 1594
mp 6765 10351 10354
mp 10307 10355 1594
mp 10343 10349 10356
mp 8322 10339 10357
mp 10312 1594 10358
intro 10359
* 7629 117
s 10361
* 10314 10362
= 10245 10363
imp 10364 89
all 10365
imp 10366 89
subst 1374 1 132 1594 1800
* 449 506
s 10369
* 10370 1
= 10371 5
imp 10372 89
all 10373
imp 10374 89
* 10275 7979
= 1 10308
* 8288 1
* 1 8288
= 10378 10379
spec 66 7979 1594
spec 10380 10275 10381
refl 10276
law 10383
subst 10377 10276 10376 10382 10384
* 6588 1
= 10386 10231
imp 10387 89
all 10388
imp 10389 89
= 10371 10362
imp 10391 89
all 10392
imp 10393 89
* 10362 5
= 10371 10395
imp 10396 89
all 10397
imp 10398 89
imp 10394 10399
* 1515 944
s 10401
* 10402 1
= 10403 17
imp 10404 89
all 10405
imp 10406 89
= 10403 69
imp 10408 89
all 10409
imp 10410 89
imp 10407 10411
all 10412
spec 622 6559 1594
spec 10413 10275 10414
spec 10400 7979 10415
* 6559 17
= 10417 10275
spec 10388 17 1594
mp 10418 10419 1594
intro 10420
mp 10390 10416 10421
subst 10375 10376 10276 10385 10422
subst 10367 132 1 10368 10423
mp 10312 1594 10424
intro 10425
mp 10307 10360 10426
intro 10427
dne 10428
subst 10274 10276 10280 10306 10429
intro 10430
gen 10431
mp 10266 10269 10432
intro 10433
mp 10256 1594 10434
intro 10435
gen 10436
mp 10157 1594 10437
intro 10438
dne 10439
mp 10240 1594 10440
intro 10441
gen 10442
mp 10160 10225 10443
intro 10444
dne 10445
mp 10153 1594 10446
intro 10447
gen 10448
mp 10072 10138 10449
intro 10450
dne 10451
intro 10452
intro 10453
gen 10454
mp 10087 10134 10455
mp 10075 10079 10456
intro 10457
intro 10458
gen 10459
gen 10460
mp 755 10068 10461
intro 10462
s 153
* 17 10464
+ 10465 5
* 117 10466
s 10467
= 10468 1
* 17 17
* 5 10470
* 1 10471
* 1 17
+ 10473 1761
+ 10472 10474
+ 51 10475
s 667
* 10477 10464
= 1 10478
= 10478 1
+ 51 1761
+ 51 10473
* 10481 10482
+ 51 1762
+ 51 5967
* 10484 10485
= 10486 1
+ 10472 1761
+ 10482 10488
* 5 9145
+ 10490 1762
+ 10485 10491
= 10492 1
+ 10473 10488
+ 51 10494
+ 5967 10491
+ 51 10496
= 10497 420
+ 10490 1
+ 5967 10499
+ 5967 1
+ 10490 10501
= 10500 10502
+ 2775 8
+ 2775 1
+ 5 10505
= 10504 10506
all 10507
spec 34 10473 1594
spec 10508 10472 10509
spec 10503 1761 10510
refl 10495
law 10512
subst 10498 10494 10475 10511 10513
+ 10485 1
+ 51 10501
= 10515 10516
+ 1863 1
= 10518 9977
all 10519
spec 23 51 1594
spec 10520 10473 10521
spec 10517 10488 10522
subst 10493 10495 10476 10514 10523
* 51 10482
* 1761 10482
+ 10525 10526
* 51 10485
* 1762 10485
+ 10528 10529
= 10530 1
+ 10482 10526
+ 10485 10529
= 10533 10515
= 10529 1
+ 1761 10472
+ 1762 1
+ 1 1762
= 10537 10538
spec 15 1761 1594
spec 10539 10472 10540
* 1761 10473
+ 9444 10542
* 1762 51
* 1762 5967
+ 10544 10545
= 10546 1
+ 1761 10542
+ 1762 10545
= 10549 10537
= 10545 1
* 1 10470
* 5 10552
* 5 9144
* 17 10554
= 10555 1
* 64 10470
spec 9453 10470 9454
* 59 10470
* 69 9144
* 1 9144
= 10560 10561
= 70 10473
spec 66 5 1594
spec 10563 1 10564
refl 10559
law 10566
subst 10562 59 64 10565 10567
= 1 10560
* 153 1
* 117 59
= 10570 10571
all 10572
spec 86 5 1594
spec 10573 1 10574
spec 84 10470 10575
subst 10569 10559 10553 10576 10567
subst 10556 10559 10557 10568 10577
subst 10556 10557 10472 10558 10578
* 17 10473
* 5 10580
* 117 5967
* 17 10582
= 10583 70
= 10582 1
* 10473 17
* 5967 1
* 5 611
= 10587 10588
spec 85 17 2810
spec 10589 17 10590
* 70 17
* 153 117
= 10593 553
= 611 553
spec 66 17 1594
spec 10595 1 10596
refl 10592
law 10598
subst 10594 70 10473 10597 10599
= 1 10593
spec 9383 1 9384
spec 10572 17 10602
subst 10601 10592 10580 10603 10599
subst 10585 10592 10586 10600 10604
subst 10585 10586 10552 10591 10605
refl 10581
law 10607
subst 10584 10580 10552 10606 10608
* 17 611
= 9471 10610
spec 10573 17 10574
spec 10611 10473 10612
subst 10551 10581 10553 10609 10613
subst 10551 10553 10472 10579 10614
refl 10548
law 10616
subst 10550 10542 10472 10615 10617
+ 1 10545
= 10546 10619
spec 53 1761 1594
refl 10543
law 10622
subst 10620 9444 1761 10621 10623
subst 10547 10548 10536 10618 10624
* 1762 420
+ 10544 9471
= 10626 10627
* 1199 8
* 1199 5
+ 10630 9377
= 10629 10631
all 10632
spec 74 1761 1594
spec 10633 51 10634
spec 10628 10473 10635
subst 10535 10543 10536 10625 10636
subst 10535 10536 10488 10541 10637
refl 10532
law 10639
subst 10534 10526 10488 10638 10640
+ 1 10529
= 10530 10642
= 10528 1
* 51 10473
+ 1840 10645
* 51 5967
+ 1840 10647
= 10648 1
+ 51 10645
+ 51 10647
= 10651 420
spec 56 10473 1594
refl 10650
law 10654
subst 10652 10645 10473 10653 10655
+ 1 10647
= 10648 10657
refl 10646
law 10659
subst 10658 1840 51 1855 10660
subst 10649 10650 10482 10656 10661
* 51 420
+ 1840 55
= 10663 10664
spec 9946 51 9947
spec 10665 10473 10666
subst 10644 10646 10482 10662 10667
refl 10527
law 10669
subst 10643 10525 10482 10668 10670
subst 10531 10532 10489 10641 10671
* 10484 1
+ 55 9471
= 10673 10674
spec 1867 1761 1868
spec 10675 10482 10676
subst 10487 10527 10489 10672 10677
subst 10487 10489 10476 10524 10678
* 10481 716
* 10484 10464
= 10681 10673
= 10464 1
+ 10473 51
+ 1 5967
= 10501 10685
spec 15 10473 1594
spec 10686 51 10687
s 10473
+ 5967 51
= 1 10690
= 10690 1
+ 10473 0
s 10693
+ 5967 0
s 10695
= 10696 198
add0 10473
law 10698
refl 10694
law 10700
subst 10697 10693 10473 10699 10701
addS 10473 0
law 10703
subst 10692 10694 10689 10702 10704
refl 10684
law 10706
subst 10691 10684 10689 10705 10707
= 10464 198
refl 716
law 10710
subst 10709 70 10473 10597 10711
subst 10683 10689 10684 10708 10712
subst 10683 10684 10482 10688 10713
refl 10680
law 10715
subst 10682 716 10482 10714 10716
* 1 10464
= 10478 10718
= 10477 1
+ 1761 51
spec 10539 51 10540
s 1761
+ 1762 51
= 1 10724
= 10724 1
+ 1761 0
s 10727
+ 1762 0
s 10729
= 10730 198
add0 1761
law 10732
refl 10728
law 10734
subst 10731 10727 1761 10733 10735
addS 1761 0
law 10737
subst 10726 10728 10723 10736 10738
refl 10721
law 10740
subst 10725 10721 10723 10739 10741
= 10477 198
spec 10595 5 10596
refl 721
law 10745
subst 10743 69 1761 10744 10746
subst 10720 10723 10721 10742 10747
subst 10720 10721 10481 10722 10748
refl 722
law 10750
subst 10719 721 10481 10749 10751
subst 10480 10680 10483 10717 10752
subst 10480 10483 10476 10679 10753
subst 10479 722 10476 10754 10751
+ 10475 51
+ 5967 1762
+ 10490 10757
+ 10758 51
= 10759 1
+ 51 10474
+ 10472 10761
+ 10490 420
+ 51 10499
= 10763 10764
* 17 9166
+ 10766 8
+ 10766 1
+ 5 10768
= 10767 10769
all 10770
spec 34 10472 1594
spec 10771 51 10772
spec 10765 10474 10773
+ 10474 51
+ 10472 10775
+ 10757 51
+ 10490 10777
= 10778 10499
= 10777 1
+ 10473 10481
+ 5967 420
= 10782 10516
spec 10508 51 10509
spec 10783 1761 10784
+ 10473 10721
+ 5967 10724
= 10787 10501
refl 10786
law 10789
subst 10788 10721 10481 10722 10790
+ 10757 1
+ 5967 10537
= 10792 10793
+ 2775 5
+ 10795 1
= 10796 10504
all 10797
spec 23 10473 1594
spec 10798 1761 10799
spec 10794 51 10800
subst 10780 10786 10781 10791 10801
subst 10780 10781 10761 10785 10802
refl 10776
law 10804
subst 10779 10775 10761 10803 10805
+ 10758 1
+ 10490 10792
= 10807 10808
+ 10766 5
+ 10810 1
= 10811 10767
all 10812
spec 23 10472 1594
spec 10813 10474 10814
spec 10809 51 10815
subst 10760 10776 10762 10806 10816
subst 10760 10762 10476 10774 10817
s 10475
= 1 10759
+ 10475 0
s 10821
+ 10758 0
s 10823
= 10824 198
add0 10475
law 10826
refl 10822
law 10828
subst 10825 10821 10475 10827 10829
addS 10475 0
law 10831
subst 10760 10822 10819 10830 10832
refl 10756
law 10834
subst 10820 10756 10819 10833 10835
= 10468 198
= 10467 1
* 1 1761
+ 10839 5
+ 1 10840
* 17 10841
* 5 1762
+ 10843 17
+ 5 10844
* 117 10845
= 10846 1
* 17 10840
+ 70 10848
* 117 10844
+ 153 10850
= 10851 1
+ 10473 10848
+ 5967 10850
= 10854 10501
= 10850 1
* 17 10839
+ 10857 69
* 117 10843
+ 10859 667
= 10860 1
+ 10472 69
+ 10490 667
= 10863 10499
refl 10862
law 10865
subst 10864 69 1761 10744 10866
+ 1 667
= 10860 10868
= 10859 1
* 17 1761
* 1 10871
* 5 9834
= 10873 59
= 9834 1
* 1761 17
spec 10611 17 10612
* 69 17
= 9840 553
refl 10878
law 10880
subst 10879 69 1761 10744 10881
= 1 9840
* 667 1
* 117 70
= 10884 10885
spec 9383 5 9384
spec 10886 17 10887
subst 10883 10878 10871 10888 10881
subst 10875 10878 10876 10882 10889
subst 10875 10876 10471 10877 10890
refl 10872
law 10892
subst 10874 10871 10471 10891 10893
* 10473 1761
spec 10589 1761 10590
* 70 1761
* 153 1762
= 10898 9143
refl 10897
law 10900
subst 10899 70 10473 10597 10901
= 1 10898
spec 10572 1761 10602
subst 10903 10897 10857 10904 10901
subst 10870 10897 10895 10902 10905
subst 10870 10895 10872 10896 10906
subst 10870 10872 10472 10894 10907
refl 10858
law 10909
subst 10869 10857 10472 10908 10910
subst 10861 10862 10488 10867 10911
+ 10843 1
* 117 10913
+ 10859 611
= 10914 10915
spec 3404 10839 3405
spec 10916 5 10917
subst 10856 10858 10488 10912 10918
refl 10853
law 10920
subst 10855 10848 10488 10919 10921
+ 1 10850
= 10851 10923
refl 10849
law 10925
subst 10924 70 10473 10597 10926
subst 10852 10853 10494 10922 10927
spec 3404 1 3405
spec 8585 10840 10929
subst 10847 10849 10494 10928 10930
subst 10847 10494 10475 10511 10931
= 10467 611
= 10466 1
+ 10840 1
+ 10844 5
= 10936 1
+ 10839 13
+ 10843 8
+ 5 10913
= 10939 10940
* 17 1199
+ 10942 8
+ 10942 1
+ 5 10944
= 10943 10945
all 10946
spec 34 10839 1594
spec 10947 1 10948
spec 10941 5 10949
+ 10839 8
+ 10843 18
= 10952 10913
refl 10951
law 10954
subst 10953 8 13 8741 10955
+ 10844 1
+ 10843 25
= 10957 10958
+ 10942 5
+ 10960 1
= 10961 10943
all 10962
spec 23 10839 1594
spec 10963 5 10964
spec 10959 1 10965
subst 10937 10951 10938 10956 10966
subst 10937 10938 10841 10950 10967
= 10466 13
= 10465 1
* 5 10482
* 17 10485
= 10972 1
+ 5 10839
spec 7884 10839 7885
* 5 10473
+ 2914 10976
* 17 5967
+ 1841 10978
= 10979 1
+ 5 10976
+ 17 10978
= 10982 25
= 10978 1
* 64 17
spec 9453 17 9454
* 59 17
* 69 117
= 10988 553
refl 10987
law 10990
subst 10989 59 64 10565 10991
= 1 10988
spec 84 17 10575
subst 10993 10987 10976 10994 10991
subst 10984 10987 10985 10992 10995
subst 10984 10985 10839 10986 10996
refl 10981
law 10998
subst 10983 10976 10839 10997 10999
+ 1 10978
= 10979 11001
refl 10977
law 11003
subst 11002 2914 5 8595 11004
subst 10980 10981 10974 11000 11005
spec 8602 10473 8603
subst 10973 10977 10974 11006 11007
subst 10973 10974 10840 10975 11008
= 10465 70
refl 717
law 11011
subst 11010 716 10482 10714 11012
subst 10970 10971 10840 11009 11013
refl 718
law 11015
subst 10969 717 10840 11014 11016
subst 10934 10935 10841 10968 11017
refl 719
law 11019
subst 10933 718 10841 11018 11020
subst 10838 10842 10475 10932 11021
refl 720
law 11023
subst 10837 719 10475 11022 11024
subst 10469 10819 10756 10836 11025
subst 10469 10756 10476 10818 11026
subst 10469 10476 722 10755 11027
gen 11028
gen 11029
gen 11030
mp 726 10463 11031
intro 11032
* 4723 5
* 6559 1
s 11035
= 11034 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
= 58 230
imp 11044 89
all 11045
spec 7326 198 1594
spec 424 1 1594
mp 424 11047 11048
= 118 132
imp 11050 89
all 11051
imp 11052 89
imp 858 191
imp 7211 11054
spec 10120 17 10121
spec 11055 117 11056
+ 198 5
= 11058 17
spec 735 5 1594
+ 6 17
= 11061 1
+ 51 13
+ 173 5
= 1 11064
= 11064 1
+ 1805 5
= 11067 1
+ 51 18
= 11069 420
refl 9977
law 11071
subst 11070 8 13 8741 11072
+ 1805 1
+ 51 25
= 11074 11075
spec 10520 5 10521
spec 11076 1 11077
subst 11068 9977 11063 11073 11078
= 11064 13
= 173 1
+ 5 51
spec 7884 51 7885
= 1 1808
= 1808 1
+ 5 0
s 11086
= 1817 198
add0 5
law 11089
refl 11087
law 11091
subst 11088 11086 5 11090 11092
addS 5 0
law 11094
subst 11085 11087 6 11093 11095
refl 11082
law 11097
subst 11084 11082 6 11096 11098
subst 11081 11082 1863 11083 11099
refl 7
law 11101
subst 11080 6 1863 11100 11102
subst 11066 10518 11063 11079 11103
subst 11065 7 11063 11104 11102
+ 420 5
spec 10520 1 10521
spec 10519 5 11107
= 11061 42
= 6 1
spec 15 1 1594
spec 14 51 11111
= 1 11082
= 11082 1
s 4231
= 11087 198
add0 1
law 11117
refl 11115
law 11119
subst 11116 4231 1 11118 11120
addS 1 0
law 11122
subst 11114 11115 198 11121 11123
refl 6042
law 11125
subst 11113 6042 198 11124 11126
subst 11110 6042 420 11112 11127
refl 11058
law 11129
subst 11109 198 420 11128 11130
subst 11062 11106 11063 11108 11131
subst 11062 11063 7 11105 11132
subst 11062 7 17 1594 11133
mp 11059 11060 11134
intro 11135
mp 737 11057 11136
mp 11053 11137 1594
mp 7906 11049 11138
* 7476 5
s 10386
= 11140 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
* 4723 1
* 4722 4722
* 4722 11150
s 11151
= 11149 11152
imp 11153 89
all 11154
= 420 4722
imp 11156 89
all 11157
imp 11158 89
spec 665 694 1594
= 420 236
imp 11161 89
all 11162
imp 11163 89
imp 602 11164
imp 8089 11165
spec 609 173 1594
spec 11166 230 11167
mp 8085 11168 8120
mp 7373 11169 1594
mp 11159 11160 11170
* 231 506
s 11172
* 11173 5
s 10371
= 11174 11175
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
* 228 7475
* 2760 11183
+ 11184 5
* 7476 11185
= 11186 11141
imp 11187 89
all 11188
imp 11189 89
* 251 4722
* 1557 11191
+ 11192 1
spec 11180 11193 1594
* 4723 11193
* 6559 11192
s 11196
= 11195 11197
spec 11188 11192 1594
= 11186 1
* 4723 11192
+ 11201 11149
* 7476 11184
+ 11203 11140
= 11204 1
+ 11201 11152
* 7475 7475
* 7475 11207
s 11208
+ 11203 11209
= 11210 1
* 811 11192
s 11212
+ 11201 11213
* 6472 11184
s 11215
+ 11203 11216
= 11217 1
+ 4723 811
* 11219 11192
s 11220
+ 7476 6472
* 11222 11184
s 11223
* 1 11184
s 11225
= 11224 11226
= 1 6588
= 6588 1
+ 251 173
* 11230 367
s 11231
+ 228 251
* 11233 454
s 11234
= 11235 1
+ 4722 811
s 11237
= 1 11222
+ 7476 1
+ 7475 1
s 11241
= 11240 11242
spec 11 4722 1594
spec 11243 811 11244
refl 11219
law 11246
subst 11239 11219 11238 11245 11247
= 11235 198
* 11233 1
+ 239 256
= 11250 11251
+ 231 5
* 11253 1
+ 2055 59
= 11254 11255
all 11256
spec 80 251 1594
spec 11257 173 11258
spec 11252 367 11259
refl 11232
law 11261
subst 11249 11231 11237 11260 11262
subst 11236 11238 11219 11248 11263
* 1 454
s 11265
= 6588 11266
+ 251 17
s 11268
= 1 11233
addS 251 17
law 11271
refl 11230
law 11273
subst 11270 11230 11269 11272 11274
= 231 198
+ 228 117
= 1 11277
refl 11268
law 11279
subst 11278 11268 132 1594 11280
refl 228
law 11282
subst 11276 132 11268 11281 11283
subst 2857 11269 11230 11275 11284
refl 6559
law 11286
subst 11267 228 11230 11285 11287
subst 11229 11232 11219 11264 11288
subst 11228 6559 11219 11289 11287
refl 11221
law 11291
subst 11227 11219 6559 11290 11292
+ 11201 11212
s 11294
+ 11203 11215
s 11296
= 11297 198
= 1 11223
* 11222 1
* 7476 1
* 6472 1
+ 11301 11302
= 11300 11303
+ 11173 5
* 11305 1
* 11173 1
+ 11307 59
= 11306 11308
all 11309
spec 80 4723 1594
spec 11310 811 11311
spec 11304 11192 11312
refl 11220
law 11314
subst 11299 11220 11294 11313 11315
refl 11295
law 11317
subst 11298 11294 11220 11316 11318
addS 11201 11212
law 11320
subst 11218 11295 11221 11319 11321
subst 11218 11221 11197 11293 11322
+ 11203 198
= 11210 11324
= 1 11215
= 11215 1
* 173 1557
* 367 11191
* 11328 11329
* 454 11183
* 1 11331
= 11332 11208
* 251 2760
= 1 11334
= 11334 1
* 173 5
* 251 11337
* 251 17
* 228 11339
= 11340 239
refl 11338
law 11342
subst 11341 11337 367 1594 11343
+ 10843 5967
+ 1761 11345
+ 5 11346
= 1 11340
= 11340 1
+ 5 1761
* 1837 11350
* 2788 9147
= 11352 1
+ 11350 11345
+ 9147 1
+ 17 10537
= 11355 11356
spec 8476 1761 8477
spec 11357 11345 11358
* 51 11350
* 117 11350
+ 11360 11361
* 51 9147
* 132 9147
+ 11363 11364
= 11365 1
+ 11350 11361
+ 9147 11364
= 11368 11355
= 11364 1
+ 5967 10843
+ 1 2775
= 10505 11372
spec 15 5967 1594
spec 11373 10843 11374
* 117 1761
+ 153 11376
* 132 1762
+ 151 11378
= 11379 1
+ 5967 11376
+ 2775 11378
= 11382 10505
= 11378 1
* 5 667
* 17 9137
= 11386 70
refl 11385
law 11388
subst 11387 667 1762 9541 11389
* 5967 17
* 2775 1
* 17 1104
= 11392 11393
spec 10573 117 10574
spec 11394 17 11395
* 153 17
* 151 117
= 11398 553
refl 11397
law 11400
subst 11399 153 5967 9875 11401
= 1 11398
* 151 1
* 132 70
= 11404 11405
spec 9850 5 9851
spec 11406 17 11407
subst 11403 11397 11376 11408 11401
subst 11384 11397 11391 11402 11409
subst 11384 11391 11385 11396 11410
subst 11384 11385 10843 11390 11411
refl 11381
law 11413
subst 11383 11376 10843 11412 11414
+ 1 11378
= 11379 11416
refl 11377
law 11418
subst 11417 153 5967 9875 11419
subst 11380 11381 11371 11415 11420
* 132 25
+ 151 1104
= 11422 11423
* 230 8
+ 2814 2807
= 11425 11426
all 11427
spec 74 117 1594
spec 11428 5 11429
spec 11424 1761 11430
subst 11370 11377 11371 11421 11431
subst 11370 11371 11345 11375 11432
refl 11367
law 11434
subst 11369 11361 11345 11433 11435
+ 1 11364
= 11365 11437
= 11363 1
* 51 1761
+ 348 11440
+ 3360 9921
= 11442 1
+ 5 11440
+ 17 9921
= 11445 25
spec 56 1761 1594
refl 11444
law 11448
subst 11446 11440 1761 11447 11449
+ 1 9921
= 11442 11451
refl 11441
law 11453
subst 11452 348 5 9935 11454
subst 11443 11444 11350 11450 11455
spec 9942 1761 9948
subst 11439 11441 11350 11456 11457
refl 11362
law 11459
subst 11438 11360 11350 11458 11460
subst 11366 11367 11354 11436 11461
spec 10039 11350 10040
subst 11353 11362 11354 11462 11463
subst 11353 11354 11347 11359 11464
* 1837 11337
* 2788 11339
= 11467 3211
= 11339 1
* 1805 5
* 1837 17
= 11471 1
+ 348 69
+ 3360 667
= 11474 1
+ 5 69
+ 17 667
= 11477 25
refl 11476
law 11479
subst 11478 69 1761 10744 11480
= 11474 10868
refl 11473
law 11483
subst 11482 348 5 9935 11484
subst 11475 11476 11350 11481 11485
spec 1862 5 1869
subst 11472 11473 11350 11486 11487
= 11339 10473
refl 11337
law 11490
subst 11489 173 1805 1832 11491
subst 11469 11470 11350 11488 11492
refl 11466
law 11494
subst 11468 11337 11350 11493 11495
* 1 11339
= 11340 11497
subst 11498 251 1837 9514 11343
subst 11349 11466 11351 11496 11499
subst 11349 11351 11347 11465 11500
subst 11348 11338 11347 11501 11343
+ 5 5967
* 1805 11503
* 1837 3353
= 11505 1
+ 1761 10843
+ 11503 11507
+ 1762 10942
+ 3353 11509
= 11510 1
+ 5967 11507
+ 5 11512
+ 2775 11509
+ 17 11514
= 11515 25
= 11514 1
+ 1761 11371
+ 2775 10942
+ 1762 11519
= 11520 10537
refl 11518
law 11522
subst 11521 11371 11345 11375 11523
+ 2775 10537
+ 1762 10505
= 11525 11526
+ 994 8
+ 994 1
+ 5 11529
= 11528 11530
all 11531
spec 34 5967 1594
spec 11532 1761 11533
spec 11527 10843 11534
subst 11517 11518 11346 11524 11535
refl 11513
law 11537
subst 11516 11512 11346 11536 11538
+ 3353 1
+ 17 10505
= 11540 11541
spec 8476 5967 8477
spec 11542 11507 11543
subst 11511 11513 11347 11539 11544
* 51 11503
* 17 11503
+ 11546 11547
* 51 3353
* 117 3353
+ 11549 11550
= 11551 1
+ 11503 11547
+ 3353 11550
= 11554 11540
= 11550 1
+ 69 10978
* 117 2775
+ 667 11558
= 11559 1
+ 1761 10978
+ 1762 11558
= 11562 10537
= 11558 1
* 1761 117
spec 10611 117 10612
* 667 132
= 11567 2773
refl 10988
law 11569
subst 11568 69 1761 10744 11570
= 1 11567
spec 10886 117 10887
subst 11572 10988 10978 11573 11570
subst 11564 10988 11565 11571 11574
subst 11564 11565 10843 11566 11575
refl 11561
law 11577
subst 11563 10978 10843 11576 11578
+ 1 11558
= 11559 11580
refl 11557
law 11582
subst 11581 69 1761 10744 11583
subst 11560 11561 11507 11579 11584
* 117 25
+ 667 611
= 11586 11587
spec 3404 5 3405
spec 11588 5967 11589
subst 11556 11557 11507 11585 11590
refl 11553
law 11592
subst 11555 11547 11507 11591 11593
+ 1 11550
= 11551 11595
= 11549 1
+ 348 10647
* 51 2775
+ 3360 11599
= 11600 1
+ 5 10647
+ 17 11599
= 11603 25
spec 56 5967 1594
refl 11602
law 11606
subst 11604 10647 5967 11605 11607
+ 1 11599
= 11600 11609
refl 11598
law 11611
subst 11610 348 5 9935 11612
subst 11601 11602 11503 11608 11613
spec 9942 5967 9948
subst 11597 11598 11503 11614 11615
refl 11548
law 11617
subst 11596 11546 11503 11616 11618
subst 11552 11553 11508 11594 11619
spec 1862 11503 1869
subst 11506 11548 11508 11620 11621
subst 11506 11508 11347 11545 11622
* 1805 1557
* 1837 2760
= 11625 1860
= 2760 1
* 1837 5
= 3357 1
+ 348 153
= 3361 1
+ 5 153
= 3366 25
refl 11632
law 11634
subst 11633 153 5967 9875 11635
+ 1 151
= 3361 11637
refl 11630
law 11639
subst 11638 348 5 9935 11640
subst 11631 11632 11503 11636 11641
spec 10039 5 10040
subst 11629 11630 11503 11642 11643
= 2760 10473
refl 1557
law 11646
subst 11645 251 1837 9514 11647
subst 11627 11628 11503 11644 11648
refl 11624
law 11650
subst 11626 1557 11503 11649 11651
* 1 2760
= 11334 11653
refl 11328
law 11655
subst 11654 173 1805 1832 11656
subst 11336 11624 11504 11652 11657
subst 11336 11504 11347 11623 11658
subst 11336 11347 11338 11502 11659
subst 11336 11338 4722 11344 11660
subst 11335 11328 4722 11661 11656
* 7475 1
= 11663 11208
= 1 11331
= 11331 1
* 367 251
* 11667 4722
* 454 228
* 11669 7475
* 1 7475
= 11670 11671
= 5771 11265
spec 66 367 1594
spec 11673 251 11674
refl 11668
law 11676
subst 11672 11667 4722 11675 11677
= 1 11670
* 11669 1
* 454 239
= 11680 11681
* 506 5
* 11683 1
* 506 59
= 11684 11685
all 11686
spec 86 367 1594
spec 11687 251 11688
spec 11682 4722 11689
subst 11679 11668 11329 11690 11677
subst 11666 11668 11150 11678 11691
refl 11329
law 11693
subst 11665 11329 11150 11692 11694
refl 11151
law 11696
subst 11664 11150 11329 11695 11697
subst 11333 4722 11328 11662 11698
* 2760 1
* 6472 11700
* 11334 5771
= 11701 11702
* 6518 59
* 506 1
* 236 11705
= 11704 11706
all 11707
* 231 17
* 11709 59
* 526 70
= 11710 11711
all 11712
all 11713
spec 673 173 1594
spec 11714 367 11715
spec 11708 1557 11716
spec 11703 11191 11717
subst 11327 11330 11151 11699 11718
refl 11212
law 11720
subst 11326 11212 11151 11719 11721
refl 11206
law 11723
subst 11325 11151 11212 11722 11724
subst 11211 11214 11197 11323 11725
+ 11203 1
= 11204 11727
refl 11202
law 11729
subst 11728 11149 11152 1594 11730
subst 11205 11206 11197 11726 11731
+ 11184 1
* 7476 11733
+ 11203 11301
= 11734 11735
* 11173 8
+ 11174 11307
= 11737 11738
all 11739
spec 74 4723 1594
spec 11740 11192 11741
spec 11736 1 11742
subst 11200 11202 11197 11732 11743
mp 11198 11199 11744
intro 11745
mp 11190 11194 11746
intro 11747
mp 11182 1594 11748
intro 11749
gen 11750
mp 11155 11171 11751
intro 11752
dne 11753
mp 11148 1594 11754
intro 11755
gen 11756
mp 11046 11139 11757
intro 11758
dne 11759
mp 11043 1594 11760
intro 11761
gen 11762
mp 223 1594 11763
intro 11764
dne 11765
intro 11766
intro 11767
intro 11768
intro 11769
gen 11770
gen 11771
gen 11772
gen 11773
mp 715 11033 11774
intro 11775
* 9137 69
= 11777 1
* 117 83
* 117 69
* 132 11780
= 11781 1
* 117 9452
* 151 153
= 1 11784
spec 11406 70 11407
refl 669
law 11787
subst 11785 669 11783 11786 11788
= 11781 1104
= 11780 1
* 17 153
= 1 11792
= 11792 1
= 11792 70
refl 9452
law 11796
subst 11795 70 10473 10597 11797
subst 11794 10976 10839 10997 11798
subst 11793 9452 10839 11799 11797
* 17 64
= 11376 1
* 1 69
= 11385 59
refl 11803
law 11805
subst 11804 69 1761 10744 11806
* 10473 5
spec 10589 5 10590
* 70 5
= 11397 10473
refl 11810
law 11812
subst 11811 70 10473 10597 11813
= 1 11397
spec 10572 5 10602
subst 11815 11810 11801 11816 11813
subst 11802 11810 11808 11814 11817
subst 11802 11808 11803 11809 11818
subst 11802 11803 10839 11807 11819
= 11780 611
refl 83
law 11822
subst 11821 59 64 10565 11823
subst 11791 11801 10839 11820 11824
subst 11791 10839 9452 11800 11825
refl 11779
law 11827
subst 11790 83 9452 11826 11828
subst 11782 11783 669 11789 11829
spec 9849 59 9852
subst 11778 11779 669 11830 11831
gen 11832
gen 11833
gen 11834
gen 11835
mp 674 11776 11836
intro 11837
spec 656 1 1594
mp 602 11839 1594
* 173 1
* 17 10470
s 11842
= 11841 11843
imp 11844 89
all 11845
imp 11846 89
s 59
* 6 11848
= 11849 660
spec 11845 11848 1594
s 64
* 198 11852
* 1 1
* 1 11854
s 11855
= 11853 11856
subst 1765 5 198 1594 1767
* 6 5
s 11859
* 1129 11860
= 11861 1
+ 11854 11855
+ 11854 11863
+ 11854 11864
+ 1 11865
+ 1 11866
+ 1 11867
+ 51 11868
+ 51 11869
* 198 198
* 198 11871
s 11872
* 6 6
* 6 11874
s 11875
= 1 11876
= 11876 1
+ 11869 51
+ 658 659
+ 658 11880
+ 658 11881
+ 5 11882
+ 5 11883
+ 5 11884
+ 51 11885
+ 11886 51
= 11887 1
+ 11868 51
+ 51 11889
+ 11885 51
+ 51 11891
= 11892 420
= 11891 1
+ 51 11867
+ 1 11895
spec 9978 11867 9980
+ 11867 51
+ 1 11898
+ 11884 51
+ 5 11900
= 11901 8
= 11900 1
+ 51 11866
+ 1 11904
spec 9978 11866 9980
+ 11866 51
+ 1 11907
+ 11883 51
+ 5 11909
= 11910 8
= 11909 1
+ 51 11865
+ 1 11913
spec 9978 11865 9980
+ 11865 51
+ 1 11916
+ 11882 51
+ 5 11918
= 11919 8
= 11918 1
+ 51 11864
+ 11854 11922
+ 658 420
+ 658 1
+ 51 11925
= 11924 11926
+ 10470 8
+ 10470 1
+ 5 11929
= 11928 11930
all 11931
spec 34 11854 1594
spec 11932 51 11933
spec 11927 11864 11934
+ 11864 51
+ 11854 11936
+ 11881 51
+ 658 11938
= 11939 11925
= 11938 1
+ 51 11863
+ 11854 11942
spec 11927 11863 11934
+ 11863 51
+ 11854 11945
+ 11880 51
+ 658 11947
= 11948 11925
= 11947 1
+ 51 11855
+ 11854 11951
spec 11927 11855 11934
+ 11855 51
+ 11854 11954
+ 659 51
+ 658 11956
= 11957 11925
+ 659 1
+ 1 659
= 11959 11960
spec 15 11855 1594
spec 11961 51 11962
refl 11955
law 11964
subst 11958 11954 11951 11963 11965
+ 11880 1
+ 658 11959
= 11967 11968
+ 10470 5
+ 11970 1
= 11971 11928
all 11972
spec 23 11854 1594
spec 11973 11855 11974
spec 11969 51 11975
subst 11950 11955 11952 11966 11976
subst 11950 11952 11942 11953 11977
refl 11946
law 11979
subst 11949 11945 11942 11978 11980
+ 11881 1
+ 658 11967
= 11982 11983
spec 11973 11863 11974
spec 11984 51 11985
subst 11941 11946 11943 11981 11986
subst 11941 11943 11922 11944 11987
refl 11937
law 11989
subst 11940 11936 11922 11988 11990
+ 11882 1
+ 658 11982
= 11992 11993
spec 11973 11864 11974
spec 11994 51 11995
subst 11921 11937 11923 11991 11996
subst 11921 11923 11913 11935 11997
refl 11917
law 11999
subst 11920 11916 11913 11998 12000
+ 11883 1
+ 5 11992
= 12002 12003
spec 22 11865 8519
spec 12004 51 12005
subst 11912 11917 11914 12001 12006
subst 11912 11914 11904 11915 12007
refl 11908
law 12009
subst 11911 11907 11904 12008 12010
+ 11884 1
+ 5 12002
= 12012 12013
spec 22 11866 8519
spec 12014 51 12015
subst 11903 11908 11905 12011 12016
subst 11903 11905 11895 11906 12017
refl 11899
law 12019
subst 11902 11898 11895 12018 12020
+ 11885 1
+ 5 12012
= 12022 12023
spec 22 11867 8519
spec 12024 51 12025
subst 11894 11899 11896 12021 12026
subst 11894 11896 11869 11897 12027
refl 11890
law 12029
subst 11893 11889 11869 12028 12030
+ 11886 1
+ 51 12022
= 12032 12033
spec 10520 11868 10521
spec 12034 51 12035
subst 11888 11890 11870 12031 12036
s 11869
= 1 11887
+ 11869 0
s 12040
+ 11886 0
s 12042
= 12043 198
add0 11869
law 12045
refl 12041
law 12047
subst 12044 12040 11869 12046 12048
addS 11869 0
law 12050
subst 11888 12041 12038 12049 12051
refl 11879
law 12053
subst 12039 11879 12038 12052 12054
= 11876 198
= 11875 1
+ 1 11854
+ 1 12058
+ 51 12059
* 420 12060
+ 5 658
+ 5 12062
+ 51 12063
* 1863 12064
= 12065 1
+ 1 11864
+ 12060 12067
+ 5 11881
+ 12064 12069
= 12070 1
+ 12059 12067
+ 51 12072
+ 12063 12069
+ 51 12074
= 12075 420
= 12074 1
+ 12058 12067
+ 1 12078
+ 12062 12069
+ 5 12080
= 12081 8
= 12080 1
+ 11854 12067
+ 1 12084
+ 658 12069
+ 5 12086
= 12087 8
+ 658 8
+ 5 11925
= 12089 12090
spec 11932 1 11933
spec 12091 11864 12092
refl 12085
law 12094
subst 12088 12084 11866 12093 12095
+ 12062 1
= 12097 12090
spec 22 11854 8519
spec 12098 12067 12099
subst 12083 12085 11867 12096 12100
refl 12079
law 12102
subst 12082 12078 11867 12101 12103
+ 12063 1
+ 5 12097
= 12105 12106
spec 22 12058 8519
spec 12107 12067 12108
subst 12077 12079 11868 12104 12109
refl 12073
law 12111
subst 12076 12072 11868 12110 12112
+ 12064 1
+ 51 12105
= 12114 12115
spec 10520 12059 10521
spec 12116 12067 12117
subst 12071 12073 11869 12113 12118
* 51 12060
* 1 12060
+ 12120 12121
* 51 12064
* 5 12064
+ 12123 12124
= 12125 1
+ 12060 12121
+ 12064 12124
= 12128 12114
= 12124 1
* 1 12059
+ 52 12131
* 5 12063
+ 2914 12133
= 12134 1
+ 1 12131
+ 5 12133
= 12137 8
= 12133 1
* 1 12058
+ 11854 12140
* 5 12062
+ 658 12142
= 12143 11925
* 5 8
+ 658 59
= 12145 12146
spec 73 1 2925
spec 12147 11854 12148
refl 12141
law 12150
subst 12144 12140 11863 12149 12151
spec 12147 12058 12148
subst 12139 12141 11864 12152 12153
refl 12136
law 12155
subst 12138 12131 11864 12154 12156
+ 1 12133
= 12134 12158
refl 12132
law 12160
subst 12159 52 1 2918 12161
subst 12135 12136 12067 12157 12162
spec 2924 12059 2926
subst 12130 12132 12067 12163 12164
refl 12127
law 12166
subst 12129 12121 12067 12165 12167
+ 1 12124
= 12125 12169
= 12123 1
* 51 12059
+ 1840 12172
* 51 12063
+ 1840 12174
= 12175 1
+ 51 12172
+ 51 12174
= 12178 420
= 12174 1
* 51 12058
+ 55 12181
* 51 12062
+ 348 12183
= 12184 1
+ 1 12181
+ 5 12183
= 12187 8
= 12183 1
* 51 11854
+ 55 12190
* 51 658
+ 348 12192
= 12193 1
+ 1 12190
+ 5 12192
= 12196 8
spec 56 11854 1594
refl 12195
law 12199
subst 12197 12190 11854 12198 12200
+ 1 12192
= 12193 12202
refl 12191
law 12204
subst 12203 55 1 3225 12205
subst 12194 12195 12058 12201 12206
spec 9946 1 9947
spec 9945 11854 12208
subst 12189 12191 12058 12207 12209
refl 12186
law 12211
subst 12188 12181 12058 12210 12212
+ 1 12183
= 12184 12214
refl 12182
law 12216
subst 12215 55 1 3225 12217
subst 12185 12186 12059 12213 12218
spec 9945 12058 12208
subst 12180 12182 12059 12219 12220
refl 12177
law 12222
subst 12179 12172 12059 12221 12223
+ 1 12174
= 12175 12225
refl 12173
law 12227
subst 12226 1840 51 1855 12228
subst 12176 12177 12060 12224 12229
spec 10665 12059 10666
subst 12171 12173 12060 12230 12231
refl 12122
law 12233
subst 12170 12120 12060 12232 12234
subst 12126 12127 12068 12168 12235
spec 1867 1 1868
spec 1866 12060 12237
subst 12066 12122 12068 12236 12238
subst 12066 12068 11869 12119 12239
* 420 11871
* 1863 11874
= 12242 1864
= 11874 1
* 420 420
* 1863 1863
= 12246 1
+ 420 12058
spec 10519 12058 11107
* 1 420
+ 10663 12250
* 51 1863
* 5 1863
+ 12252 12253
= 12254 1
+ 420 12250
+ 1863 12253
= 12257 10518
= 12253 1
+ 52 11854
+ 2914 658
+ 1 658
= 12261 12262
refl 12260
law 12264
subst 12263 52 1 2918 12265
spec 2924 1 2926
subst 12259 12260 12058 12266 12267
refl 12256
law 12269
subst 12258 12250 12058 12268 12270
+ 1 12253
= 12254 12272
= 12252 1
+ 1840 348
= 12275 1
+ 51 55
+ 51 348
= 12278 420
refl 12277
law 12280
subst 12279 55 1 3225 12281
+ 1 348
= 12275 12283
refl 10664
law 12285
subst 12284 1840 51 1855 12286
subst 12276 12277 420 12282 12287
spec 10665 1 10666
subst 12274 10664 420 12288 12289
refl 12251
law 12291
subst 12273 10663 420 12290 12292
subst 12255 12256 12248 12271 12293
spec 1866 420 12237
subst 12247 12251 12248 12294 12295
subst 12247 12248 12060 12249 12296
* 420 198
* 1863 6
= 12299 1864
refl 12298
law 12301
subst 12300 198 420 11128 12302
* 1 6
= 11874 12304
refl 11871
law 12306
subst 12305 198 420 11128 12307
subst 12244 12298 12245 12303 12308
subst 12244 12245 12060 12297 12309
refl 12241
law 12311
subst 12243 11871 12060 12310 12312
* 1 11874
= 11875 12314
refl 11872
law 12316
subst 12315 198 420 11128 12317
subst 12057 12241 12061 12313 12318
subst 12057 12061 11869 12240 12319
refl 11873
law 12321
subst 12056 11872 11869 12320 12322
subst 11878 12038 11879 12055 12323
subst 11878 11879 11870 12037 12324
subst 11877 11873 11870 12325 12322
+ 51 420
+ 51 12058
* 12327 12328
+ 51 1863
+ 51 12062
* 12330 12331
= 12332 1
+ 1 12067
+ 51 12334
+ 12328 12335
+ 5 12069
+ 51 12337
+ 12331 12338
= 12339 1
+ 12058 12335
+ 51 12341
+ 12062 12338
+ 51 12343
= 12344 420
= 12343 1
+ 11854 12335
+ 1 12347
+ 658 12338
+ 5 12349
= 12350 8
= 12349 1
+ 11854 12334
+ 51 12353
+ 658 12337
+ 51 12355
= 12356 420
= 12355 1
spec 12091 12067 12092
subst 12358 12085 11867 12096 12359
refl 12354
law 12361
subst 12357 12353 11867 12360 12362
spec 11927 12334 11934
subst 12352 12354 11895 12363 12364
refl 12348
law 12366
subst 12351 12347 11895 12365 12367
spec 12098 12335 12099
subst 12346 12348 11896 12368 12369
subst 12346 11896 11869 11897 12370
refl 12342
law 12372
subst 12345 12341 11869 12371 12373
+ 12331 1
+ 51 12097
= 12375 12376
spec 10520 12058 10521
spec 12377 12335 12378
subst 12340 12342 11870 12374 12379
* 51 12328
* 420 12328
+ 12381 12382
* 51 12331
* 1863 12331
+ 12384 12385
= 12386 1
+ 12328 12382
+ 12331 12385
= 12389 12375
= 12385 1
+ 1 11863
+ 12328 12392
+ 5 11880
+ 12331 12394
= 12395 1
+ 12058 12392
+ 51 12397
+ 12062 12394
+ 51 12399
= 12400 420
= 12399 1
+ 11854 12392
+ 1 12403
+ 658 12394
+ 5 12405
= 12406 8
spec 12091 11863 12092
refl 12404
law 12409
subst 12407 12403 12067 12408 12410
spec 12098 12392 12099
subst 12402 12404 12334 12411 12412
refl 12398
law 12414
subst 12401 12397 12334 12413 12415
spec 12377 12392 12378
subst 12396 12398 12335 12416 12417
* 1 12328
+ 12381 12419
* 5 12331
+ 12384 12421
= 12422 1
+ 12328 12419
+ 12331 12421
= 12425 12375
= 12421 1
+ 52 12140
+ 2914 12142
= 12429 1
+ 1 12140
+ 5 12142
= 12432 8
refl 12431
law 12434
subst 12433 12140 11863 12149 12435
+ 1 12142
= 12429 12437
refl 12428
law 12439
subst 12438 52 1 2918 12440
subst 12430 12431 12392 12436 12441
spec 2924 12058 2926
subst 12427 12428 12392 12442 12443
refl 12424
law 12445
subst 12426 12419 12392 12444 12446
+ 1 12421
= 12422 12448
= 12384 1
+ 1840 12181
+ 1840 12183
= 12452 1
+ 51 12181
+ 51 12183
= 12455 420
refl 12454
law 12457
subst 12456 12181 12058 12210 12458
= 12452 12214
refl 12451
law 12461
subst 12460 1840 51 1855 12462
subst 12453 12454 12328 12459 12463
spec 10665 12058 10666
subst 12450 12451 12328 12464 12465
refl 12420
law 12467
subst 12449 12381 12328 12466 12468
subst 12423 12424 12393 12447 12469
spec 1866 12328 12237
subst 12391 12420 12393 12470 12471
subst 12391 12393 12335 12418 12472
refl 12388
law 12474
subst 12390 12382 12335 12473 12475
+ 1 12385
= 12386 12477
refl 12383
law 12479
subst 12478 12381 12328 12466 12480
subst 12387 12388 12336 12476 12481
* 12330 1
+ 55 1864
= 12483 12484
spec 1867 420 1868
spec 12485 12328 12486
subst 12333 12383 12336 12482 12487
subst 12333 12336 11870 12380 12488
* 198 1
s 12490
* 12327 12491
* 12330 11860
= 12493 12483
= 11860 1
+ 12058 51
+ 12062 51
= 12497 1
+ 51 11854
+ 1 12499
spec 9978 11854 9980
+ 11854 51
+ 1 12502
+ 658 51
+ 5 12504
= 12505 8
= 11925 12262
spec 15 11854 1594
spec 12507 51 12508
refl 12503
law 12510
subst 12506 12502 12499 12509 12511
spec 12098 51 12099
subst 12498 12503 12500 12512 12513
subst 12498 12500 12328 12501 12514
s 12058
= 1 12497
+ 12058 0
s 12518
+ 12062 0
s 12520
= 12521 198
add0 12058
law 12523
refl 12519
law 12525
subst 12522 12518 12058 12524 12526
addS 12058 0
law 12528
subst 12498 12519 12516 12527 12529
refl 12496
law 12531
subst 12517 12496 12516 12530 12532
= 11860 198
= 11859 1
* 420 1
* 1863 5
= 12537 1
+ 55 11854
+ 348 658
= 12540 12262
refl 12539
law 12542
subst 12541 55 1 3225 12543
spec 1866 1 12237
subst 12538 12539 12058 12544 12545
= 11859 64
refl 12490
law 12548
subst 12547 198 420 11128 12549
subst 12535 12536 12058 12546 12550
refl 12491
law 12552
subst 12534 12490 12058 12551 12553
subst 12495 12516 12496 12533 12554
subst 12495 12496 12328 12515 12555
refl 12492
law 12557
subst 12494 12491 12328 12556 12558
* 1 11860
= 11861 12560
s 198
= 1129 1
+ 420 51
+ 1863 51
= 12565 1
+ 51 6042
+ 51 11082
= 12568 420
refl 12567
law 12570
subst 12569 6042 420 11112 12571
spec 10519 51 11107
subst 12566 12567 12327 12572 12573
s 420
= 1 12565
+ 420 0
s 12577
+ 1863 0
s 12579
= 12580 198
add0 420
law 12582
refl 12578
law 12584
subst 12581 12577 420 12583 12585
addS 420 0
law 12587
subst 12566 12578 12575 12586 12588
refl 12564
law 12590
subst 12576 12564 12575 12589 12591
= 1129 198
refl 12562
law 12594
subst 12593 198 420 11128 12595
subst 12563 12575 12564 12592 12596
subst 12563 12564 12327 12574 12597
* 12562 12491
refl 12599
law 12600
subst 12561 12562 12327 12598 12601
subst 11862 12492 12329 12559 12602
subst 11862 12329 11870 12489 12603
subst 11862 11870 11873 12326 12604
subst 11857 198 5 11858 12605
mp 11850 11851 12606
intro 12607
mp 11847 1594 12608
intro 12609
gen 12610
mp 201 11840 12611
intro 12612
dne 12613
intro 12614
gen 12615
mp 666 11838 12616
intro 12617
spec 203 1 1594
imp 602 5531
spec 194 0 1594
spec 12620 1 12621
mp 602 12622 1594
mp 5530 12623 5455
intro 12624
mp 197 12619 12625
intro 12626
gen 12627
mp 657 12618 12628
intro 12629
= 8 251
imp 12631 89
all 12632
imp 12633 89
imp 12634 641
imp 602 12635
all 12636
imp 12637 645
imp 12638 89
imp 12639 89
imp 602 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 653 12645
all 12646
= 8 0
imp 12648 89
all 12649
imp 12650 89
imp 12651 641
imp 602 12652
all 12653
imp 12654 205
imp 12655 89
imp 12656 89
imp 602 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
ind 653
imp 12651 1476
imp 602 12664
all 12665
imp 107 89
imp 12666 12667
imp 12668 89
imp 12669 89
imp 424 12670
imp 12671 89
spec 12660 198 1594
mp 424 1594 11048
= 420 0
imp 12675 89
all 12676
imp 12677 89
spec 186 0 1594
imp 113 602
imp 598 12680
all 12681
spec 130 51 1594
spec 12682 1 12683
spec 12681 0 12684
mp 602 12685 1594
mp 12651 12686 1594
mp 12678 12679 12687
intro 12688
dne 12689
intro 12690
intro 12691
gen 12692
mp 12666 1594 12693
mp 107 12694 7851
intro 12695
mp 12669 12674 12696
intro 12697
mp 12672 12673 12698
intro 12699
mp 12662 12663 12700
= 8 228
imp 12702 89
all 12703
imp 12704 89
imp 12705 641
imp 602 12706
all 12707
imp 858 89
imp 12708 12709
imp 12710 89
imp 12711 89
imp 602 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
* 5 173
= 420 12718
imp 12719 89
all 12720
imp 12721 89
* 17 251
= 59 12723
imp 12724 89
all 12725
imp 12726 89
imp 12634 12727
imp 602 12728
all 12729
= 118 12718
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
imp 12730 12735
imp 12736 89
imp 12737 89
imp 12722 12738
imp 12739 89
spec 12715 12304 1594
= 420 173
imp 12742 89
all 12743
imp 12744 89
spec 609 1 1594
spec 608 6 12746
mp 602 12747 1594
spec 424 5 1594
mp 12745 12748 12749
mp 12722 1594 12750
imp 1760 89
= 70 117
imp 12753 89
all 12754
imp 12755 89
= 70 153
imp 12757 89
all 12758
imp 12759 89
imp 12756 12760
spec 622 1 1594
spec 621 5 12762
spec 12761 173 12763
imp 682 730
imp 602 12765
spec 12766 1 1594
mp 602 12767 1594
spec 624 17 10352
spec 214 173 10350
mp 12634 12770 1594
mp 12752 12771 1594
mp 268 12769 12772
mp 637 12768 12773
mp 641 12764 12774
mp 12727 1594 12775
intro 12776
= 64 12718
spec 12725 5 1594
= 10473 12723
* 1 251
= 256 12781
spec 66 173 1594
spec 12782 5 12783
subst 12780 173 1 1801 12784
mp 12778 12779 12785
intro 12786
mp 12727 1594 12787
intro 12788
mp 12752 12777 12789
intro 12790
dne 12791
intro 12792
intro 12793
gen 12794
mp 12730 1594 12795
= 8 12718
imp 12797 89
all 12798
imp 12799 89
spec 5519 1 5520
spec 8030 12304 12801
mp 126 12802 1594
spec 632 1 1594
spec 631 6 12804
mp 12745 12805 12749
mp 12800 12803 12806
mp 12734 12796 12807
intro 12808
mp 12737 12751 12809
intro 12810
mp 12740 12741 12811
intro 12812
intro 12813
mp 126 1594 1594
intro 12815
intro 12816
mp 646 1594 12817
intro 12818
dne 12819
mp 126 12814 12820
intro 12821
mp 644 1594 1594
intro 12823
intro 12824
mp 646 1594 12825
intro 12826
dne 12827
mp 644 12822 12828
intro 12829
mp 647 1594 1594
intro 12831
intro 12832
mp 649 1594 12833
intro 12834
dne 12835
mp 647 12830 12836
intro 12837
mp 649 1594 7189
intro 12839
dne 12840
mp 602 12838 12841
intro 12842
mp 650 12843 1594
mp 12717 1594 12844
intro 12845
gen 12846
mp 652 1594 12847
intro 12848
dne 12849
intro 12850
gen 12851
mp 12647 12701 12852
gen 12853
mp 655 12630 12854
intro 12855
+ 1841 1
= 12857 69
imp 12858 89
all 12859
imp 12860 89
= 25 1841
imp 12862 89
all 12863
imp 12864 89
= 118 1843
imp 12866 89
all 12867
imp 12868 89
+ 1843 1
= 12870 5
imp 12871 89
all 12872
imp 12873 89
imp 12874 126
imp 12869 12875
spec 8031 2914 8032
spec 12876 59 12877
= 5 2914
imp 3349 126
spec 115 5 1594
spec 12880 2914 12881
= 1 1841
refl 2914
law 12884
subst 12883 2914 5 8595 12885
mp 12879 12882 12886
mp 12865 12878 12887
= 12870 153
imp 12889 89
all 12890
imp 12891 89
imp 602 12892
imp 10164 12893
= 152 3401
imp 12895 89
all 12896
imp 12897 89
imp 113 12898
imp 8081 12899
all 12900
= 2859 117
imp 12902 89
all 12903
imp 12904 89
* 230 17
+ 12906 1
= 12907 153
imp 12908 89
all 12909
imp 12910 89
imp 113 12911
imp 12905 12912
all 12913
all 12914
spec 162 5 1594
spec 12915 5 12916
spec 12901 51 12917
spec 12894 1 12918
mp 7224 12919 7226
mp 602 12920 1594
mp 12861 12888 12921
intro 12922
gen 12923
gen 12924
mp 633 12856 12925
intro 12926
+ 1808 1
= 12928 11082
imp 12929 89
all 12930
imp 12931 89
= 9228 18
imp 12933 89
all 12934
imp 12935 89
imp 12936 8028
all 12937
spec 171 5 1594
spec 12938 1 12939
spec 169 51 12940
= 174 11082
imp 12942 89
all 12943
imp 12944 89
= 12928 173
imp 12946 89
all 12947
imp 12948 89
+ 1813 1
= 12950 251
imp 12951 89
all 12952
imp 12953 89
= 12950 5
imp 12955 89
all 12956
imp 12957 89
imp 4267 12958
imp 12954 12959
+ 2858 1
= 12961 17
imp 12962 89
all 12963
imp 12964 89
= 12961 5
imp 12966 89
all 12967
imp 12968 89
imp 113 12969
imp 12965 12970
all 12971
spec 130 11082 1594
spec 12972 6 12973
spec 12960 6042 12974
= 11082 6
imp 11085 12958
spec 115 11082 1594
spec 12977 6 12978
refl 6
law 12980
subst 1760 6 1863 11100 12981
subst 11085 1863 6 12982 11083
mp 12976 12979 12983
mp 12949 12975 12984
= 7 11082
imp 12986 89
all 12987
imp 12988 89
= 391 173
imp 12990 89
all 12991
imp 12992 89
imp 191 4267
imp 12993 12994
spec 4280 198 4281
spec 12995 6042 12996
mp 178 12997 1594
= 198 6042
imp 11110 191
spec 115 198 1594
spec 13000 6042 13001
subst 11113 6042 420 11112 11126
subst 11110 420 6042 13003 11128
mp 12999 13002 13004
mp 12989 12998 13005
mp 12945 12985 13006
mp 12932 12941 13007
intro 13008
gen 13009
gen 13010
mp 626 12927 13011
intro 13012
= 1104 667
imp 13014 89
all 13015
imp 13016 89
* 117 64
= 13018 69
spec 13015 64 1594
* 132 1761
= 13021 1
* 611 5
* 3401 17
= 13024 10473
refl 13023
law 13026
subst 13025 611 17 1594 13027
= 1 13024
spec 9850 1 9851
spec 9382 5 13030
subst 13029 13023 13018 13031 13027
subst 13022 13023 69 13028 13032
mp 13019 13020 13033
intro 13034
mp 13017 1594 13035
intro 13036
gen 13037
mp 614 1594 13038
intro 13039
dne 13040
intro 13041
gen 13042
gen 13043
gen 13044
mp 623 13013 13045
intro 13046
+ 1840 1
= 13048 69
imp 13049 89
all 13050
imp 13051 89
= 420 1840
imp 13053 89
all 13054
imp 13055 89
= 13048 5
imp 13057 89
all 13058
imp 13059 89
imp 13060 602
imp 13056 13061
spec 12682 1840 12683
spec 13062 59 13063
= 51 1840
imp 5386 602
spec 115 51 1594
spec 13066 1840 13067
= 1 1840
refl 1840
law 13070
subst 13069 1840 51 1855 13071
mp 13065 13068 13072
mp 13056 13064 13073
= 13048 153
imp 13075 89
all 13076
imp 13077 89
imp 602 13078
imp 792 13079
= 8100 3401
imp 13081 89
all 13082
imp 13083 89
imp 113 13084
imp 678 13085
all 13086
spec 8115 5 8116
spec 13087 51 13088
spec 13080 1 13089
mp 598 13090 1594
mp 602 13091 1594
mp 13052 13074 13092
intro 13093
intro 13094
gen 13095
gen 13096
mp 610 13047 13097
intro 13098
imp 6076 1616
imp 13100 89
imp 13101 89
imp 362 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 6076 1539
imp 13111 89
imp 13112 89
imp 362 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 109
imp 13110 13122
all 13123
all 13124
imp 592 13125
all 13126
imp 366 470
all 13128
all 13129
imp 13130 1701
imp 13131 89
imp 13132 89
imp 362 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13130 404
imp 13142 89
imp 13143 89
imp 362 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 109
imp 13141 13153
all 13154
all 13155
ind 592
imp 366 522
all 13158
all 13159
imp 13160 404
imp 13161 89
imp 13162 89
imp 362 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 416
spec 418 17 1594
spec 13172 1 13173
mp 13152 13174 1594
subst 1374 1 51 13175 1800
spec 13172 5 13173
mp 13141 13177 1594
subst 3349 51 1 13176 13178
intro 13179
intro 13180
gen 13181
gen 13182
mp 13156 13157 13183
imp 2533 6116
all 13185
all 13186
imp 13187 2552
imp 13188 89
imp 13189 89
imp 362 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
= 17 2773
imp 13199 89
imp 13198 13200
imp 13201 89
imp 13202 89
all 13203
imp 6119 2594
imp 13205 89
imp 13206 89
imp 362 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 2609 6167
all 13216
all 13217
imp 13218 2628
imp 13219 89
imp 13220 89
imp 362 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
= 5 2816
imp 13230 89
imp 13229 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13215 13236
imp 453 6167
all 13238
all 13239
imp 13240 490
imp 13241 89
imp 13242 89
imp 362 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 505 6213
all 13252
all 13253
imp 13254 541
imp 13255 89
imp 13256 89
imp 362 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
= 5 8726
imp 13266 89
imp 13265 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13251 13272
all 13273
spec 563 117 1594
spec 13274 17 13275
spec 13237 5 13276
mp 13110 13277 1594
= 17 2816
imp 13279 89
imp 13229 13280
imp 13281 89
imp 13282 89
all 13283
= 229 2580
imp 13285 89
all 13286
imp 13287 89
+ 2585 132
= 17 13289
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 13288 13294
imp 13295 89
imp 13296 89
imp 6119 13297
imp 13298 89
imp 13299 89
imp 362 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 6170 3700
imp 13309 89
imp 13310 89
imp 362 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 3849 6213
all 13320
all 13321
= 391 3854
imp 13323 89
all 13324
imp 13325 89
+ 3859 117
= 17 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13326 13332
imp 13333 89
imp 13334 89
imp 13322 13335
imp 13336 89
imp 13337 89
imp 362 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 13346 13267
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13319 13351
imp 453 6213
all 13353
all 13354
imp 13355 490
imp 13356 89
imp 13357 89
imp 362 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
* 5 3120
s 13367
+ 13368 1
= 13369 373
imp 13370 89
all 13371
imp 13372 89
+ 378 13367
= 132 13374
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 13373 13379
imp 13380 89
imp 297 13381
imp 505 13382
all 13383
all 13384
imp 13385 541
imp 13386 89
imp 13387 89
imp 362 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
= 5 11265
imp 13397 89
imp 13396 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13366 13403
all 13404
spec 563 132 1594
spec 13405 117 13406
spec 13352 5 13407
mp 13308 13408 1594
= 117 17
= 8421 1
mp 13279 1594 1594
intro 13412
intro 13413
mp 13281 1594 13414
intro 13415
dne 13416
subst 3205 17 2816 13417 3207
= 8421 8726
imp 13218 3806
imp 13420 89
imp 13421 89
imp 362 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
= 3486 3854
imp 13431 89
all 13432
imp 13433 89
+ 3859 230
= 17 13435
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13434 13440
imp 13441 89
imp 13442 89
imp 13322 13443
imp 13444 89
imp 13445 89
imp 362 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13346 3349
imp 13454 13455
= 174 2173
imp 13457 89
all 13458
imp 13459 89
imp 13460 13382
all 13461
all 13462
* 1883 5
s 13464
= 229 13465
imp 13466 89
all 13467
imp 13468 89
* 1 13465
+ 13470 132
= 17 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 13469 13476
imp 13477 89
imp 13478 89
imp 13463 13479
imp 13480 89
imp 13481 89
imp 362 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
= 391 13465
imp 13491 89
all 13492
imp 13493 89
+ 13470 117
= 17 13495
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13494 13500
imp 13501 89
imp 13502 89
imp 13463 13503
imp 13504 89
imp 13505 89
imp 362 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 109
imp 13490 13515
all 13516
spec 13517 5 1594
spec 13456 1 13518
= 117 1025
imp 13520 89
imp 13430 13521
mp 13430 1594 1594
intro 13523
intro 13524
mp 13522 1594 13525
intro 13526
dne 13527
mp 13430 13519 13528
mp 13229 1594 1594
intro 13530
intro 13531
mp 13281 1594 13532
intro 13533
dne 13534
mp 13229 13529 13535
refl 1025
law 13537
subst 13419 5 1 13536 13538
subst 13411 2816 17 13418 13539
mp 13520 1594 1594
intro 13541
intro 13542
mp 13522 1594 13543
intro 13544
dne 13545
subst 7682 1025 17 13540 13546
mp 13410 1594 13547
intro 13548
gen 13549
mp 13284 13409 13550
intro 13551
dne 13552
mp 37 1594 13553
intro 13554
gen 13555
mp 13204 13278 13556
intro 13557
dne 13558
intro 13559
intro 13560
gen 13561
gen 13562
intro 13563
gen 13564
mp 13127 13184 13565
gen 13566
mp 594 13099 13567
intro 13568
imp 13204 89
= 117 2816
imp 13571 89
imp 13229 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
s 11709
= 7 13578
imp 13579 89
all 13580
imp 13581 89
* 1 13578
+ 13583 5
= 117 13584
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 13582 13589
imp 13590 89
imp 13591 89
all 13592
imp 4529 89
all 13594
imp 13595 89
all 13596
spec 447 5 1594
spec 13597 1 13598
spec 445 117 13599
= 132 8726
imp 13601 89
imp 13346 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
spec 13605 1 1594
= 132 355
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 353 13613
imp 13614 89
= 367 290
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 288 13620
imp 13621 89
= 367 6108
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 6107 13627
imp 13628 89
imp 13622 13629
imp 2533 13630
all 13631
all 13632
= 174 2538
imp 13634 89
all 13635
imp 13636 89
+ 2543 17
= 132 13638
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 13637 13643
imp 13644 89
imp 13645 89
imp 13633 13646
imp 13647 89
imp 13648 89
imp 13615 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
spec 13227 17 1594
= 347 4608
imp 13656 89
all 13657
imp 13658 89
+ 4613 51
= 117 13660
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 13659 13665
imp 13666 89
* 371 132
s 13668
= 509 13669
imp 13670 89
all 13671
imp 13672 89
* 1 13669
+ 13674 507
= 230 13675
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 13673 13680
imp 13681 89
imp 968 13682
imp 505 13683
all 13684
all 13685
imp 13686 13592
imp 13687 89
imp 13688 89
imp 13667 13689
imp 13690 89
spec 13652 5 1594
mp 13667 1594 1594
= 391 1484
imp 13694 89
all 13695
imp 13696 89
* 1389 230
s 13698
= 6103 13699
imp 13700 89
all 13701
imp 13702 89
* 1 13699
+ 13704 6101
= 367 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 13703 13710
imp 13711 89
imp 6557 13712
imp 13697 13713
* 371 367
s 13715
= 6154 13716
imp 13717 89
all 13718
imp 13719 89
* 1 13716
+ 13721 6152
= 454 13722
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
imp 13720 13727
imp 13728 89
imp 825 13729
imp 3681 13730
all 13731
spec 13732 5 1594
spec 13714 1 13733
= 6784 1515
imp 13735 89
all 13736
imp 13737 89
imp 6804 4267
imp 7068 13739
spec 4280 367 4281
spec 13740 449 13741
mp 505 13742 1594
spec 107 367 1594
mp 13738 13743 13744
mp 1519 13734 13745
mp 968 13746 1594
intro 13747
intro 13748
gen 13749
gen 13750
mp 13686 1594 13751
mp 13591 13752 1594
intro 13753
mp 13688 13693 13754
intro 13755
mp 13691 13692 13756
intro 13757
mp 13654 13655 13758
intro 13759
mp 13229 1594 13760
* 1523 17
s 13762
= 370 13763
imp 13764 89
all 13765
imp 13766 89
* 1 13763
+ 13768 368
= 117 13769
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
imp 13767 13774
imp 13775 89
= 229 13763
imp 13777 89
all 13778
imp 13779 89
+ 13768 132
= 117 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13780 13786
imp 13787 89
* 2578 117
s 13789
= 3486 13790
imp 13791 89
all 13792
imp 13793 89
* 1 13790
+ 13795 230
= 132 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13794 13801
imp 13802 89
= 7 13790
imp 13804 89
all 13805
imp 13806 89
+ 13795 5
= 132 13808
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13807 13813
imp 13814 89
imp 13815 7682
imp 13803 13816
* 1628 132
s 13818
= 174 13819
imp 13820 89
all 13821
imp 13822 89
* 1 13819
+ 13824 17
= 230 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13823 13830
imp 13831 89
= 7 13819
imp 13833 89
all 13834
imp 13835 89
+ 13824 5
= 230 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13836 13842
imp 13843 89
imp 13844 109
imp 13832 13845
all 13846
imp 6557 109
imp 6545 13848
all 13849
all 13850
= 454 319
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 317 13856
imp 13857 89
= 454 331
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 330 13863
imp 13864 89
imp 13865 109
imp 13858 13866
all 13867
all 13868
all 13869
spec 344 17 1594
spec 13870 5 13871
spec 13851 228 13872
spec 13847 117 13873
spec 13817 2816 13874
mp 13788 13875 1594
= 3486 231
imp 13877 89
all 13878
imp 13879 89
= 1774 449
imp 13881 89
all 13882
imp 13883 89
* 449 117
s 13885
= 7 13886
imp 13887 89
all 13888
imp 13889 89
* 1 13886
+ 13891 5
= 132 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13890 13897
imp 13898 89
= 457 13790
imp 13900 89
all 13901
imp 13902 89
+ 13795 455
= 132 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13903 13909
imp 13910 89
imp 13899 13911
imp 13884 13912
imp 1519 13683
all 13914
spec 13915 132 1594
spec 13913 1 13916
spec 97 228 1594
mp 13880 13917 13918
mp 13591 13919 1594
mp 13776 13876 13920
mp 13571 13761 13921
intro 13922
mp 13574 13608 13923
intro 13924
mp 13607 1594 13925
intro 13926
gen 13927
mp 13593 13600 13928
intro 13929
dne 13930
intro 13931
mp 489 1594 1594
intro 13933
intro 13934
mp 491 1594 13935
intro 13936
dne 13937
mp 489 13932 13938
intro 13939
mp 473 1594 1594
intro 13941
intro 13942
mp 491 1594 13943
intro 13944
dne 13945
mp 473 13940 13946
intro 13947
mp 492 1594 1594
intro 13949
intro 13950
mp 494 1594 13951
intro 13952
dne 13953
mp 492 13948 13954
intro 13955
mp 494 1594 6447
intro 13957
dne 13958
mp 362 13956 13959
intro 13960
mp 495 13961 1594
mp 13577 1594 13962
intro 13963
gen 13964
mp 497 1594 13965
intro 13966
dne 13967
mp 13570 1594 13968
intro 13969
gen 13970
mp 500 1594 13971
intro 13972
dne 13973
intro 13974
gen 13975
gen 13976
gen 13977
mp 564 13569 13978
intro 13979
imp 306 89
all 13981
+ 769 5
= 13983 17
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
imp 330 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
* 198 5
spec 436 13994 1594
spec 13993 17 13995
imp 338 89
all 13997
imp 13998 89
spec 13997 1 1594
= 13983 230
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 330 14005
imp 14006 89
imp 14007 338
* 695 1
+ 14009 5
= 14010 367
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 4364 14015
imp 14016 89
imp 14017 4373
all 14018
= 299 454
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 288 14024
imp 14025 89
= 454 290
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 288 14031
imp 14032 89
imp 14026 14033
all 14034
all 14035
spec 441 117 1594
spec 14036 17 14037
spec 14019 5 14038
spec 14008 1 14039
mp 306 14040 1594
mp 297 14000 14041
intro 14042
mp 13999 1594 14043
intro 14044
gen 14045
mp 13982 13996 14046
intro 14047
dne 14048
gen 14049
gen 14050
gen 14051
mp 448 13980 14052
intro 14053
mp 288 1594 1594
intro 14055
intro 14056
mp 305 1594 14057
intro 14058
dne 14059
mp 288 1594 14060
mp 303 1594 1594
intro 14062
intro 14063
mp 305 1594 14064
intro 14065
dne 14066
spec 321 1 1594
= 230 1
+ 7965 17
= 14070 42
= 769 318
spec 66 284 1594
spec 14072 1 14073
refl 299
law 14075
subst 14071 298 289 14074 14076
= 1 14070
subst 14078 299 132 1594 14076
subst 14069 299 290 14077 14079
mp 291 14068 14080
intro 14081
mp 323 1594 14082
intro 14083
gen 14084
mp 302 14067 14085
intro 14086
dne 14087
mp 294 14061 14088
intro 14089
intro 14090
gen 14091
gen 14092
gen 14093
gen 14094
mp 442 14054 14095
intro 14096
= 269 173
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 268 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 435 14107
all 14108
= 7 173
imp 14110 89
all 14111
imp 14112 89
+ 11841 5
= 14114 0
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 14113 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
ind 435
+ 58 0
= 14126 0
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 424 14131
imp 14132 89
spec 14122 0 1594
* 198 0
+ 14135 0
= 14136 0
spec 14128 0 1594
* 6 0
+ 14139 0
= 14140 1
mul0 198
law 14142
add0 14135
law 14144
subst 14141 14135 0 14143 14145
mp 14137 14138 14146
intro 14147
mp 14130 12674 14148
intro 14149
mp 14133 14134 14150
intro 14151
mp 14124 14125 14152
+ 239 5
= 14154 251
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 10142 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
mp 429 1594 1594
intro 14165
intro 14166
mp 431 1594 14167
intro 14168
dne 14169
+ 2055 5
= 14171 228
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 10229 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
= 6 251
imp 14182 89
= 4647 228
imp 14184 89
all 14185
imp 14186 89
+ 239 173
= 14188 251
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14187 14193
imp 14194 89
spec 14179 6 1594
imp 11081 89
= 1390 5
imp 14198 89
all 14199
imp 14200 89
imp 14197 14201
imp 4267 14202
spec 215 6 1594
spec 14203 251 14204
mp 7232 14205 1594
mp 14183 14206 1594
mp 14187 1594 14207
+ 256 6
= 14209 173
spec 14190 1 1594
+ 236 173
= 14212 1
s 269
+ 236 17
s 14215
= 14216 198
refl 14214
law 14218
subst 14217 269 17 1594 14219
addS 256 5
law 14221
subst 14213 14214 173 14220 14222
mp 14210 14211 14223
intro 14224
mp 14192 14208 14225
intro 14226
mp 14195 14196 14227
intro 14228
mp 14181 1594 14229
intro 14230
+ 239 0
= 14232 251
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 8089 14237
imp 14238 89
spec 14179 0 1594
spec 424 117 1594
mp 8089 1594 14241
* 251 198
+ 14243 0
= 14244 173
spec 14234 198 1594
* 228 6
+ 14247 0
= 14248 1
+ 256 251
+ 236 228
= 14251 1
+ 64 1
+ 64 173
= 14253 14254
subst 1760 6 251 1594 12981
refl 251
law 14257
subst 1994 251 6 14256 14258
+ 58 6
refl 14260
law 14261
subst 14255 6 251 14259 14262
subst 14252 14209 173 14223 14263
mulS 251 1
law 14265
add0 14243
law 14267
subst 14249 14243 14250 14266 14268
subst 14249 14250 173 14264 14269
mp 14245 14246 14270
intro 14271
mp 14236 14242 14272
intro 14273
mp 14239 14240 14274
intro 14275
mp 14181 1594 14276
intro 14277
mp 14183 14231 14278
intro 14279
dne 14280
mp 14181 1594 14281
intro 14282
gen 14283
mp 428 14170 14284
intro 14285
dne 14286
intro 14287
mp 268 1594 1594
intro 14289
intro 14290
mp 431 1594 14291
intro 14292
dne 14293
mp 268 14288 14294
mp 14164 1594 14295
intro 14296
gen 14297
mp 434 1594 14298
intro 14299
dne 14300
intro 14301
gen 14302
mp 14109 14153 14303
gen 14304
mp 437 14097 14305
intro 14306
imp 102 424
spec 180 0 1594
spec 14308 1 14309
mp 102 14310 5536
gen 14311
mp 425 14307 14312
intro 14313
= 17 51
= 229 4608
imp 14316 89
all 14317
imp 14318 89
+ 4613 132
= 117 14320
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 14319 14325
imp 14326 89
= 117 1
imp 4621 14328
imp 14327 14329
= 174 4571
imp 14331 89
all 14332
imp 14333 89
+ 4576 17
= 132 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14334 14340
imp 14341 89
= 7 4571
imp 14343 89
all 14344
imp 14345 89
+ 4576 5
= 132 14347
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 14346 14352
imp 14353 89
imp 14354 109
imp 14342 14355
all 14356
= 367 319
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 317 14362
imp 14363 89
= 367 331
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 330 14369
imp 14370 89
imp 14371 109
imp 14364 14372
all 14373
all 14374
all 14375
spec 344 5 1594
spec 14376 1 14377
spec 342 0 14378
spec 14357 17 14379
spec 14330 51 14380
mp 403 14381 1594
mp 362 14382 1594
intro 14383
mp 403 1594 1594
intro 14385
intro 14386
mp 405 1594 14387
intro 14388
dne 14389
mp 403 14384 14390
intro 14391
mp 390 1594 1594
intro 14393
intro 14394
mp 405 1594 14395
intro 14396
dne 14397
mp 390 14392 14398
intro 14399
mp 406 1594 1594
intro 14401
intro 14402
mp 408 1594 14403
intro 14404
dne 14405
mp 406 14400 14406
intro 14407
mp 408 1594 6447
intro 14409
dne 14410
mp 362 14408 14411
intro 14412
mp 409 14413 1594
mp 14315 1594 14414
intro 14415
gen 14416
mp 411 1594 14417
intro 14418
dne 14419
mp 1759 1594 14420
intro 14421
gen 14422
mp 414 1594 14423
intro 14424
dne 14425
intro 14426
gen 14427
gen 14428
mp 419 14314 14429
intro 14430
+ 769 17
= 14432 230
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 317 14437
imp 14438 89
+ 8142 117
= 14440 367
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 7946 14445
imp 14446 89
= 7 7298
imp 14448 89
all 14449
imp 14450 89
+ 8142 5
= 14452 367
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 14451 14457
imp 14458 89
imp 14459 3349
imp 14447 14460
+ 8154 17
= 14462 454
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 7333 14467
imp 14468 89
= 7 7329
imp 14470 89
all 14471
imp 14472 89
+ 8154 5
= 14474 454
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14473 14479
imp 14480 89
imp 14481 109
imp 14469 14482
all 14483
= 257 506
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 255 14489
imp 14490 89
= 269 506
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 268 14496
imp 14497 89
imp 14498 109
imp 14491 14499
all 14500
all 14501
spec 281 132 1594
spec 14502 283 14503
spec 14484 5 14504
spec 14461 1 14505
+ 7303 5
= 367 14507
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 14451 14512
imp 14513 89
imp 14514 14459
+ 8176 5
= 14516 454
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 816 14521
imp 14522 89
imp 825 14523
all 14524
= 506 290
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 288 14530
imp 14531 89
= 299 506
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 288 14537
imp 14538 89
imp 14532 14539
all 14540
all 14541
spec 310 132 1594
spec 14542 117 14543
spec 14525 17 14544
spec 14515 5 14545
mp 326 14546 1594
mp 14439 14506 14547
spec 14515 1 14545
mp 338 14549 1594
mp 14007 14548 14550
intro 14551
intro 14552
gen 14553
gen 14554
gen 14555
gen 14556
gen 14557
mp 345 14431 14558
intro 14559
mp 296 1594 14057
intro 14561
dne 14562
mp 288 1594 14563
spec 14434 1 1594
= 14070 1
subst 14566 290 132 7883 14077
mp 300 14565 14567
intro 14568
mp 14436 1594 14569
intro 14570
gen 14571
mp 293 7874 14572
intro 14573
dne 14574
mp 303 14564 14575
intro 14576
intro 14577
gen 14578
gen 14579
gen 14580
gen 14581
mp 311 14560 14582
intro 14583
imp 241 89
all 14585
= 237 14215
= 8523 1809
= 132 117
imp 14588 14589
= 2860 13
= 230 5
imp 14591 14592
all 14593
spec 46 117 1594
spec 14594 17 14595
spec 14590 236 14596
+ 11709 132
= 14598 1
= 367 1
+ 2055 117
+ 11709 117
= 14601 14602
= 391 231
imp 14604 89
all 14605
imp 14606 89
= 229 449
imp 14608 89
all 14609
imp 14610 89
+ 526 117
= 14612 367
+ 2055 132
= 14614 367
imp 14615 209
imp 14613 14616
imp 14611 14617
= 3486 1515
imp 14619 89
all 14620
imp 14621 89
+ 2537 132
= 14623 454
+ 2161 230
= 14625 454
imp 14626 209
imp 14624 14627
imp 14622 14628
all 14629
= 1774 1484
imp 14631 89
all 14632
imp 14633 89
+ 2613 230
= 14635 506
* 1515 1
+ 14637 17
= 14638 506
imp 14639 209
imp 14636 14640
imp 14634 14641
all 14642
all 14643
= 229 1883
imp 14645 89
all 14646
imp 14647 89
+ 3853 117
= 14649 944
* 1484 1
+ 14651 17
= 14652 944
imp 14653 209
imp 14650 14654
imp 14648 14655
all 14656
all 14657
all 14658
= 237 2090
= 240 2090
imp 14661 209
imp 14660 14662
imp 235 14663
all 14664
all 14665
all 14666
all 14667
spec 249 230 1594
spec 14668 132 14669
spec 14659 17 14670
spec 14644 117 14671
spec 14630 1 14672
spec 14618 5 14673
mp 14607 14674 1594
mp 241 14675 1594
mp 238 14676 1594
mp 113 5421 14677
= 3486 449
imp 14679 89
all 14680
imp 14681 89
= 14598 367
= 14601 367
imp 14684 637
imp 14683 14685
imp 14682 14686
= 1774 1515
imp 14688 89
all 14689
imp 14690 89
+ 2537 230
= 14692 454
+ 2161 132
= 14694 454
imp 14695 209
imp 14693 14696
imp 14691 14697
all 14698
= 5100 1484
imp 14700 89
all 14701
imp 14702 89
+ 2613 367
= 14704 506
imp 14705 14640
imp 14703 14706
all 14707
all 14708
spec 14659 117 14670
spec 14709 17 14710
spec 14699 5 14711
spec 14687 1 14712
mp 235 14713 1594
mp 238 14714 1594
mp 241 14715 1594
mp 209 14678 14716
subst 1765 5 1 14717 1767
subst 1374 1 5 14718 1800
refl 14215
law 14720
subst 14603 5 1 14719 14721
= 1 14612
refl 240
law 14724
subst 14723 240 230 1594 14725
subst 14600 240 14215 14722 14726
subst 14599 230 14215 14727 1594
mp 14587 14597 14728
mp 13410 1594 14729
intro 14730
gen 14731
mp 14586 1594 14732
intro 14733
dne 14734
mp 37 1594 14735
intro 14736
gen 14737
mp 260 1594 14738
intro 14739
dne 14740
intro 14741
mp 273 1594 1594
intro 14743
intro 14744
mp 275 1594 14745
intro 14746
dne 14747
mp 273 14742 14748
intro 14749
mp 275 1594 14291
intro 14751
dne 14752
mp 268 14750 14753
intro 14754
mp 276 14755 1594
intro 14756
mp 261 1594 1594
intro 14758
intro 14759
mp 263 1594 14760
intro 14761
dne 14762
mp 261 14757 14763
intro 14764
mp 255 1594 1594
intro 14766
intro 14767
mp 263 1594 14768
intro 14769
dne 14770
mp 255 14765 14771
intro 14772
mp 264 14773 1594
intro 14774
intro 14775
gen 14776
gen 14777
gen 14778
gen 14779
mp 282 14584 14780
intro 14781
s 14598
+ 14783 1
= 14784 14598
imp 14785 89
all 14786
imp 14787 89
spec 186 237 1594
+ 14612 1
= 14790 14598
imp 14791 89
all 14792
imp 14793 89
= 14784 14612
imp 14795 89
all 14796
imp 14797 89
+ 13885 230
s 14799
+ 14800 1
* 449 17
+ 14802 132
= 14801 14803
imp 14804 89
all 14805
imp 14806 89
+ 14803 1
= 14808 5
imp 14809 89
all 14810
imp 14811 89
= 14801 5
imp 14813 89
all 14814
imp 14815 89
imp 14812 14816
imp 14807 14817
* 1515 132
+ 14819 367
s 14820
+ 14821 1
= 14822 17
imp 14823 89
all 14824
imp 14825 89
= 14822 5
imp 14827 89
all 14828
imp 14829 89
imp 113 14830
imp 14826 14831
all 14832
s 237
spec 130 14834 1594
spec 14833 240 14835
spec 14818 237 14836
+ 11709 231
+ 14838 1
= 14839 14612
imp 14840 89
all 14841
imp 14842 89
= 14784 14838
imp 14844 89
all 14845
imp 14846 89
+ 13885 449
= 14801 14848
imp 14849 89
all 14850
imp 14851 89
+ 14848 1
= 14853 5
imp 14854 89
all 14855
imp 14856 89
imp 14857 14816
imp 14852 14858
spec 14833 14251 14835
spec 14859 240 14860
+ 11709 228
+ 14862 1
= 14863 14838
imp 14864 89
all 14865
imp 14866 89
= 14784 14862
imp 14868 89
all 14869
imp 14870 89
+ 13885 231
= 14801 14872
imp 14873 89
all 14874
imp 14875 89
+ 14872 1
= 14877 5
imp 14878 89
all 14879
imp 14880 89
imp 14881 14816
imp 14876 14882
+ 236 251
spec 14833 14884 14835
spec 14883 14251 14885
= 14834 14884
= 14783 1
imp 14888 14816
spec 115 14834 1594
spec 14889 14884 14890
= 1 14862
addS 236 117
law 14893
refl 14884
law 14895
subst 14892 14884 14834 14894 14896
mp 14887 14891 14897
mp 14871 14886 14898
+ 11709 1
= 14900 11709
imp 14901 89
all 14902
imp 14903 89
+ 13885 1
= 14905 13885
imp 14906 89
all 14907
imp 14908 89
= 3486 5
imp 14910 89
all 14911
imp 14912 89
+ 13885 5
= 14877 14914
imp 14915 89
all 14916
imp 14917 89
imp 14913 14918
imp 14909 14919
+ 14819 1
= 14921 14819
imp 14922 89
all 14923
imp 14924 89
+ 14819 17
+ 14926 1
+ 14819 5
= 14927 14928
imp 14929 89
all 14930
imp 14931 89
imp 113 14932
imp 14925 14933
all 14934
+ 2192 1
= 14936 117
imp 14937 89
all 14938
imp 14939 89
+ 2192 17
+ 14941 1
= 14942 140
imp 14943 89
all 14944
imp 14945 89
imp 113 14946
imp 14940 14947
all 14948
all 14949
spec 149 236 1594
spec 14950 236 14951
spec 14935 251 14952
spec 14920 228 14953
spec 97 236 1594
mp 14904 14954 14955
mp 235 14956 1594
mp 14867 14899 14957
mp 14847 14861 14958
+ 526 1
= 14960 14612
imp 14961 89
all 14962
imp 14963 89
= 14839 526
imp 14965 89
all 14966
imp 14967 89
= 14853 14802
imp 14969 89
all 14970
imp 14971 89
+ 14802 1
= 14973 5
imp 14974 89
all 14975
imp 14976 89
imp 14977 14857
imp 14972 14978
+ 14819 1515
+ 14980 1
= 14981 17
imp 14982 89
all 14983
imp 14984 89
= 14981 5
imp 14986 89
all 14987
imp 14988 89
imp 113 14989
imp 14985 14990
all 14991
spec 130 14251 1594
spec 14992 239 14993
spec 14979 240 14994
* 231 173
+ 14996 1
= 14997 526
imp 14998 89
all 14999
imp 15000 89
= 14839 14996
imp 15002 89
all 15003
imp 15004 89
* 449 251
= 14853 15006
imp 15007 89
all 15008
imp 15009 89
+ 15006 1
= 15011 5
imp 15012 89
all 15013
imp 15014 89
imp 15015 14857
imp 15010 15016
spec 14992 14247 14993
spec 15017 239 15018
= 14251 14247
= 14838 1
imp 15021 14857
spec 115 14251 1594
spec 15022 14247 15023
= 1 14996
mulS 228 5
law 15026
refl 14247
law 15028
subst 15025 14247 14251 15027 15029
mp 15020 15024 15030
mp 15005 15019 15031
= 15011 2537
imp 15033 89
all 15034
imp 15035 89
imp 4267 15036
imp 13884 15037
= 5100 1515
imp 15039 89
all 15040
imp 15041 89
* 1515 17
+ 15043 1
= 15044 2613
imp 15045 89
all 15046
imp 15047 89
imp 113 15048
imp 15042 15049
all 15050
= 5113 117
imp 15052 89
all 15053
imp 15054 89
* 1484 17
+ 15056 1
= 15057 153
imp 15058 89
all 15059
imp 15060 89
imp 113 15061
imp 15055 15062
all 15063
all 15064
spec 162 228 1594
spec 15065 228 15066
spec 15051 6 15067
spec 15038 1 15068
mp 13880 15069 13918
mp 191 15070 1594
mp 15001 15032 15071
mp 14968 14995 15072
= 240 240
spec 14962 17 1594
mp 15074 15075 14725
intro 15076
mp 14964 15073 15077
mp 14843 14959 15078
mp 14798 14837 15079
= 240 237
= 14612 1
imp 15082 14812
spec 115 240 1594
spec 15083 237 15084
= 1 14598
refl 237
law 15087
subst 15086 237 230 1594 15088
subst 15082 230 237 15089 1594
mp 15081 15085 15090
mp 14794 15080 15091
mp 14788 14789 15092
intro 15093
imp 209 89
spec 226 1 1594
spec 225 5 15096
mp 15095 15097 1594
mp 191 15094 15098
intro 15099
dne 15100
intro 15101
intro 15102
intro 15103
gen 15104
gen 15105
gen 15106
gen 15107
gen 15108
gen 15109
mp 250 14782 15110
intro 15111
imp 1374 89
spec 214 5 10350
imp 645 637
spec 211 5 1594
spec 15115 1 15116
mp 205 15117 1594
mp 209 15114 15118
spec 12880 1 12881
subst 1374 1 5 1594 1800
mp 109 15120 15121
mp 113 1594 15122
intro 15123
mp 15113 15119 15124
intro 15125
gen 15126
gen 15127
mp 227 15112 15128
intro 15129
spec 4280 1 4281
spec 10119 5 15131
spec 4997 1 4998
mp 113 15133 1594
mp 192 15134 1594
mp 191 15132 15135
mp 209 15136 1594
mp 4254 4255 15137
intro 15138
dne 15139
intro 15140
intro 15141
gen 15142
gen 15143
mp 220 15130 15144
intro 15145
mp 197 12619 1594
= 229 117
imp 15148 89
all 15149
imp 15150 89
spec 15149 1 1594
+ 228 5
= 15153 1
= 1 138
refl 140
law 15156
subst 15155 140 17 1594 15157
subst 3205 17 140 15158 3207
= 15153 133
+ 51 1809
+ 117 198
+ 132 6
= 1 15163
= 15163 1
+ 117 420
+ 132 1863
= 15167 1
+ 51 118
+ 51 6847
= 15170 420
spec 8929 1 8930
refl 15169
law 15173
subst 15171 118 1809 15172 15174
+ 132 420
+ 51 133
= 15176 15177
spec 8941 51 8942
spec 15178 1 15179
subst 15168 15169 15161 15175 15180
= 15163 133
refl 15162
law 15183
subst 15182 198 420 11128 15184
subst 15165 15166 15161 15181 15185
subst 15164 15162 15161 15186 15184
+ 1837 1
+ 2788 5
= 15189 1
+ 2788 1
= 15191 15177
spec 10520 117 10521
spec 15192 1 15193
subst 15190 15169 15161 15175 15194
= 15153 13
refl 391
law 15197
subst 15196 251 1837 9514 15198
subst 15154 15188 15161 15195 15199
subst 15154 15161 15162 15187 15200
subst 15160 198 5 11858 15201
subst 15154 140 17 15159 15202
mp 10114 15152 15203
intro 15204
mp 15151 1594 15205
intro 15206
gen 15207
mp 201 15147 15208
intro 15209
dne 15210
mp 10117 1594 15211
intro 15212
= 117 118
= 1 1818
refl 1816
law 15216
subst 15215 1816 17 1822 15217
subst 15214 0 1 5455 15218
subst 14328 25 5 1594 15219
mp 37 1594 15220
intro 15221
dne 15222
mp 10117 1594 15223
intro 15224
mp 197 15213 15225
intro 15226
dne 15227
mp 10117 1594 15228
intro 15229
gen 15230
mp 112 1594 15231
intro 15232
dne 15233
intro 15234
intro 15235
gen 15236
gen 15237
mp 216 15146 15238
intro 15239
imp 191 89
= 8 173
imp 15242 89
all 15243
imp 15244 89
imp 15241 15245
all 15246
imp 211 15247
all 15248
imp 102 89
imp 15250 12651
all 15251
ind 211
mp 102 1594 5536
intro 15254
dne 15255
intro 15256
gen 15257
mp 15252 15253 15258
= 25 251
imp 15260 89
all 15261
imp 15262 89
spec 180 1 1594
spec 179 17 15264
imp 12709 682
spec 15266 1 1594
= 229 6
imp 15268 89
all 15269
imp 15270 89
imp 858 15271
spec 180 17 1594
spec 15272 1 15273
mp 126 15274 1594
subst 4277 198 5 11858 15275
mp 10117 1594 15276
intro 15277
mp 645 15267 15278
mp 637 15265 15279
subst 12705 198 5 11858 15280
mp 15263 1594 15281
intro 15282
gen 15283
mp 201 15147 15284
intro 15285
dne 15286
mp 15245 1594 15287
intro 15288
spec 102 6 1594
subst 12634 0 1 5455 15290
mp 15245 1594 15291
intro 15292
mp 197 15289 15293
intro 15294
dne 15295
intro 15296
gen 15297
intro 15298
gen 15299
mp 15249 15259 15300
mp 212 15240 15301
intro 15302
= 198 0
imp 15304 89
= 6 198
imp 15306 89
all 15307
imp 15308 89
imp 15305 15309
imp 203 15310
all 15311
= 0 0
imp 15313 89
= 0 198
imp 15315 89
all 15316
imp 15317 89
imp 15314 15318
ind 203
mp 15313 1594 5539
intro 15321
dne 15322
intro 15323
mp 15319 15320 15324
= 198 198
spec 15307 1 1594
refl 198
law 15328
mp 15326 15327 15329
intro 15330
intro 15331
intro 15332
gen 15333
mp 15312 15325 15334
mp 204 15303 15335
intro 15336
mp 191 15132 1594
spec 115 1 1594
spec 114 5 15339
subst 1765 5 1 1594 1767
mp 1374 15340 15341
mp 209 15338 15342
mp 4254 4255 15343
intro 15344
intro 15345
gen 15346
gen 15347
mp 195 15337 15348
intro 15349
nz 1
law 15351
+ 5 198
= 15353 11086
+ 1 6
= 15355 4231
= 6 0
imp 15356 15357
+ 1 173
= 15359 13
= 173 5
imp 15360 15361
all 15362
spec 46 198 1594
spec 15363 0 15364
spec 15358 5 15365
+ 17 6
= 15367 1
= 1 1816
refl 11086
law 15370
subst 15369 11086 5 11090 15371
subst 11066 5 11086 15372 1594
+ 17 1863
= 15374 1
+ 17 420
= 15376 11075
spec 8783 51 8784
spec 15377 1 15378
subst 15375 9977 11063 11073 15379
= 15367 25
refl 15353
law 15382
subst 15381 198 420 11128 15383
subst 15368 9976 11063 15380 15384
subst 15368 11063 7 11105 15385
subst 15368 7 11086 15373 15386
mp 15354 15366 15387
mp 15304 15352 15388
mp 89 1594 15389
intro 15390
gen 15391
mp 184 1594 15392
intro 15393
dne 15394
intro 15395
gen 15396
mp 187 15350 15397
intro 15398
spec 12991 1 1594
+ 251 5
= 15401 198
= 1 140
refl 25
law 15404
subst 15403 25 5 1594 15405
subst 1765 5 25 15406 1767
= 15401 1
+ 51 42
s 25
s 140
= 1 15411
= 15411 1
+ 42 51
+ 5 117
+ 15415 51
= 15416 1
+ 1 1805
spec 9978 17 9980
+ 1 1808
+ 5 1813
= 15421 8
refl 15420
law 15423
subst 15422 1808 1805 1812 15424
+ 15415 1
= 15426 8781
spec 22 17 8519
spec 15427 51 15428
subst 15417 15420 15418 15425 15429
subst 15417 15418 15409 15419 15430
s 42
= 1 15416
+ 42 0
s 15434
+ 15415 0
s 15436
= 15437 198
add0 42
law 15439
refl 15435
law 15441
subst 15438 15434 42 15440 15442
addS 42 0
law 15444
subst 15417 15435 15432 15443 15445
refl 15414
law 15447
subst 15433 15414 15432 15446 15448
= 15411 198
spec 1810 1 1811
refl 15410
law 15452
subst 15450 25 42 15451 15453
subst 15413 15432 15414 15449 15454
subst 15413 15414 15409 15431 15455
subst 15412 15410 15409 15456 15453
+ 1837 5
= 15458 1
+ 51 140
= 15460 420
refl 11075
law 15462
subst 15461 25 42 15451 15463
= 15188 15169
spec 10520 17 10521
spec 15465 1 15466
subst 15459 11075 15409 15464 15467
= 15401 13
refl 174
law 15470
subst 15469 173 1805 1832 15471
subst 15408 11074 15409 15468 15472
subst 15408 15409 15410 15457 15473
subst 15402 25 5 15407 15474
mp 175 15400 15475
intro 15476
mp 12993 1594 15477
intro 15478
gen 15479
mp 112 1594 15480
intro 15481
dne 15482
intro 15483
gen 15484
gen 15485
mp 181 15399 15486
intro 15487
spec 135 1 1594
+ 118 5
= 15490 18
= 9228 118
= 6847 117
imp 15492 15493
= 6713 8
= 6712 5
imp 15495 15496
all 15497
spec 40 118 1594
spec 15498 17 15499
spec 15494 5 15500
+ 6847 17
= 15502 1
+ 1 15415
+ 138 5
= 1 15505
= 15505 1
+ 17 132
+ 15508 5
= 15509 1
+ 5 1809
spec 32 117 8799
+ 17 6847
= 15513 25
refl 8781
law 15515
subst 15514 118 1809 15172 15516
+ 15508 1
+ 17 133
= 15518 15519
spec 8476 117 8477
spec 15520 1 15521
subst 15510 8781 15511 15517 15522
subst 15510 15511 15504 15512 15523
= 15505 13
spec 8929 5 8930
refl 164
law 15527
subst 15525 140 15415 15526 15528
subst 15507 15426 15504 15524 15529
subst 15506 164 15504 15530 15528
+ 1809 5
+ 5 132
+ 15533 17
= 15534 1
+ 1 140
+ 5 138
= 15537 8
refl 15536
law 15539
subst 15538 140 15415 15526 15540
+ 15533 1
= 15542 8950
spec 22 117 8519
spec 15543 5 15544
subst 15535 15536 15504 15541 15545
= 15502 42
refl 15490
law 15548
subst 15547 118 1809 15172 15549
subst 15503 15532 15504 15546 15550
subst 15503 15504 164 15531 15551
subst 15503 164 18 1594 15552
mp 15491 15501 15553
mp 119 15489 15554
intro 15555
mp 137 1594 15556
intro 15557
gen 15558
mp 167 1594 15559
intro 15560
dne 15561
intro 15562
gen 15563
gen 15564
gen 15565
mp 172 15488 15566
intro 15567
+ 3363 1
= 15569 151
imp 15570 89
all 15571
imp 15572 89
* 367 132
+ 15574 1
= 15575 3363
imp 15576 89
all 15577
imp 15578 89
+ 5967 1104
+ 3363 15580
= 15581 151
spec 15577 15580 1594
+ 2775 64
+ 15574 15584
= 15585 553
= 1 8364
refl 774
law 15588
subst 15587 774 132 1594 15589
subst 5583 132 774 15590 7882
* 8364 5
+ 2775 15592
+ 15574 15593
* 8364 1
= 15594 15595
= 1 6847
refl 118
law 15598
subst 15597 118 17 1594 15599
subst 3205 17 118 15600 3207
= 15594 1
+ 5967 994
+ 2816 15603
+ 64 15604
* 774 118
* 8364 6847
= 1 15607
= 15607 1
+ 5 230
* 15610 1809
+ 17 367
* 15612 15533
= 15613 1
+ 64 5967
+ 2816 994
+ 15615 15616
+ 1761 2775
+ 368 1554
+ 15618 15619
= 15620 1
+ 5967 15616
+ 64 15622
+ 2775 15619
+ 1761 15624
= 15625 9179
+ 2775 8446
+ 368 10505
= 15627 15628
spec 11532 2816 11533
spec 15629 994 15630
refl 15623
law 15632
subst 15626 15622 15604 15631 15633
+ 15618 1
+ 1761 10505
= 15635 15636
spec 9295 5967 9296
spec 15637 15616 15638
subst 15621 15623 15605 15634 15639
* 5 1809
* 230 1809
+ 15641 15642
* 17 15533
* 367 15533
+ 15644 15645
= 15646 1
+ 15615 15642
+ 15618 15645
= 15649 15635
= 15645 1
+ 2807 3363
+ 2828 15574
= 15653 1
+ 2816 3363
+ 368 15574
= 15656 8446
spec 9014 117 9015
refl 15655
law 15659
subst 15657 3363 994 15658 15660
+ 1 15574
= 15653 15662
refl 15652
law 15664
subst 15663 2807 2816 9016 15665
subst 15654 15655 15616 15661 15666
* 367 8
+ 2828 5685
= 15668 15669
* 454 8
* 454 5
+ 15672 5771
= 15671 15673
all 15674
spec 74 230 1594
spec 15675 1 15676
spec 15670 117 15677
subst 15651 15652 15616 15667 15678
refl 15648
law 15680
subst 15650 15642 15616 15679 15681
+ 1 15645
= 15646 15683
= 15644 1
+ 59 5967
+ 69 2775
= 15687 11372
refl 15686
law 15689
subst 15688 59 64 10565 15690
spec 8586 1 8587
spec 72 117 15692
subst 15685 15686 15615 15691 15693
refl 15643
law 15695
subst 15684 15641 15615 15694 15696
subst 15647 15648 15617 15682 15697
* 15612 1
+ 70 5685
= 15699 15700
* 140 1
+ 611 59
= 15702 15703
all 15704
spec 80 5 1594
spec 15705 230 15706
spec 15701 1809 15707
subst 15614 15643 15617 15698 15708
subst 15614 15617 15605 15640 15709
* 15610 118
* 15612 6847
= 15712 15699
refl 15711
law 15714
subst 15713 118 1809 15172 15715
* 1 6847
= 15607 15717
spec 8671 5 8672
refl 15606
law 15720
subst 15718 774 15610 15719 15721
subst 15609 15711 15611 15716 15722
subst 15609 15611 15605 15710 15723
subst 15608 15606 15605 15724 15721
+ 2816 5967
+ 64 15726
+ 994 15727
+ 368 2775
+ 1761 15729
+ 1554 15730
= 15731 1
+ 994 15726
+ 64 15733
+ 1554 15729
+ 1761 15735
= 15736 9179
= 15735 1
+ 994 5967
+ 2816 15739
+ 1554 2775
+ 368 15741
= 15742 8446
+ 1554 1
+ 1 1554
= 15744 15745
spec 15 994 1594
spec 15746 5967 15747
refl 15740
law 15749
subst 15743 15739 15603 15748 15750
+ 1554 8446
+ 368 15744
= 15752 15753
+ 1304 8
+ 1304 1
+ 5 15756
= 15755 15757
all 15758
spec 34 994 1594
spec 15759 2816 15760
spec 15754 5967 15761
subst 15738 15740 15604 15751 15762
refl 15734
law 15764
subst 15737 15733 15604 15763 15765
+ 1554 9179
+ 1761 15744
= 15767 15768
spec 15759 64 15760
spec 15769 15726 15770
subst 15732 15734 15605 15766 15771
* 774 1
+ 5967 15773
+ 994 15774
+ 1554 15593
= 15776 15744
= 15593 1
+ 64 2816
+ 5967 15779
+ 1761 368
+ 2775 15781
= 15782 1
+ 5967 2816
+ 64 15784
+ 2775 368
+ 1761 15786
= 15787 9179
spec 11373 2816 11374
refl 15785
law 15790
subst 15788 15784 15726 15789 15791
+ 2775 9179
= 15793 15636
spec 11532 64 11533
spec 15794 2816 15795
subst 15783 15785 15727 15792 15796
= 15593 10505
= 15592 1
* 15610 1
* 15612 5
= 15801 1
+ 59 2807
+ 69 2828
= 15804 1
+ 64 2807
+ 1761 2828
= 15807 9179
refl 15806
law 15809
subst 15808 2807 2816 9016 15810
= 15804 9020
refl 15803
law 15813
subst 15812 59 64 10565 15814
subst 15805 15806 15779 15811 15815
spec 15701 1 15707
subst 15802 15803 15779 15816 15817
= 15592 64
refl 15773
law 15820
subst 15819 774 15610 15719 15821
subst 15799 15800 15779 15818 15822
refl 15774
law 15824
subst 15798 15773 15779 15823 15825
subst 15778 15780 15727 15797 15826
refl 15775
law 15828
subst 15777 15774 15727 15827 15829
+ 1 15593
= 15594 15831
+ 3363 15774
refl 15833
law 15834
subst 15832 3363 994 15658 15835
subst 15602 15775 15728 15830 15836
subst 15602 15728 15605 15772 15837
subst 15602 15605 15606 15725 15838
subst 15596 118 17 15601 15839
subst 15586 774 132 15591 15840
mp 15582 15583 15841
intro 15842
mp 15579 1594 15843
intro 15844
gen 15845
mp 121 1594 15846
intro 15847
dne 15848
mp 15573 1594 15849
intro 15850
gen 15851
mp 136 1594 15852
intro 15853
dne 15854
intro 15855
intro 15856
gen 15857
gen 15858
gen 15859
gen 15860
mp 163 15568 15861
intro 15862
+ 230 117
+ 15864 1
= 15865 138
imp 15866 89
all 15867
imp 15868 89
+ 367 132
+ 15870 1
= 15871 15864
imp 15872 89
all 15873
imp 15874 89
+ 15864 8
= 15876 138
spec 15873 8 1594
+ 15870 18
= 15879 1809
+ 8364 1
= 15879 15881
= 15879 1
+ 117 230
+ 5 15884
+ 1 15885
+ 774 118
+ 8364 6847
= 1 15888
= 15888 1
+ 15610 1809
+ 15612 15533
= 15892 1
+ 1 15884
+ 5 15894
spec 32 15884 8799
+ 230 1809
+ 5 15897
+ 367 15533
+ 17 15899
= 15900 25
= 15899 1
+ 1 15864
+ 5 15870
= 15904 8
spec 8671 117 8672
refl 15903
law 15907
subst 15905 15864 15884 15906 15908
+ 367 8
+ 5 6769
= 15910 15911
+ 454 8
+ 5 6784
= 15913 15914
all 15915
spec 34 230 1594
spec 15916 1 15917
spec 15912 117 15918
subst 15902 15903 15894 15909 15919
refl 15898
law 15921
subst 15901 15897 15894 15920 15922
+ 15612 1
+ 17 6769
= 15924 15925
spec 8476 230 8477
spec 15926 1809 15927
subst 15893 15898 15895 15923 15928
subst 15893 15895 15886 15896 15929
+ 15610 118
+ 15612 6847
= 15932 15924
refl 15931
law 15934
subst 15933 118 1809 15172 15935
+ 1 6847
= 15888 15937
refl 15887
law 15939
subst 15938 774 15610 15719 15940
subst 15890 15931 15891 15936 15941
subst 15890 15891 15886 15930 15942
subst 15889 15887 15886 15943 15940
+ 15884 13
+ 132 367
+ 15946 8529
= 15947 1
+ 1 15610
+ 117 15949
+ 5 15612
+ 132 15951
= 15952 1
+ 117 15610
+ 1 15954
+ 132 15612
+ 5 15956
= 15957 8
+ 132 25
= 15959 15519
spec 8941 5 8942
spec 15960 230 15961
refl 15955
law 15963
subst 15958 15954 15885 15962 15964
spec 8951 15610 8952
subst 15953 15955 15886 15965 15966
+ 230 13
+ 117 15968
+ 367 8529
+ 132 15970
= 15971 133
= 15970 1
+ 1 774
+ 5 8364
= 15975 8
refl 15974
law 15977
subst 15976 774 15610 15719 15978
spec 15912 5 15918
subst 15973 15974 15949 15979 15980
refl 15969
law 15982
subst 15972 15968 15949 15981 15983
+ 15946 1
+ 132 6769
= 15985 15986
+ 774 1
= 15988 8938
all 15989
spec 23 117 1594
spec 15990 230 15991
spec 15987 13 15992
subst 15948 15969 15950 15984 15993
subst 15948 15950 15886 15967 15994
+ 15884 8
+ 15946 18
= 15997 15985
refl 15996
law 15999
subst 15998 8 13 8741 16000
+ 1 18
= 15879 16002
refl 15876
law 16004
subst 16003 15864 15884 15906 16005
subst 15883 15996 15945 16001 16006
subst 15883 15945 15886 15995 16007
subst 15883 15886 15887 15944 16008
subst 15882 118 17 15601 16009
subst 15880 774 132 15591 16010
mp 15877 15878 16011
intro 16012
mp 15875 1594 16013
intro 16014
gen 16015
mp 121 1594 16016
intro 16017
dne 16018
mp 15869 1594 16019
intro 16020
gen 16021
mp 136 1594 16022
intro 16023
dne 16024
intro 16025
intro 16026
gen 16027
gen 16028
gen 16029
gen 16030
mp 150 15863 16031
intro 16032
= 8949 17
spec 12903 8 1594
+ 230 18
= 16036 1
= 16036 13
= 1 6712
subst 16039 6847 117 1594 6854
refl 117
law 16041
subst 1097 117 6847 16040 16042
+ 1 15533
+ 6712 5
= 1 16045
= 16045 1
+ 7021 5
= 16048 1
+ 5 8523
spec 32 132 8799
+ 17 774
= 16052 25
spec 2861 1 2862
refl 8950
law 16055
subst 16053 133 8523 16054 16056
+ 7021 1
+ 17 2859
= 16058 16059
spec 8476 132 8477
spec 16060 1 16061
subst 16049 8950 16050 16057 16062
subst 16049 16050 16044 16051 16063
= 16045 13
spec 2861 5 2862
refl 9228
law 16067
subst 16065 6847 15533 16066 16068
subst 16047 15542 16044 16064 16069
subst 16046 9228 16044 16070 16068
+ 132 13
+ 230 8529
= 16073 1
+ 5 6712
= 16075 8
refl 15937
law 16077
subst 16076 6847 15533 16066 16078
all 15912
spec 34 132 1594
spec 16080 1 16081
spec 8940 5 16082
subst 16074 15937 16044 16079 16083
= 16036 2859
refl 8949
law 16086
subst 16085 8 13 8741 16087
subst 16037 16072 16044 16084 16088
subst 16037 16044 9228 16071 16089
subst 16038 6847 117 16043 16090
subst 16037 118 17 15601 16091
mp 16034 16035 16092
intro 16093
mp 12905 1594 16094
intro 16095
gen 16096
mp 121 1594 16097
intro 16098
dne 16099
mp 8028 1594 16100
intro 16101
gen 16102
mp 121 1594 16103
intro 16104
dne 16105
intro 16106
intro 16107
gen 16108
gen 16109
gen 16110
mp 131 16033 16111
intro 16112
= 11086 1
spec 111 0 1594
= 1816 1
subst 16116 5 1 1594 11090
mp 16114 16115 16117
intro 16118
intro 16119
gen 16120
gen 16121
mp 116 16113 16122
intro 16123
= 6042 198
spec 105 51 1594
subst 1477 198 420 11128 15329
subst 11114 420 198 16127 11112
mp 16125 16126 16128
intro 16129
gen 16130
mp 108 16124 16131
intro 16132
spec 100 1 1594
spec 3 1 1594
mp 3 16134 16135
intro 16136
gen 16137
mp 103 16133 16138
intro 16139
= 4231 1
spec 95 0 1594
mp 16141 16142 11118
intro 16143
gen 16144
mp 98 16140 16145
intro 16146
spec 90 1 1594
mp 56 16148 3225
intro 16149
gen 16150
mp 93 16147 16151
intro 16152
* 69 198
* 5 198
* 17 16155
= 16154 16156
imp 84 16157
all 16158
* 59 0
* 1 0
* 5 16161
= 16160 16162
ind 84
* 69 0
= 16165 1
* 5 0
= 5553 70
= 1 16167
mul0 1
law 16170
refl 16161
law 16172
subst 16169 16161 0 16171 16173
refl 16167
law 16175
subst 16168 0 16161 16174 16176
= 1 5553
mul0 5
law 16179
subst 16178 16167 0 16180 16176
subst 5530 16167 16162 16177 16181
mul0 59
law 16183
subst 16166 0 16162 16182 16184
mp 16163 16164 16185
* 667 6
= 16187 1
+ 82 69
* 667 5
+ 16190 667
= 16191 1
+ 83 69
+ 11780 667
= 16194 1
+ 59 5
* 17 16196
+ 69 17
* 117 16198
= 16199 611
* 17 6
= 1 16201
mulS 5 1
law 16203
refl 16155
law 16205
subst 16202 16155 16196 16204 16206
refl 16197
law 16208
subst 16200 16196 16155 16207 16209
= 1 16199
+ 69 1
* 117 16212
+ 11780 611
= 16213 16214
spec 3404 59 3405
spec 16215 5 16216
subst 16211 16197 16193 16217 16209
subst 16195 16197 16156 16210 16218
= 16191 10868
refl 16189
law 16221
subst 16220 82 83 1594 16222
subst 16192 16193 16156 16219 16223
mulS 69 1
law 16225
subst 16188 16189 16156 16224 16226
intro 16227
gen 16228
mp 16159 16186 16229
gen 16230
gen 16231
mp 87 16153 16232
intro 16233
+ 117 17
* 16235 5
= 16236 1
* 1 18
* 5 16235
= 16239 1
+ 10473 64
+ 5967 1761
= 16242 1
+ 70 64
+ 153 1761
= 16245 5490
spec 66 1 1594
spec 65 5 16247
refl 16244
law 16249
subst 16246 64 59 16248 16250
+ 1 1761
= 16242 16252
spec 65 17 16247
refl 16241
law 16255
subst 16253 10473 70 16254 16256
subst 16243 16244 77 16251 16257
* 5 118
+ 5967 59
= 16259 16260
spec 73 17 2925
spec 16261 5 16262
subst 16240 16241 77 16258 16263
* 16235 1
* 1 16235
= 16265 16266
spec 66 18 1594
spec 16267 1 16268
subst 16237 16238 77 16264 16269
gen 16270
gen 16271
gen 16272
mp 81 16234 16273
intro 16274
* 17 15353
* 17 198
+ 69 16277
= 16276 16278
imp 72 16279
all 16280
* 5 4231
+ 59 16167
= 16282 16283
ind 72
* 17 11086
= 16286 1
= 69 1
+ 59 0
+ 69 0
= 16290 16212
refl 16289
law 16292
subst 16291 0 16167 16181 16293
= 1 16290
add0 59
law 16296
subst 16295 16289 59 16297 16293
subst 16288 16289 16283 16294 16298
= 16286 70
refl 16282
law 16301
subst 16300 4231 1 11118 16302
subst 16287 59 16283 16299 16303
mp 16284 16285 16304
* 117 15367
= 16306 1
* 17 9
s 18
* 117 16309
= 16310 1
+ 68 17
* 117 18
+ 16313 117
= 16314 1
+ 71 17
+ 667 153
+ 16317 117
= 16318 1
+ 70 17
+ 69 16320
+ 153 117
+ 667 16322
+ 667 1
= 16323 16324
* 117 6
= 1 16326
mulS 17 1
law 16328
refl 16277
law 16330
subst 16327 16277 16320 16329 16331
refl 16321
law 16333
subst 16325 16320 16277 16332 16334
+ 16317 1
+ 667 5490
= 16336 16337
+ 9137 5
+ 16339 1
+ 9137 8
= 16340 16341
all 16342
spec 23 69 1594
spec 16343 70 16344
spec 16338 17 16345
subst 16319 16321 16278 16335 16346
= 16314 1809
refl 16312
law 16349
subst 16348 68 71 1594 16350
subst 16315 16316 16278 16347 16351
mulS 17 8
law 16353
subst 16311 16312 16278 16352 16354
= 16306 611
addS 5 1
law 16357
refl 16276
law 16359
subst 16356 15353 9 16358 16360
subst 16307 16308 16278 16355 16361
intro 16362
gen 16363
mp 16281 16305 16364
gen 16365
gen 16366
mp 75 16275 16367
intro 16368
= 16155 13994
imp 65 16370
all 16371
= 16161 48
ind 65
= 16167 1
subst 5475 48 0 5473 5477
subst 16375 0 48 16376 16171
mp 16373 16374 16377
= 16201 1
= 16198 1
+ 64 5
* 6 17
= 1 16382
spec 62 1 1594
spec 61 5 16384
refl 13994
law 16386
subst 16383 13994 16381 16385 16387
= 16198 42
refl 16196
law 16390
subst 16389 59 64 1594 16391
subst 16380 16381 13994 16388 16392
subst 16379 16196 13994 16393 16204
intro 16394
gen 16395
mp 16372 16378 16396
gen 16397
mp 67 16369 16398
intro 16399
* 6 198
+ 16155 198
= 16401 16402
imp 61 16403
all 16404
+ 16161 0
= 14135 16406
ind 61
= 14139 1
+ 16167 0
= 1 16410
add0 16161
law 16412
refl 16406
law 16414
subst 16411 16406 16161 16413 16415
subst 5530 16161 16406 16416 16174
subst 16409 0 16406 16417 14143
mp 16407 16408 16418
* 173 6
= 16420 1
+ 11337 173
= 16422 1
+ 60 6
+ 69 5
+ 16425 173
= 16426 1
+ 60 5
s 16428
+ 16425 17
s 16430
= 16431 1
+ 16196 1
s 16433
+ 16198 5
s 16435
= 16436 1
+ 16196 198
+ 16198 6
= 16439 15355
refl 16438
law 16441
subst 16440 16196 16155 16207 16442
= 1 16439
addS 16196 1
law 16445
subst 16444 16438 16434 16446 16442
subst 16437 16438 16402 16443 16447
= 16431 198
+ 16425 1
+ 16212 5
= 16450 16451
+ 757 1
+ 16324 5
= 16453 16454
all 16455
spec 29 59 1594
spec 16456 1 16457
spec 16452 5 16458
refl 16429
law 16460
subst 16449 16428 16433 16459 16461
subst 16432 16434 16402 16448 16462
addS 60 5
law 16464
subst 16427 16429 16402 16463 16465
= 16422 15359
subst 16467 58 60 1594 14262
subst 16423 16424 16402 16466 16468
mulS 6 1
law 16470
subst 16421 14260 16402 16469 16471
intro 16472
gen 16473
mp 16405 16419 16474
gen 16475
mp 63 16400 16476
intro 16477
* 51 198
= 16479 198
imp 56 16480
all 16481
= 4130 0
ind 56
mp 16483 16484 4211
* 51 6
= 16486 1
+ 55 51
+ 348 51
= 16489 1
+ 55 0
s 16491
+ 348 0
s 16493
= 16494 1
s 55
= 349 198
refl 16496
law 16498
subst 16497 55 1 1594 16499
= 16494 198
add0 55
law 16502
refl 16492
law 16504
subst 16501 16491 55 16503 16505
subst 16495 16496 198 16500 16506
addS 55 0
law 16508
subst 16490 16492 198 16507 16509
mulS 51 1
law 16511
subst 16487 16488 198 16510 16512
intro 16513
gen 16514
mp 16482 16485 16515
mp 57 16478 16516
intro 16517
= 2914 1
+ 16161 1
+ 16167 5
= 16521 1
= 16521 13
refl 16520
law 16524
subst 16523 16161 0 16171 16525
subst 16522 2 1 16135 16526
mulS 1 0
law 16528
subst 16519 16520 1 16527 16529
gen 16530
mp 54 16518 16531
intro 16532
* 0 198
= 16534 0
imp 49 16535
all 16536
* 0 0
= 16538 0
ind 49
mul0 0
law 16541
mp 16539 16540 16542
* 0 6
= 16544 1
+ 48 0
+ 5474 0
= 16547 1
add0 48
law 16549
subst 16548 48 0 1594 16550
mulS 0 1
law 16552
subst 16545 16546 0 16551 16553
intro 16554
gen 16555
mp 16537 16543 16556
mp 50 16533 16557
intro 16558
= 118 25
imp 16560 13410
= 133 8
= 132 5
imp 16562 16563
all 16564
spec 40 17 1594
spec 16565 5 16566
spec 16561 1 16567
= 140 1
= 15415 1
spec 14 5 11111
subst 16570 13 8 16571 1594
subst 16569 42 8 16572 15451
mp 36 16568 16573
intro 16574
gen 16575
gen 16576
gen 16577
mp 47 16559 16578
intro 16579
+ 17 198
= 16581 15353
imp 16582 37
imp 38 16583
all 16584
= 11086 4231
imp 16586 109
ind 38
subst 16116 4231 1 11118 1594
subst 3349 11086 1 16589 15372
intro 16590
mp 16587 16588 16591
= 15410 9
inj 25 8
law 16594
+ 117 6
= 16596 1
subst 16597 15353 9 16358 1594
= 1 16596
addS 17 1
law 16600
refl 16581
law 16602
subst 16599 16581 15410 16601 16603
subst 15413 16581 9 16598 16604
mp 16593 16595 16605
mp 36 1594 16606
intro 16607
intro 16608
gen 16609
mp 16585 16592 16610
gen 16611
gen 16612
mp 41 16580 16613
intro 16614
+ 117 18
= 16616 1
+ 16235 5
= 16618 1
+ 8529 1
+ 17 117
+ 16621 1
= 16622 9206
spec 8476 17 8477
spec 16623 1 16624
= 16618 13
spec 1810 5 1811
refl 19
law 16628
subst 16626 18 8529 16627 16629
subst 16619 16620 31 16625 16630
= 1 16618
+ 16235 1
= 16633 9205
spec 9230 5 9231
spec 16634 1 16635
subst 16632 19 20 16636 16629
subst 16617 19 31 16631 16637
gen 16638
gen 16639
gen 16640
mp 35 16615 16641
intro 16642
+ 17 13
+ 140 17
= 1 16645
spec 9230 1 9231
spec 8475 5 16647
refl 26
law 16649
subst 16646 26 16644 16648 16650
= 16616 118
refl 20
law 16653
subst 16652 8 13 8741 16654
subst 16617 16644 26 16651 16655
subst 16619 20 26 16656 16636
gen 16657
gen 16658
gen 16659
mp 30 16643 16660
intro 16661
+ 18 198
+ 17 15353
= 16663 16664
imp 21 16665
all 16666
+ 8 0
+ 5 4231
= 16668 16669
ind 21
+ 18 0
= 16672 1
= 18 25
= 1 11086
refl 4231
law 16676
subst 16675 4231 1 11118 16677
refl 8
law 16679
subst 16674 1 4231 16678 16680
add0 8
law 16682
subst 16673 8 16669 16681 16683
mp 16670 16671 16684
+ 16235 6
= 16686 1
s 19
s 16618
= 16689 1
s 20
s 16616
= 16692 1
+ 17 9
+ 117 16309
= 16695 118
= 1 15367
subst 16697 15353 9 16358 15383
refl 16694
law 16699
subst 16696 9 15353 16698 16700
= 1 16695
addS 17 8
law 16703
subst 16702 16694 16691 16704 16700
subst 16693 16694 16664 16701 16705
= 16689 198
refl 16688
law 16708
subst 16707 19 20 1594 16709
subst 16690 16691 16664 16706 16710
addS 18 1
law 16712
subst 16687 16688 16664 16711 16713
intro 16714
gen 16715
mp 16667 16685 16716
gen 16717
gen 16718
mp 24 16662 16719
intro 16720
= 15353 11058
imp 14 16722
all 16723
= 4231 2
ind 14
+ 0 5
= 1 16727
refl 2
law 16729
subst 16728 2 1 16135 16730
subst 16114 1 2 16731 11118
mp 16725 16726 16732
= 16309 1
s 13
= 1 11061
spec 11 1 1594
spec 10 5 16737
subst 16736 11058 16735 16738 11130
= 16309 198
refl 9
law 16741
subst 16740 8 13 1594 16742
subst 16734 16735 11058 16739 16743
subst 15368 9 11058 16744 16358
intro 16745
gen 16746
mp 16724 16733 16747
gen 16748
mp 16 16721 16749
intro 16750
+ 6 198
s 15353
= 16752 16753
imp 10 16754
all 16755
+ 198 0
= 16757 11115
ind 10
+ 6 0
= 16760 1
subst 15306 1 4231 16678 15329
add0 198
law 16763
subst 16761 198 11115 16762 16764
mp 16758 16759 16765
+ 173 6
= 16767 1
s 7
s 11064
= 16770 1
s 9
s 16309
= 16773 198
refl 16772
law 16775
subst 16774 9 15353 16698 16776
= 16770 198
refl 16769
law 16779
subst 16778 7 9 1594 16780
subst 16771 16772 16753 16777 16781
addS 6 1
law 16783
subst 16768 16769 16753 16782 16784
intro 16785
gen 16786
mp 16756 16766 16787
gen 16788
mp 12 16751 16789
intro 16790
+ 0 198
= 16792 198
imp 3 16793
all 16794
= 4228 0
ind 3
mp 16796 16797 4230
+ 0 6
= 16799 1
s 2
s 16727
= 16802 198
refl 16801
law 16804
subst 16803 2 1 1594 16805
addS 0 1
law 16807
subst 16800 16801 198 16806 16808
intro 16809
gen 16810
mp 16795 16798 16811
mp 4 16791 16812"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((Nat.succ n3) = n0) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n3 * n2)) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + (n3 * n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n2 * n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (n2 * n1)) + n5) = (Nat.succ ((Nat.succ (n2 * n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n2 * n0)) * n4))) + (n2 * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0))))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n2 * n0)) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (n2 * n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, ((n0 * n4) = n1)) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → (((Nat.succ n3) = n0) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n3 * n2)) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + (n3 * n2))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n2 * n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (n2 * n1)) + n5) = (Nat.succ ((Nat.succ (n2 * n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n2 * n0)) * n4))) + (n2 * n1))))))))))))) → (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ n0))) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0)))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n2 * n0)) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (n2 * n0))))))))))))))))))) :=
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
