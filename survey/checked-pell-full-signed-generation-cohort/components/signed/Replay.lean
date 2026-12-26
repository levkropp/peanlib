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
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
= 82 10
imp 83 40
all 84
imp 85 40
v n11
+ 60 87
+ 88 37
+ 10 50
= 89 90
imp 91 40
all 92
imp 93 40
imp 86 94
imp 79 95
imp 56 96
imp 53 97
all 98
all 99
all 100
all 101
imp 102 40
imp 49 103
imp 104 40
imp 105 40
imp 43 106
imp 107 40
* 1 63
* 0 67
+ 109 110
+ 59 111
+ 112 3
* 0 63
* 1 67
+ 114 115
+ 73 116
+ 117 32
= 113 118
s 50
+ 120 37
= 121 10
imp 122 40
all 123
imp 124 40
+ 54 37
= 126 51
imp 127 40
all 128
imp 129 40
+ 9 10
= 126 131
imp 132 40
all 133
imp 134 40
+ 32 3
* 136 136
+ 137 32
+ 3 3
* 139 139
+ 140 3
+ 138 141
* 142 142
+ 143 138
s 144
+ 145 37
* 32 54
s 147
= 146 148
imp 149 40
all 150
imp 151 40
* 37 148
+ 153 144
= 51 154
imp 155 40
all 156
imp 157 40
imp 158 40
imp 152 159
imp 160 40
+ 5 6
* 162 162
+ 163 5
* 131 131
+ 165 9
+ 164 166
* 167 167
+ 168 164
s 169
+ 170 37
* 120 54
s 172
= 171 173
imp 174 40
all 175
imp 176 40
* 37 173
+ 178 169
= 51 179
imp 180 40
all 181
imp 182 40
imp 183 40
imp 177 184
imp 185 40
= 121 6
imp 187 40
all 188
imp 189 40
s 51
+ 191 37
* 120 10
s 193
= 192 194
imp 195 40
all 196
imp 197 40
* 37 194
+ 199 51
= 9 200
imp 201 40
all 202
imp 203 40
imp 204 40
imp 198 205
imp 206 40
s 54
+ 208 37
s 120
* 210 10
s 211
= 209 212
imp 213 40
all 214
imp 215 40
* 37 212
+ 217 54
= 9 218
imp 219 40
all 220
imp 221 40
imp 222 40
imp 216 223
imp 224 40
= 0 169
+ 50 51
* 227 227
+ 228 50
* 126 126
+ 230 54
+ 229 231
* 232 232
+ 233 229
= 1 234
v n21
* 5 236
v n20
* 6 238
+ 237 239
v n23
v n19
* 9 242
v n18
* 10 244
+ 243 245
* 241 246
v n22
* 10 242
* 9 244
+ 249 250
* 248 251
+ 247 252
+ 240 253
+ 254 51
* 6 236
* 5 238
+ 256 257
* 248 246
* 241 251
+ 259 260
+ 258 261
+ 262 50
= 255 263
* 5 242
* 6 244
+ 265 266
* 9 236
* 10 238
+ 268 269
+ 267 270
+ 271 37
* 6 242
* 5 244
+ 273 274
* 10 236
* 9 238
+ 276 277
+ 275 278
+ 279 54
= 272 280
imp 281 40
imp 56 282
imp 283 40
imp 284 40
imp 264 285
imp 286 40
imp 287 40
imp 53 288
imp 289 40
imp 290 40
imp 235 291
imp 292 40
imp 293 40
imp 226 294
imp 295 40
imp 296 40
all 297
imp 298 40
imp 299 40
all 300
imp 301 40
imp 302 40
all 303
imp 304 40
imp 305 40
all 306
imp 307 40
imp 308 40
all 309
imp 310 40
imp 311 40
all 312
imp 313 40
imp 314 40
all 315
imp 316 40
imp 317 40
all 318
imp 319 40
imp 225 320
imp 207 321
imp 190 322
all 323
all 324
all 325
imp 326 40
imp 186 327
imp 328 40
imp 329 40
imp 161 330
imp 331 40
imp 332 40
all 333
imp 334 40
imp 335 40
all 336
imp 337 40
imp 338 40
imp 135 339
imp 340 40
imp 341 40
all 342
imp 343 40
imp 130 344
imp 125 345
imp 119 346
imp 56 347
imp 53 348
imp 108 349
imp 34 350
imp 12 351
imp 8 352
imp 4 353
all 354
all 355
all 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363
* 10 63
* 9 67
+ 365 366
+ 59 367
+ 368 3
* 9 63
* 10 67
+ 370 371
+ 73 372
+ 373 32
= 369 374
* 227 3
= 376 3
* 126 3
= 378 3
* 3 3
+ 228 380
+ 230 380
* 10 382
* 3 126
+ 384 378
* 9 385
+ 383 386
+ 381 387
+ 388 3
* 3 227
+ 390 376
* 9 382
* 10 385
+ 392 393
+ 391 394
+ 395 32
= 389 396
+ 32 37
= 398 90
imp 399 40
all 400
imp 401 40
+ 3 37
+ 51 54
= 403 404
imp 405 40
all 406
imp 407 40
= 50 227
= 51 3
= 54 126
= 37 3
imp 412 40
imp 411 413
imp 414 40
imp 415 40
imp 410 416
imp 417 40
imp 418 40
imp 409 419
imp 420 40
imp 421 40
= 54 3
= 37 126
imp 424 40
imp 423 425
imp 426 40
imp 427 40
imp 410 428
imp 429 40
imp 430 40
imp 409 431
imp 432 40
imp 433 40
= 50 3
= 51 227
imp 436 428
imp 437 40
imp 438 40
imp 435 439
imp 440 40
imp 441 40
imp 436 416
imp 443 40
imp 444 40
imp 435 445
imp 446 40
imp 442 447
imp 434 448
imp 422 449
imp 450 40
imp 408 451
imp 452 40
imp 453 40
imp 402 454
imp 455 40
imp 456 40
imp 397 457
imp 458 40
imp 459 40
imp 379 460
imp 461 40
imp 462 40
imp 377 463
imp 464 40
imp 49 465
imp 375 466
imp 56 467
imp 53 468
imp 12 469
all 470
all 471
all 472
all 473
all 474
all 475
+ 162 3
* 477 477
+ 478 162
+ 131 3
* 480 480
+ 481 131
+ 479 482
* 483 483
+ 484 479
s 485
+ 486 37
= 487 173
imp 488 40
all 489
imp 490 40
+ 178 485
= 51 492
imp 493 40
all 494
imp 495 40
imp 496 40
imp 491 497
imp 498 40
imp 499 327
imp 500 40
imp 501 40
imp 161 502
imp 503 40
imp 504 40
all 505
imp 506 40
imp 507 40
all 508
imp 509 40
= 10 90
= 51 404
imp 423 40
imp 512 513
imp 514 40
imp 515 40
imp 435 516
imp 517 40
imp 518 40
imp 511 519
imp 520 40
imp 521 40
= 54 404
imp 523 40
imp 410 524
imp 525 40
imp 526 40
imp 435 527
imp 528 40
imp 529 40
imp 511 530
imp 531 40
imp 532 40
= 10 3
= 50 90
imp 535 527
imp 536 40
imp 537 40
imp 534 538
imp 539 40
imp 540 40
imp 535 516
imp 542 40
imp 543 40
imp 534 544
imp 545 40
imp 541 546
imp 533 547
imp 522 548
imp 549 40
imp 510 550
imp 551 40
imp 552 40
imp 135 553
imp 554 40
imp 555 40
all 556
imp 557 40
imp 119 558
imp 56 559
imp 53 560
imp 108 561
imp 34 562
imp 12 563
imp 8 564
imp 4 565
all 566
all 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
imp 476 576
imp 364 577"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 160 5
imp 174 89
all 175
imp 176 89
imp 104 89
imp 177 178
all 179
all 180
= 1 0
imp 182 89
s 1
= 5 184
imp 185 89
all 186
imp 187 89
imp 183 188
all 189
imp 108 89
= 8 17
imp 192 89
all 193
imp 194 89
imp 191 195
all 196
all 197
imp 178 177
imp 108 199
all 200
all 201
= 8 0
imp 203 182
all 204
all 205
* 17 184
* 5 184
= 207 208
imp 209 37
imp 117 210
all 211
all 212
all 213
all 210
all 215
all 216
v n5
+ 218 17
+ 127 112
= 219 220
= 113 18
+ 218 1
+ 127 5
= 223 224
imp 222 225
imp 221 226
all 227
all 228
all 229
all 230
all 231
all 232
v n7
+ 234 127
v n6
+ 236 218
= 235 237
+ 234 112
+ 239 128
+ 236 17
+ 218 5
+ 241 242
= 240 243
imp 222 244
imp 238 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
all 253
+ 5 17
+ 1 112
= 255 256
imp 222 257
all 258
all 259
all 260
all 261
= 59 0
* 5 5
* 1 1
+ 264 265
+ 266 0
+ 64 59
* 8 8
+ 268 269
= 267 270
imp 263 271
all 272
all 273
= 18 113
imp 222 275
all 276
all 277
all 278
all 279
* 218 5
* 127 1
+ 281 282
* 112 1
+ 69 284
+ 283 285
* 127 5
* 218 1
+ 287 288
+ 148 70
+ 289 290
= 286 291
imp 221 292
all 293
all 294
all 295
all 296
all 297
all 298
* 234 112
* 236 17
+ 300 301
+ 302 289
* 236 112
* 234 17
+ 304 305
+ 306 283
= 303 307
imp 222 308
imp 238 309
all 310
all 311
all 312
all 313
all 314
all 315
all 316
all 317
* 112 17
= 319 0
* 112 112
* 17 17
+ 321 322
* 127 266
* 218 268
+ 324 325
+ 323 326
+ 327 0
* 17 112
+ 329 319
* 218 266
* 127 268
+ 331 332
+ 330 333
+ 334 51
= 328 335
+ 112 17
* 337 337
* 127 269
+ 338 339
* 218 269
+ 51 341
= 340 342
imp 336 343
imp 263 344
imp 320 345
all 346
all 347
all 348
all 349
all 350
all 351
+ 51 5
s 353
+ 354 1
= 355 17
imp 356 89
all 357
imp 358 89
= 7 17
imp 360 89
all 361
imp 362 89
imp 359 363
all 364
all 365
= 5 0
imp 183 367
imp 263 368
all 369
all 370
imp 363 182
imp 263 372
all 373
all 374
s 51
+ 376 1
= 377 18
imp 378 89
all 379
imp 380 89
imp 359 381
imp 263 382
all 383
all 384
s 127
+ 386 1
= 387 112
imp 388 89
all 389
imp 390 89
+ 51 1
= 392 17
imp 393 89
all 394
imp 395 89
s 146
+ 397 1
= 398 148
imp 399 89
all 400
imp 401 89
imp 108 402
imp 396 403
imp 391 404
all 405
all 406
all 407
all 408
= 392 6
imp 410 89
all 411
imp 412 89
all 413
= 377 5
imp 415 89
all 416
imp 417 89
= 377 264
imp 419 89
all 420
imp 421 89
imp 418 422
all 423
* 218 127
= 425 0
+ 51 112
s 427
+ 428 1
= 429 127
imp 430 89
all 431
imp 432 89
s 218
+ 434 1
= 435 236
imp 436 89
all 437
imp 438 89
imp 433 439
imp 343 440
imp 263 441
imp 320 442
imp 426 443
all 444
all 445
all 446
all 447
all 448
all 449
v n8
* 451 266
v n9
* 453 268
+ 452 454
+ 323 455
+ 456 0
* 453 266
* 451 268
+ 458 459
+ 330 460
+ 461 51
= 457 462
+ 451 234
+ 464 1
= 465 220
imp 466 89
all 467
imp 468 89
imp 433 469
imp 463 470
imp 263 471
imp 320 472
all 473
all 474
all 475
all 476
imp 477 89
imp 363 478
imp 479 89
imp 480 89
imp 433 481
imp 482 89
imp 483 439
imp 336 484
imp 263 485
imp 320 486
imp 426 487
all 488
all 489
all 490
all 491
all 492
all 493
* 337 0
= 495 0
* 8 0
= 497 0
* 0 0
+ 338 499
+ 269 499
* 127 501
* 0 8
+ 503 497
* 218 504
+ 502 505
+ 500 506
+ 507 0
* 0 337
+ 509 495
* 218 501
* 127 504
+ 511 512
+ 510 513
+ 514 51
= 508 515
= 392 220
imp 517 89
all 518
imp 519 89
= 2 18
imp 521 89
all 522
imp 523 89
= 112 337
= 17 0
= 5 8
imp 527 183
imp 528 89
imp 529 89
imp 526 530
imp 531 89
imp 532 89
imp 525 533
imp 534 89
imp 535 89
= 1 8
imp 537 89
imp 367 538
imp 539 89
imp 540 89
imp 526 541
imp 542 89
imp 543 89
imp 525 544
imp 545 89
imp 546 89
= 112 0
= 17 337
imp 549 541
imp 550 89
imp 551 89
imp 548 552
imp 553 89
imp 554 89
imp 549 530
imp 556 89
imp 557 89
imp 548 558
imp 559 89
imp 555 560
imp 547 561
imp 536 562
imp 563 89
imp 524 564
imp 565 89
imp 566 89
imp 520 567
imp 568 89
imp 569 89
imp 516 570
imp 571 89
imp 572 89
imp 498 573
imp 574 89
imp 575 89
imp 496 576
imp 577 89
imp 439 578
imp 336 579
imp 263 580
imp 320 581
imp 426 582
all 583
all 584
all 585
all 586
all 587
all 588
imp 589 589
* 453 451
= 591 0
* 234 236
= 593 0
* 234 234
* 236 236
+ 595 596
* 218 218
* 127 127
+ 598 599
* 451 600
* 127 218
+ 602 425
* 453 603
+ 601 604
+ 597 605
+ 606 0
* 236 234
+ 608 593
* 453 600
* 451 603
+ 610 611
+ 609 612
+ 613 51
= 607 614
+ 51 234
s 616
+ 617 1
= 618 451
imp 619 89
all 620
imp 621 89
v n12
* 623 266
v n13
* 625 268
+ 624 626
+ 323 627
+ 628 0
* 625 266
* 623 268
+ 630 631
+ 330 632
+ 633 51
= 629 634
v n11
+ 623 636
+ 637 1
= 638 220
imp 639 89
all 640
imp 641 89
imp 433 642
imp 635 643
imp 263 644
imp 320 645
all 646
all 647
all 648
all 649
imp 650 89
imp 439 651
imp 652 89
imp 653 89
imp 622 654
imp 655 89
s 112
+ 657 1
= 658 127
imp 659 89
all 660
imp 661 89
+ 218 127
= 8 663
imp 664 89
all 665
imp 666 89
+ 51 0
* 668 668
+ 669 51
+ 0 0
* 671 671
+ 672 0
+ 670 673
* 674 674
+ 675 670
s 676
+ 677 1
* 51 5
s 679
= 678 680
imp 681 89
all 682
imp 683 89
* 1 680
+ 685 676
= 17 686
imp 687 89
all 688
imp 689 89
imp 690 89
imp 684 691
imp 692 89
+ 234 236
* 694 694
+ 695 234
* 663 663
+ 697 218
+ 696 698
* 699 699
+ 700 696
s 701
+ 702 1
* 657 5
s 704
= 703 705
imp 706 89
all 707
imp 708 89
* 1 705
+ 710 701
= 17 711
imp 712 89
all 713
imp 714 89
imp 715 89
imp 709 716
imp 717 89
= 658 236
imp 719 89
all 720
imp 721 89
* 657 127
s 723
= 160 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 17
= 218 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
s 657
* 738 127
s 739
= 7 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 5
= 218 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 453 701
+ 338 112
+ 269 5
+ 755 756
* 757 757
+ 758 755
= 451 759
v n21
* 234 761
v n20
* 236 763
+ 762 764
v n23
v n19
* 218 767
v n18
* 127 769
+ 768 770
* 766 771
v n22
* 127 767
* 218 769
+ 774 775
* 773 776
+ 772 777
+ 765 778
+ 779 17
* 236 761
* 234 763
+ 781 782
* 773 771
* 766 776
+ 784 785
+ 783 786
+ 787 112
= 780 788
* 234 767
* 236 769
+ 790 791
* 218 761
* 127 763
+ 793 794
+ 792 795
+ 796 1
* 236 767
* 234 769
+ 798 799
* 127 761
* 218 763
+ 801 802
+ 800 803
+ 804 5
= 797 805
imp 806 89
imp 263 807
imp 808 89
imp 809 89
imp 789 810
imp 811 89
imp 812 89
imp 320 813
imp 814 89
imp 815 89
imp 760 816
imp 817 89
imp 818 89
imp 754 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 753 845
imp 737 846
imp 722 847
all 848
all 849
all 850
imp 851 89
imp 718 852
imp 853 89
imp 854 89
imp 693 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
imp 667 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 195 869
imp 662 870
imp 463 871
imp 263 872
imp 320 873
imp 656 874
imp 615 875
imp 426 876
imp 594 877
imp 592 878
all 879
all 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
all 888
imp 889 889
s 453
+ 891 1
v n10
= 892 893
imp 894 89
all 895
imp 896 89
* 451 501
* 453 504
+ 898 899
+ 500 900
+ 901 0
* 453 501
* 451 504
+ 903 904
+ 510 905
+ 906 51
= 902 907
imp 908 570
imp 909 89
imp 910 89
imp 498 911
imp 912 89
imp 913 89
imp 496 914
imp 915 89
+ 663 0
= 8 917
imp 918 89
all 919
imp 920 89
+ 694 0
* 922 922
+ 923 694
* 917 917
+ 925 663
+ 924 926
* 927 927
+ 928 924
s 929
+ 930 1
= 931 705
imp 932 89
all 933
imp 934 89
+ 710 929
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 943 852
imp 944 89
imp 945 89
imp 693 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
imp 921 955
imp 956 89
imp 957 89
all 958
* 893 453
= 960 0
* 451 234
= 962 0
* 236 218
= 964 0
* 451 451
+ 966 595
+ 596 598
* 453 968
* 218 236
+ 970 964
* 893 971
+ 969 972
+ 967 973
+ 974 0
* 234 451
+ 976 962
* 893 968
* 453 971
+ 978 979
+ 977 980
+ 981 51
= 975 982
+ 51 451
s 984
+ 985 1
= 986 453
imp 987 89
all 988
imp 989 89
s 236
+ 991 1
= 992 234
imp 993 89
all 994
imp 995 89
v n14
* 997 268
+ 630 998
+ 323 999
+ 1000 0
* 997 266
+ 1002 626
+ 330 1003
+ 1004 51
= 1001 1005
+ 625 623
+ 1007 1
= 1008 220
imp 1009 89
all 1010
imp 1011 89
imp 433 1012
imp 1006 1013
imp 263 1014
imp 320 1015
all 1016
all 1017
all 1018
all 1019
imp 1020 89
imp 996 1021
imp 1022 89
imp 1023 89
imp 990 1024
imp 1025 89
* 220 0
= 1027 0
= 76 0
* 220 220
+ 1030 499
* 18 18
+ 1032 265
* 453 1033
* 1 18
+ 1035 76
* 893 1036
+ 1034 1037
+ 1031 1038
+ 1039 0
* 0 220
+ 1041 1027
* 893 1033
* 453 1036
+ 1043 1044
+ 1042 1045
+ 1046 51
= 1040 1047
= 392 663
imp 1049 89
all 1050
imp 1051 89
= 8 337
imp 1053 89
all 1054
imp 1055 89
+ 237 0
= 8 1057
imp 1058 89
all 1059
imp 1060 89
+ 464 0
* 1062 1062
+ 1063 464
+ 237 127
* 1065 1065
+ 1066 237
+ 1064 1067
* 1068 1068
+ 1069 1064
s 1070
+ 1071 1
= 1072 705
imp 1073 89
all 1074
imp 1075 89
+ 710 1070
= 17 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1076 1082
imp 1083 89
* 234 773
+ 1085 781
v n24
+ 802 774
* 1087 1088
+ 794 768
* 766 1090
+ 1089 1091
+ 1086 1092
+ 1093 17
* 236 773
+ 1095 762
* 766 1088
* 1087 1090
+ 1097 1098
+ 1096 1099
+ 1100 112
= 1094 1101
+ 782 798
* 218 773
+ 1104 801
+ 1103 1105
+ 1106 1
+ 764 790
* 127 773
+ 1109 793
+ 1108 1110
+ 1111 5
= 1107 1112
imp 1113 89
imp 263 1114
imp 1115 89
imp 1116 89
imp 1102 1117
imp 1118 89
imp 1119 89
imp 320 1120
imp 1121 89
imp 1122 89
imp 760 1123
imp 1124 89
imp 1125 89
imp 754 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 753 1152
imp 737 1153
imp 722 1154
all 1155
all 1156
all 1157
imp 1158 89
imp 1084 1159
imp 1160 89
imp 1161 89
imp 693 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1061 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1056 1176
imp 1052 1177
imp 1048 1178
imp 1029 1179
imp 1028 1180
imp 1026 1181
imp 983 1182
imp 965 1183
imp 963 1184
imp 961 1185
* 636 893
= 1187 0
* 453 453
+ 1189 966
* 893 597
* 636 609
+ 1191 1192
+ 1190 1193
+ 1194 0
* 451 453
+ 1196 591
* 636 597
* 893 609
+ 1198 1199
+ 1197 1200
+ 1201 51
= 1195 1202
+ 51 453
s 1204
+ 1205 1
= 1206 893
imp 1207 89
all 1208
imp 1209 89
s 234
+ 1211 1
= 1212 451
imp 1213 89
all 1214
imp 1215 89
v n15
* 1217 268
+ 1002 1218
+ 323 1219
+ 1220 0
* 1217 266
+ 1222 998
+ 330 1223
+ 1224 51
= 1221 1225
+ 997 625
+ 1227 1
= 1228 220
imp 1229 89
all 1230
imp 1231 89
imp 433 1232
imp 1226 1233
imp 263 1234
imp 320 1235
all 1236
all 1237
all 1238
all 1239
imp 1240 89
imp 1216 1241
imp 1242 89
imp 1243 89
imp 1210 1244
imp 1245 89
* 663 0
= 1247 0
+ 697 499
* 893 266
* 636 268
+ 1250 1251
+ 1249 1252
+ 1253 0
* 0 663
+ 1255 1247
* 636 266
* 893 268
+ 1257 1258
+ 1256 1259
+ 1260 51
= 1254 1261
= 392 237
imp 1263 89
all 1264
imp 1265 89
= 8 922
imp 1267 89
all 1268
imp 1269 89
+ 453 451
+ 1271 0
* 1272 1272
+ 1273 1271
+ 1274 698
* 1275 1275
+ 1276 1274
s 1277
+ 1278 1
= 1279 705
imp 1280 89
all 1281
imp 1282 89
+ 710 1277
= 17 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
* 234 766
+ 1292 1095
v n25
* 1294 795
* 1087 803
+ 1295 1296
+ 1293 1297
+ 1298 17
* 236 766
+ 1300 1085
* 1087 795
* 1294 803
+ 1302 1303
+ 1301 1304
+ 1305 112
= 1299 1306
* 218 766
+ 1308 1109
+ 765 1309
+ 1310 1
* 127 766
+ 1312 1104
+ 783 1313
+ 1314 5
= 1311 1315
imp 1316 89
imp 263 1317
imp 1318 89
imp 1319 89
imp 1307 1320
imp 1321 89
imp 1322 89
imp 320 1323
imp 1324 89
imp 1325 89
imp 760 1326
imp 1327 89
imp 1328 89
imp 754 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 753 1355
imp 737 1356
imp 722 1357
all 1358
all 1359
all 1360
imp 1361 89
imp 1291 1362
imp 1363 89
imp 1364 89
imp 693 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1270 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 195 1379
imp 1266 1380
imp 1262 1381
imp 263 1382
imp 1248 1383
imp 1246 1384
imp 1203 1385
imp 594 1386
imp 592 1387
imp 1188 1388
all 1389
* 623 636
= 1391 0
* 893 893
+ 1393 1189
* 636 967
* 623 977
+ 1395 1396
+ 1394 1397
+ 1398 0
* 453 893
+ 1400 960
* 623 967
* 636 977
+ 1402 1403
+ 1401 1404
+ 1405 51
= 1399 1406
+ 51 893
s 1408
+ 1409 1
= 1410 636
imp 1411 89
all 1412
imp 1413 89
s 451
+ 1415 1
= 1416 453
imp 1417 89
all 1418
imp 1419 89
v n16
* 1421 268
+ 1222 1422
+ 323 1423
+ 1424 0
* 1421 266
+ 1426 1218
+ 330 1427
+ 1428 51
= 1425 1429
+ 1217 997
+ 1431 1
= 1432 220
imp 1433 89
all 1434
imp 1435 89
imp 433 1436
imp 1430 1437
imp 263 1438
imp 320 1439
all 1440
all 1441
all 1442
all 1443
imp 1444 89
imp 1420 1445
imp 1446 89
imp 1447 89
imp 1414 1448
imp 1449 89
* 237 17
= 1451 0
* 237 237
+ 1453 322
+ 1257 631
+ 1454 1455
+ 1456 0
* 17 237
+ 1458 1451
+ 624 1251
+ 1459 1460
+ 1461 51
= 1457 1462
= 658 694
imp 1464 89
all 1465
imp 1466 89
+ 464 127
= 8 1468
imp 1469 89
all 1470
imp 1471 89
+ 893 453
+ 1473 236
* 1474 1474
+ 1475 1473
+ 1476 698
* 1477 1477
+ 1478 1476
s 1479
+ 1480 1
= 1481 705
imp 1482 89
all 1483
imp 1484 89
+ 710 1479
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1485 1491
imp 1492 89
* 234 1087
+ 1494 1300
v n26
* 1496 1105
* 1294 1110
+ 1497 1498
+ 1495 1499
+ 1500 17
* 236 1087
+ 1502 1292
* 1294 1105
* 1496 1110
+ 1504 1505
+ 1503 1506
+ 1507 112
= 1501 1508
* 218 1087
+ 1510 1312
+ 1086 1511
+ 1512 1
* 127 1087
+ 1514 1308
+ 1096 1515
+ 1516 5
= 1513 1517
imp 1518 89
imp 263 1519
imp 1520 89
imp 1521 89
imp 1509 1522
imp 1523 89
imp 1524 89
imp 320 1525
imp 1526 89
imp 1527 89
imp 760 1528
imp 1529 89
imp 1530 89
imp 754 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 753 1557
imp 737 1558
imp 722 1559
all 1560
all 1561
all 1562
imp 1563 89
imp 1493 1564
imp 1565 89
imp 1566 89
imp 693 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1472 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 195 1581
imp 1467 1582
imp 1463 1583
imp 263 1584
imp 1452 1585
imp 1450 1586
imp 1407 1587
imp 963 1588
imp 961 1589
imp 1392 1590
all 1591
all 1592
* 625 623
= 1594 0
* 636 636
+ 1596 1393
* 623 1190
* 625 1197
+ 1598 1599
+ 1597 1600
+ 1601 0
* 893 636
+ 1603 1187
* 625 1190
* 623 1197
+ 1605 1606
+ 1604 1607
+ 1608 51
= 1602 1609
+ 51 636
s 1611
+ 1612 1
= 1613 623
imp 1614 89
all 1615
imp 1616 89
v n17
* 1618 268
+ 1426 1619
+ 323 1620
+ 1621 0
* 1618 266
+ 1623 1422
+ 330 1624
+ 1625 51
= 1622 1626
+ 1421 1217
+ 1628 1
= 1629 220
imp 1630 89
all 1631
imp 1632 89
imp 433 1633
imp 1627 1634
imp 263 1635
imp 320 1636
all 1637
all 1638
all 1639
all 1640
imp 1641 89
imp 897 1642
imp 1643 89
imp 1644 89
imp 1617 1645
imp 1646 89
* 234 1294
+ 1648 1502
v n27
* 1650 1309
* 1496 1313
+ 1651 1652
+ 1649 1653
+ 1654 17
* 236 1294
+ 1656 1494
* 1496 1309
* 1650 1313
+ 1658 1659
+ 1657 1660
+ 1661 112
= 1655 1662
* 218 1294
+ 1664 1514
+ 1293 1665
+ 1666 1
* 127 1294
+ 1668 1510
+ 1301 1669
+ 1670 5
= 1667 1671
imp 1672 89
imp 263 1673
imp 1674 89
imp 1675 89
imp 1663 1676
imp 1677 89
imp 1678 89
imp 320 1679
imp 1680 89
imp 1681 89
imp 760 1682
imp 1683 89
imp 1684 89
imp 754 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 753 1711
imp 737 1712
imp 722 1713
all 1714
all 1715
all 1716
imp 1717 89
imp 718 1718
imp 1719 89
imp 1720 89
imp 693 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 667 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 195 1735
imp 662 1736
imp 635 1737
imp 263 1738
imp 320 1739
imp 1647 1740
imp 1610 1741
imp 592 1742
imp 1188 1743
imp 1595 1744
all 1745
all 1746
all 1747
* 997 625
= 1749 0
* 893 127
= 1751 0
* 623 623
+ 1753 1596
+ 1393 599
* 625 1755
* 127 893
+ 1757 1751
* 997 1758
+ 1756 1759
+ 1754 1760
+ 1761 0
* 636 623
+ 1763 1391
* 997 1755
* 625 1758
+ 1765 1766
+ 1764 1767
+ 1768 51
= 1762 1769
+ 51 623
s 1771
+ 1772 1
= 1773 625
imp 1774 89
all 1775
imp 1776 89
= 435 636
imp 1778 89
all 1779
imp 1780 89
* 769 268
+ 1623 1782
+ 323 1783
+ 1784 0
* 769 266
+ 1786 1619
+ 330 1787
+ 1788 51
= 1785 1789
+ 1618 1421
+ 1791 1
= 1792 220
imp 1793 89
all 1794
imp 1795 89
imp 433 1796
imp 1790 1797
imp 263 1798
imp 320 1799
all 1800
all 1801
all 1802
all 1803
imp 1804 89
imp 1781 1805
imp 1806 89
imp 1807 89
imp 1777 1808
imp 1809 89
* 234 1496
+ 1811 1656
v n28
+ 1510 770
* 1813 1814
+ 1514 775
* 1650 1816
+ 1815 1817
+ 1812 1818
+ 1819 17
* 236 1496
+ 1821 1648
* 1650 1814
* 1813 1816
+ 1823 1824
+ 1822 1825
+ 1826 112
= 1820 1827
+ 1494 791
* 218 1496
+ 1830 1668
+ 1829 1831
+ 1832 1
+ 1502 799
* 127 1496
+ 1835 1664
+ 1834 1836
+ 1837 5
= 1833 1838
imp 1839 89
imp 263 1840
imp 1841 89
imp 1842 89
imp 1828 1843
imp 1844 89
imp 1845 89
imp 320 1846
imp 1847 89
imp 1848 89
imp 760 1849
imp 1850 89
imp 1851 89
imp 754 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 753 1878
imp 737 1879
imp 722 1880
all 1881
all 1882
all 1883
imp 1884 89
imp 718 1885
imp 1886 89
imp 1887 89
imp 693 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 667 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 195 1902
imp 662 1903
imp 1006 1904
imp 263 1905
imp 320 1906
imp 1810 1907
imp 1770 1908
imp 1752 1909
imp 1392 1910
imp 1750 1911
all 1912
all 1913
all 1914
all 1915
* 1217 997
= 1917 0
* 625 625
+ 1919 1753
* 997 600
* 1217 603
+ 1921 1922
+ 1920 1923
+ 1924 0
* 623 625
+ 1926 1594
* 1217 600
* 997 603
+ 1928 1929
+ 1927 1930
+ 1931 51
= 1925 1932
+ 51 625
s 1934
+ 1935 1
= 1936 997
imp 1937 89
all 1938
imp 1939 89
* 767 268
+ 1786 1941
+ 323 1942
+ 1943 0
* 767 266
+ 1945 1782
+ 330 1946
+ 1947 51
= 1944 1948
+ 769 1618
+ 1950 1
= 1951 220
imp 1952 89
all 1953
imp 1954 89
imp 433 1955
imp 1949 1956
imp 263 1957
imp 320 1958
all 1959
all 1960
all 1961
all 1962
imp 1963 89
imp 439 1964
imp 1965 89
imp 1966 89
imp 1940 1967
imp 1968 89
* 234 1650
+ 1970 1821
v n29
* 1972 771
* 1813 776
+ 1973 1974
+ 1971 1975
+ 1976 17
* 236 1650
+ 1978 1811
* 1813 771
* 1972 776
+ 1980 1981
+ 1979 1982
+ 1983 112
= 1977 1984
* 218 1650
+ 1986 1835
+ 792 1987
+ 1988 1
* 127 1650
+ 1990 1830
+ 800 1991
+ 1992 5
= 1989 1993
imp 1994 89
imp 263 1995
imp 1996 89
imp 1997 89
imp 1985 1998
imp 1999 89
imp 2000 89
imp 320 2001
imp 2002 89
imp 2003 89
imp 760 2004
imp 2005 89
imp 2006 89
imp 754 2007
imp 2008 89
imp 2009 89
all 2010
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
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 753 2033
imp 737 2034
imp 722 2035
all 2036
all 2037
all 2038
imp 2039 89
imp 718 2040
imp 2041 89
imp 2042 89
imp 693 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 667 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 195 2057
imp 662 2058
imp 1226 2059
imp 263 2060
imp 320 2061
imp 1969 2062
imp 1933 2063
imp 426 2064
imp 1595 2065
imp 1918 2066
all 2067
all 2068
all 2069
all 2070
all 2071
* 1421 1217
= 2073 0
* 997 236
= 2075 0
* 997 997
+ 2077 596
* 1421 603
+ 1928 2079
+ 2078 2080
+ 2081 0
* 236 997
+ 2083 2075
* 1421 600
+ 2085 1922
+ 2084 2086
+ 2087 51
= 2082 2088
= 618 1217
imp 2090 89
all 2091
imp 2092 89
* 763 268
+ 1945 2094
+ 323 2095
+ 2096 0
* 763 266
+ 2098 1941
+ 330 2099
+ 2100 51
= 2097 2101
+ 767 636
+ 2103 1
= 2104 220
imp 2105 89
all 2106
imp 2107 89
imp 433 2108
imp 2102 2109
imp 263 2110
imp 320 2111
all 2112
all 2113
all 2114
all 2115
imp 2116 89
imp 439 2117
imp 2118 89
imp 2119 89
imp 2093 2120
imp 2121 89
* 234 1813
+ 2123 764
v n30
* 2125 771
+ 2126 1981
+ 2124 2127
+ 2128 17
* 236 1813
+ 2130 782
* 2125 776
+ 1973 2132
+ 2131 2133
+ 2134 112
= 2129 2135
* 218 1813
+ 2137 794
+ 792 2138
+ 2139 1
* 127 1813
+ 2141 802
+ 800 2142
+ 2143 5
= 2140 2144
imp 2145 89
imp 263 2146
imp 2147 89
imp 2148 89
imp 2136 2149
imp 2150 89
imp 2151 89
imp 320 2152
imp 2153 89
imp 2154 89
imp 760 2155
imp 2156 89
imp 2157 89
imp 754 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 753 2184
imp 737 2185
imp 722 2186
all 2187
all 2188
all 2189
imp 2190 89
imp 718 2191
imp 2192 89
imp 2193 89
imp 693 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 667 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 195 2208
imp 662 2209
imp 1430 2210
imp 263 2211
imp 320 2212
imp 2122 2213
imp 2089 2214
imp 426 2215
imp 2076 2216
imp 2074 2217
all 2218
all 2219
all 2220
all 2221
all 2222
all 2223
* 1618 1421
= 2225 0
* 1618 603
+ 2085 2227
+ 597 2228
+ 2229 0
* 1618 600
+ 2231 2079
+ 609 2232
+ 2233 51
= 2230 2234
* 761 268
+ 2098 2236
+ 323 2237
+ 2238 0
* 761 266
+ 2240 2094
+ 330 2241
+ 2242 51
= 2239 2243
imp 2244 643
imp 263 2245
imp 320 2246
all 2247
all 2248
all 2249
all 2250
imp 2251 89
imp 439 2252
imp 2253 89
imp 2254 89
imp 622 2255
imp 2256 89
v n31
* 2258 771
+ 2259 2132
+ 765 2260
+ 2261 17
* 2258 776
+ 2126 2263
+ 783 2264
+ 2265 112
= 2262 2266
imp 2267 810
imp 2268 89
imp 2269 89
imp 320 2270
imp 2271 89
imp 2272 89
imp 760 2273
imp 2274 89
imp 2275 89
imp 754 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 753 2302
imp 737 2303
imp 722 2304
all 2305
all 2306
all 2307
imp 2308 89
imp 718 2309
imp 2310 89
imp 2311 89
imp 693 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 667 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 195 2326
imp 662 2327
imp 1627 2328
imp 263 2329
imp 320 2330
imp 2257 2331
imp 2235 2332
imp 426 2333
imp 594 2334
imp 2226 2335
all 2336
all 2337
all 2338
all 2339
all 2340
all 2341
all 2342
* 769 451
= 2344 0
* 769 603
+ 601 2346
+ 597 2347
+ 2348 0
* 769 600
+ 2350 611
+ 609 2351
+ 2352 51
= 2349 2353
* 773 268
+ 624 2355
+ 323 2356
+ 2357 0
* 773 266
+ 2359 631
+ 330 2360
+ 2361 51
= 2358 2362
imp 2363 643
imp 263 2364
imp 320 2365
all 2366
all 2367
all 2368
all 2369
imp 2370 89
imp 439 2371
imp 2372 89
imp 2373 89
imp 622 2374
imp 2375 89
+ 452 1782
+ 323 2377
+ 2378 0
+ 1786 459
+ 330 2380
+ 2381 51
= 2379 2382
v n32
* 2384 771
+ 2385 777
+ 765 2386
+ 2387 17
* 2384 776
+ 784 2389
+ 783 2390
+ 2391 112
= 2388 2392
imp 2393 810
imp 2394 89
imp 2395 89
imp 320 2396
imp 2397 89
imp 2398 89
imp 760 2399
imp 2400 89
imp 2401 89
imp 754 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 753 2428
imp 737 2429
imp 722 2430
all 2431
all 2432
all 2433
imp 2434 89
imp 718 2435
imp 2436 89
imp 2437 89
imp 693 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 667 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 195 2452
imp 662 2453
imp 2383 2454
imp 263 2455
imp 320 2456
imp 2376 2457
imp 2354 2458
imp 426 2459
imp 594 2460
imp 2345 2461
all 2462
all 2463
all 2464
all 2465
all 2466
all 2467
all 2468
all 2469
hyp
mp 889 2471 2471
spec 888 453 2472
spec 2470 451 2473
spec 2343 234 2474
spec 2224 236 2475
spec 2072 218 2476
spec 1916 127 2477
spec 1748 337 2478
spec 1593 0 2479
spec 1390 8 2480
spec 1186 0 2481
mp 592 2482 2471
mp 594 2483 2471
mp 426 2484 2471
mp 615 2485 2471
mp 656 2486 2471
mp 496 2487 2471
mp 498 2488 2471
mp 908 2489 2471
mp 520 2490 2471
mp 524 2491 2471
= 8 237
imp 2493 89
all 2494
imp 2495 89
* 1057 1057
+ 2497 237
+ 1064 2498
* 2499 2499
+ 2500 1064
s 2501
+ 2502 1
= 2503 705
imp 2504 89
all 2505
imp 2506 89
+ 710 2501
= 17 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
imp 2515 1159
imp 2516 89
imp 2517 89
imp 693 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
= 218 663
= 127 0
imp 526 89
imp 525 2529
imp 2530 89
imp 2531 89
imp 2528 2532
imp 2533 89
imp 2534 89
imp 2527 2535
imp 2536 89
imp 2537 89
imp 549 89
imp 548 2539
imp 2540 89
imp 2541 89
imp 2528 2542
imp 2543 89
imp 2544 89
imp 2527 2545
imp 2546 89
imp 2547 89
= 218 0
= 127 663
imp 2550 2542
imp 2551 89
imp 2552 89
imp 2549 2553
imp 2554 89
imp 2555 89
imp 2550 2532
imp 2557 89
imp 2558 89
imp 2549 2559
imp 2560 89
imp 2556 2561
imp 2548 2562
imp 2538 2563
imp 2564 89
imp 2526 2565
imp 2566 89
imp 2567 89
imp 2496 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
= 127 220
= 17 18
imp 367 89
imp 2575 2576
imp 2577 89
imp 2578 89
imp 548 2579
imp 2580 89
imp 2581 89
imp 2574 2582
imp 2583 89
imp 2584 89
= 5 18
imp 2586 89
imp 526 2587
imp 2588 89
imp 2589 89
imp 548 2590
imp 2591 89
imp 2592 89
imp 2574 2593
imp 2594 89
imp 2595 89
= 112 220
imp 2597 2590
imp 2598 89
imp 2599 89
imp 2528 2600
imp 2601 89
imp 2602 89
imp 2597 2579
imp 2604 89
imp 2605 89
imp 2528 2606
imp 2607 89
imp 2603 2608
imp 2596 2609
imp 2585 2610
imp 2611 89
imp 954 2612
imp 2613 89
imp 2614 89
imp 667 2615
imp 2616 89
spec 2571 1 2471
= 25 17
imp 2619 89
all 2620
imp 2621 89
imp 108 108
imp 2622 2623
spec 125 1 2471
spec 124 1 2625
spec 2624 220 2626
= 1 1
spec 110 1 2471
spec 109 1 2629
refl 1
law 2631
mp 2628 2630 2632
mp 92 2627 2633
+ 917 1
= 2635 663
imp 2636 89
all 2637
imp 2638 89
= 25 1057
imp 2640 89
all 2641
imp 2642 89
+ 1057 1
= 2644 5
imp 2645 89
all 2646
imp 2647 89
imp 2648 108
imp 2643 2649
+ 220 0
spec 124 2651 2625
spec 2650 220 2652
mp 921 2653 2471
= 2651 220
= 917 1
imp 2656 2648
spec 110 2651 2471
spec 2657 220 2658
+ 112 127
= 1 663
+ 1 218
= 223 2662
spec 15 127 2471
spec 2663 112 2664
refl 220
law 2666
subst 2661 220 2660 2665 2667
+ 2660 0
add0 2660
law 2670
+ 1 0
= 917 2672
refl 2651
law 2674
subst 2673 220 2660 2665 2675
subst 2656 2669 2660 2671 2676
subst 2656 2660 220 2668 2677
mp 2655 2659 2678
mp 2639 2654 2679
mp 667 2634 2680
mp 667 2471 2681
mp 954 2471 2471
mp 2611 2683 2471
intro 2684
mp 2614 2682 2685
intro 2686
mp 2617 2618 2687
intro 2688
intro 2689
intro 2683
intro 2691
mp 956 2471 2692
intro 2693
dne 2694
mp 954 2690 2695
intro 2696
mp 921 2471 2471
intro 2698
intro 2699
mp 956 2471 2700
intro 2701
dne 2702
mp 921 2697 2703
intro 2704
mp 957 2705 2471
mp 2573 2471 2706
intro 2707
gen 2708
mp 959 2492 2709
intro 2710
dne 2711
intro 2712
mp 563 2471 2471
intro 2714
intro 2715
mp 565 2471 2716
intro 2717
dne 2718
mp 563 2713 2719
intro 2720
mp 524 2471 2471
intro 2722
intro 2723
mp 565 2471 2724
intro 2725
dne 2726
mp 524 2721 2727
intro 2728
mp 566 2471 2471
intro 2730
intro 2731
mp 568 2471 2732
intro 2733
dne 2734
mp 566 2729 2735
intro 2736
mp 520 2471 2471
intro 2738
intro 2739
mp 568 2471 2740
intro 2741
dne 2742
mp 520 2737 2743
intro 2744
mp 569 2471 2471
intro 2746
intro 2747
mp 909 2471 2748
intro 2749
dne 2750
mp 569 2745 2751
intro 2752
mp 908 2471 2471
intro 2754
intro 2755
mp 909 2471 2756
intro 2757
dne 2758
mp 908 2753 2759
intro 2760
mp 910 2471 2471
intro 2762
intro 2763
mp 912 2471 2764
intro 2765
dne 2766
mp 910 2761 2767
intro 2768
mp 498 2471 2471
intro 2770
intro 2771
mp 912 2471 2772
intro 2773
dne 2774
mp 498 2769 2775
intro 2776
mp 913 2471 2471
intro 2778
intro 2779
mp 915 2471 2780
intro 2781
dne 2782
mp 913 2777 2783
intro 2784
mp 496 2471 2471
intro 2786
intro 2787
mp 915 2471 2788
intro 2789
dne 2790
mp 496 2785 2791
intro 2792
* 127 112
= 2794 0
= 70 0
+ 599 321
+ 322 265
* 453 2798
* 1 17
+ 2800 70
* 893 2801
+ 2799 2802
+ 2797 2803
+ 2804 0
* 112 127
+ 2806 2794
* 893 2798
* 453 2801
+ 2808 2809
+ 2807 2810
+ 2811 51
= 2805 2812
s 893
+ 2814 1
= 2815 636
imp 2816 89
all 2817
imp 2818 89
* 25 0
= 2820 0
* 25 25
+ 2822 499
* 453 2823
* 0 25
+ 2825 2820
* 893 2826
+ 2824 2827
+ 1031 2828
+ 2829 0
* 893 2823
* 453 2826
+ 2831 2832
+ 1042 2833
+ 2834 51
= 2830 2835
= 2 135
imp 2837 89
all 2838
imp 2839 89
= 17 25
imp 2841 183
imp 2842 89
imp 2843 89
imp 548 2844
imp 2845 89
imp 2846 89
imp 2574 2847
imp 2848 89
imp 2849 89
= 1 25
imp 2851 89
imp 526 2852
imp 2853 89
imp 2854 89
imp 548 2855
imp 2856 89
imp 2857 89
imp 2574 2858
imp 2859 89
imp 2860 89
imp 2597 2855
imp 2862 89
imp 2863 89
imp 2528 2864
imp 2865 89
imp 2866 89
imp 2597 2844
imp 2868 89
imp 2869 89
imp 2528 2870
imp 2871 89
imp 2867 2872
imp 2861 2873
imp 2850 2874
imp 2875 89
imp 2840 2876
imp 2877 89
imp 2878 89
imp 1052 2879
imp 2880 89
imp 2881 89
imp 2836 2882
imp 2883 89
imp 2884 89
imp 2821 2885
imp 2886 89
imp 2887 89
imp 1028 2888
imp 2889 89
imp 2819 2890
imp 2813 2891
imp 2796 2892
imp 2795 2893
imp 961 2894
+ 600 1252
+ 2896 0
+ 603 1259
+ 2898 51
= 2897 2899
s 636
+ 2901 1
= 2902 623
imp 2903 89
all 2904
imp 2905 89
* 893 501
* 636 504
+ 2907 2908
+ 1249 2909
+ 2910 0
* 636 501
* 893 504
+ 2912 2913
+ 1256 2914
+ 2915 51
= 2911 2916
imp 2528 530
imp 2918 89
imp 2919 89
imp 2527 2920
imp 2921 89
imp 2922 89
imp 2528 541
imp 2924 89
imp 2925 89
imp 2527 2926
imp 2927 89
imp 2928 89
imp 2550 541
imp 2930 89
imp 2931 89
imp 2549 2932
imp 2933 89
imp 2934 89
imp 2550 530
imp 2936 89
imp 2937 89
imp 2549 2938
imp 2939 89
imp 2935 2940
imp 2929 2941
imp 2923 2942
imp 2943 89
imp 524 2944
imp 2945 89
imp 2946 89
imp 1266 2947
imp 2948 89
imp 2949 89
imp 2917 2950
imp 2951 89
imp 2952 89
imp 498 2953
imp 2954 89
imp 2955 89
imp 1248 2956
imp 2957 89
imp 2906 2958
imp 2900 2959
imp 263 2960
imp 426 2961
imp 1188 2962
all 2963
= 301 0
+ 596 322
+ 2966 1455
+ 2967 0
* 17 236
+ 2969 301
+ 2970 1460
+ 2971 51
= 2968 2972
s 623
+ 2974 1
= 2975 625
imp 2976 89
all 2977
imp 2978 89
* 241 0
= 2980 0
* 241 241
+ 2982 499
* 623 504
+ 2912 2984
+ 2983 2985
+ 2986 0
* 0 241
+ 2988 2980
* 623 501
+ 2990 2908
+ 2989 2991
+ 2992 51
= 2987 2993
= 392 239
imp 2995 89
all 2996
imp 2997 89
= 236 241
imp 2999 533
imp 3000 89
imp 3001 89
imp 2999 544
imp 3003 89
imp 3004 89
= 236 0
= 17 241
imp 3007 541
imp 3008 89
imp 3009 89
imp 3006 3010
imp 3011 89
imp 3012 89
imp 3007 530
imp 3014 89
imp 3015 89
imp 3006 3016
imp 3017 89
imp 3013 3018
imp 3005 3019
imp 3002 3020
imp 3021 89
imp 524 3022
imp 3023 89
imp 3024 89
imp 2998 3025
imp 3026 89
imp 3027 89
imp 2994 3028
imp 3029 89
imp 3030 89
imp 498 3031
imp 3032 89
imp 3033 89
imp 2981 3034
imp 3035 89
imp 2979 3036
imp 2973 3037
imp 263 3038
imp 2965 3039
imp 1392 3040
all 3041
all 3042
s 625
+ 3044 1
= 3045 997
imp 3046 89
all 3047
imp 3048 89
* 625 504
+ 2990 3050
+ 500 3051
+ 3052 0
* 625 501
+ 3054 2984
+ 510 3055
+ 3056 51
= 3053 3057
imp 3058 570
imp 3059 89
imp 3060 89
imp 498 3061
imp 3062 89
imp 3063 89
imp 496 3064
imp 3065 89
imp 3049 3066
imp 635 3067
imp 263 3068
imp 320 3069
imp 1595 3070
all 3071
all 3072
all 3073
* 997 127
= 3075 0
+ 324 998
+ 323 3077
+ 3078 0
+ 1002 332
+ 330 3080
+ 3081 51
= 3079 3082
= 435 1217
imp 3084 89
all 3085
imp 3086 89
* 997 504
+ 502 3088
+ 500 3089
+ 3090 0
* 997 501
+ 3092 512
+ 510 3093
+ 3094 51
= 3091 3095
imp 3096 570
imp 3097 89
imp 3098 89
imp 498 3099
imp 3100 89
imp 3101 89
imp 496 3102
imp 3103 89
imp 3087 3104
imp 3083 3105
imp 263 3106
imp 320 3107
imp 3076 3108
all 3109
all 3110
all 3111
all 3112
mp 589 2471 2471
spec 588 453 3114
spec 3113 451 3115
spec 3074 112 3116
spec 3043 17 3117
spec 2964 5 3118
spec 2895 1 3119
mp 592 3120 2471
mp 320 3121 2471
mp 263 3122 2471
mp 463 3123 2471
mp 897 3124 2471
mp 916 2793 3125
intro 3126
* 236 1
= 3128 0
+ 596 265
* 453 3130
* 1 236
+ 3132 3128
* 893 3133
+ 3131 3134
+ 967 3135
+ 3136 0
* 893 3130
* 453 3133
+ 3138 3139
+ 977 3140
+ 3141 51
= 3137 3142
= 7 234
imp 3144 89
all 3145
imp 3146 89
imp 3147 1021
imp 3148 89
imp 3149 89
imp 990 3150
imp 3151 89
imp 3152 2819
imp 3143 3153
imp 3129 3154
imp 963 3155
imp 961 3156
+ 1190 1252
+ 3158 0
+ 1197 1259
+ 3160 51
= 3159 3161
imp 363 1241
imp 3163 89
imp 3164 89
imp 1210 3165
imp 3166 89
imp 3167 2906
imp 3162 3168
imp 263 3169
imp 592 3170
imp 1188 3171
all 3172
* 893 17
= 3174 0
+ 1393 322
+ 3176 1455
+ 3177 0
* 17 893
+ 3179 3174
+ 3180 1460
+ 3181 51
= 3178 3182
= 429 636
imp 3184 89
all 3185
imp 3186 89
+ 1217 234
+ 3188 1
= 3189 220
imp 3190 89
all 3191
imp 3192 89
imp 433 3193
imp 1430 3194
imp 263 3195
imp 320 3196
all 3197
all 3198
all 3199
all 3200
imp 3201 89
imp 363 3202
imp 3203 89
imp 3204 89
imp 3187 3205
imp 3206 89
imp 3207 2979
imp 3183 3208
imp 263 3209
imp 3175 3210
imp 1392 3211
all 3212
all 3213
imp 1627 470
imp 263 3215
imp 320 3216
all 3217
all 3218
all 3219
all 3220
imp 3221 89
imp 363 3222
imp 3223 89
imp 3224 89
imp 433 3225
imp 3226 89
imp 3227 3049
imp 635 3228
imp 263 3229
imp 320 3230
imp 1595 3231
all 3232
all 3233
all 3234
imp 2383 470
imp 263 3236
imp 320 3237
all 3238
all 3239
all 3240
all 3241
imp 3242 89
imp 363 3243
imp 3244 89
imp 3245 89
imp 433 3246
imp 3247 89
imp 3248 3087
imp 3083 3249
imp 263 3250
imp 320 3251
imp 3076 3252
all 3253
all 3254
all 3255
all 3256
spec 493 453 2471
spec 3257 451 3258
spec 3235 234 3259
spec 3214 236 3260
spec 3173 218 3261
spec 3157 127 3262
mp 592 3263 2471
mp 594 3264 2471
mp 426 3265 2471
mp 615 3266 2471
mp 656 3267 2471
mp 897 3127 3268
intro 3269
intro 3270
intro 3271
intro 3272
intro 3273
intro 3274
intro 3275
intro 3276
gen 3277
gen 3278
gen 3279
gen 3280
gen 3281
gen 3282
gen 3283
gen 3284
gen 3285
gen 3286
intro 3287
intro 3288
intro 3289
intro 2471
mp 890 3290 3291
intro 3292
mp 590 3293 3291
intro 3294
* 218 2822
+ 1030 3296
* 236 2822
+ 51 3298
= 3297 3299
+ 51 127
s 3301
+ 3302 1
= 3303 218
imp 3304 89
all 3305
imp 3306 89
imp 3307 996
imp 3300 3308
imp 2796 3309
imp 2795 3310
imp 965 3311
* 236 269
+ 697 3313
* 234 269
+ 51 3315
= 3314 3316
+ 51 218
s 3318
+ 3319 1
= 3320 236
imp 3321 89
all 3322
imp 3323 89
imp 3324 1216
imp 3317 3325
imp 263 3326
imp 426 3327
imp 594 3328
all 3329
+ 2982 3315
* 451 269
+ 51 3332
= 3331 3333
= 429 234
imp 3335 89
all 3336
imp 3337 89
imp 3338 1420
imp 3334 3339
imp 263 3340
imp 2965 3341
imp 963 3342
all 3343
all 3344
+ 338 3332
* 453 269
+ 51 3347
= 3346 3348
imp 433 897
imp 3349 3350
imp 263 3351
imp 320 3352
imp 592 3353
all 3354
all 3355
all 3356
* 893 269
+ 51 3358
= 340 3359
imp 433 1781
imp 3360 3361
imp 263 3362
imp 320 3363
imp 1752 3364
all 3365
all 3366
all 3367
all 3368
spec 449 218 2471
spec 3369 127 3370
spec 3357 112 3371
spec 3345 17 3372
spec 3330 5 3373
spec 3312 1 3374
mp 426 3375 2471
mp 320 3376 2471
mp 263 3377 2471
mp 343 3378 2471
mp 433 3379 2471
intro 3380
* 218 2798
* 236 2801
+ 3382 3383
+ 2797 3384
+ 3385 0
* 236 2798
* 218 2801
+ 3387 3388
+ 2807 3389
+ 3390 51
= 3386 3391
imp 3392 3300
imp 2796 3393
imp 2795 3394
* 236 266
* 234 268
+ 3396 3397
+ 600 3398
+ 3399 0
* 234 266
* 236 268
+ 3401 3402
+ 603 3403
+ 3404 51
= 3400 3405
imp 3406 3317
imp 263 3407
imp 426 3408
all 3409
+ 3401 459
+ 2966 3411
+ 3412 0
+ 452 3397
+ 2970 3414
+ 3415 51
= 3413 3416
imp 3417 3334
imp 263 3418
imp 2965 3419
all 3420
all 3421
imp 463 3349
imp 263 3423
imp 320 3424
all 3425
all 3426
all 3427
+ 324 1258
+ 323 3429
+ 3430 0
+ 1250 332
+ 330 3432
+ 3433 51
= 3431 3434
imp 3435 3360
imp 263 3436
imp 320 3437
all 3438
all 3439
all 3440
all 3441
spec 351 218 2471
spec 3442 127 3443
spec 3428 112 3444
spec 3422 17 3445
spec 3410 5 3446
spec 3395 1 3447
mp 320 3448 2471
mp 263 3449 2471
mp 336 3450 2471
mp 343 3381 3451
intro 3452
mp 477 2471 2471
intro 3454
intro 3455
mp 479 2471 3456
intro 3457
dne 3458
mp 477 3453 3459
intro 3460
mp 363 2471 2471
intro 3462
intro 3463
mp 479 2471 3464
intro 3465
dne 3466
mp 363 3461 3467
intro 3468
mp 480 2471 2471
intro 3470
intro 3471
mp 482 2471 3472
intro 3473
dne 3474
mp 480 3469 3475
intro 3476
mp 433 2471 2471
intro 3478
intro 3479
mp 482 2471 3480
intro 3481
dne 3482
mp 433 3477 3483
intro 3484
mp 483 3485 2471
intro 3486
intro 3487
intro 3488
intro 3489
intro 3490
gen 3491
gen 3492
gen 3493
gen 3494
gen 3495
gen 3496
mp 494 3295 3497
intro 3498
= 377 220
imp 3500 89
all 3501
imp 3502 89
imp 2549 89
= 1 218
refl 127
law 3506
subst 3505 127 0 2471 3507
= 0 218
imp 3509 89
= 2 236
imp 3511 89
all 3512
imp 3513 89
= 0 1
imp 3515 89
= 392 5
imp 3517 89
all 3518
imp 3519 89
imp 3516 3520
imp 97 3521
spec 201 0 2471
spec 3522 218 3523
spec 97 218 2471
mp 3514 3524 3525
refl 0
law 3527
subst 182 0 218 2471 3528
mp 2549 2471 3529
intro 3530
mp 3510 3526 3531
subst 3147 0 127 3508 3532
intro 3533
= 602 0
= 288 0
imp 183 2549
imp 3536 3537
spec 370 127 2471
spec 3538 218 3539
= 970 1
= 1 964
= 3128 3132
spec 66 218 2471
spec 3543 127 3544
refl 425
law 3546
subst 3542 425 602 3545 3547
subst 3541 425 0 2471 3548
mp 3535 3540 3549
mp 3504 3550 2471
mp 2528 3534 3551
intro 3552
= 340 51
= 377 51
imp 3555 89
all 3556
imp 3557 89
spec 172 51 2471
+ 1030 1
= 3560 51
imp 3561 89
all 3562
imp 3563 89
= 377 1030
imp 3565 89
all 3566
imp 3567 89
= 377 697
imp 3569 89
all 3570
imp 3571 89
+ 697 1
= 3573 5
imp 3574 89
all 3575
imp 3576 89
imp 3577 418
imp 3572 3578
= 377 17
imp 3580 89
all 3581
imp 3582 89
imp 108 418
imp 3583 3584
all 3585
spec 125 376 2471
spec 3586 338 3587
spec 3579 51 3588
spec 423 337 2471
mp 3503 3590 2471
mp 3568 3589 3591
= 3560 1030
imp 3593 89
all 3594
imp 3595 89
= 3573 697
imp 3597 89
all 3598
imp 3599 89
imp 3577 3577
imp 3600 3601
+ 1453 1
= 3603 17
imp 3604 89
all 3605
imp 3606 89
= 3603 5
imp 3608 89
all 3609
imp 3610 89
imp 108 3611
imp 3607 3612
all 3613
spec 125 338 2471
spec 3614 338 3615
spec 3602 51 3616
= 338 338
= 1030 1
imp 3619 3577
spec 110 338 2471
spec 3620 338 3621
refl 338
law 3623
mp 3618 3622 3624
mp 3596 3617 3625
* 218 1032
+ 1030 3627
+ 3628 1
= 3629 51
imp 3630 89
all 3631
imp 3632 89
= 3560 3628
imp 3634 89
all 3635
imp 3636 89
* 236 338
+ 697 3638
= 3573 3639
imp 3640 89
all 3641
imp 3642 89
+ 3639 1
= 3644 5
imp 3645 89
all 3646
imp 3647 89
imp 3648 3577
imp 3643 3649
spec 3614 340 3615
spec 3650 51 3651
= 340 340
spec 3635 339 2471
refl 340
law 3655
mp 3653 3654 3656
intro 3657
mp 3637 3652 3658
= 3628 1
imp 3660 3648
spec 110 340 2471
spec 3661 51 3662
mp 3554 3663 2471
mp 3633 3659 3664
mp 3564 3626 3665
mp 3564 3592 3666
mp 3558 3559 3667
intro 3668
dne 3669
intro 3670
* 1 1032
+ 51 3672
= 3673 51
= 1 236
refl 218
law 3676
subst 3675 218 0 2471 3677
* 0 1032
+ 51 3679
= 3680 1
add0 51
law 3682
= 3680 392
* 0 269
= 3679 1
+ 64 264
+ 64 3687
+ 265 3688
* 0 3689
spec 49 3689 2471
= 3679 48
= 1032 1
* 13 13
* 255 255
= 3695 1
+ 265 64
+ 3697 3687
* 5 17
+ 264 3699
+ 3700 1
+ 3699 1
+ 264 3702
= 3701 3703
+ 322 5
+ 3705 1
+ 322 8
= 3706 3707
all 3708
spec 23 265 2471
spec 3709 64 3710
spec 3704 3687 3711
* 1 13
* 5 13
+ 3713 3714
* 5 255
* 17 255
+ 3716 3717
= 3718 1
+ 3697 3714
+ 3700 3717
= 3721 3701
= 3717 1
+ 59 264
+ 69 322
+ 1 322
= 3725 3726
= 70 2800
spec 66 5 2471
spec 3728 1 3729
refl 3724
law 3731
subst 3727 59 64 3730 3732
* 112 8
+ 148 284
= 3734 3735
all 3736
spec 74 5 2471
spec 3737 1 3738
spec 72 5 3739
subst 3723 3724 3687 3733 3740
refl 3720
law 3742
subst 3722 3714 3687 3741 3743
+ 1 3717
= 3718 3745
* 5 8
+ 264 59
= 3747 3748
spec 74 1 2471
spec 73 1 3750
spec 3749 5 3751
refl 3715
law 3753
subst 3746 3713 3697 3752 3754
subst 3719 3720 3698 3744 3755
* 255 1
+ 59 70
= 3757 3758
spec 80 1 2471
spec 79 5 3760
spec 3759 13 3761
subst 3696 3715 3698 3756 3762
subst 3696 3698 3689 3712 3763
* 13 8
* 255 18
= 3766 3757
= 25 42
spec 15 5 2471
spec 3768 1 3769
refl 3765
law 3771
subst 3767 8 13 3770 3772
= 1032 1035
refl 269
law 3775
subst 3774 8 13 3770 3776
subst 3693 3765 3694 3773 3777
subst 3693 3694 3689 3764 3778
refl 3685
law 3780
subst 3692 269 3689 3779 3781
subst 3686 3690 0 3691 3782
+ 51 3685
refl 3784
law 3785
subst 3684 3685 0 3783 3786
subst 3681 668 51 3683 3787
subst 3674 0 218 3678 3788
subst 3660 342 51 3789 2471
mp 3554 3671 3790
intro 3791
mp 3504 3553 3792
intro 3793
= 282 0
= 355 218
imp 3796 89
all 3797
imp 3798 89
= 377 242
imp 3800 89
all 3801
imp 3802 89
imp 3799 3803
imp 3795 3804
spec 384 112 2471
spec 3805 17 3806
mp 320 3807 2471
mp 433 3808 2471
mp 3503 3794 3809
intro 3810
intro 3811
intro 3812
intro 3813
intro 3814
gen 3815
gen 3816
gen 3817
gen 3818
gen 3819
gen 3820
mp 450 3499 3821
intro 3822
* 51 51
s 3824
+ 3825 1
= 3826 264
imp 3827 89
all 3828
imp 3829 89
= 377 3825
imp 3831 89
all 3832
imp 3833 89
= 3826 5
imp 3835 89
all 3836
imp 3837 89
imp 3838 418
imp 3834 3839
spec 3586 3825 3587
spec 3840 265 3841
= 376 3825
= 376 1
imp 3844 418
spec 110 376 2471
spec 3845 3825 3846
+ 51 51
= 1 3825
= 3825 1
= 1 3848
= 3848 1
s 668
= 3853 184
refl 3853
law 3855
subst 3854 668 51 3683 3856
addS 51 0
law 3858
subst 3852 3853 376 3857 3859
refl 3848
law 3861
subst 3851 3848 376 3860 3862
= 3825 184
spec 56 51 2471
refl 3825
law 3866
subst 3864 3824 51 3865 3867
subst 3850 376 3848 3863 3868
subst 3849 3825 3848 3869 3867
subst 3844 3848 3825 3870 3863
mp 3843 3847 3871
mp 3834 3842 3872
+ 264 1
= 3874 264
imp 3875 89
all 3876
imp 3877 89
= 3826 322
imp 3879 89
all 3880
imp 3881 89
+ 322 1
= 3883 5
imp 3884 89
all 3885
imp 3886 89
imp 3887 3838
imp 3882 3888
= 3826 17
imp 3890 89
all 3891
imp 3892 89
imp 108 3838
imp 3893 3894
all 3895
spec 125 3825 2471
spec 3896 265 3897
spec 3889 265 3898
= 392 51
imp 3900 89
all 3901
imp 3902 89
= 3826 69
imp 3904 89
all 3905
imp 3906 89
imp 3520 3907
imp 3903 3908
imp 3583 3909
= 377 112
imp 3911 89
all 3912
imp 3913 89
* 51 17
s 3915
+ 3916 1
= 3917 148
imp 3918 89
all 3919
imp 3920 89
imp 108 3921
imp 396 3922
imp 3914 3923
all 3924
all 3925
spec 408 51 2471
spec 3926 1 3927
spec 3925 51 3928
spec 3910 1 3929
mp 418 3930 2471
spec 413 0 2471
mp 3903 3931 3932
= 392 376
imp 3934 89
all 3935
imp 3936 89
imp 418 3520
imp 3937 3938
imp 108 3520
imp 396 3940
all 3941
spec 125 51 2471
spec 3942 376 3943
spec 3939 1 3944
spec 102 51 2471
mp 3937 3945 3946
mp 418 3947 2471
mp 3520 3933 3948
mp 3830 3899 3949
= 265 265
= 264 1
imp 3952 3887
spec 110 265 2471
spec 3953 265 3954
refl 265
law 3956
mp 3951 3955 3957
mp 3878 3950 3958
mp 3830 3873 3959
intro 3960
gen 3961
mp 424 3823 3962
intro 3963
imp 97 413
spec 166 0 2471
spec 3965 1 3966
spec 97 1 2471
mp 97 3967 3968
gen 3969
mp 414 3964 3970
intro 3971
* 386 17
+ 3973 1
= 3974 148
imp 3975 89
all 3976
imp 3977 89
= 398 3973
imp 3979 89
all 3980
imp 3981 89
* 218 112
s 3983
+ 3984 1
* 434 112
= 3985 3986
imp 3987 89
all 3988
imp 3989 89
+ 3986 1
= 3991 5
imp 3992 89
all 3993
imp 3994 89
= 3985 5
imp 3996 89
all 3997
imp 3998 89
imp 3995 3999
imp 3990 4000
* 236 127
s 4002
+ 4003 1
= 4004 17
imp 4005 89
all 4006
imp 4007 89
= 4004 5
imp 4009 89
all 4010
imp 4011 89
imp 108 4012
imp 4008 4013
all 4014
s 148
spec 125 4016 2471
spec 4015 704 4017
spec 4001 70 4018
+ 146 51
+ 4020 1
= 4021 3973
imp 4022 89
all 4023
imp 4024 89
= 398 4020
imp 4026 89
all 4027
imp 4028 89
+ 3983 51
= 3985 4030
imp 4031 89
all 4032
imp 4033 89
+ 4030 1
= 4035 5
imp 4036 89
all 4037
imp 4038 89
imp 4039 3999
imp 4034 4040
+ 148 51
spec 4015 4042 4017
spec 4041 704 4043
= 4016 4042
= 397 1
imp 4046 3999
spec 110 4016 2471
spec 4047 4042 4048
* 5 112
+ 51 4050
= 1 4020
= 4020 1
+ 4050 51
* 17 127
+ 4055 1
+ 1 4055
= 4056 4057
spec 15 4050 2471
spec 4058 51 4059
+ 1 51
= 4020 4061
* 1 127
= 282 4063
spec 66 112 2471
spec 4064 5 4065
refl 4042
law 4067
subst 4062 148 4050 4066 4068
subst 4053 4054 4051 4060 4069
subst 4052 4042 4051 4070 4068
s 4050
+ 4055 51
= 1 4073
= 4073 1
+ 4050 0
s 4076
+ 4055 0
s 4078
= 4079 184
add0 4050
law 4081
refl 4077
law 4083
subst 4080 4076 4050 4082 4084
addS 4050 0
law 4086
subst 4075 4077 4072 4085 4087
refl 4054
law 4089
subst 4074 4054 4072 4088 4090
= 397 184
refl 4016
law 4093
subst 4092 148 4050 4066 4094
subst 4046 4072 4054 4091 4095
subst 4046 4054 4051 4060 4096
subst 4046 4051 4042 4071 4097
mp 4045 4049 4098
mp 4029 4044 4099
+ 146 17
+ 4101 1
= 4102 3973
imp 4103 89
all 4104
imp 4105 89
= 4021 4101
imp 4107 89
all 4108
imp 4109 89
+ 3983 112
= 4035 4111
imp 4112 89
all 4113
imp 4114 89
+ 4111 1
= 4116 5
imp 4117 89
all 4118
imp 4119 89
imp 4120 4039
imp 4115 4121
+ 4002 51
+ 4123 1
= 4124 17
imp 4125 89
all 4126
imp 4127 89
= 4124 5
imp 4129 89
all 4130
imp 4131 89
imp 108 4132
imp 4128 4133
all 4134
+ 148 5
spec 125 4042 2471
spec 4135 4136 4137
spec 4122 704 4138
= 147 146
imp 4140 89
all 4141
imp 4142 89
+ 3983 1
= 4144 3983
imp 4145 89
all 4146
imp 4147 89
+ 3983 5
= 4035 4149
imp 4150 89
all 4151
imp 4152 89
imp 3520 4153
imp 4148 4154
+ 4002 1
= 4156 4002
imp 4157 89
all 4158
imp 4159 89
+ 4002 17
+ 4161 1
+ 4002 5
= 4162 4163
imp 4164 89
all 4165
imp 4166 89
imp 108 4167
imp 4160 4168
all 4169
* 234 218
+ 4171 1
= 4172 112
imp 4173 89
all 4174
imp 4175 89
+ 4171 17
+ 4177 1
= 4178 135
imp 4179 89
all 4180
imp 4181 89
imp 108 4182
imp 4176 4183
all 4184
all 4185
spec 144 148 2471
spec 4186 148 4187
spec 4170 51 4188
spec 4155 5 4189
spec 92 148 2471
mp 4143 4190 4191
mp 396 4192 2471
mp 4110 4139 4193
= 4136 704
= 4101 1
imp 4196 4120
spec 110 4136 2471
spec 4197 704 4198
+ 5 4050
= 1 3973
= 3973 1
* 427 5
* 3301 17
= 4204 1
+ 679 148
+ 3915 146
= 4207 1
+ 5 148
+ 17 146
= 4210 25
refl 4209
law 4212
subst 4211 148 4050 4066 4213
+ 1 146
= 4207 4215
spec 56 5 2471
refl 4206
law 4218
subst 4216 679 5 4217 4219
subst 4208 4209 4200 4214 4220
* 3301 1
+ 55 282
= 4222 4223
* 353 1
+ 55 59
= 4225 4226
all 4227
spec 80 51 2471
spec 4228 112 4229
spec 4224 5 4230
subst 4205 4206 4200 4221 4231
= 3973 2800
= 386 1
+ 112 51
+ 1 127
= 128 4236
spec 15 112 2471
spec 4237 51 4238
+ 127 51
= 1 4240
= 4240 1
+ 112 0
s 4243
+ 127 0
s 4245
= 4246 184
add0 112
law 4248
refl 4244
law 4250
subst 4247 4243 112 4249 4251
addS 112 0
law 4253
subst 4242 4244 657 4252 4254
refl 4235
law 4256
subst 4241 4235 657 4255 4257
subst 4234 4235 427 4239 4258
refl 704
law 4260
subst 4233 657 427 4259 4261
subst 4202 4203 4200 4232 4262
subst 4201 704 4200 4263 4261
+ 4050 5
spec 4058 5 4059
= 4101 42
refl 4136
law 4268
subst 4267 148 4050 4066 4269
subst 4196 4265 4200 4266 4270
subst 4196 4200 704 4264 4271
mp 4195 4199 4272
mp 4106 4194 4273
mp 4025 4100 4274
mp 3982 4019 4275
= 435 127
imp 4277 89
all 4278
imp 4279 89
= 3991 287
imp 4281 89
all 4282
imp 4283 89
imp 121 4284
imp 4280 4285
= 992 218
imp 4287 89
all 4288
imp 4289 89
* 991 17
+ 4291 1
= 4292 281
imp 4293 89
all 4294
imp 4295 89
imp 108 4296
imp 4290 4297
all 4298
= 1212 112
imp 4300 89
all 4301
imp 4302 89
* 1211 17
+ 4304 1
= 4305 148
imp 4306 89
all 4307
imp 4308 89
imp 108 4309
imp 4303 4310
all 4311
all 4312
spec 157 657 2471
spec 4313 17 4314
spec 4299 5 4315
spec 4286 1 4316
mp 391 4317 2471
mp 108 4318 2471
mp 3978 4276 4319
intro 4320
intro 4321
intro 4322
gen 4323
gen 4324
gen 4325
gen 4326
mp 409 3972 4327
intro 4328
= 355 18
imp 4330 89
all 4331
imp 4332 89
= 377 354
imp 4334 89
all 4335
imp 4336 89
+ 51 17
s 4338
= 377 4339
imp 4340 89
all 4341
imp 4342 89
+ 4339 1
= 4344 5
imp 4345 89
all 4346
imp 4347 89
imp 4348 418
imp 4343 4349
s 392
spec 3586 4351 3587
spec 4350 8 4352
= 376 4351
spec 3845 4351 3846
= 1 5
subst 4356 1 0 2471 2632
= 1 3853
= 3853 1
subst 4359 376 3848 3863 3857
subst 4358 3853 3848 4360 3856
subst 3844 3848 3853 4361 3863
subst 4354 0 1 4357 4362
mp 4354 4355 4363
mp 4337 4353 4364
= 25 18
imp 4366 89
all 4367
imp 4368 89
= 4344 112
imp 4370 89
all 4371
imp 4372 89
imp 121 4348
imp 4373 4374
= 429 17
imp 4376 89
all 4377
imp 4378 89
= 429 5
imp 4380 89
all 4381
imp 4382 89
imp 108 4383
imp 4379 4384
all 4385
spec 125 4351 2471
spec 4386 5 4387
spec 4375 8 4388
mp 359 4389 2471
= 17 1
imp 4391 121
spec 110 5 2471
spec 4392 8 4393
+ 17 0
= 1 4395
+ 5 0
add0 5
law 4398
refl 4397
law 4400
subst 4396 4397 5 4399 4401
subst 2841 0 1 4357 4402
mp 527 4394 4403
mp 4369 4390 4404
mp 4333 4365 4405
intro 4406
= 7 112
imp 4408 89
all 4409
imp 4410 89
imp 4411 182
imp 2796 4412
spec 374 5 2471
spec 4413 1 4414
mp 263 4415 2471
mp 363 4416 2471
mp 182 4407 4417
intro 4418
= 355 112
imp 4420 89
all 4421
imp 4422 89
imp 4423 4411
spec 365 5 2471
spec 4424 1 4425
mp 359 4426 2471
mp 363 4419 4427
intro 4428
intro 4429
gen 4430
gen 4431
mp 385 4329 4432
intro 4433
= 64 0
spec 370 1 2471
spec 369 5 4436
= 3699 1
= 1 69
refl 59
law 4440
subst 4439 59 64 3730 4441
subst 4438 59 0 2471 4442
mp 4435 4437 4443
= 0 5
imp 3520 3516
spec 180 0 2471
spec 4446 5 4447
= 392 159
imp 4449 89
all 4450
imp 4451 89
imp 177 3520
imp 4452 4453
spec 3942 184 3943
spec 4454 5 4455
mp 413 4456 3969
mp 363 4457 2471
mp 396 4448 4458
= 1 17
refl 5
law 4461
subst 4460 5 0 2471 4462
mp 4445 4459 4463
intro 4464
mp 2576 4444 4465
intro 4466
intro 4467
gen 4468
gen 4469
mp 375 4434 4470
intro 4471
spec 189 1 2471
mp 183 4473 2471
* 0 184
= 207 4475
* 112 184
= 4477 4475
imp 4478 548
* 127 184
= 4480 208
= 127 5
imp 4481 4482
all 4483
spec 216 17 2471
spec 4484 0 4485
spec 4479 1 4486
mp 4476 4487 2471
intro 4488
* 112 6
= 4490 1
= 319 1
* 0 6
= 1 4493
spec 49 184 2471
refl 4475
law 4496
subst 4494 4475 0 4495 4497
subst 4492 0 4475 4498 2471
= 4490 284
subst 4460 5 184 2471 4462
refl 207
law 4502
subst 4500 184 5 4501 4503
subst 4491 69 4475 4499 4504
mp 4476 4489 4505
mp 526 2471 4506
intro 4507
gen 4508
mp 187 4474 4509
intro 4510
dne 4511
intro 4512
intro 4513
gen 4514
gen 4515
mp 371 4472 4516
intro 4517
= 7 354
imp 4519 89
all 4520
imp 4521 89
= 160 4339
imp 4523 89
all 4524
imp 4525 89
imp 4348 177
imp 4526 4527
= 658 17
imp 4529 89
all 4530
imp 4531 89
= 658 5
imp 4533 89
all 4534
imp 4535 89
imp 108 4536
imp 4532 4537
all 4538
spec 125 184 2471
spec 4539 4351 4540
spec 4528 5 4541
= 8 353
imp 4543 89
all 4544
imp 4545 89
spec 166 1 2471
spec 165 392 4547
= 4061 392
spec 4544 51 2471
spec 15 1 2471
spec 14 51 4551
mp 4549 4550 4552
intro 4553
mp 4546 4548 4554
mp 4522 4542 4555
mp 359 4556 2471
intro 4557
gen 4558
gen 4559
mp 366 4518 4560
intro 4561
* 218 0
+ 339 4563
+ 338 4564
+ 4565 0
* 236 0
+ 3627 4567
+ 1030 4568
+ 4569 0
= 4570 1
* 127 0
+ 341 4572
+ 0 4573
+ 4574 51
* 236 1032
+ 4576 4563
+ 0 4577
+ 4578 51
= 4579 1
* 1 218
* 1 4581
* 5 218
* 1 4583
* 5 4583
+ 4584 4585
+ 4584 4586
+ 4582 4587
+ 51 4588
+ 51 4576
= 1 4590
= 4590 392
= 4576 1
* 218 3689
+ 3699 322
+ 3699 4595
+ 264 4596
* 236 4597
= 4598 1
* 218 265
* 218 3688
+ 4600 4601
* 236 264
* 236 4596
+ 4603 4604
= 4605 1
+ 4582 4601
* 5 236
* 5 4608
+ 4609 4604
+ 4609 1
= 4610 4611
= 4604 1
* 218 64
* 218 3687
+ 4614 4615
* 236 3699
* 236 4595
+ 4617 4618
= 4619 1
+ 4584 4615
* 5 2969
+ 4622 4618
+ 4622 1
= 4623 4624
= 4618 1
* 218 264
+ 4614 4627
* 236 322
+ 4617 4629
= 4630 1
+ 4584 4627
+ 4622 4629
= 4633 4624
= 4629 1
* 5 281
* 17 301
= 4637 70
spec 3543 5 3544
refl 4636
law 4640
subst 4638 281 4583 4639 4641
* 4583 5
* 2969 1
* 17 3128
= 4644 4645
* 148 1
* 112 59
= 4647 4648
all 4649
spec 86 5 2471
spec 4650 218 4651
spec 4646 5 4652
* 281 5
* 301 17
= 4655 2800
refl 4654
law 4657
subst 4656 281 4583 4639 4658
= 1 4655
* 301 1
* 236 70
= 4661 4662
* 234 5
* 4664 1
* 234 59
= 4665 4666
all 4667
spec 86 218 2471
spec 4668 5 4669
spec 4663 5 4670
subst 4660 4654 4627 4671 4658
subst 4635 4654 4643 4659 4672
subst 4635 4643 4636 4653 4673
subst 4635 4636 4585 4642 4674
refl 4632
law 4676
subst 4634 4627 4585 4675 4677
+ 1 4629
= 4630 4679
= 4617 1
* 1 281
* 5 301
= 4683 59
refl 4682
law 4685
subst 4684 281 4583 4639 4686
* 4581 5
* 4608 1
* 5 3128
= 4689 4690
spec 86 1 2471
spec 85 218 4692
spec 4691 5 4693
* 288 5
* 236 5
* 4696 17
= 4697 2800
spec 3543 1 3544
refl 4695
law 4700
subst 4698 288 4581 4699 4701
= 1 4697
* 4696 1
* 236 59
= 4704 4705
spec 4668 1 4669
spec 4706 5 4707
subst 4703 4695 4614 4708 4701
subst 4681 4695 4688 4702 4709
subst 4681 4688 4682 4694 4710
subst 4681 4682 4584 4687 4711
refl 4628
law 4713
subst 4680 4614 4584 4712 4714
subst 4631 4632 4586 4678 4715
* 236 3702
+ 4617 3128
= 4717 4718
* 234 8
* 234 1
+ 4664 4721
= 4720 4722
all 4723
spec 74 218 2471
spec 4724 64 4725
spec 4719 264 4726
subst 4626 4628 4586 4716 4727
refl 4621
law 4729
subst 4625 4615 4586 4728 4730
+ 1 4618
= 4619 4732
refl 4616
law 4734
subst 4733 4614 4584 4712 4735
subst 4620 4621 4587 4731 4736
spec 4719 3687 4726
subst 4613 4616 4587 4737 4738
refl 4607
law 4740
subst 4612 4601 4587 4739 4741
+ 1 4604
= 4605 4743
= 4603 1
* 1 288
* 5 4696
= 4747 59
refl 4746
law 4749
subst 4748 288 4581 4699 4750
* 4581 1
spec 4691 1 4693
* 288 1
* 4696 5
= 4755 64
refl 4754
law 4757
subst 4756 288 4581 4699 4758
= 1 4755
spec 4706 1 4707
subst 4760 4754 4600 4761 4758
subst 4745 4754 4752 4759 4762
subst 4745 4752 4746 4753 4763
subst 4745 4746 4582 4751 4764
refl 4602
law 4766
subst 4744 4600 4582 4765 4767
subst 4606 4607 4588 4742 4768
* 236 3874
+ 4603 3128
= 4770 4771
spec 4724 265 4725
spec 4772 3688 4773
subst 4599 4602 4588 4769 4774
= 4576 3128
refl 341
law 4777
subst 4776 269 3689 3779 4778
subst 4593 4594 4588 4775 4779
refl 342
law 4781
subst 4592 341 4588 4780 4782
subst 4591 342 4589 4783 4782
+ 4588 51
* 17 2969
+ 4622 4786
+ 4622 4787
+ 4609 4788
+ 4789 51
= 4790 1
+ 51 4587
+ 4582 4792
+ 4609 392
+ 51 4611
= 4794 4795
* 17 234
* 17 4797
+ 4798 8
+ 4798 1
+ 5 4800
= 4799 4801
all 4802
spec 34 4582 2471
spec 4803 51 4804
spec 4796 4587 4805
+ 4587 51
+ 4582 4807
+ 4788 51
+ 4609 4809
= 4810 4611
= 4809 1
+ 51 4586
+ 4584 4813
+ 4622 392
+ 51 4624
= 4815 4816
* 112 234
* 17 4818
+ 4819 8
+ 4819 1
+ 5 4821
= 4820 4822
all 4823
spec 34 4584 2471
spec 4824 51 4825
spec 4817 4586 4826
+ 4586 51
+ 4584 4828
+ 4787 51
+ 4622 4830
= 4831 4624
= 4830 1
+ 51 4585
+ 4584 4834
spec 4817 4585 4826
+ 4585 51
+ 4584 4837
+ 4786 51
+ 4622 4839
= 4840 4624
+ 4786 1
+ 1 4786
= 4842 4843
spec 15 4585 2471
spec 4844 51 4845
refl 4838
law 4847
subst 4841 4837 4834 4846 4848
+ 4787 1
+ 4622 4842
= 4850 4851
+ 4819 5
+ 4853 1
= 4854 4820
all 4855
spec 23 4584 2471
spec 4856 4585 4857
spec 4852 51 4858
subst 4833 4838 4835 4849 4859
subst 4833 4835 4813 4836 4860
refl 4829
law 4862
subst 4832 4828 4813 4861 4863
+ 4788 1
+ 4622 4850
= 4865 4866
spec 4856 4586 4857
spec 4867 51 4868
subst 4812 4829 4814 4864 4869
subst 4812 4814 4792 4827 4870
refl 4808
law 4872
subst 4811 4807 4792 4871 4873
+ 4789 1
+ 4609 4865
= 4875 4876
+ 4798 5
+ 4878 1
= 4879 4799
all 4880
spec 23 4582 2471
spec 4881 4587 4882
spec 4877 51 4883
subst 4791 4808 4793 4874 4884
subst 4791 4793 4589 4806 4885
= 4579 4061
= 4578 1
+ 0 4588
spec 3 4588 2471
= 4578 2
= 4577 1
+ 4588 0
add0 4588
law 4894
+ 4588 4572
+ 4789 4563
= 4897 4875
mul0 127
law 4899
refl 4896
law 4901
subst 4898 4572 0 4900 4902
+ 1 4563
= 4577 4904
refl 4573
law 4906
subst 4905 341 4588 4780 4907
subst 4892 4896 4893 4903 4908
subst 4892 4893 4588 4895 4909
refl 4574
law 4911
subst 4891 4573 4588 4910 4912
subst 4888 4889 4588 4890 4913
refl 4575
law 4915
subst 4887 4574 4588 4914 4916
subst 4580 4785 4589 4886 4917
subst 4580 4589 342 4784 4918
+ 4565 334
+ 4574 327
= 4920 4921
+ 322 264
* 236 4923
+ 3699 69
* 218 4925
+ 4924 4926
+ 2807 4927
+ 4569 4928
* 218 4923
* 236 4925
+ 4930 4931
+ 2797 4932
+ 4578 4933
= 4929 4934
+ 4933 1
+ 4928 51
= 4936 4937
+ 4569 1
= 4939 4579
imp 4938 4940
imp 4935 4941
* 234 0
+ 3638 4943
+ 697 4944
* 234 323
* 236 330
+ 4946 4947
+ 603 4948
+ 4945 4949
* 234 338
+ 4951 4567
+ 0 4952
* 236 323
* 234 330
+ 4954 4955
+ 600 4956
+ 4953 4957
= 4950 4958
+ 4957 1
+ 4949 5
= 4960 4961
+ 4945 1
+ 4953 5
= 4963 4964
imp 4962 4965
imp 4959 4966
all 4967
* 234 1030
* 451 0
+ 4969 4970
+ 1453 4971
+ 4972 17
* 451 1030
+ 4974 4943
+ 0 4975
* 234 2797
* 451 2807
+ 4977 4978
+ 968 4979
+ 4976 4980
= 4973 4981
+ 4980 1
= 4983 18
+ 4972 1
+ 4976 5
= 4985 4986
imp 4984 4987
imp 4982 4988
all 4989
all 4990
* 451 697
* 453 0
+ 4992 4993
+ 695 4994
+ 4995 17
* 453 697
+ 4997 4970
+ 0 4998
+ 4999 112
= 4996 5000
+ 4995 1
+ 4999 5
= 5002 5003
imp 222 5004
imp 5001 5005
all 5006
all 5007
all 5008
* 464 464
* 453 1453
* 893 0
+ 5011 5012
+ 5010 5013
+ 5014 17
= 5015 220
+ 5014 1
= 5017 224
imp 222 5018
imp 5016 5019
all 5020
all 5021
all 5022
all 5023
spec 232 4565 2471
spec 5024 4574 5025
spec 5009 327 5026
spec 4991 334 5027
spec 4968 51 5028
spec 4942 0 5029
+ 4564 333
+ 4573 326
= 5031 5032
+ 338 330
+ 0 323
= 5034 5035
+ 1030 2807
+ 0 2797
= 5037 5038
+ 4568 1
+ 4577 4932
= 5040 5041
+ 2807 1
+ 4569 5043
= 5044 4934
imp 5042 5045
imp 5039 5046
+ 697 603
+ 0 600
= 5048 5049
+ 4944 1
+ 4952 5
= 5051 5052
+ 603 1
+ 4945 5054
+ 600 5
+ 4953 5056
= 5055 5057
imp 5053 5058
imp 5050 5059
all 5060
+ 1453 971
+ 0 968
= 5062 5063
+ 4971 1
= 5065 18
+ 971 1
+ 4972 5067
+ 0 17
+ 968 5
+ 5069 5070
= 5068 5071
imp 5066 5072
imp 5064 5073
all 5074
all 5075
+ 695 609
+ 0 597
= 5077 5078
+ 695 112
+ 609 1
+ 5080 5081
+ 597 5
+ 5069 5083
= 5082 5084
imp 222 5085
imp 5079 5086
all 5087
all 5088
all 5089
+ 5010 127
+ 0 967
= 5091 5092
+ 5010 112
+ 5094 128
+ 967 5
+ 5069 5096
= 5095 5097
imp 222 5098
imp 5093 5099
all 5100
all 5101
all 5102
all 5103
* 1271 1271
+ 5105 127
+ 0 218
= 5106 5107
+ 5105 112
+ 5109 128
+ 5069 242
= 5110 5111
imp 222 5112
imp 5108 5113
all 5114
all 5115
all 5116
all 5117
all 5118
* 1473 1473
+ 5120 127
= 5121 237
+ 5120 112
+ 5123 128
= 5124 243
imp 222 5125
imp 5122 5126
all 5127
all 5128
all 5129
all 5130
all 5131
all 5132
spec 253 338 2471
spec 5133 0 5134
spec 5119 323 5135
spec 5104 330 5136
spec 5090 4564 5137
spec 5076 4573 5138
spec 5061 326 5139
spec 5047 333 5140
+ 323 0
+ 330 338
= 5142 5143
+ 2797 1
+ 2807 1030
= 5145 5146
+ 1 2797
= 5037 5148
imp 5147 5149
+ 600 1
+ 603 5
= 5151 5152
+ 5 603
+ 1 600
= 5154 5155
imp 5153 5156
all 5157
+ 968 1
= 5159 18
+ 1 968
= 255 5161
imp 5160 5162
all 5163
all 5164
spec 261 323 2471
spec 5165 330 5166
spec 5158 338 5167
spec 5150 0 5168
+ 599 265
+ 5170 0
+ 4063 282
* 128 128
+ 5172 5173
= 5171 5174
imp 3795 5175
spec 273 112 2471
spec 5176 17 5177
mp 320 5178 2471
mp 5144 5169 5179
mp 5036 5141 5180
= 5032 5031
+ 4577 1
+ 4568 4927
= 5183 5184
= 5184 5183
imp 5185 5186
+ 4952 1
+ 4944 5
= 5188 5189
= 5189 5188
imp 5190 5191
all 5192
+ 4975 1
= 5194 18
= 18 5194
imp 5195 5196
all 5197
all 5198
spec 279 4573 2471
spec 5199 4564 5200
spec 5193 333 5201
spec 5187 326 5202
+ 269 268
+ 0 266
= 5204 5205
+ 127 218
= 663 5207
+ 218 236
= 237 5209
+ 1032 1
+ 0 4923
= 5211 5212
+ 4930 3128
+ 4577 5214
+ 4924 288
+ 4568 5216
= 5215 5217
imp 5213 5218
imp 5210 5219
+ 236 234
= 694 5221
+ 338 1
+ 0 5
= 5223 5224
+ 4696 4721
+ 4952 5226
+ 4664 3128
+ 4944 5228
= 5227 5229
imp 5225 5230
imp 5222 5231
all 5232
+ 234 451
= 464 5234
= 3560 18
+ 4974 305
* 451 1
+ 4664 5238
+ 5237 5239
* 451 17
+ 4969 5241
* 451 5
+ 5243 4721
+ 5242 5244
= 5240 5245
imp 5236 5246
imp 5235 5247
all 5248
all 5249
+ 451 453
= 1271 5251
* 453 112
+ 5253 5241
* 453 1
+ 5243 5255
+ 5254 5256
* 451 112
* 453 17
+ 5258 5259
* 453 5
+ 5261 5238
+ 5260 5262
= 5257 5263
imp 222 5264
imp 5252 5265
all 5266
all 5267
all 5268
+ 893 127
+ 453 893
= 5270 5271
* 893 112
+ 5273 5259
* 893 1
+ 287 5275
+ 5274 5276
+ 5253 3174
* 893 5
+ 5279 282
+ 5278 5280
= 5277 5281
imp 222 5282
imp 5272 5283
all 5284
all 5285
all 5286
all 5287
+ 636 127
+ 893 218
= 5289 5290
* 636 112
+ 5292 3174
+ 5293 289
* 636 17
+ 5273 5295
+ 5296 283
= 5294 5297
imp 222 5298
imp 5291 5299
all 5300
all 5301
all 5302
all 5303
all 5304
+ 623 127
= 5306 237
* 623 112
+ 5308 301
+ 5309 289
* 623 17
+ 304 5311
+ 5312 283
= 5310 5313
imp 222 5314
imp 5307 5315
all 5316
all 5317
all 5318
all 5319
all 5320
all 5321
spec 317 218 2471
spec 5322 127 5323
spec 5305 218 5324
spec 5288 127 5325
spec 5269 269 5326
spec 5250 0 5327
spec 5233 266 5328
spec 5220 268 5329
+ 236 1
+ 1 236
= 5331 5332
spec 15 218 2471
spec 5333 127 5334
mp 5208 5330 5335
+ 4923 1
+ 4925 1032
= 5337 5338
+ 1032 4925
+ 1 4923
= 5340 5341
imp 5339 5342
+ 323 1
+ 330 5
= 5344 5345
+ 5 330
+ 1 323
= 5347 5348
imp 5346 5349
all 5350
= 5145 18
= 255 5148
imp 5352 5353
all 5354
all 5355
spec 261 266 2471
spec 5356 268 5357
spec 5351 269 5358
spec 5343 0 5359
+ 2798 0
+ 2801 2822
= 5361 5362
imp 2796 5363
spec 273 5 2471
spec 5364 1 5365
mp 263 5366 2471
mp 271 5360 5367
mp 5206 5336 5368
mp 5182 5203 5369
mp 5033 5181 5370
mp 4922 5030 5371
mp 336 5372 2471
subst 4571 4575 342 4919 5373
* 1 4063
* 5 127
* 1 5376
* 5 5376
+ 329 321
+ 329 5379
+ 322 5380
+ 5378 5381
+ 5377 5382
+ 5377 5383
+ 5375 5384
= 1 4570
+ 5385 0
add0 5385
law 5388
= 4570 2672
= 4569 1
+ 5377 5378
+ 5377 5392
+ 5375 5393
+ 5381 5394
+ 2806 599
+ 2806 5396
+ 321 5397
* 17 218
* 5 5399
* 17 5399
+ 5400 5401
+ 5400 5402
+ 4585 5403
+ 5398 5404
= 5405 1
+ 5378 5380
+ 5377 5407
+ 5377 5408
+ 5375 5409
+ 322 5410
+ 5401 5397
+ 5400 5412
+ 5400 5413
+ 4585 5414
+ 321 5415
= 5416 1
+ 322 5409
+ 5375 5418
+ 321 5414
+ 4585 5420
+ 4585 1
= 5421 5422
= 5420 1
+ 322 5408
+ 5377 5425
+ 321 5413
+ 5400 5427
+ 5400 1
= 5428 5429
= 5427 1
+ 322 5407
+ 5377 5432
+ 321 5412
+ 5400 5434
= 5435 5429
+ 5401 1
+ 321 5437
+ 321 1
+ 5401 5439
= 5438 5440
+ 599 8
+ 599 1
+ 5 5443
= 5442 5444
all 5445
spec 34 322 2471
spec 5446 5378 5447
spec 5441 5380 5448
refl 5433
law 5450
subst 5436 5432 5382 5449 5451
+ 321 5429
+ 5400 5439
= 5453 5454
spec 5446 5377 5447
spec 5455 5407 5456
subst 5431 5433 5383 5452 5457
refl 5426
law 5459
subst 5430 5425 5383 5458 5460
spec 5455 5408 5456
subst 5424 5426 5384 5461 5462
refl 5419
law 5464
subst 5423 5418 5384 5463 5465
+ 321 5422
+ 4585 5439
= 5467 5468
spec 5446 5375 5447
spec 5469 5409 5470
subst 5417 5419 5385 5466 5471
+ 5380 5394
+ 322 5473
+ 5397 5404
+ 321 5475
= 5476 5439
= 5475 1
+ 5378 5379
+ 5377 5479
+ 5377 5480
+ 5375 5481
+ 329 5482
+ 5401 5396
+ 5400 5484
+ 5400 5485
+ 4585 5486
+ 2806 5487
= 5488 1
+ 329 5481
+ 5375 5490
+ 2806 5486
+ 4585 5492
= 5493 5422
= 5492 1
+ 329 5480
+ 5377 5496
+ 2806 5485
+ 5400 5498
= 5499 5429
= 5498 1
+ 329 5479
+ 5377 5502
+ 2806 5484
+ 5400 5504
= 5505 5429
+ 2806 5437
+ 2806 1
+ 5401 5508
= 5507 5509
+ 602 8
+ 602 1
+ 5 5512
= 5511 5513
all 5514
spec 34 329 2471
spec 5515 5378 5516
spec 5510 5379 5517
refl 5503
law 5519
subst 5506 5502 5407 5518 5520
+ 2806 5429
+ 5400 5508
= 5522 5523
spec 5515 5377 5516
spec 5524 5479 5525
subst 5501 5503 5408 5521 5526
refl 5497
law 5528
subst 5500 5496 5408 5527 5529
spec 5524 5480 5525
subst 5495 5497 5409 5530 5531
refl 5491
law 5533
subst 5494 5490 5409 5532 5534
+ 2806 5422
+ 4585 5508
= 5536 5537
spec 5515 5375 5516
spec 5538 5481 5539
subst 5489 5491 5410 5535 5540
+ 5379 5394
+ 329 5542
+ 5396 5404
+ 2806 5544
= 5545 5508
= 5544 1
+ 5378 321
+ 5377 5548
+ 5377 5549
+ 5375 5550
+ 329 5551
+ 5401 599
+ 5400 5553
+ 5400 5554
+ 4585 5555
+ 2806 5556
= 5557 1
+ 329 5550
+ 5375 5559
+ 2806 5555
+ 4585 5561
= 5562 5422
= 5561 1
+ 329 5549
+ 5377 5565
+ 2806 5554
+ 5400 5567
= 5568 5429
= 5567 1
+ 329 5548
+ 5377 5571
+ 2806 5553
+ 5400 5573
= 5574 5429
spec 5510 321 5517
refl 5572
law 5577
subst 5575 5571 5479 5576 5578
spec 5524 5548 5525
subst 5570 5572 5480 5579 5580
refl 5566
law 5582
subst 5569 5565 5480 5581 5583
spec 5524 5549 5525
subst 5564 5566 5481 5584 5585
refl 5560
law 5587
subst 5563 5559 5481 5586 5588
spec 5538 5550 5539
subst 5558 5560 5482 5589 5590
+ 321 5394
+ 329 5592
+ 599 5404
+ 2806 5594
= 5595 5508
= 5594 1
+ 321 5393
+ 5375 5598
+ 599 5403
+ 4585 5600
= 5601 5422
= 5600 1
+ 321 5392
+ 5377 5604
+ 599 5402
+ 5400 5606
= 5607 5429
= 5606 1
+ 321 5378
+ 5377 5610
+ 599 5401
+ 5400 5612
= 5613 5429
+ 1 599
= 5443 5615
spec 15 321 2471
spec 5616 5378 5617
refl 5611
law 5619
subst 5614 5610 5548 5618 5620
+ 599 5429
+ 5400 5443
= 5622 5623
+ 598 8
+ 598 1
+ 5 5626
= 5625 5627
all 5628
spec 34 321 2471
spec 5629 5377 5630
spec 5624 5378 5631
subst 5609 5611 5549 5621 5632
refl 5605
law 5634
subst 5608 5604 5549 5633 5635
spec 5624 5392 5631
subst 5603 5605 5550 5636 5637
refl 5599
law 5639
subst 5602 5598 5550 5638 5640
+ 599 5422
+ 4585 5443
= 5642 5643
spec 5629 5375 5630
spec 5644 5393 5645
subst 5597 5599 5551 5641 5646
refl 5593
law 5648
subst 5596 5592 5551 5647 5649
+ 5396 1
+ 2806 5443
= 5651 5652
+ 602 5
+ 5654 1
= 5655 5511
all 5656
spec 23 329 2471
spec 5657 321 5658
spec 5653 5394 5659
subst 5547 5593 5552 5650 5660
subst 5547 5552 5482 5591 5661
refl 5543
law 5663
subst 5546 5542 5482 5662 5664
+ 5397 1
+ 2806 5651
= 5666 5667
spec 5657 5379 5658
spec 5668 5394 5669
subst 5478 5543 5483 5665 5670
subst 5478 5483 5410 5541 5671
refl 5474
law 5673
subst 5477 5473 5410 5672 5674
+ 5398 1
+ 321 5666
= 5676 5677
+ 599 5
+ 5679 1
= 5680 5442
all 5681
spec 23 322 2471
spec 5682 5380 5683
spec 5678 5394 5684
subst 5406 5474 5411 5675 5685
subst 5406 5411 5385 5472 5686
+ 5381 4564
+ 5398 4568
= 5689 5676
= 4568 1
+ 5394 0
add0 5394
law 5693
+ 5394 4563
+ 5404 4567
+ 5404 1
= 5696 5697
mul0 218
law 5699
refl 5695
law 5701
subst 5698 4563 0 5700 5702
+ 1 4567
= 4568 5704
= 3627 1
* 127 3689
* 218 4597
= 5708 1
* 127 265
* 127 3688
+ 5710 5711
* 218 4596
+ 4627 5713
= 5714 1
+ 5375 5711
+ 4585 5713
= 5717 5422
= 5713 1
* 127 64
* 127 3687
+ 5720 5721
* 218 3699
* 218 4595
+ 5723 5724
= 5725 1
+ 5377 5721
+ 5400 5724
= 5728 5429
= 5724 1
* 127 264
+ 5720 5731
* 218 322
+ 5723 5733
= 5734 1
+ 5377 5731
+ 5400 5733
= 5737 5429
= 5733 1
* 5 287
* 218 17
* 17 5741
= 5742 70
= 288 4581
spec 66 127 2471
spec 5744 5 5745
refl 5740
law 5747
subst 5743 287 5376 5746 5748
* 5376 5
* 5399 1
* 17 288
= 5751 5752
spec 4650 127 4651
spec 5753 5 5754
* 287 5
* 5741 17
= 5757 2800
refl 5756
law 5759
subst 5758 287 5376 5746 5760
= 1 5757
* 5741 1
* 218 70
= 5763 5764
all 4706
spec 86 127 2471
spec 5766 5 5767
spec 5765 5 5768
subst 5762 5756 5731 5769 5760
subst 5739 5756 5750 5761 5770
subst 5739 5750 5740 5755 5771
subst 5739 5740 5378 5749 5772
refl 5736
law 5774
subst 5738 5731 5378 5773 5775
+ 1 5733
= 5734 5777
= 5723 1
* 1 287
* 5 5741
= 5781 59
refl 5780
law 5783
subst 5782 287 5376 5746 5784
* 4063 5
* 4583 1
* 5 288
= 5787 5788
spec 85 127 4692
spec 5789 5 5790
* 282 5
* 281 17
= 5793 2800
spec 5744 1 5745
refl 5792
law 5796
subst 5794 282 4063 5795 5797
= 1 5793
* 281 1
* 218 59
= 5800 5801
spec 5766 1 5767
spec 5802 5 5803
subst 5799 5792 5720 5804 5797
subst 5779 5792 5786 5798 5805
subst 5779 5786 5780 5791 5806
subst 5779 5780 5377 5785 5807
refl 5732
law 5809
subst 5778 5720 5377 5808 5810
subst 5735 5736 5392 5776 5811
* 218 3702
+ 5723 288
= 5813 5814
* 236 8
+ 4696 3128
= 5816 5817
all 5818
spec 74 127 2471
spec 5819 64 5820
spec 5815 264 5821
subst 5730 5732 5392 5812 5822
refl 5727
law 5824
subst 5729 5721 5392 5823 5825
+ 1 5724
= 5725 5827
refl 5722
law 5829
subst 5828 5720 5377 5808 5830
subst 5726 5727 5393 5826 5831
spec 5815 3687 5821
subst 5719 5722 5393 5832 5833
refl 5716
law 5835
subst 5718 5711 5393 5834 5836
+ 1 5713
= 5714 5838
= 4627 1
* 1 282
= 4636 59
refl 5841
law 5843
subst 5842 282 4063 5795 5844
* 4063 1
spec 5789 1 5790
* 282 1
= 4654 64
refl 5848
law 5850
subst 5849 282 4063 5795 5851
= 1 4654
spec 5802 1 5803
subst 5853 5848 5710 5854 5851
subst 5840 5848 5846 5852 5855
subst 5840 5846 5841 5847 5856
subst 5840 5841 5375 5845 5857
refl 5712
law 5859
subst 5839 5710 5375 5858 5860
subst 5715 5716 5394 5837 5861
* 218 3874
+ 4627 288
= 5863 5864
spec 5819 265 5820
spec 5865 3688 5866
subst 5709 5712 5394 5862 5867
= 3627 288
refl 339
law 5870
subst 5869 269 3689 3779 5871
subst 5706 5707 5394 5868 5872
refl 4564
law 5874
subst 5705 339 5394 5873 5875
subst 5691 5695 5692 5703 5876
subst 5691 5692 5394 5694 5877
refl 5688
law 5879
subst 5690 4564 5394 5878 5880
+ 1 4568
= 4569 5882
+ 17 112
* 5884 5884
* 2660 2660
= 5886 1
+ 322 329
+ 5888 5379
+ 321 2806
+ 5890 1
+ 321 5508
= 5891 5892
spec 5682 329 5683
spec 5893 5379 5894
* 17 5884
* 112 5884
+ 5896 5897
* 112 2660
* 127 2660
+ 5899 5900
= 5901 1
+ 5888 5897
+ 5890 5900
= 5904 5891
= 5900 1
+ 319 321
+ 2794 599
= 5908 5615
spec 4064 17 4065
refl 5907
law 5911
subst 5909 319 329 5910 5912
* 127 113
+ 2794 282
= 5914 5915
* 218 8
+ 281 288
= 5917 5918
all 5919
spec 74 112 2471
spec 5920 17 5921
spec 5916 112 5922
subst 5906 5907 5379 5913 5923
refl 5903
law 5925
subst 5905 5897 5379 5924 5926
+ 1 5900
= 5901 5928
* 112 113
+ 321 284
= 5930 5931
* 127 8
+ 287 282
= 5933 5934
all 5935
spec 74 17 2471
spec 5936 17 5937
spec 5932 112 5938
refl 5898
law 5940
subst 5929 5896 5888 5939 5941
subst 5902 5903 5889 5927 5942
* 2660 1
+ 284 282
= 5944 5945
* 224 1
+ 282 59
= 5947 5948
all 5949
spec 80 17 2471
spec 5950 112 5951
spec 5946 5884 5952
subst 5887 5898 5889 5943 5953
subst 5887 5889 5381 5895 5954
* 5884 337
* 2660 220
= 5957 5944
spec 4237 17 4238
refl 5956
law 5960
subst 5958 337 5884 5959 5961
* 1 220
= 1030 5963
subst 5964 337 5884 5959 3624
subst 3619 5956 5885 5962 5965
subst 3619 5885 5381 5955 5966
refl 4565
law 5968
subst 5883 338 5381 5967 5969
subst 5391 5688 5395 5881 5970
subst 5391 5395 5385 5687 5971
refl 4566
law 5973
subst 5390 4565 5385 5972 5974
subst 4571 5387 5385 5389 5975
subst 5386 4566 5385 5976 5974
+ 5381 339
+ 5398 3627
= 5979 5676
refl 5978
law 5981
subst 5980 339 5394 5873 5982
+ 1 3627
= 3628 5984
subst 5985 338 5381 5967 3656
subst 3660 5978 5395 5983 5986
subst 3660 5395 5385 5687 5987
subst 3660 5385 4566 5977 5988
subst 3660 4566 342 5374 5989
intro 5990
intro 5991
intro 5992
gen 5993
gen 5994
gen 5995
gen 5996
gen 5997
gen 5998
mp 352 4562 5999
intro 6000
+ 3983 146
+ 6002 289
+ 2794 5741
+ 6004 283
= 6003 6005
+ 302 6004
+ 306 6002
= 6007 6008
* 451 127
+ 6010 300
+ 425 304
+ 6011 6012
* 234 127
+ 6014 5258
+ 4002 3983
+ 6015 6016
= 6013 6017
+ 6016 1
+ 301 281
+ 6012 6020
= 6019 6021
+ 6011 1
+ 6015 6020
= 6023 6024
imp 6022 6025
imp 6018 6026
* 453 218
+ 6028 6010
+ 964 6014
+ 6029 6030
* 451 218
* 453 127
+ 6032 6033
+ 4171 4002
+ 6034 6035
= 6031 6036
+ 6035 1
+ 6030 5
= 6038 6039
+ 6029 1
+ 6034 5
= 6041 6042
imp 6040 6043
imp 6037 6044
all 6045
* 893 236
+ 6047 6028
+ 6048 17
* 453 236
* 893 218
+ 6050 6051
* 451 236
+ 6053 4171
+ 6052 6054
= 6049 6055
+ 6054 1
= 6057 18
+ 6048 1
+ 6052 5
= 6059 6060
imp 6058 6061
imp 6056 6062
all 6063
all 6064
* 636 234
+ 6066 6047
+ 6067 17
* 893 234
* 636 236
+ 6069 6070
+ 6071 112
= 6068 6072
+ 6067 1
+ 6071 5
= 6074 6075
imp 222 6076
imp 6073 6077
all 6078
all 6079
all 6080
* 623 451
+ 6082 6066
+ 6083 17
= 6084 220
+ 6083 1
= 6086 224
imp 222 6087
imp 6085 6088
all 6089
all 6090
all 6091
all 6092
spec 232 302 2471
spec 6093 306 6094
spec 6081 6002 6095
spec 6065 6004 6096
spec 6046 283 6097
spec 6027 289 6098
+ 451 218
= 6100 694
+ 6010 4721
+ 425 3128
+ 6102 6103
+ 6014 5238
+ 4002 288
+ 6105 6106
= 6104 6107
imp 6101 6108
+ 453 236
= 6110 464
+ 5262 5226
+ 5256 5228
= 6112 6113
imp 6111 6114
all 6115
+ 893 17
= 6117 1271
+ 5279 5255
+ 69 5238
+ 6119 6120
+ 5261 5275
+ 5243 70
+ 6122 6123
= 6121 6124
imp 6118 6125
all 6126
all 6127
+ 636 17
+ 893 112
= 6129 6130
* 636 5
+ 6132 5275
+ 6133 285
* 636 1
+ 5279 6135
+ 6136 290
= 6134 6137
imp 6131 6138
all 6139
all 6140
all 6141
+ 623 17
= 6143 220
* 623 5
+ 6145 282
+ 6146 285
* 623 1
+ 287 6148
+ 6149 290
= 6147 6150
imp 6144 6151
all 6152
all 6153
all 6154
all 6155
spec 298 234 2471
spec 6156 236 6157
spec 6142 218 6158
spec 6128 127 6159
spec 6116 112 6160
spec 6109 17 6161
mp 238 6162 2471
mp 6009 6099 6163
* 112 218
+ 6165 4055
+ 6166 289
+ 5399 2806
+ 6168 283
= 6167 6169
+ 6002 6168
+ 6004 6166
= 6171 6172
* 112 236
+ 6174 602
+ 6016 6175
* 127 236
+ 6177 6165
+ 6012 6178
= 6176 6179
+ 6178 1
+ 6175 6020
= 6181 6182
imp 6183 6022
imp 6180 6184
* 127 234
+ 6186 970
+ 6035 6187
* 218 234
+ 6189 6177
+ 6030 6190
= 6188 6191
+ 6190 1
+ 6187 5
= 6193 6194
imp 6195 6040
imp 6192 6196
all 6197
+ 6054 17
+ 593 6032
* 236 451
+ 6201 6189
+ 6200 6202
= 6199 6203
+ 6202 1
= 6205 18
+ 6200 5
= 6057 6207
imp 6206 6208
imp 6204 6209
all 6210
all 6211
* 453 234
+ 6213 6053
+ 6214 17
+ 962 6050
+ 6216 112
= 6215 6217
+ 6214 1
+ 6216 5
= 6219 6220
imp 222 6221
imp 6218 6222
all 6223
all 6224
all 6225
* 893 451
+ 6227 6213
+ 6228 17
= 6229 220
+ 6228 1
= 6231 224
imp 222 6232
imp 6230 6233
all 6234
all 6235
all 6236
all 6237
spec 232 6002 2471
spec 6238 6004 6239
spec 6226 6166 6240
spec 6212 6168 6241
spec 6198 283 6242
spec 6185 289 6243
= 6176 1
+ 2806 6165
+ 5399 6246
+ 4055 6247
= 1 6179
= 6179 1
+ 4055 6165
+ 6168 6251
+ 6165 6177
+ 6175 6253
= 6254 1
+ 4055 6246
+ 5399 6256
+ 6165 1
+ 6174 6258
+ 6174 1
+ 6165 6260
= 6259 6261
+ 6186 8
+ 6186 1
+ 5 6264
= 6263 6265
all 6266
spec 34 5399 2471
spec 6267 4055 6268
spec 6262 6246 6269
+ 2806 6251
+ 5399 6271
+ 602 6253
+ 6174 6273
= 6274 6260
+ 602 6258
+ 6165 5512
= 6276 6277
+ 970 8
+ 970 1
+ 5 6280
= 6279 6281
all 6282
spec 34 2806 2471
spec 6283 4055 6284
spec 6278 6165 6285
refl 6272
law 6287
subst 6275 6271 6256 6286 6288
+ 6175 1
+ 6174 5512
= 6290 6291
+ 6186 5
+ 6293 1
= 6294 6263
all 6295
spec 23 5399 2471
spec 6296 2806 6297
spec 6292 6251 6298
subst 6255 6272 6257 6289 6299
subst 6255 6257 6248 6270 6300
+ 6168 6166
+ 6175 6178
= 6303 6290
+ 6177 1
+ 1 6177
= 6305 6306
spec 15 6165 2471
spec 6307 4055 6308
refl 6302
law 6310
subst 6304 6166 6251 6309 6311
+ 1 6178
= 6179 6313
= 6012 1
+ 2806 5399
+ 1 602
= 5512 6317
spec 15 2806 2471
spec 6318 5399 6319
+ 2806 5741
+ 602 304
= 6322 5512
spec 3543 17 3544
refl 6321
law 6325
subst 6323 5741 5399 6324 6326
+ 1 304
= 6012 6328
spec 5744 112 5745
refl 6004
law 6331
subst 6329 2794 2806 6330 6332
subst 6315 6321 6316 6327 6333
subst 6315 6316 6168 6320 6334
refl 6172
law 6336
subst 6314 6004 6168 6335 6337
subst 6250 6302 6252 6312 6338
subst 6250 6252 6248 6301 6339
subst 6249 6172 6248 6340 6337
+ 6251 6168
+ 6253 6175
= 6343 1
+ 6165 6168
+ 4055 6345
+ 6177 6175
+ 6165 6347
= 6348 6258
= 6347 1
+ 6165 2806
+ 5399 6351
+ 6177 602
+ 6174 6353
= 6354 6260
spec 6307 2806 6308
refl 6352
law 6357
subst 6355 6351 6246 6356 6358
+ 6177 6260
+ 6174 6305
= 6360 6361
+ 6189 8
+ 6189 1
+ 5 6364
= 6363 6365
all 6366
spec 34 6165 2471
spec 6367 5399 6368
spec 6362 2806 6369
subst 6350 6352 6247 6359 6370
refl 6346
law 6372
subst 6349 6345 6247 6371 6373
+ 6253 1
+ 6165 6305
= 6375 6376
+ 6177 5
+ 6378 1
+ 6177 8
= 6379 6380
all 6381
spec 23 4055 2471
spec 6382 6165 6383
spec 6377 6168 6384
subst 6344 6346 6248 6374 6385
+ 1 6175
= 6176 6387
= 6016 1
+ 6165 146
+ 6177 3983
= 6391 6305
spec 5744 17 5745
refl 6390
law 6394
subst 6392 146 4055 6393 6395
+ 1 3983
= 6016 6397
spec 3543 112 3544
refl 6002
law 6400
subst 6398 3983 6165 6399 6401
subst 6389 6390 6166 6396 6402
subst 6389 6166 6251 6309 6403
refl 6171
law 6405
subst 6388 6002 6251 6404 6406
subst 6245 6342 6248 6386 6407
subst 6245 6248 6172 6341 6408
mp 6173 6244 6409
+ 4583 4063
+ 6411 289
+ 4581 5376
+ 6413 283
= 6412 6414
+ 6166 6413
+ 6168 6411
= 6416 6417
+ 4608 5399
+ 6178 6419
+ 2969 4583
+ 6175 6421
= 6420 6422
+ 6421 1
+ 6419 6020
= 6424 6425
imp 6426 6183
imp 6423 6427
+ 4797 6174
+ 6190 6429
+ 4818 2969
+ 6187 6431
= 6430 6432
+ 6431 1
+ 6429 5
= 6434 6435
imp 6436 6195
imp 6433 6437
all 6438
+ 6202 17
* 218 451
+ 6441 608
* 127 451
+ 6443 4818
+ 6442 6444
= 6440 6445
+ 6444 1
= 6447 18
+ 6442 5
= 6205 6449
imp 6448 6450
imp 6446 6451
all 6452
all 6453
* 234 453
+ 6455 6201
+ 6456 17
* 236 453
+ 6458 976
+ 6459 112
= 6457 6460
+ 6456 1
+ 6459 5
= 6462 6463
imp 222 6464
imp 6461 6465
all 6466
all 6467
all 6468
* 451 893
+ 6470 6455
+ 6471 17
= 6472 220
+ 6471 1
= 6474 224
imp 222 6475
imp 6473 6476
all 6477
all 6478
all 6479
all 6480
spec 232 6166 2471
spec 6481 6168 6482
spec 6469 6411 6483
spec 6454 6413 6484
spec 6439 283 6485
spec 6428 289 6486
= 224 337
+ 6177 284
+ 4608 70
+ 6489 6490
+ 6174 282
+ 2969 59
+ 6492 6493
= 6491 6494
imp 6488 6495
= 241 663
+ 4696 288
+ 69 282
+ 6498 6499
+ 281 3128
+ 287 70
+ 6501 6502
= 6500 6503
imp 6497 6504
all 6505
all 6506
+ 234 17
+ 236 112
= 6508 6509
+ 5228 285
+ 5226 290
= 6511 6512
imp 6510 6513
all 6514
all 6515
all 6516
+ 451 17
= 6518 220
+ 5243 282
+ 6520 285
+ 287 5238
+ 6522 290
= 6521 6523
imp 6519 6524
all 6525
all 6526
all 6527
all 6528
spec 298 112 2471
spec 6529 17 6530
spec 6517 5 6531
spec 6507 1 6532
spec 294 218 6533
spec 6496 127 6534
mp 222 6535 2471
mp 6418 6487 6536
+ 5741 4696
+ 6421 6538
= 6539 1
+ 5376 4583
+ 4581 6541
+ 4063 6542
= 1 6425
= 6425 1
+ 4063 4583
+ 6413 6546
+ 4583 2969
+ 6419 6548
= 6549 1
+ 4063 6541
+ 4581 6551
+ 4583 1
+ 4608 6553
+ 4608 1
+ 4583 6555
= 6554 6556
+ 4797 8
+ 4797 1
+ 5 6559
= 6558 6560
all 6561
spec 34 4581 2471
spec 6562 4063 6563
spec 6557 6541 6564
+ 5376 6546
+ 4581 6566
+ 5399 6548
+ 4608 6568
= 6569 6555
+ 5399 6553
+ 5399 1
+ 4583 6572
= 6571 6573
+ 6174 8
+ 5 6260
= 6575 6576
all 6577
spec 34 5376 2471
spec 6578 4063 6579
spec 6574 4583 6580
refl 6567
law 6582
subst 6570 6566 6551 6581 6583
+ 6419 1
+ 4608 6572
= 6585 6586
+ 4797 5
+ 6588 1
= 6589 6558
all 6590
spec 23 4581 2471
spec 6591 5376 6592
spec 6587 6546 6593
subst 6550 6567 6552 6584 6594
subst 6550 6552 6543 6565 6595
= 6425 6585
= 6020 1
+ 2969 1
+ 1 2969
= 6599 6600
spec 15 4583 2471
spec 6601 4063 6602
+ 4583 282
+ 2969 281
= 6605 6599
refl 6604
law 6607
subst 6606 282 4063 5795 6608
+ 1 281
= 6020 6610
refl 283
law 6612
subst 6611 281 4583 4639 6613
subst 6598 6604 6411 6609 6614
subst 6598 6411 6546 6603 6615
refl 6414
law 6617
subst 6597 283 6546 6616 6618
subst 6545 6547 6543 6596 6619
subst 6544 6414 6543 6620 6618
+ 6546 6413
+ 6548 6419
= 6623 1
+ 4583 6413
+ 4063 6625
+ 2969 6419
+ 4583 6627
= 6628 6553
= 6627 1
+ 4583 5376
+ 4581 6631
+ 2969 5399
+ 4608 6633
= 6634 6555
spec 6601 5376 6602
refl 6632
law 6637
subst 6635 6631 6541 6636 6638
+ 2969 6555
+ 4608 6599
= 6640 6641
+ 4818 8
+ 4818 1
+ 5 6644
= 6643 6645
all 6646
spec 34 4583 2471
spec 6647 4581 6648
spec 6642 5376 6649
subst 6630 6632 6542 6639 6650
refl 6626
law 6652
subst 6629 6625 6542 6651 6653
+ 6548 1
+ 4583 6599
= 6655 6656
+ 2969 5
+ 6658 1
+ 2969 8
= 6659 6660
all 6661
spec 23 4063 2471
spec 6662 4583 6663
spec 6657 6413 6664
subst 6624 6626 6543 6654 6665
+ 6546 289
+ 6548 6538
= 6668 6655
= 6538 1
+ 5376 4581
+ 1 5399
= 6572 6672
spec 15 5376 2471
spec 6673 4581 6674
+ 5376 288
+ 5399 4696
= 6677 6572
refl 6676
law 6679
subst 6678 288 4581 4699 6680
+ 1 4696
= 6538 6682
refl 289
law 6684
subst 6683 287 5376 5746 6685
subst 6670 6676 6671 6681 6686
subst 6670 6671 6413 6675 6687
refl 6667
law 6689
subst 6669 289 6413 6688 6690
+ 1 6538
= 6539 6692
refl 6412
law 6694
subst 6693 6411 6546 6603 6695
subst 6540 6667 6622 6691 6696
subst 6540 6622 6543 6666 6697
subst 6540 6543 6414 6621 6698
mp 6415 6537 6699
mp 6170 6410 6700
mp 6006 6164 6701
intro 6702
intro 6703
gen 6704
gen 6705
gen 6706
gen 6707
gen 6708
gen 6709
gen 6710
gen 6711
mp 318 6001 6712
intro 6713
+ 319 287
+ 6020 6715
= 6716 1
* 219 5
* 220 1
+ 6718 6719
* 6509 17
* 663 5
+ 6721 6722
= 6723 1
* 220 5
+ 6725 6719
* 663 17
+ 6727 6722
= 6728 1
* 219 1
+ 6725 6730
* 6509 5
+ 6727 6732
= 6733 1
+ 4050 5376
+ 4581 6735
+ 2800 6736
+ 146 148
+ 6538 6738
= 1 6739
= 6739 1
+ 2800 4050
+ 6413 6742
+ 4050 4055
+ 6419 6744
= 6745 1
+ 2800 6735
+ 4581 6747
+ 4050 1
+ 4608 6749
+ 4050 6555
= 6750 6751
spec 6562 2800 6563
spec 6752 6735 6753
+ 5376 6742
+ 4581 6755
+ 5399 6744
+ 4608 6757
= 6758 6555
= 6757 1
+ 5376 4050
+ 2800 6761
+ 5399 4055
+ 4050 6763
= 6764 6749
spec 6673 4050 6674
refl 6762
law 6767
subst 6765 6761 6735 6766 6768
+ 5399 6749
+ 4050 6572
= 6770 6771
spec 6578 2800 6579
spec 6772 4050 6773
subst 6760 6762 6747 6769 6774
refl 6756
law 6776
subst 6759 6755 6747 6775 6777
spec 6587 6742 6593
subst 6746 6756 6748 6778 6779
subst 6746 6748 6737 6754 6780
+ 6413 290
+ 6419 6738
= 6783 6585
= 6738 1
+ 4050 2800
spec 4058 2800 4059
+ 4050 70
+ 4055 148
= 6789 4056
* 1 112
= 284 6791
spec 66 17 2471
spec 6792 1 6793
refl 6788
law 6795
subst 6790 70 2800 6794 6796
+ 1 148
= 6738 6798
refl 290
law 6800
subst 6799 148 4050 4066 6801
subst 6785 6788 6786 6797 6802
subst 6785 6786 6742 6787 6803
refl 6782
law 6805
subst 6784 290 6742 6804 6806
+ 1 6738
= 6739 6808
refl 291
law 6810
subst 6809 289 6413 6688 6811
subst 6741 6782 6743 6807 6812
subst 6741 6743 6737 6781 6813
subst 6740 291 6737 6814 6811
+ 2800 4581
+ 6735 6816
+ 4055 5399
+ 4050 4608
+ 6818 6819
= 6820 1
+ 2800 6413
+ 4050 6822
+ 4050 6419
+ 4055 6824
= 6825 1
+ 4050 6413
+ 2800 6827
+ 4055 6419
+ 4050 6829
= 6830 6749
+ 4055 6555
+ 4608 4056
= 6832 6833
+ 6165 8
+ 5 6258
= 6835 6836
all 6837
spec 34 4050 2471
spec 6838 4581 6839
spec 6834 5376 6840
refl 6828
law 6842
subst 6831 6827 6736 6841 6843
+ 4055 6749
+ 4050 4056
= 6845 6846
spec 6838 2800 6839
spec 6847 6413 6848
subst 6826 6828 6737 6844 6849
+ 5376 6816
+ 4050 6851
+ 5399 6819
+ 4055 6853
= 6854 4056
= 6853 1
+ 2800 6671
+ 5399 4608
+ 4050 6858
= 6859 6749
refl 6857
law 6861
subst 6860 6671 6413 6675 6862
spec 6772 4581 6773
subst 6856 6857 6822 6863 6864
refl 6852
law 6866
subst 6855 6851 6822 6865 6867
+ 6818 1
+ 4055 6572
= 6869 6870
+ 6165 5
+ 6872 1
= 6873 6835
all 6874
spec 23 4050 2471
spec 6875 5376 6876
spec 6871 6816 6877
subst 6821 6852 6823 6868 6878
subst 6821 6823 6737 6850 6879
+ 6735 6730
+ 6818 6732
= 6882 6869
= 6732 1
+ 17 218
* 6885 1
+ 112 236
* 6887 5
= 6888 1
+ 70 288
+ 148 4696
= 6891 1
+ 2800 288
+ 4050 4696
= 6894 6749
refl 6893
law 6896
subst 6895 288 4581 4699 6897
= 6891 6682
refl 6890
law 6900
subst 6899 70 2800 6794 6901
subst 6892 6893 6816 6898 6902
* 6887 1
+ 284 3128
= 6904 6905
spec 5950 218 5951
spec 6906 1 6907
subst 6889 6890 6816 6903 6908
= 6732 64
spec 5333 17 5334
refl 6730
law 6912
subst 6910 219 6885 6911 6913
subst 6884 6886 6816 6909 6914
refl 6881
law 6916
subst 6883 6730 6816 6915 6917
+ 1 6732
= 6733 6919
= 6727 1
* 2660 5
* 5207 17
= 6923 1
+ 148 287
+ 146 5741
= 6926 1
+ 4050 287
+ 4055 5741
= 6929 4056
refl 6928
law 6931
subst 6930 287 5376 5746 6932
+ 1 5741
= 6926 6934
refl 6925
law 6936
subst 6935 148 4050 4066 6937
subst 6927 6928 6735 6933 6938
* 5207 1
+ 282 288
= 6940 6941
* 242 1
+ 288 59
= 6943 6944
all 6945
spec 80 112 2471
spec 6946 127 6947
spec 6942 5 6948
subst 6924 6925 6735 6939 6949
= 6727 2800
refl 6725
law 6952
subst 6951 220 2660 2665 6953
subst 6921 6922 6735 6950 6954
refl 6731
law 6956
subst 6920 6725 6735 6955 6957
subst 6734 6881 6817 6918 6958
subst 6734 6817 6737 6880 6959
subst 6734 6737 291 6815 6960
+ 6727 64
= 6728 6962
= 1 6509
refl 219
law 6965
subst 6964 219 220 2471 6966
refl 6726
law 6968
subst 6963 220 219 6967 6969
subst 6729 6731 291 6961 6970
+ 2800 6722
= 6723 6972
refl 6720
law 6974
subst 6973 219 220 2471 6975
subst 6724 6726 291 6971 6976
+ 3699 4583
+ 4063 6978
+ 6791 6979
= 1 6723
+ 6791 4063
+ 6978 6982
+ 329 2969
+ 6984 6541
= 6985 1
+ 6791 6546
+ 3699 6987
+ 5376 6548
+ 329 6989
= 6990 1
+ 3699 6546
+ 6791 6992
+ 329 6548
+ 5376 6994
+ 5376 1
= 6995 6996
+ 329 6553
+ 329 1
+ 4583 6999
= 6998 7000
+ 2806 8
+ 5 5508
= 7002 7003
all 7004
spec 34 3699 2471
spec 7005 4063 7006
spec 7001 4583 7007
refl 6993
law 7009
subst 6997 6992 6979 7008 7010
+ 329 6996
+ 5376 6999
= 7012 7013
spec 7005 6791 7006
spec 7014 6546 7015
subst 6991 6993 6980 7011 7016
+ 4583 6982
+ 3699 7018
+ 2969 6541
+ 329 7020
= 7021 6999
= 7020 1
+ 6791 6411
+ 5376 6421
= 7025 6996
refl 7024
law 7027
subst 7026 6411 6546 6603 7028
+ 2969 6996
+ 5376 6599
= 7030 7031
spec 6647 6791 6648
spec 7032 4063 7033
subst 7023 7024 6987 7029 7034
refl 7019
law 7036
subst 7022 7018 6987 7035 7037
+ 6984 1
+ 329 6599
= 7039 7040
+ 2806 5
+ 7042 1
= 7043 7002
all 7044
spec 23 3699 2471
spec 7045 4583 7046
spec 7041 6982 7047
subst 6986 7019 6988 7038 7048
subst 6986 6988 6980 7017 7049
+ 6978 6719
+ 6984 6722
= 7052 7039
= 6722 1
* 5207 5
= 7055 1
+ 287 281
= 7057 1
+ 6791 282
+ 5376 281
= 7060 6996
refl 7059
law 7062
subst 7061 282 4063 5795 7063
= 7057 6610
spec 4064 1 4065
refl 5945
law 7067
subst 7065 284 6791 7066 7068
subst 7058 7059 6982 7064 7069
spec 6942 1 6948
subst 7056 5945 6982 7070 7071
= 6722 64
refl 6719
law 7074
subst 7073 220 2660 2665 7075
subst 7054 5944 6982 7072 7076
refl 7051
law 7078
subst 7053 6719 6982 7077 7079
+ 1 6722
= 6723 7081
= 6721 1
* 6885 5
* 6887 17
= 7085 1
+ 69 281
+ 319 301
= 7088 1
+ 3699 281
+ 329 301
= 7091 6999
refl 7090
law 7093
subst 7092 281 4583 4639 7094
+ 1 301
= 7088 7096
spec 6792 5 6793
refl 7087
law 7099
subst 7097 69 3699 7098 7100
subst 7089 7090 6978 7095 7101
spec 6906 5 6907
subst 7086 7087 6978 7102 7103
= 6721 2800
refl 6718
law 7106
subst 7105 219 6885 6911 7107
subst 7083 7084 6978 7104 7108
subst 7082 6718 6978 7109 6975
subst 6724 7051 6983 7080 7110
subst 6724 6983 6980 7050 7111
subst 6981 6720 6980 7112 6975
+ 6791 3699
+ 6546 7114
+ 5376 329
+ 6548 7116
= 7117 1
+ 6791 6978
+ 4063 7119
+ 4583 6996
+ 5376 6553
= 7121 7122
+ 5 6599
= 6660 7124
all 7125
spec 34 4063 2471
spec 7126 6791 7127
spec 7123 6978 7128
+ 4583 7114
+ 4063 7130
+ 2969 7116
+ 4583 7132
= 7133 6553
= 7132 1
+ 4583 3699
+ 6791 7136
+ 2969 329
+ 5376 7138
= 7139 6996
spec 6601 3699 6602
refl 7137
law 7142
subst 7140 7136 6978 7141 7143
spec 7032 3699 7033
subst 7135 7137 7119 7144 7145
refl 7131
law 7147
subst 7134 7130 7119 7146 7148
spec 6657 7114 6664
subst 7118 7131 7120 7149 7150
subst 7118 7120 6980 7129 7151
+ 6546 285
+ 6548 6715
= 7154 6655
= 6715 1
+ 3699 6791
+ 1 329
= 6999 7158
spec 15 3699 2471
spec 7159 6791 7160
+ 3699 284
+ 329 287
= 7163 6999
refl 7162
law 7165
subst 7164 284 6791 7066 7166
+ 1 287
= 6715 7168
refl 285
law 7170
subst 7169 69 3699 7098 7171
subst 7156 7162 7157 7167 7172
subst 7156 7157 7114 7161 7173
refl 7153
law 7175
subst 7155 285 7114 7174 7176
+ 1 6715
= 6716 7178
refl 286
law 7180
subst 7179 283 6546 6616 7181
subst 6717 7153 7115 7177 7182
subst 6717 7115 6980 7152 7183
subst 6717 6980 6720 7113 7184
subst 6717 6720 291 6977 7185
intro 7186
gen 7187
gen 7188
gen 7189
gen 7190
gen 7191
gen 7192
mp 299 6714 7193
intro 7194
= 337 1
refl 113
law 7197
= 1 224
subst 7199 113 18 2471 7198
subst 7196 113 113 7198 7200
refl 18
law 7202
subst 7196 18 113 7201 7203
intro 7204
gen 7205
gen 7206
gen 7207
gen 7208
mp 280 7195 7209
intro 7210
+ 4923 0
= 7212 1
= 4923 1
s 376
s 7215
* 7216 59
+ 266 7217
* 7216 69
+ 4923 7219
= 7220 1
+ 64 3688
+ 64 7222
+ 265 7223
= 1 5338
= 5338 1
+ 64 64
+ 7227 3689
+ 3699 3699
+ 7229 4597
= 7230 1
+ 265 7222
+ 64 7232
+ 3699 3874
= 7234 3703
+ 329 8
+ 5 6999
= 7236 7237
all 7238
spec 34 64 2471
spec 7239 265 7240
spec 7235 7222 7241
+ 64 3689
+ 64 7243
+ 3699 4597
+ 3699 7245
= 7246 3702
spec 7235 3688 7241
refl 7244
law 7249
subst 7247 7243 7232 7248 7250
+ 7229 1
+ 3699 3702
= 7252 7253
+ 329 5
+ 7255 1
= 7256 7236
all 7257
spec 23 64 2471
spec 7258 64 7259
spec 7254 3689 7260
subst 7231 7244 7233 7251 7261
subst 7231 7233 7224 7242 7262
+ 7227 269
+ 7229 1032
= 7265 7252
refl 7264
law 7267
subst 7266 269 3689 3779 7268
+ 1 1032
= 5338 7270
= 4925 3702
refl 268
law 7273
subst 7272 59 64 3730 7274
refl 270
law 7276
subst 7271 268 7227 7275 7277
subst 7226 7264 7228 7269 7278
subst 7226 7228 7224 7263 7279
subst 7225 270 7224 7280 7277
+ 265 264
+ 64 7227
+ 64 7283
+ 7282 7284
+ 264 322
+ 3699 7229
+ 3699 7287
+ 7286 7288
= 7289 1
+ 264 7284
+ 265 7291
+ 322 7288
+ 264 7293
= 7294 3874
= 7293 1
+ 264 7283
+ 64 7297
+ 322 7287
+ 3699 7299
= 7300 3702
= 7299 1
+ 264 7227
+ 64 7303
+ 322 7229
+ 3699 7305
= 7306 3702
= 7305 1
+ 264 64
+ 64 7309
+ 322 3699
+ 3699 7311
= 7312 3702
= 3883 3726
spec 15 264 2471
spec 7314 64 7315
refl 7310
law 7317
subst 7313 7309 3687 7316 7318
+ 322 3702
+ 3699 3883
= 7320 7321
+ 321 8
+ 5 5439
= 7323 7324
all 7325
spec 34 264 2471
spec 7326 64 7327
spec 7322 64 7328
subst 7308 7310 3688 7319 7329
refl 7304
law 7331
subst 7307 7303 3688 7330 7332
spec 7322 7227 7328
subst 7302 7304 7222 7333 7334
refl 7298
law 7336
subst 7301 7297 7222 7335 7337
spec 7322 7283 7328
subst 7296 7298 7223 7338 7339
refl 7292
law 7341
subst 7295 7291 7223 7340 7342
+ 7286 1
+ 264 3883
= 7344 7345
spec 3709 264 3710
spec 7346 7284 7347
subst 7290 7292 7224 7343 7348
+ 7282 7217
+ 7286 7219
= 7351 7344
= 7219 1
+ 51 3848
+ 51 7354
* 7355 64
* 7355 3699
= 7357 1
* 51 64
* 7354 64
+ 7359 7360
* 51 3699
* 7354 3699
+ 7362 7363
= 7364 1
+ 64 7360
+ 3699 7363
= 7367 3702
= 7363 1
* 3848 64
+ 7359 7370
* 3848 3699
+ 7362 7372
= 7373 1
+ 64 7370
+ 3699 7372
= 7376 3702
= 7372 1
+ 7359 7359
+ 7362 7362
= 7380 1
+ 64 7359
+ 3699 7362
= 7383 3702
spec 56 64 2471
refl 7382
law 7386
subst 7384 7359 64 7385 7387
+ 1 7362
= 7380 7389
refl 7379
law 7391
subst 7390 7359 64 7385 7392
subst 7381 7382 7227 7388 7393
* 3848 1
+ 55 55
= 7395 7396
spec 4228 51 4229
spec 7397 64 7398
subst 7378 7379 7227 7394 7399
refl 7375
law 7401
subst 7377 7370 7227 7400 7402
+ 1 7372
= 7373 7404
refl 7371
law 7406
subst 7405 7359 64 7385 7407
subst 7374 7375 7283 7403 7408
* 7354 1
+ 55 7395
= 7410 7411
spec 4228 3848 4229
spec 7412 64 7413
subst 7369 7371 7283 7409 7414
refl 7366
law 7416
subst 7368 7360 7283 7415 7417
+ 1 7363
= 7364 7419
refl 7361
law 7421
subst 7420 7359 64 7385 7422
subst 7365 7366 7284 7418 7423
* 7355 1
+ 55 7410
= 7425 7426
spec 4228 7354 4229
spec 7427 64 7428
subst 7358 7361 7284 7424 7429
* 7355 59
* 7355 69
= 7432 7425
refl 7431
law 7434
subst 7433 59 64 3730 7435
* 1 69
= 7219 7437
= 7216 1
+ 7354 51
= 7440 1
+ 3848 51
+ 51 7442
= 7443 392
+ 3848 1
+ 51 392
= 7445 7446
+ 353 1
+ 51 8
= 7448 7449
all 7450
spec 23 51 2471
spec 7451 51 7452
spec 7447 51 7453
refl 7443
law 7455
subst 7444 7442 7354 7454 7456
+ 7354 1
+ 51 7445
= 7458 7459
spec 7451 3848 7452
spec 7460 51 7461
subst 7441 7443 7355 7457 7462
s 7354
= 1 7440
+ 7354 0
s 7466
= 7467 184
add0 7354
law 7469
refl 7467
law 7471
subst 7468 7466 7354 7470 7472
addS 7354 0
law 7474
subst 7441 7467 7464 7473 7475
refl 7440
law 7477
subst 7465 7440 7464 7476 7478
= 7216 184
= 7215 1
s 3848
= 1 7442
= 7442 1
+ 3848 0
s 7485
= 7486 184
add0 3848
law 7488
refl 7486
law 7490
subst 7487 7485 3848 7489 7491
addS 3848 0
law 7493
subst 7484 7486 7482 7492 7494
refl 7442
law 7496
subst 7483 7442 7482 7495 7497
= 7215 184
refl 7215
law 7500
subst 7499 376 3848 3863 7501
subst 7481 7482 7442 7498 7502
subst 7481 7442 7354 7454 7503
refl 7216
law 7505
subst 7480 7215 7354 7504 7506
subst 7439 7464 7440 7479 7507
subst 7439 7440 7355 7463 7508
refl 7217
law 7510
subst 7438 7216 7355 7509 7511
subst 7353 7431 7356 7436 7512
subst 7353 7356 7284 7430 7513
refl 7350
law 7515
subst 7352 7217 7284 7514 7516
+ 1 7219
= 7220 7518
spec 7314 265 7315
refl 7218
law 7521
subst 7519 266 7282 7520 7522
subst 7221 7350 7285 7517 7523
subst 7221 7285 7224 7349 7524
subst 7221 7224 270 7281 7525
* 7216 1
+ 4923 7527
= 4923 7528
subst 4439 59 0 2471 4441
* 7216 0
+ 266 7531
+ 4923 7531
= 1 7533
= 7533 1
+ 7282 0
add0 7282
law 7537
+ 7282 7531
+ 7286 7531
= 7540 7344
= 7531 1
* 7355 0
mul0 7355
law 7544
* 1 0
= 7531 7546
refl 7531
law 7548
subst 7547 7216 7355 7509 7549
subst 7542 7543 0 7545 7550
refl 7539
law 7552
subst 7541 7531 0 7551 7553
+ 1 7531
= 7533 7555
refl 7532
law 7557
subst 7556 266 7282 7520 7558
subst 7535 7539 7536 7554 7559
subst 7535 7536 7282 7538 7560
subst 7534 7532 7282 7561 7558
subst 7214 7282 7532 7562 7520
subst 7529 0 59 7530 7563
subst 7214 7218 270 7526 7564
= 1 4923
refl 266
law 7567
subst 7566 266 7282 7520 7568
= 7212 2672
refl 267
law 7571
subst 7570 266 7282 7520 7572
subst 7213 7536 7282 7538 7573
subst 7213 7282 266 7569 7574
subst 7213 266 270 7565 7575
intro 7576
gen 7577
gen 7578
mp 274 7211 7579
intro 7580
= 5884 1
spec 4237 1 4238
subst 7196 113 256 7583 7200
= 1 337
= 113 256
spec 15 17 2471
spec 7586 5 7587
subst 7585 18 255 7588 7203
subst 7582 18 256 7584 7589
intro 7590
gen 7591
gen 7592
gen 7593
gen 7594
mp 262 7581 7595
intro 7596
+ 451 127
+ 7598 242
= 7599 1
+ 235 113
+ 6100 224
= 7602 1
+ 237 113
+ 694 224
= 7605 1
+ 237 18
+ 694 337
= 7608 1
+ 17 5209
+ 5 7610
+ 239 241
= 1 7612
= 7612 1
+ 17 236
+ 5 218
+ 7615 7616
+ 112 234
+ 7618 7615
= 7619 1
+ 5 5209
+ 17 7621
+ 112 25
+ 17 113
= 7623 7624
+ 127 8
+ 5 128
= 7626 7627
all 7628
spec 34 17 2471
spec 7629 5 7630
spec 7625 5209 7631
+ 236 7616
+ 17 7633
+ 234 7615
+ 112 7635
= 7636 113
= 7635 1
+ 5 237
+ 17 694
= 7640 25
+ 234 1
+ 1 234
= 7642 7643
spec 15 236 2471
spec 7644 218 7645
refl 7639
law 7647
subst 7641 237 5209 7646 7648
+ 234 25
+ 17 7642
= 7650 7651
+ 451 8
+ 451 1
+ 5 7654
= 7653 7655
all 7656
spec 34 236 2471
spec 7657 5 7658
spec 7652 218 7659
subst 7638 7639 7621 7649 7660
refl 7634
law 7662
subst 7637 7633 7621 7661 7663
+ 7618 1
+ 112 7642
= 7665 7666
+ 224 1
= 7668 7626
all 7669
spec 23 17 2471
spec 7670 236 7671
spec 7667 7616 7672
subst 7620 7634 7622 7664 7673
subst 7620 7622 7611 7632 7674
+ 7615 242
+ 7618 241
= 7677 7665
spec 5333 5 5334
refl 7676
law 7680
subst 7678 242 7616 7679 7681
+ 1 241
= 7612 7683
spec 7644 17 7645
refl 243
law 7686
subst 7684 241 7615 7685 7687
subst 7614 7676 7617 7682 7688
subst 7614 7617 7611 7675 7689
subst 7613 243 7611 7690 7687
+ 5209 255
+ 5221 5884
= 7693 1
+ 5 7615
+ 218 7695
+ 17 7618
+ 236 7697
= 7698 1
+ 218 7615
+ 5 7700
+ 236 7618
+ 17 7702
= 7703 25
+ 236 113
+ 112 5331
= 7705 7706
+ 234 8
+ 5 7642
= 7708 7709
all 7710
spec 34 218 2471
spec 7711 17 7712
spec 7707 236 7713
refl 7701
law 7715
subst 7704 7700 7610 7714 7716
+ 236 25
+ 17 5331
= 7718 7719
spec 7711 5 7712
spec 7720 7615 7721
subst 7699 7701 7611 7717 7722
+ 236 255
+ 218 7724
+ 234 5884
+ 236 7726
= 7727 5331
= 7726 1
+ 5 241
+ 17 239
= 7731 25
refl 7730
law 7733
subst 7732 241 7615 7685 7734
spec 7652 17 7659
subst 7729 7730 7695 7735 7736
refl 7725
law 7738
subst 7728 7724 7695 7737 7739
+ 5221 1
+ 236 7642
= 7741 7742
+ 234 5
+ 7744 1
= 7745 7708
all 7746
spec 23 218 2471
spec 7747 236 7748
spec 7743 255 7749
subst 7694 7725 7696 7740 7750
subst 7694 7696 7611 7723 7751
+ 5209 18
+ 5221 337
= 7754 7741
refl 7753
law 7756
subst 7755 18 255 7588 7757
+ 1 337
= 7608 7759
refl 7607
law 7761
subst 7760 237 5209 7646 7762
subst 7609 7753 7692 7758 7763
subst 7609 7692 7611 7752 7764
subst 7609 7611 243 7691 7765
+ 694 1
= 7767 7608
subst 7768 18 113 7200 7762
subst 7606 7607 243 7766 7769
+ 1 224
= 7771 7605
= 1 6100
refl 235
law 7774
subst 7773 235 237 2471 7775
refl 7604
law 7777
subst 7772 237 235 7776 7778
subst 7603 7604 243 7770 7779
+ 127 234
+ 112 7781
+ 1 7782
= 1 7602
+ 7781 256
+ 218 451
+ 5 127
+ 7786 7787
= 7788 1
+ 1 7618
+ 127 7790
+ 127 451
+ 5 7792
+ 218 7793
= 7794 1
+ 127 7618
+ 1 7796
+ 218 7792
+ 5 7798
= 7799 8
+ 218 128
+ 127 223
= 7801 7802
+ 236 8
+ 5 5331
= 7804 7805
all 7806
spec 34 127 2471
spec 7807 112 7808
spec 7803 234 7809
refl 7797
law 7811
subst 7800 7796 7782 7810 7812
+ 218 8
+ 5 223
= 7814 7815
spec 7807 1 7808
spec 7816 7618 7817
subst 7795 7797 7783 7813 7818
+ 234 256
+ 127 7820
+ 451 7787
+ 218 7822
= 7823 223
= 7822 1
+ 1 239
+ 5 7598
= 7827 8
+ 1 451
= 7654 7829
spec 15 234 2471
spec 7830 112 7831
refl 7826
law 7833
subst 7828 239 7618 7832 7834
+ 453 8
+ 453 1
+ 5 7837
= 7836 7838
all 7839
spec 34 234 2471
spec 7840 1 7841
spec 7656 112 7842
subst 7825 7826 7790 7835 7843
refl 7821
law 7845
subst 7824 7820 7790 7844 7846
+ 7786 1
+ 218 7654
= 7848 7849
+ 236 5
+ 7851 1
= 7852 7804
all 7853
spec 23 127 2471
spec 7854 234 7855
spec 7850 256 7856
subst 7789 7821 7791 7847 7857
subst 7789 7791 7783 7819 7858
+ 7781 113
+ 7786 224
= 7861 7848
refl 7860
law 7863
subst 7862 113 256 7583 7864
= 7602 7771
spec 7830 127 7831
refl 7601
law 7868
subst 7866 235 7781 7867 7869
subst 7603 7860 7785 7865 7870
subst 7603 7785 7783 7859 7871
subst 7784 7601 7783 7872 7869
+ 7618 4236
+ 7792 7616
= 7875 1
+ 1 7781
+ 112 7877
all 7816
spec 34 112 2471
spec 7879 1 7880
spec 7628 7781 7881
+ 234 4236
+ 112 7883
+ 451 7616
+ 127 7885
= 7886 128
= 7885 1
+ 1 235
+ 5 6100
= 7890 8
refl 7889
law 7892
subst 7891 235 7781 7867 7893
spec 7656 127 7842
subst 7888 7889 7877 7894 7895
refl 7884
law 7897
subst 7887 7883 7877 7896 7898
+ 7792 1
+ 127 7654
= 7900 7901
+ 242 1
= 7903 7814
all 7904
spec 23 112 2471
spec 7905 234 7906
spec 7902 4236 7907
subst 7876 7884 7878 7899 7908
subst 7876 7878 7783 7882 7909
+ 7618 128
+ 7792 242
= 7912 7900
spec 2663 1 2664
refl 7911
law 7915
subst 7913 128 4236 7914 7916
+ 1 242
= 7599 7918
refl 240
law 7920
subst 7919 239 7618 7832 7921
subst 7600 7911 7874 7917 7922
subst 7600 7874 7783 7910 7923
subst 7600 7783 7601 7873 7924
subst 7600 7601 243 7780 7925
intro 7926
intro 7927
gen 7928
gen 7929
gen 7930
gen 7931
gen 7932
gen 7933
gen 7934
gen 7935
mp 254 7597 7936
intro 7937
+ 223 337
+ 224 337
= 7939 7940
+ 219 1
= 7852 7942
= 7851 219
imp 7943 7944
+ 6508 1
= 7946 8
= 6508 5
imp 7947 7948
all 7949
spec 40 223 2471
spec 7950 224 7951
spec 7945 337 7952
mp 7941 7953 2471
intro 7954
+ 7851 220
= 7956 1
+ 219 113
+ 6509 224
= 7959 1
+ 220 18
+ 663 337
= 7962 1
+ 17 2660
+ 5 7964
+ 219 220
= 1 7966
= 7966 1
+ 7787 5884
+ 6885 2660
= 7970 1
+ 127 5884
+ 5 7972
+ 218 2660
+ 17 7974
= 7975 25
= 7974 1
+ 17 220
+ 112 663
= 7979 113
refl 7978
law 7981
subst 7980 220 2660 2665 7982
+ 218 113
+ 112 223
= 7984 7985
spec 7807 17 7808
spec 7986 112 7987
subst 7977 7978 7964 7983 7988
refl 7973
law 7990
subst 7976 7972 7964 7989 7991
+ 6885 1
+ 17 223
= 7993 7994
+ 135 1
+ 112 8
= 7996 7997
all 7998
spec 23 5 2471
spec 7999 127 8000
spec 7995 5884 8001
subst 7971 7973 7965 7992 8002
+ 7787 337
+ 6885 220
= 8005 7993
refl 8004
law 8007
subst 8006 337 5884 5959 8008
+ 1 220
= 7966 8010
spec 2663 5 2664
refl 7940
law 8013
subst 8011 224 7787 8012 8014
subst 7968 8004 7969 8009 8015
subst 7968 7969 7965 8003 8016
subst 7967 7940 7965 8017 8014
+ 2660 255
+ 5207 5884
= 8020 1
+ 17 127
+ 5 8022
+ 112 8023
+ 112 218
+ 17 8025
+ 127 8026
= 8027 1
+ 112 8022
+ 5 8029
+ 127 8025
+ 17 8031
= 8032 25
+ 127 113
+ 112 128
= 8034 8035
spec 7879 17 7880
spec 8036 127 8037
refl 8030
law 8039
subst 8033 8029 7964 8038 8040
+ 127 25
+ 17 128
= 8042 8043
spec 7879 5 7880
spec 8044 8022 8045
subst 8028 8030 7965 8041 8046
+ 127 255
+ 112 8048
+ 218 5884
+ 127 8050
= 8051 128
= 8050 1
+ 5 133
+ 218 112
+ 17 8055
= 8056 25
spec 2663 17 2664
refl 8054
law 8059
subst 8057 133 8022 8058 8060
+ 218 25
= 8062 7994
spec 7807 5 7808
spec 8063 17 8064
subst 8053 8054 8023 8061 8065
refl 8049
law 8067
subst 8052 8048 8023 8066 8068
+ 5207 1
= 8070 7802
spec 7905 127 7906
spec 8071 255 8072
subst 8021 8049 8024 8069 8073
subst 8021 8024 7965 8047 8074
+ 2660 18
+ 5207 337
= 8077 8070
refl 8076
law 8079
subst 8078 18 255 7588 8080
= 7962 7759
refl 7961
law 8083
subst 8082 220 2660 2665 8084
subst 7963 8076 8019 8081 8085
subst 7963 8019 7965 8075 8086
subst 7963 7965 7940 8018 8087
= 7771 7962
+ 663 1
= 8090 7962
subst 8091 18 113 7200 8084
subst 8089 220 219 6967 8092
subst 7960 7961 7940 8088 8093
+ 1 8026
= 1 7959
+ 6885 256
+ 6887 7787
= 8098 1
+ 1 8025
+ 17 8100
+ 5 113
= 7997 8102
spec 7629 1 7630
spec 8103 8025 8104
+ 218 256
+ 17 8106
+ 236 7787
+ 112 8108
= 8109 113
= 8108 1
+ 1 8055
+ 236 127
+ 5 8113
= 8114 8
spec 5333 112 5334
refl 8112
law 8117
subst 8115 8055 8025 8116 8118
spec 7711 1 7712
spec 7806 112 8120
subst 8111 8112 8100 8119 8121
refl 8107
law 8123
subst 8110 8106 8100 8122 8124
+ 6887 1
= 8126 7706
spec 7670 218 7671
spec 8127 256 8128
subst 8099 8107 8101 8125 8129
subst 8099 8101 8095 8105 8130
+ 6885 113
+ 6887 224
= 8133 8126
refl 8132
law 8135
subst 8134 113 256 7583 8136
= 7959 7771
refl 7958
law 8139
subst 8138 219 6885 6911 8140
subst 7960 8132 8097 8137 8141
subst 7960 8097 8095 8131 8142
subst 8096 7958 8095 8143 8140
+ 2662 5884
+ 5 236
+ 8146 2660
= 8147 1
+ 1 8050
+ 236 2660
+ 5 8150
= 8151 8
= 8150 1
+ 112 8113
= 8154 113
refl 8056
law 8156
subst 8155 8055 8025 8116 8157
spec 7707 112 7713
subst 8153 8056 8026 8158 8159
refl 8149
law 8161
subst 8152 8050 8026 8160 8162
+ 8146 1
= 8164 7805
spec 23 1 2471
spec 22 218 8166
spec 8165 5884 8167
subst 8148 8149 8095 8163 8168
+ 2662 337
+ 8146 220
= 8171 8164
refl 8170
law 8173
subst 8172 337 5884 5959 8174
= 7956 8010
spec 5333 1 5334
refl 7939
law 8178
subst 8176 223 2662 8177 8179
subst 7957 8170 8145 8175 8180
subst 7957 8145 8095 8169 8181
subst 7957 8095 7958 8144 8182
subst 7957 7958 7940 8094 8183
mp 7941 7955 8184
intro 8185
intro 8186
gen 8187
gen 8188
gen 8189
gen 8190
gen 8191
gen 8192
mp 233 7938 8193
intro 8194
imp 117 89
= 208 207
= 25 112
imp 8198 89
all 8199
imp 8200 89
= 113 127
imp 8202 89
all 8203
imp 8204 89
= 207 4477
= 17 112
imp 8206 8207
imp 8205 8208
= 128 17
imp 8210 89
all 8211
imp 8212 89
= 4477 208
= 112 5
imp 8214 8215
imp 8213 8216
all 8217
spec 213 5 2471
spec 8218 17 8219
spec 8209 1 8220
= 128 5
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
= 8 127
imp 8227 89
all 8228
imp 8229 89
imp 8226 8230
spec 197 17 2471
spec 8231 5 8232
mp 8196 8233 2471
mp 8201 8221 8234
= 1 4490
subst 8236 207 208 2471 4503
mp 8197 8235 8237
subst 4460 5 17 8238 4462
mp 37 2471 8239
intro 8240
= 4477 207
= 112 17
imp 8242 8243
imp 132 8244
= 223 17
imp 8246 89
all 8247
imp 8248 89
imp 8249 4483
all 8250
spec 213 17 2471
spec 8251 5 8252
spec 8245 1 8253
mp 117 8254 2471
mp 209 8255 2471
mp 37 2471 8256
intro 8257
mp 8196 8241 8258
intro 8259
dne 8260
intro 8261
gen 8262
gen 8263
gen 8264
mp 217 8195 8265
intro 8266
* 1 6
= 8268 0
= 127 1
= 127 128
= 1 4245
refl 4243
law 8273
subst 8272 4243 112 4249 8274
subst 8271 0 1 4357 8275
subst 8270 113 17 2471 8276
intro 8277
+ 64 1
= 8279 0
= 3702 0
imp 8281 182
spec 205 64 2471
spec 8282 1 8283
+ 3699 5
= 8285 1
* 5 159
= 1 8287
mulS 1 5
law 8289
refl 8268
law 8291
subst 8288 8268 8279 8290 8292
subst 8286 8268 0 2471 8293
mp 8280 8284 8294
mp 182 8278 8295
intro 8296
+ 4490 8268
+ 4490 0
= 8298 8299
+ 1 8287
= 8301 2672
= 8287 0
imp 8302 8303
* 17 657
+ 1 8305
= 8306 13
= 8305 5
imp 8307 8308
all 8309
spec 46 8268 2471
spec 8310 0 8311
spec 8304 4490 8312
* 127 159
+ 8314 8287
= 8315 1
* 113 6
* 224 159
= 8318 1
* 17 6
* 112 159
= 8321 1
+ 8314 0
= 1 8323
add0 4490
law 8325
refl 8299
law 8327
subst 8324 8299 4490 8326 8328
= 1 8314
refl 4490
law 8331
subst 8330 4490 8320 2471 8332
subst 8322 4490 8299 8329 8333
* 1 159
= 8318 8335
refl 8317
law 8337
subst 8336 113 17 2471 8338
subst 8319 8320 8299 8334 8339
+ 4050 112
+ 64 8341
+ 1 8342
= 1 8318
* 256 353
* 7787 4338
= 8346 1
+ 1 64
+ 8348 8341
+ 5 3699
+ 8350 1
+ 5 3702
= 8351 8352
spec 22 64 8166
spec 8353 8341 8354
* 1 353
* 112 353
+ 8356 8357
* 5 4338
* 127 4338
+ 8359 8360
= 8361 1
+ 8348 8357
+ 8350 8360
= 8364 8351
= 8360 1
+ 112 4050
spec 4237 4050 4238
* 112 51
+ 8369 148
* 127 51
+ 8371 146
= 8372 1
+ 112 148
+ 127 146
= 8375 128
refl 8374
law 8377
subst 8376 148 4050 4066 8378
= 8372 4215
spec 53 112 2471
refl 8370
law 8382
subst 8380 8369 112 8381 8383
subst 8373 8374 8367 8379 8384
* 127 392
+ 8371 282
= 8386 8387
spec 5920 51 5921
spec 8388 5 8389
subst 8366 8370 8367 8385 8390
subst 8366 8367 8341 8368 8391
refl 8363
law 8393
subst 8365 8357 8341 8392 8394
+ 1 8360
= 8361 8396
= 8359 1
+ 52 64
* 5 51
+ 8400 3699
+ 1 3699
= 8401 8402
spec 53 1 2471
refl 8399
law 8405
subst 8403 52 1 8404 8406
* 5 392
+ 8400 59
= 8408 8409
spec 73 51 3750
spec 8410 5 8411
subst 8398 8399 8348 8407 8412
refl 8358
law 8414
subst 8397 8356 8348 8413 8415
subst 8362 8363 8349 8395 8416
* 7787 1
+ 59 282
= 8418 8419
spec 79 112 3760
spec 8420 353 8421
subst 8347 8358 8349 8417 8422
subst 8347 8349 8343 8355 8423
* 256 6
* 7787 159
= 8426 8418
= 159 1
+ 5 51
spec 3768 51 3769
+ 17 51
= 1 8431
= 8431 1
s 4397
s 4395
= 8435 184
refl 8434
law 8437
subst 8436 4397 5 4399 8438
addS 5 0
law 8440
subst 8433 8434 6 8439 8441
refl 8429
law 8443
subst 8432 8429 6 8442 8444
subst 8428 8429 353 8430 8445
refl 8425
law 8447
subst 8427 6 353 8446 8448
subst 8336 113 256 7583 8338
subst 8319 8425 8345 8449 8450
subst 8319 8345 8343 8424 8451
subst 8344 8317 8343 8452 8338
+ 8341 8348
+ 4055 127
+ 8455 8350
= 8456 1
+ 64 112
+ 1 8458
+ 4050 8459
+ 3699 127
+ 5 8461
+ 4055 8462
= 8463 1
+ 4050 8458
+ 1 8465
+ 4055 8461
+ 5 8467
= 8468 8
+ 4055 3702
+ 3699 4056
= 8470 8471
spec 6838 64 6839
spec 8472 112 8473
refl 8466
law 8475
subst 8469 8465 8342 8474 8476
+ 4055 8
+ 5 4056
= 8478 8479
spec 6838 1 6839
spec 8480 8458 8481
subst 8464 8466 8343 8477 8482
+ 112 8348
+ 4050 8484
+ 127 8350
+ 4055 8486
= 8487 4056
= 8486 1
+ 112 64
+ 1 8490
+ 127 3699
+ 5 8492
= 8493 8
spec 4237 64 4238
refl 8491
law 8496
subst 8494 8490 8458 8495 8497
spec 7628 64 7881
subst 8489 8491 8459 8498 8499
refl 8485
law 8501
subst 8488 8484 8459 8500 8502
+ 8455 1
+ 4055 128
= 8504 8505
spec 6875 112 6876
spec 8506 8348 8507
subst 8457 8485 8460 8503 8508
subst 8457 8460 8343 8483 8509
+ 8341 8268
+ 8455 8287
= 8512 8504
= 8287 1
= 8287 59
subst 8515 6 353 8446 8292
subst 8514 8356 8348 8413 8516
refl 8511
law 8518
subst 8513 8268 8348 8517 8519
= 8315 8301
= 8314 1
= 8314 282
subst 8523 6 353 8446 8332
subst 8522 8357 8341 8392 8524
refl 8298
law 8526
subst 8521 4490 8341 8525 8527
subst 8316 8511 8454 8520 8528
subst 8316 8454 8343 8510 8529
subst 8316 8343 8317 8453 8530
subst 8316 8317 8299 8340 8531
mp 8300 8313 8532
mp 8269 8297 8533
mp 8243 2471 8534
intro 8535
gen 8536
mp 116 2471 8537
intro 8538
dne 8539
intro 8540
intro 8541
gen 8542
gen 8543
gen 8544
mp 214 8267 8545
intro 8546
+ 5 184
= 8548 0
= 184 0
imp 8549 8550
imp 204 8551
all 8552
= 2672 0
= 0 0
imp 8554 8555
ind 204
intro 3528
mp 8556 8557 8558
= 9 0
nz 8
law 8561
s 18
= 8563 1
+ 17 6
= 1 8565
addS 5 1
law 8567
refl 8548
law 8569
subst 8566 8548 9 8568 8570
subst 8564 8548 0 2471 8571
mp 8560 8562 8572
intro 8573
dne 8574
intro 8575
intro 8576
gen 8577
mp 8553 8559 8578
gen 8579
mp 206 8547 8580
intro 8581
spec 389 1 2471
+ 386 5
= 8584 1
= 1 112
= 1 133
refl 135
law 8588
subst 8587 135 17 2471 8589
refl 17
law 8591
subst 8586 17 135 8590 8592
= 8584 128
+ 51 256
+ 112 184
+ 127 6
= 1 8597
= 8597 1
+ 112 392
+ 127 353
= 8601 1
+ 51 113
+ 51 224
= 8604 392
refl 8603
law 8606
subst 8605 113 256 7583 8607
+ 127 392
+ 51 128
= 8609 8610
spec 7879 51 7880
spec 8611 1 8612
subst 8602 8603 8595 8608 8613
= 8597 128
= 6 1
= 1 8429
= 8429 1
s 2672
= 8434 184
add0 1
law 8621
refl 8619
law 8623
subst 8620 2672 1 8622 8624
addS 1 0
law 8626
subst 8618 8619 184 8625 8627
refl 4061
law 8629
subst 8617 4061 184 8628 8630
subst 8616 4061 392 4552 8631
refl 8596
law 8633
subst 8615 184 392 8632 8634
subst 8599 8600 8595 8614 8635
subst 8598 8596 8595 8636 8634
+ 427 1
+ 3301 5
= 8639 1
+ 3301 1
= 8641 8610
spec 7451 112 7452
spec 8642 1 8643
subst 8640 8603 8595 8608 8644
= 8584 13
refl 658
law 8647
subst 8646 657 427 4259 8648
subst 8585 8638 8595 8645 8649
subst 8585 8595 8596 8637 8650
subst 8594 184 5 4501 8651
subst 8585 135 17 8593 8652
mp 4529 8583 8653
intro 8654
mp 391 2471 8655
intro 8656
gen 8657
mp 187 4474 8658
intro 8659
dne 8660
mp 4532 2471 8661
intro 8662
= 112 1
= 112 113
= 1 4243
add0 17
law 8667
refl 4395
law 8669
subst 8666 4395 17 8668 8670
subst 8665 0 1 4357 8671
subst 8664 25 5 2471 8672
mp 37 2471 8673
intro 8674
dne 8675
mp 4532 2471 8676
intro 8677
mp 183 8663 8678
intro 8679
dne 8680
mp 4532 2471 8681
intro 8682
gen 8683
mp 107 2471 8684
intro 8685
dne 8686
intro 8687
intro 8688
gen 8689
gen 8690
mp 202 8582 8691
intro 8692
imp 177 89
= 8 159
imp 8695 89
all 8696
imp 8697 89
imp 8694 8698
all 8699
imp 197 8700
all 8701
imp 97 89
imp 203 89
all 8704
imp 8705 89
imp 8703 8706
all 8707
ind 197
mp 97 2471 3968
intro 8710
dne 8711
intro 8712
gen 8713
mp 8708 8709 8714
= 25 657
imp 8716 89
all 8717
imp 8718 89
= 8 386
imp 8720 89
all 8721
imp 8722 89
= 8 112
imp 8724 89
all 8725
imp 8726 89
spec 165 17 4547
imp 121 89
spec 8231 1 2471
= 387 5
imp 8731 89
all 8732
imp 8733 89
= 387 6
imp 8735 89
all 8736
imp 8737 89
imp 8225 8738
spec 166 17 2471
spec 8739 1 8740
mp 121 8741 2471
subst 8734 184 5 4501 8742
mp 4532 2471 8743
intro 8744
mp 8729 8730 8745
mp 8727 8728 8746
subst 8723 184 5 4501 8747
mp 8719 2471 8748
intro 8749
gen 8750
mp 187 4474 8751
intro 8752
dne 8753
mp 8698 2471 8754
intro 8755
= 8 657
imp 8757 89
all 8758
imp 8759 89
spec 97 6 2471
subst 8760 0 1 4357 8761
mp 8698 2471 8762
intro 8763
mp 183 8756 8764
intro 8765
dne 8766
intro 8767
gen 8768
intro 8769
gen 8770
mp 8702 8715 8771
mp 198 8693 8772
intro 8773
imp 8550 89
= 6 184
imp 8776 89
all 8777
imp 8778 89
imp 8775 8779
imp 189 8780
all 8781
imp 8555 89
= 0 184
imp 8784 89
all 8785
imp 8786 89
imp 8783 8787
ind 189
mp 8555 2471 3528
intro 8790
dne 8791
intro 8792
mp 8788 8789 8793
= 184 184
spec 8777 1 2471
refl 184
law 8797
mp 8795 8796 8798
intro 8799
intro 8800
intro 8801
gen 8802
mp 8782 8794 8803
mp 190 8774 8804
intro 8805
= 160 17
imp 8807 89
all 8808
imp 8809 89
spec 172 5 2471
= 387 17
imp 8812 89
all 8813
imp 8814 89
imp 108 8734
imp 8815 8816
all 8817
spec 125 6 2471
spec 8818 1 8819
spec 4538 5 8820
mp 177 8821 2471
spec 109 5 2629
subst 4460 5 1 2471 4462
mp 4356 8823 8824
mp 195 8822 8825
mp 8810 8811 8826
intro 8827
intro 8828
gen 8829
gen 8830
mp 181 8806 8831
intro 8832
nz 1
law 8834
= 8548 4397
+ 1 6
= 8837 2672
= 6 0
imp 8838 8839
+ 1 159
= 8841 13
= 159 5
imp 8842 8843
all 8844
spec 46 184 2471
spec 8845 0 8846
spec 8840 5 8847
= 8565 1
+ 159 5
= 8850 1
subst 8851 5 4397 4402 2471
+ 51 13
= 1 8850
+ 4338 5
= 8855 1
+ 51 18
= 8857 392
refl 7449
law 8859
subst 8858 8 13 3770 8860
+ 4338 1
+ 51 25
= 8862 8863
spec 7451 5 7452
spec 8864 1 8865
subst 8856 7449 8853 8861 8866
= 8850 13
refl 7
law 8869
subst 8868 6 353 8446 8870
subst 8851 7448 8853 8867 8871
subst 8854 7 8853 8872 8870
+ 5 392
+ 17 353
= 8875 1
+ 17 392
= 8877 8863
all 8103
spec 34 5 2471
spec 8879 51 8880
spec 8878 1 8881
subst 8876 7449 8853 8861 8882
= 8565 25
subst 8884 184 392 8632 8570
subst 8849 8874 8853 8883 8885
subst 8849 8853 7 8873 8886
subst 8849 7 4397 8852 8887
mp 8836 8848 8888
mp 8550 8835 8889
mp 89 2471 8890
intro 8891
gen 8892
mp 170 2471 8893
intro 8894
dne 8895
intro 8896
gen 8897
mp 173 8833 8898
intro 8899
= 658 159
imp 8901 89
all 8902
imp 8903 89
spec 8902 1 2471
+ 657 5
= 8906 184
= 1 135
refl 25
law 8909
subst 8908 25 5 2471 8910
subst 4460 5 25 8911 4462
= 8906 1
+ 51 42
s 25
s 135
= 1 8916
= 8916 1
+ 42 51
+ 5 112
+ 8920 51
= 8921 1
+ 1 4338
= 8874 7449
spec 34 1 2471
spec 33 51 8925
spec 8924 17 8926
+ 1 8431
+ 5 4235
= 8929 8
spec 7586 51 7587
refl 8928
law 8932
subst 8930 8431 4338 8931 8933
+ 8920 1
= 8935 8102
spec 22 17 8166
spec 8936 51 8937
subst 8922 8928 8923 8934 8938
subst 8922 8923 8914 8927 8939
s 42
= 1 8921
+ 42 0
s 8943
+ 8920 0
s 8945
= 8946 184
add0 42
law 8948
refl 8944
law 8950
subst 8947 8943 42 8949 8951
addS 42 0
law 8953
subst 8922 8944 8941 8952 8954
refl 8919
law 8956
subst 8942 8919 8941 8955 8957
= 8916 184
spec 7586 1 7587
refl 8915
law 8961
subst 8959 25 42 8960 8962
subst 8918 8941 8919 8958 8963
subst 8918 8919 8914 8940 8964
subst 8917 8915 8914 8965 8962
+ 427 5
= 8967 1
+ 51 135
= 8969 392
refl 8863
law 8971
subst 8970 25 42 8960 8972
= 8638 8603
spec 7451 17 7452
spec 8974 1 8975
subst 8968 8863 8914 8973 8976
= 8906 13
= 657 1
= 1 4235
= 4235 1
= 4244 184
refl 8435
law 8983
subst 8982 4395 17 8668 8984
addS 17 0
law 8986
subst 8981 8435 159 8985 8987
refl 8431
law 8989
subst 8980 8431 159 8988 8990
subst 8979 8431 4338 8931 8991
refl 160
law 8993
subst 8978 159 4338 8992 8994
subst 8913 8862 8914 8977 8995
subst 8913 8914 8915 8966 8996
subst 8907 25 5 8912 8997
mp 161 8905 8998
intro 8999
mp 8904 2471 9000
intro 9001
gen 9002
mp 107 2471 9003
intro 9004
dne 9005
intro 9006
gen 9007
gen 9008
mp 167 8900 9009
intro 9010
= 4144 146
imp 9012 89
all 9013
imp 9014 89
= 4156 3983
imp 9016 89
all 9017
imp 9018 89
+ 4050 282
+ 3983 9020
= 9021 146
spec 9017 9020 2471
+ 4055 64
+ 4002 9024
= 9025 6791
= 1 241
refl 242
law 9028
subst 9027 242 127 2471 9029
subst 3505 127 242 9030 3507
* 241 5
+ 4055 9032
+ 4002 9033
* 241 1
= 9034 9035
subst 7199 113 17 2471 7198
subst 8586 17 113 9037 8592
= 9034 1
+ 4050 6165
+ 4581 9040
+ 64 9041
* 242 113
* 241 224
= 1 9044
= 9044 1
* 7616 256
* 7615 7787
= 9048 1
+ 64 4050
+ 4581 6165
+ 9050 9051
+ 3699 4055
+ 4608 6177
+ 9053 9054
= 9055 1
+ 4050 9051
+ 64 9057
+ 4055 9054
+ 3699 9059
= 9060 3702
spec 6834 6165 6840
refl 9058
law 9063
subst 9061 9057 9041 9062 9064
+ 9053 1
= 9066 8471
spec 7258 4050 7259
spec 9067 9051 9068
subst 9056 9058 9042 9065 9069
* 5 256
* 218 256
+ 9071 9072
* 17 7787
* 236 7787
+ 9074 9075
= 9076 1
+ 9050 9072
+ 9053 9075
= 9079 9066
= 9075 1
+ 288 3983
+ 4696 4002
= 9083 1
+ 4581 3983
+ 4608 4002
= 9086 6555
refl 9085
law 9088
subst 9087 3983 6165 6399 9089
+ 1 4002
= 9083 9091
refl 9082
law 9093
subst 9092 288 4581 4699 9094
subst 9084 9085 9051 9090 9095
spec 4724 1 4725
spec 5818 112 9097
subst 9081 9082 9051 9096 9098
refl 9078
law 9100
subst 9080 9072 9051 9099 9101
+ 1 9075
= 9076 9103
= 9074 1
+ 59 4050
+ 69 4055
= 9107 4057
refl 9106
law 9109
subst 9108 59 64 3730 9110
spec 72 112 3739
subst 9105 9106 9050 9111 9112
refl 9073
law 9114
subst 9104 9071 9050 9113 9115
subst 9077 9078 9052 9102 9116
* 7615 1
+ 70 3128
= 9118 9119
* 135 1
+ 284 59
= 9121 9122
all 9123
spec 80 5 2471
spec 9124 218 9125
spec 9120 256 9126
subst 9049 9073 9052 9117 9127
subst 9049 9052 9042 9070 9128
* 7616 113
* 7615 224
= 9131 9118
refl 9130
law 9133
subst 9132 113 256 7583 9134
* 1 224
= 9044 9136
refl 9043
law 9138
subst 9137 242 7616 7679 9139
subst 9046 9130 9047 9135 9140
subst 9046 9047 9042 9129 9141
subst 9045 9043 9042 9142 9139
+ 4581 4050
+ 64 9144
+ 6165 9145
+ 4608 4055
+ 3699 9147
+ 6177 9148
= 9149 1
+ 6165 9144
+ 64 9151
+ 6177 9147
+ 3699 9153
= 9154 3702
= 9153 1
+ 6165 4050
+ 4581 9157
+ 6177 4055
+ 4608 9159
= 9160 6555
spec 6307 4050 6308
refl 9158
law 9163
subst 9161 9157 9040 9162 9164
+ 6177 6555
+ 4608 6305
= 9166 9167
spec 6367 4581 6368
spec 9168 4050 9169
subst 9156 9158 9041 9165 9170
refl 9152
law 9172
subst 9155 9151 9041 9171 9173
+ 6177 3702
+ 3699 6305
= 9175 9176
spec 6367 64 6368
spec 9177 9144 9178
subst 9150 9152 9042 9174 9179
+ 4050 6943
+ 6165 9181
+ 6177 9033
= 9183 6305
= 9033 1
+ 64 4581
+ 4050 9186
+ 3699 4608
+ 4055 9188
= 9189 1
+ 4050 4581
+ 64 9191
+ 4055 4608
+ 3699 9193
= 9194 3702
spec 4058 4581 4059
refl 9192
law 9197
subst 9195 9191 9144 9196 9198
spec 8472 4581 8473
subst 9190 9192 9145 9199 9200
= 9033 4056
= 9032 1
* 7616 1
* 7615 5
= 9205 1
+ 59 288
+ 69 4696
= 9208 1
+ 64 288
+ 3699 4696
= 9211 3702
refl 9210
law 9213
subst 9212 288 4581 4699 9214
= 9208 6682
refl 9207
law 9217
subst 9216 59 64 3730 9218
subst 9209 9210 9186 9215 9219
spec 9120 1 9126
subst 9206 9207 9186 9220 9221
= 9032 64
refl 6943
law 9224
subst 9223 242 7616 7679 9225
subst 9203 9204 9186 9222 9226
refl 9181
law 9228
subst 9202 6943 9186 9227 9229
subst 9185 9187 9145 9201 9230
refl 9182
law 9232
subst 9184 9181 9145 9231 9233
+ 1 9033
= 9034 9235
+ 3983 9181
refl 9237
law 9238
subst 9236 3983 6165 6399 9239
subst 9039 9182 9146 9234 9240
subst 9039 9146 9042 9180 9241
subst 9039 9042 9043 9143 9242
subst 9036 113 17 9038 9243
subst 9026 242 127 9031 9244
mp 9022 9023 9245
intro 9246
mp 9019 2471 9247
intro 9248
gen 9249
mp 116 2471 9250
intro 9251
dne 9252
mp 9015 2471 9253
intro 9254
gen 9255
mp 131 2471 9256
intro 9257
dne 9258
intro 9259
intro 9260
gen 9261
gen 9262
gen 9263
gen 9264
mp 158 9011 9265
intro 9266
+ 8055 1
= 9268 133
imp 9269 89
all 9270
imp 9271 89
+ 8113 1
= 9273 8055
imp 9274 89
all 9275
imp 9276 89
+ 8055 8
= 9278 133
spec 9275 8 2471
+ 8113 18
= 9281 256
+ 241 1
= 9281 9283
= 9281 1
+ 5 8025
+ 1 9286
+ 242 113
+ 241 224
= 1 9289
= 9289 1
+ 7616 256
+ 7615 7787
= 9293 1
+ 5 8100
spec 8879 1 8880
spec 32 8025 9296
+ 5 8106
+ 17 8108
= 9299 25
refl 9298
law 9301
subst 9300 8106 8100 8122 9302
+ 7615 1
= 9304 7719
spec 7999 218 8000
spec 9305 256 9306
subst 9294 9298 9295 9303 9307
subst 9294 9295 9287 9297 9308
+ 7616 113
+ 7615 224
= 9311 9304
refl 9310
law 9313
subst 9312 113 256 7583 9314
= 9289 7771
refl 9288
law 9317
subst 9316 242 7616 7679 9318
subst 9291 9310 9292 9315 9319
subst 9291 9292 9287 9309 9320
subst 9290 9288 9287 9321 9318
+ 8025 13
+ 127 236
+ 9324 255
= 9325 1
+ 1 7616
+ 112 9327
+ 127 7695
= 9329 1
+ 112 7616
+ 1 9331
+ 127 7615
+ 5 9333
= 9334 8
spec 8044 218 8045
refl 9332
law 9337
subst 9335 9331 9286 9336 9338
spec 7628 7616 7881
subst 9330 9332 9287 9339 9340
+ 218 13
+ 112 9342
+ 127 7724
= 9344 128
= 7724 1
= 7730 8
refl 7918
law 9348
subst 9347 242 7616 7679 9349
spec 7806 5 8120
subst 9346 7918 9327 9350 9351
refl 9343
law 9353
subst 9345 9342 9327 9352 9354
+ 9324 1
+ 127 5331
= 9356 9357
spec 7905 218 7906
spec 9358 13 9359
subst 9326 9343 9328 9355 9360
subst 9326 9328 9287 9341 9361
+ 8025 8
+ 9324 18
= 9364 9356
refl 9363
law 9366
subst 9365 8 13 3770 9367
+ 1 18
= 9281 9369
refl 9278
law 9371
subst 9370 8055 8025 8116 9372
subst 9285 9363 9323 9368 9373
subst 9285 9323 9287 9362 9374
subst 9285 9287 9288 9322 9375
subst 9284 113 17 9038 9376
subst 9282 242 127 9031 9377
mp 9279 9280 9378
intro 9379
mp 9277 2471 9380
intro 9381
gen 9382
mp 116 2471 9383
intro 9384
dne 9385
mp 9272 2471 9386
intro 9387
gen 9388
mp 131 2471 9389
intro 9390
dne 9391
intro 9392
intro 9393
gen 9394
gen 9395
gen 9396
gen 9397
mp 145 9267 9398
intro 9399
= 223 112
imp 9401 89
all 9402
imp 9403 89
= 7626 17
spec 9402 8 2471
+ 218 18
= 9407 1
= 9407 13
= 1 127
= 1 219
refl 224
law 9412
subst 9411 224 112 2471 9413
refl 112
law 9415
subst 9410 112 224 9414 9416
+ 1 7787
+ 219 5
= 1 9419
= 9419 1
+ 7787 1
+ 6885 5
= 9423 1
+ 5 4236
spec 32 127 9296
+ 17 242
= 9427 25
refl 7627
law 9429
subst 9428 128 4236 7914 9430
spec 7995 1 8001
subst 9424 7627 9425 9431 9432
subst 9424 9425 9418 9426 9433
= 9419 13
refl 7668
law 9436
subst 9435 224 7787 8012 9437
subst 9421 9422 9418 9434 9438
subst 9420 7668 9418 9439 9437
+ 127 13
+ 218 255
= 9442 1
+ 5 219
= 9444 8
refl 7771
law 9446
subst 9445 224 7787 8012 9447
spec 7816 5 7817
subst 9443 7771 9418 9448 9449
= 9407 223
refl 7626
law 9452
subst 9451 8 13 3770 9453
subst 9408 9441 9418 9450 9454
subst 9408 9418 7668 9440 9455
subst 9409 224 112 9417 9456
subst 9408 113 17 9038 9457
mp 9405 9406 9458
intro 9459
mp 9404 2471 9460
intro 9461
gen 9462
mp 116 2471 9463
intro 9464
dne 9465
mp 8213 2471 9466
intro 9467
gen 9468
mp 116 2471 9469
intro 9470
dne 9471
intro 9472
intro 9473
gen 9474
gen 9475
gen 9476
mp 126 9400 9477
intro 9478
= 4397 1
spec 106 0 2471
= 4395 1
subst 9482 5 1 2471 4399
mp 9480 9481 9483
intro 9484
intro 9485
gen 9486
gen 9487
mp 111 9479 9488
intro 9489
= 4061 184
spec 100 51 2471
= 1 6
subst 9493 184 392 8632 8798
subst 8618 392 184 9494 4552
mp 9491 9492 9495
intro 9496
gen 9497
mp 103 9490 9498
intro 9499
spec 95 1 2471
spec 3 1 2471
mp 3 9501 9502
intro 9503
gen 9504
mp 98 9500 9505
intro 9506
= 2672 1
spec 90 0 2471
mp 9508 9509 8622
intro 9510
gen 9511
mp 93 9507 9512
intro 9513
* 69 184
* 17 208
= 9515 9516
imp 84 9517
all 9518
* 59 0
* 5 7546
= 9520 9521
ind 84
* 69 0
= 9524 1
* 5 0
* 17 0
= 9527 70
= 1 9526
mul0 1
law 9530
refl 7546
law 9532
subst 9529 7546 0 9531 9533
refl 9526
law 9535
subst 9528 0 7546 9534 9536
= 1 9527
mul0 5
law 9539
subst 9538 9526 0 9540 9536
subst 3515 9526 9521 9537 9541
mul0 59
law 9543
subst 9525 0 9521 9542 9544
mp 9522 9523 9545
* 319 6
= 9547 1
+ 82 69
* 319 5
+ 9550 319
= 9551 1
+ 83 69
* 112 69
+ 9554 319
= 9555 1
+ 59 5
* 17 9557
+ 69 17
* 112 9559
= 9560 284
= 1 8320
mulS 5 1
law 9563
refl 208
law 9565
subst 9562 208 9557 9564 9566
refl 9558
law 9568
subst 9561 9557 208 9567 9569
= 1 9560
+ 69 1
* 112 9572
+ 9554 284
= 9573 9574
spec 5936 59 5937
spec 9575 5 9576
subst 9571 9558 9553 9577 9569
subst 9556 9558 9516 9570 9578
+ 1 319
= 9551 9580
refl 9549
law 9582
subst 9581 82 83 2471 9583
subst 9552 9553 9516 9579 9584
mulS 69 1
law 9586
subst 9548 9549 9516 9585 9587
intro 9588
gen 9589
mp 9519 9546 9590
gen 9591
gen 9592
mp 87 9514 9593
intro 9594
* 337 5
= 9596 1
* 5 337
= 9598 1
+ 2800 64
+ 4050 3699
= 9601 1
+ 70 64
+ 148 3699
+ 148 1
= 9604 9605
spec 66 1 2471
spec 65 5 9607
refl 9603
law 9609
subst 9606 64 59 9608 9610
= 9601 8402
spec 65 17 9607
refl 9600
law 9614
subst 9612 2800 70 9613 9615
subst 9602 9603 77 9611 9616
* 5 113
+ 4050 59
= 9618 9619
spec 73 17 3750
spec 9620 5 9621
subst 9599 9600 77 9617 9622
* 337 1
* 1 337
= 9624 9625
spec 66 18 2471
spec 9626 1 9627
subst 9597 1035 77 9623 9628
gen 9629
gen 9630
gen 9631
mp 81 9595 9632
intro 9633
* 17 8548
+ 69 207
= 9635 9636
imp 72 9637
all 9638
* 5 2672
+ 59 9526
= 9640 9641
ind 72
* 17 4397
= 9644 1
= 69 1
+ 59 0
+ 69 0
= 9648 9572
refl 9647
law 9650
subst 9649 0 9526 9541 9651
= 1 9648
add0 59
law 9654
subst 9653 9647 59 9655 9651
subst 9646 9647 9641 9652 9656
= 9644 70
refl 9640
law 9659
subst 9658 2672 1 8622 9660
subst 9645 59 9641 9657 9661
mp 9642 9643 9662
* 112 8565
= 9664 1
* 17 9
* 112 8563
= 9667 1
+ 68 17
* 112 18
+ 9670 112
= 9671 1
+ 71 17
+ 319 148
+ 9674 112
= 9675 1
+ 70 17
+ 69 9677
+ 148 112
+ 319 9679
+ 319 1
= 9680 9681
mulS 17 1
law 9683
subst 8236 207 9677 9684 4503
refl 9678
law 9686
subst 9682 9677 207 9685 9687
+ 9674 1
+ 319 9605
= 9689 9690
+ 2794 5
+ 9692 1
+ 2794 8
= 9693 9694
all 9695
spec 23 69 2471
spec 9696 70 9697
spec 9691 17 9698
subst 9676 9678 9636 9688 9699
= 9671 256
refl 9669
law 9702
subst 9701 68 71 2471 9703
subst 9672 9673 9636 9700 9704
mulS 17 8
law 9706
subst 9668 9669 9636 9705 9707
= 9664 284
refl 9635
law 9710
subst 9709 8548 9 8568 9711
subst 9665 9666 9636 9708 9712
intro 9713
gen 9714
mp 9639 9663 9715
gen 9716
gen 9717
mp 75 9634 9718
intro 9719
* 184 5
= 208 9721
imp 65 9722
all 9723
= 7546 48
ind 65
= 9526 1
* 0 5
= 1 9728
spec 49 1 2471
refl 48
law 9731
subst 9729 48 0 9730 9732
subst 9727 0 48 9733 9531
mp 9725 9726 9734
= 8320 1
= 9559 1
+ 64 5
* 6 17
= 1 9739
spec 62 1 2471
spec 61 5 9741
refl 9721
law 9743
subst 9740 9721 9738 9742 9744
= 9559 42
refl 9557
law 9747
subst 9746 59 64 2471 9748
subst 9737 9738 9721 9745 9749
subst 9736 9557 9721 9750 9564
intro 9751
gen 9752
mp 9724 9735 9753
gen 9754
mp 67 9720 9755
intro 9756
* 6 184
+ 208 184
= 9758 9759
imp 61 9760
all 9761
* 184 0
+ 7546 0
= 9763 9764
ind 61
* 6 0
= 9767 1
+ 9526 0
= 1 9769
add0 7546
law 9771
refl 9764
law 9773
subst 9770 9764 7546 9772 9774
subst 3515 7546 9764 9775 9534
mul0 184
law 9777
subst 9768 0 9764 9776 9778
mp 9765 9766 9779
* 159 6
= 9781 1
+ 58 6
* 159 5
+ 9784 159
= 9785 1
+ 60 6
+ 69 5
+ 9788 159
= 9789 1
+ 60 5
s 9791
+ 9788 17
s 9793
= 9794 1
+ 9557 1
s 9796
+ 9559 5
s 9798
= 9799 1
+ 9557 184
+ 9559 6
= 9802 8837
refl 9801
law 9804
subst 9803 9557 208 9567 9805
= 1 9802
addS 9557 1
law 9808
subst 9807 9801 9797 9809 9805
subst 9800 9801 9759 9806 9810
= 9794 184
+ 9788 1
+ 9572 5
= 9813 9814
+ 319 5
+ 9816 1
+ 9681 5
= 9817 9818
all 9819
spec 29 59 2471
spec 9820 1 9821
spec 9815 5 9822
refl 9792
law 9824
subst 9812 9791 9796 9823 9825
subst 9795 9797 9759 9811 9826
addS 60 5
law 9828
subst 9790 9792 9759 9827 9829
= 9785 8841
refl 9783
law 9832
subst 9831 58 60 2471 9833
subst 9786 9787 9759 9830 9834
mulS 6 1
law 9836
subst 9782 9783 9759 9835 9837
intro 9838
gen 9839
mp 9762 9780 9840
gen 9841
mp 63 9757 9842
intro 9843
* 51 184
= 9845 184
imp 56 9846
all 9847
* 51 0
= 9849 0
ind 56
mul0 51
law 9852
mp 9850 9851 9853
* 51 6
= 9855 1
+ 55 51
+ 679 51
= 9858 1
+ 55 0
s 9860
+ 679 0
s 9862
= 9863 1
s 55
= 680 184
refl 9865
law 9867
subst 9866 55 1 2471 9868
= 9863 184
add0 55
law 9871
refl 9861
law 9873
subst 9870 9860 55 9872 9874
subst 9864 9865 184 9869 9875
addS 55 0
law 9877
subst 9859 9861 184 9876 9878
mulS 51 1
law 9880
subst 9856 9857 184 9879 9881
intro 9882
gen 9883
mp 9848 9854 9884
mp 57 9844 9885
intro 9886
= 8400 1
+ 7546 1
+ 9526 5
= 9890 1
= 9890 13
refl 9889
law 9893
subst 9892 7546 0 9531 9894
subst 9891 2 1 9502 9895
mulS 1 0
law 9897
subst 9888 9889 1 9896 9898
gen 9899
mp 54 9887 9900
intro 9901
= 4475 0
imp 49 9903
all 9904
= 499 0
ind 49
mul0 0
law 9908
mp 9906 9907 9909
= 4493 1
+ 48 0
+ 9728 0
= 9913 1
add0 48
law 9915
subst 9914 48 0 2471 9916
mulS 0 1
law 9918
subst 9911 9912 0 9917 9919
intro 9920
gen 9921
mp 9905 9910 9922
mp 50 9902 9923
intro 9924
= 113 25
imp 9926 8243
= 128 8
imp 9928 4482
all 9929
spec 40 17 2471
spec 9930 5 9931
spec 9927 1 9932
= 135 1
= 8920 1
spec 14 5 4551
subst 9935 13 8 9936 2471
subst 9934 42 8 9937 8960
mp 36 9933 9938
intro 9939
gen 9940
gen 9941
gen 9942
mp 47 9925 9943
intro 9944
+ 17 184
= 9946 8548
imp 9947 37
imp 38 9948
all 9949
= 4397 2672
imp 9951 104
ind 38
subst 9482 2672 1 8622 2471
subst 4391 4397 1 9954 4402
intro 9955
mp 9952 9953 9956
= 8915 9
inj 25 8
law 9959
+ 112 6
= 9961 1
subst 9962 8548 9 8568 2471
= 1 9961
addS 17 1
law 9965
refl 9946
law 9967
subst 9964 9946 8915 9966 9968
subst 8918 9946 9 9963 9969
mp 9958 9960 9970
mp 36 2471 9971
intro 9972
intro 9973
gen 9974
mp 9950 9957 9975
gen 9976
gen 9977
mp 41 9945 9978
intro 9979
+ 112 18
= 9981 1
+ 337 5
= 9983 1
+ 255 1
+ 5884 1
= 9986 7624
spec 7999 17 8000
spec 9987 1 9988
= 9983 13
refl 19
law 9991
subst 9990 18 255 7588 9992
subst 9984 9985 31 9989 9993
= 1 9983
+ 337 1
= 9996 7623
spec 7670 5 7671
spec 9997 1 9998
subst 9995 19 20 9999 9992
subst 9982 19 31 9994 10000
gen 10001
gen 10002
gen 10003
mp 35 9980 10004
intro 10005
+ 17 13
+ 135 17
= 1 10008
spec 7670 1 7671
spec 7998 5 10010
refl 26
law 10012
subst 10009 26 10007 10011 10013
= 9981 113
refl 20
law 10016
subst 10015 8 13 3770 10017
subst 9982 10007 26 10014 10018
subst 9984 20 26 10019 9999
gen 10020
gen 10021
gen 10022
mp 30 10006 10023
intro 10024
+ 18 184
+ 17 8548
= 10026 10027
imp 21 10028
all 10029
+ 8 0
+ 5 2672
= 10031 10032
ind 21
+ 18 0
= 10035 1
= 18 25
= 1 4397
refl 2672
law 10039
subst 10038 2672 1 8622 10040
refl 8
law 10042
subst 10037 1 2672 10041 10043
add0 8
law 10045
subst 10036 8 10032 10044 10046
mp 10033 10034 10047
+ 337 6
= 10049 1
s 19
s 9983
= 10052 1
s 20
s 9981
= 10055 1
+ 17 9
+ 112 8563
= 10058 113
refl 10057
law 10060
subst 10059 9 8548 8571 10061
= 1 10058
addS 17 8
law 10064
subst 10063 10057 10054 10065 10061
subst 10056 10057 10027 10062 10066
= 10052 184
refl 10051
law 10069
subst 10068 19 20 2471 10070
subst 10053 10054 10027 10067 10071
addS 18 1
law 10073
subst 10050 10051 10027 10072 10074
intro 10075
gen 10076
mp 10030 10048 10077
gen 10078
gen 10079
mp 24 10025 10080
intro 10081
+ 184 5
= 8548 10083
imp 14 10084
all 10085
= 2672 2
ind 14
= 1 5224
refl 2
law 10090
subst 10089 2 1 9502 10091
subst 9480 1 2 10092 8622
mp 10087 10088 10093
s 13
+ 6 17
= 1 10096
spec 11 1 2471
spec 10 5 10098
refl 10083
law 10100
subst 10097 10083 10095 10099 10101
= 8563 184
refl 9
law 10104
subst 10103 8 13 2471 10105
subst 8564 10095 10083 10102 10106
subst 8849 9 10083 10107 8568
intro 10108
gen 10109
mp 10086 10094 10110
gen 10111
mp 16 10082 10112
intro 10113
+ 6 184
s 8548
= 10115 10116
imp 10 10117
all 10118
+ 184 0
= 10120 8619
ind 10
+ 6 0
= 10123 1
subst 8776 1 2672 10041 8798
add0 184
law 10126
subst 10124 184 8619 10125 10127
mp 10121 10122 10128
+ 159 6
= 10130 1
s 7
s 8850
= 10133 1
s 9
s 8563
= 10136 184
refl 10135
law 10138
subst 10137 9 8548 8571 10139
= 10133 184
refl 10132
law 10142
subst 10141 7 9 2471 10143
subst 10134 10135 10116 10140 10144
addS 6 1
law 10146
subst 10131 10132 10116 10145 10147
intro 10148
gen 10149
mp 10119 10129 10150
gen 10151
mp 12 10114 10152
intro 10153
+ 0 184
= 10155 184
imp 3 10156
all 10157
= 671 0
ind 3
add0 0
law 10161
mp 10159 10160 10162
+ 0 6
= 10164 1
s 2
s 5224
= 10167 184
refl 10166
law 10169
subst 10168 2 1 2471 10170
addS 0 1
law 10172
subst 10165 10166 184 10171 10173
intro 10174
gen 10175
mp 10158 10163 10176
mp 4 10154 10177"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, (((n9 + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((n10 + n11) = (n6 + n7)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n13) = (Nat.succ ((Nat.succ n10) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((((n2 + n3) * 0) = 0) → ((((((n4 + n5) * 0) = 0) → (((((((((n2 + n3) * (n2 + n3)) + (0 * 0)) + ((n1 * (((n4 + n5) * (n4 + n5)) + (0 * 0))) + (n0 * ((0 * (n4 + n5)) + ((n4 + n5) * 0))))) + 0) = ((((0 * (n2 + n3)) + ((n2 + n3) * 0)) + ((n0 * (((n4 + n5) * (n4 + n5)) + (0 * 0))) + (n1 * ((0 * (n4 + n5)) + ((n4 + n5) * 0))))) + (Nat.succ 0))) → (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n2 + n3)) → False)) → False) → (((((∀ n6 : Nat, (((0 + n6) = (n4 + n5)) → False)) → False) → ((((((n2 = (n2 + n3)) → ((((n3 = 0) → ((((n4 = (n4 + n5)) → ((n5 = 0) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n2 = (n2 + n3)) → ((((n3 = 0) → ((((n4 = 0) → ((n5 = (n4 + n5)) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n2 = 0) → ((((n3 = (n2 + n3)) → ((((n4 = 0) → ((n5 = (n4 + n5)) → False)) → False) → False)) → False) → False)) → False) → False) → (((n2 = 0) → ((((n3 = (n2 + n3)) → ((((n4 = (n4 + n5)) → ((n5 = 0) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((n10 + n11) = (n6 + n7)) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (((((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9))) * (((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9)))) + ((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)))) + n13) = (Nat.succ ((Nat.succ n10) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + (((((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9))) * (((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9)))) + ((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7))))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n6 = (n6 + n7)) → ((((n7 = 0) → ((((n8 = (n8 + n9)) → ((n9 = 0) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n6 = (n6 + n7)) → ((((n7 = 0) → ((((n8 = 0) → ((n9 = (n8 + n9)) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n6 = 0) → ((((n7 = (n6 + n7)) → ((((n8 = 0) → ((n9 = (n8 + n9)) → False)) → False) → False)) → False) → False)) → False) → False) → (((n6 = 0) → ((((n7 = (n6 + n7)) → ((((n8 = (n8 + n9)) → ((n9 = 0) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → ((∃ n10 : Nat, ((n9 + n10) = n8)) → (∃ n10 : Nat, ((∃ n11 : Nat, ((n10 + n11) = (n6 + n7))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n13) = (Nat.succ ((Nat.succ n10) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((((n2 + n3) * 0) = 0) ∧ ((((n4 + n5) * 0) = 0) ∧ (((((((n2 + n3) * (n2 + n3)) + (0 * 0)) + ((n1 * (((n4 + n5) * (n4 + n5)) + (0 * 0))) + (n0 * ((0 * (n4 + n5)) + ((n4 + n5) * 0))))) + 0) = ((((0 * (n2 + n3)) + ((n2 + n3) * 0)) + ((n0 * (((n4 + n5) * (n4 + n5)) + (0 * 0))) + (n1 * ((0 * (n4 + n5)) + ((n4 + n5) * 0))))) + (Nat.succ 0))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n2 + n3))) ∧ ((∃ n6 : Nat, ((0 + n6) = (n4 + n5))) ∧ ((((n2 = (n2 + n3)) ∧ ((n3 = 0) ∧ ((n4 = (n4 + n5)) ∧ (n5 = 0)))) → False) → ((((n2 = (n2 + n3)) ∧ ((n3 = 0) ∧ ((n4 = 0) ∧ (n5 = (n4 + n5))))) → False) → ((((n2 = 0) ∧ ((n3 = (n2 + n3)) ∧ ((n4 = 0) ∧ (n5 = (n4 + n5))))) → False) → ((n2 = 0) ∧ ((n3 = (n2 + n3)) ∧ ((n4 = (n4 + n5)) ∧ (n5 = 0))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (∃ n10 : Nat, ((∃ n11 : Nat, ((n10 + n11) = (n6 + n7))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ (((((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9))) * (((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9)))) + ((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)))) + n13) = (Nat.succ ((Nat.succ n10) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + (((((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9))) * (((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7)) + ((((n8 + n9) + 0) * ((n8 + n9) + 0)) + (n8 + n9)))) + ((((n6 + n7) + 0) * ((n6 + n7) + 0)) + (n6 + n7))))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) ∧ ((((n6 = (n6 + n7)) ∧ ((n7 = 0) ∧ ((n8 = (n8 + n9)) ∧ (n9 = 0)))) → False) → ((((n6 = (n6 + n7)) ∧ ((n7 = 0) ∧ ((n8 = 0) ∧ (n9 = (n8 + n9))))) → False) → ((((n6 = 0) ∧ ((n7 = (n6 + n7)) ∧ ((n8 = 0) ∧ (n9 = (n8 + n9))))) → False) → ((n6 = 0) ∧ ((n7 = (n6 + n7)) ∧ ((n8 = (n8 + n9)) ∧ (n9 = 0)))))))))))))))))))))))))))))) :=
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
