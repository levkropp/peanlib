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
* 4 4
v n2
* 2 2
* 11 12
+ 13 1
= 10 14
imp 15 6
imp 9 16
imp 17 6
imp 18 6
all 19
imp 20 6
+ 11 2
v n3
= 22 23
imp 24 6
all 25
imp 26 6
* 23 12
+ 28 1
= 10 29
imp 30 6
imp 9 31
imp 32 6
v n5
* 34 12
+ 35 1
= 10 36
imp 37 6
imp 9 38
imp 39 6
imp 40 6
all 41
imp 42 6
+ 23 2
= 44 4
imp 45 6
all 46
imp 47 6
imp 43 48
all 49
imp 50 6
imp 33 51
imp 52 6
imp 53 6
imp 27 54
imp 55 6
imp 56 6
all 57
imp 58 6
imp 59 6
all 60
imp 61 6
imp 21 62
all 63
all 64"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 8 6
imp 54 44
all 55
imp 56 44
all 57
= 5 1
= 25 5
imp 60 44
all 61
imp 62 44
imp 59 63
all 64
all 65
v n3
+ 67 1
= 68 17
imp 69 44
all 70
imp 71 44
= 68 5
imp 73 44
all 74
imp 75 44
imp 63 76
imp 72 77
all 78
all 79
all 80
+ 67 5
+ 82 1
= 83 18
imp 84 44
all 85
imp 86 44
imp 87 72
all 88
all 89
all 90
s 17
+ 92 1
= 93 6
imp 94 44
all 95
imp 96 44
imp 63 97
all 98
all 99
= 7 5
imp 101 44
all 102
imp 103 44
imp 104 44
all 105
= 1 0
imp 107 44
s 1
= 5 109
imp 110 44
all 111
imp 112 44
imp 108 113
all 114
imp 63 44
= 8 17
imp 117 44
all 118
imp 119 44
imp 116 120
all 121
all 122
imp 59 44
= 93 5
imp 125 44
all 126
imp 127 44
imp 124 128
imp 63 129
all 130
all 131
imp 97 63
all 133
all 134
= 7 17
imp 136 44
all 137
imp 138 44
imp 116 139
all 140
all 141
imp 128 44
imp 143 120
all 144
all 145
s 0
+ 147 1
= 148 5
imp 149 44
all 150
imp 151 44
* 5 5
* 1 1
* 67 154
+ 155 147
= 153 156
imp 157 44
imp 152 158
imp 159 44
imp 160 44
all 161
imp 162 44
= 25 67
imp 164 44
all 165
imp 166 44
v n4
* 168 154
+ 169 147
= 153 170
imp 171 44
imp 152 172
imp 173 44
v n6
* 175 154
+ 176 147
= 153 177
imp 178 44
imp 152 179
imp 180 44
imp 181 44
all 182
imp 183 44
imp 184 76
all 185
imp 186 44
imp 174 187
imp 188 44
imp 189 44
imp 167 190
imp 191 44
imp 192 44
all 193
imp 194 44
imp 195 44
all 196
imp 197 44
imp 163 198
imp 139 199
all 200
all 201
= 7 6
imp 203 44
all 204
imp 205 44
= 7 92
imp 207 44
all 208
imp 209 44
imp 210 199
imp 174 44
all 212
imp 213 44
v n5
* 215 154
+ 216 147
= 153 217
imp 218 44
imp 152 219
imp 220 44
v n7
* 222 154
+ 223 147
= 153 224
imp 225 44
imp 152 226
imp 227 44
imp 228 44
all 229
imp 230 44
imp 231 76
all 232
imp 233 44
imp 221 234
imp 235 44
imp 236 44
imp 167 237
imp 238 44
imp 239 44
all 240
imp 241 44
imp 242 44
all 243
imp 244 44
imp 214 245
imp 139 246
all 247
hyp
spec 248 109 249
spec 211 1 250
spec 47 109 249
mp 206 251 252
gen 253
intro 254
all 211
imp 201 256
all 257
= 7 0
imp 259 44
all 260
imp 261 44
* 17 154
+ 263 147
= 153 264
imp 265 44
imp 152 266
imp 267 44
imp 268 44
all 269
imp 270 44
imp 221 44
all 272
imp 273 44
imp 274 76
all 275
imp 276 44
imp 160 277
imp 278 44
imp 279 44
imp 167 280
imp 281 44
imp 282 44
all 283
imp 284 44
imp 285 44
all 286
imp 287 44
imp 271 288
imp 262 289
all 290
ind 201
spec 105 1 249
= 93 0
imp 294 44
all 295
imp 296 44
imp 52 128
imp 297 298
s 67
+ 300 1
= 301 17
imp 302 44
all 303
imp 304 44
= 301 5
imp 306 44
all 307
imp 308 44
imp 63 309
imp 305 310
all 311
spec 80 109 249
spec 312 0 313
spec 299 1 314
mp 262 315 249
spec 52 1 249
mp 52 316 317
mp 104 293 318
intro 319
dne 320
intro 321
gen 322
mp 291 292 323
imp 214 44
imp 139 325
imp 326 44
imp 327 44
all 328
imp 329 44
imp 330 44
= 25 168
imp 332 44
all 333
imp 334 44
imp 335 237
imp 336 44
imp 337 44
all 338
imp 339 44
imp 340 44
all 341
imp 342 44
= 68 67
imp 344 44
all 345
imp 346 44
* 17 17
= 348 170
imp 349 44
imp 152 350
imp 351 44
+ 168 1
= 353 5
imp 354 44
all 355
imp 356 44
imp 184 357
all 358
imp 359 44
imp 352 360
imp 361 44
imp 362 44
imp 347 363
imp 364 44
imp 365 44
all 366
imp 367 44
spec 341 5 249
= 25 17
imp 370 44
all 371
imp 372 44
imp 373 280
imp 374 44
spec 366 1 249
spec 47 5 249
mp 373 249 377
mp 160 249 249
= 7 67
imp 380 44
all 381
imp 382 44
imp 383 44
spec 145 1 249
spec 144 17 385
= 7 168
imp 387 44
all 388
imp 389 44
imp 184 44
imp 390 391
imp 392 44
imp 393 44
all 394
imp 395 44
imp 274 44
imp 383 397
imp 398 44
spec 394 1 249
mp 383 249 249
mp 274 401 249
intro 402
mp 399 400 403
intro 404
mp 396 249 405
intro 406
mp 384 386 407
intro 408
gen 409
mp 276 379 410
intro 411
mp 279 378 412
intro 413
mp 375 376 414
intro 415
mp 368 369 416
intro 417
mp 343 249 418
intro 419
gen 420
mp 162 249 421
intro 422
dne 423
mp 198 249 424
intro 425
v n8
* 427 154
+ 428 147
= 153 429
imp 430 44
imp 152 431
imp 432 44
imp 433 44
all 434
imp 435 44
imp 436 76
all 437
imp 438 44
imp 181 439
imp 440 44
imp 441 44
imp 167 442
imp 443 44
imp 444 44
all 445
imp 446 44
imp 447 44
all 448
imp 449 44
imp 274 450
imp 383 451
spec 452 1 249
mp 139 453 249
mp 214 454 249
= 25 215
imp 456 44
all 457
imp 458 44
imp 459 442
imp 460 44
imp 461 44
all 462
imp 463 44
imp 464 44
all 465
imp 466 44
= 25 175
imp 468 44
all 469
imp 470 44
v n9
* 472 154
+ 473 147
= 153 474
imp 475 44
imp 152 476
imp 477 44
imp 478 44
all 479
imp 480 44
imp 481 76
all 482
imp 483 44
imp 228 484
imp 485 44
imp 486 44
imp 471 487
imp 488 44
imp 489 44
all 490
imp 491 44
imp 492 44
all 493
imp 494 44
= 68 215
imp 496 44
all 497
imp 498 44
= 348 177
imp 500 44
imp 152 501
imp 502 44
imp 436 357
all 504
imp 505 44
imp 503 506
imp 507 44
imp 508 44
imp 499 509
imp 510 44
imp 511 44
all 512
imp 513 44
spec 493 5 249
spec 512 1 249
= 68 168
imp 517 44
all 518
imp 519 44
imp 357 76
imp 520 521
= 353 17
imp 523 44
all 524
imp 525 44
imp 63 357
imp 526 527
all 528
spec 80 5 249
spec 529 17 530
spec 522 67 531
mp 167 532 249
= 301 168
imp 534 44
all 535
imp 536 44
= 68 300
imp 538 44
all 539
imp 540 44
s 168
= 353 542
imp 543 44
all 544
imp 545 44
+ 542 1
= 547 5
imp 548 44
all 549
imp 550 44
imp 551 357
imp 546 552
+ 215 1
= 554 17
imp 555 44
all 556
imp 557 44
= 554 5
imp 559 44
all 560
imp 561 44
imp 63 562
imp 558 563
all 564
spec 80 17 249
spec 565 92 566
spec 553 67 567
spec 57 17 249
mp 541 568 569
mp 537 570 249
mp 520 533 571
mp 335 249 572
mp 221 249 249
mp 233 574 249
intro 575
mp 236 573 576
intro 577
mp 337 516 578
intro 579
mp 514 515 580
intro 581
intro 582
mp 233 249 249
intro 584
intro 585
mp 235 249 586
intro 587
dne 588
mp 233 583 589
intro 590
intro 574
intro 592
mp 235 249 593
intro 594
dne 595
mp 221 591 596
intro 597
mp 236 249 249
intro 599
intro 600
mp 238 249 601
intro 602
dne 603
mp 236 598 604
intro 605
mp 167 249 249
intro 607
intro 608
mp 238 249 609
intro 610
dne 611
mp 167 606 612
intro 613
mp 239 614 249
mp 495 249 615
intro 616
gen 617
mp 241 249 618
intro 619
dne 620
mp 467 249 621
intro 622
gen 623
mp 244 455 624
intro 625
dne 626
intro 627
mp 214 249 249
intro 629
intro 630
mp 326 249 631
intro 632
dne 633
mp 214 628 634
intro 635
mp 139 249 249
intro 637
intro 638
mp 326 249 639
intro 640
dne 641
mp 139 636 642
intro 643
mp 327 644 249
mp 343 249 645
intro 646
gen 647
mp 329 249 648
intro 649
dne 650
mp 198 249 651
intro 652
mp 331 426 653
intro 654
dne 655
intro 656
intro 657
imp 390 451
spec 659 1 249
= 93 67
imp 661 44
all 662
imp 663 44
imp 76 128
imp 664 665
spec 312 5 313
spec 666 17 667
mp 139 668 249
= 93 300
imp 670 44
all 671
imp 672 44
= 301 6
imp 674 44
all 675
imp 676 44
imp 677 76
spec 134 5 249
spec 678 17 679
mp 673 680 249
mp 167 669 681
mp 383 660 682
intro 683
gen 684
mp 248 658 685
intro 686
gen 687
intro 688
gen 689
mp 258 324 690
mp 202 255 691
gen 692
intro 693
imp 120 44
spec 141 1 249
spec 140 5 696
mp 695 697 249
mp 128 249 698
intro 699
dne 700
intro 701
gen 702
gen 703
mp 146 694 704
intro 705
= 1 5
imp 707 44
spec 131 1 249
spec 130 5 709
imp 76 44
= 8 67
imp 712 44
all 713
imp 714 44
imp 711 715
spec 122 5 249
spec 716 1 717
mp 116 718 249
mp 120 710 719
= 17 1
imp 721 76
spec 65 5 249
spec 722 1 723
refl 1
law 725
subst 707 1 5 249 726
mp 59 724 727
mp 63 249 728
intro 729
mp 708 720 730
intro 731
gen 732
gen 733
mp 142 706 734
intro 735
+ 17 147
+ 737 1
+ 5 147
= 738 739
imp 740 44
all 741
imp 742 44
+ 168 5
+ 744 1
= 745 18
imp 746 44
all 747
imp 748 44
imp 749 526
all 750
spec 90 5 249
spec 751 1 752
spec 88 147 753
= 93 739
imp 755 44
all 756
imp 757 44
= 738 92
imp 759 44
all 760
imp 761 44
+ 67 147
+ 763 1
= 764 300
imp 765 44
all 766
imp 767 44
= 764 5
imp 769 44
all 770
imp 771 44
imp 309 772
imp 768 773
+ 1 147
+ 168 147
+ 776 1
= 777 17
imp 778 44
all 779
imp 780 44
= 777 5
imp 782 44
all 783
imp 784 44
imp 63 785
imp 781 786
all 787
spec 80 739 249
spec 788 6 789
spec 774 775 790
= 739 6
= 737 1
imp 793 772
spec 65 739 249
spec 794 6 795
+ 147 5
= 1 92
= 92 1
= 25 37
spec 15 5 249
spec 800 147 801
= 1 737
+ 5 0
s 804
+ 17 0
s 806
= 807 109
add0 5
law 809
refl 805
law 811
subst 808 804 5 810 812
addS 5 0
law 814
subst 793 805 6 813 815
refl 739
law 817
subst 803 739 6 816 818
subst 799 739 797 802 819
refl 6
law 821
subst 798 6 797 820 822
subst 793 797 6 823 802
mp 792 796 824
mp 762 791 825
= 7 739
imp 827 44
all 828
imp 829 44
= 301 92
imp 831 44
all 832
imp 833 44
imp 128 309
imp 834 835
= 547 17
imp 837 44
all 838
imp 839 44
imp 63 551
imp 840 841
all 842
spec 80 6 249
spec 843 109 844
spec 836 775 845
mp 97 846 249
= 109 775
= 6 1
imp 849 128
spec 65 109 249
spec 850 775 851
= 1 739
spec 15 1 249
spec 14 147 854
refl 775
law 856
subst 853 775 148 855 857
= 739 1
+ 1 0
s 860
= 805 109
add0 1
law 863
refl 861
law 865
subst 862 860 1 864 866
addS 1 0
law 868
subst 859 861 109 867 869
subst 853 775 109 870 857
subst 849 775 148 855 871
subst 849 148 775 858 872
mp 848 852 873
mp 830 847 874
mp 758 826 875
mp 743 754 876
intro 877
gen 878
gen 879
mp 135 736 880
intro 881
spec 114 1 249
mp 108 883 249
= 547 67
imp 885 44
all 886
imp 887 44
spec 886 1 249
+ 542 5
= 890 1
= 1 67
+ 168 17
= 1 893
refl 82
law 895
subst 894 82 17 249 896
refl 17
law 898
subst 892 17 82 897 899
= 890 353
= 1 17
refl 5
law 903
subst 902 5 109 249 904
+ 1 67
+ 147 906
+ 67 109
+ 168 6
= 1 909
= 909 1
+ 67 148
+ 168 797
= 913 1
+ 147 68
+ 147 744
= 916 148
+ 1 168
= 353 918
spec 15 67 249
spec 919 1 920
refl 915
law 922
subst 917 68 906 921 923
+ 168 148
+ 147 353
= 925 926
+ 215 8
+ 5 554
= 928 929
all 930
spec 29 67 249
spec 931 147 932
spec 927 1 933
subst 914 915 907 924 934
= 909 353
refl 908
law 937
subst 936 109 148 872 938
subst 911 912 907 935 939
subst 910 908 907 940 938
+ 147 67
+ 942 1
+ 147 168
+ 944 5
= 945 1
+ 944 1
= 947 926
+ 797 1
+ 147 8
= 949 950
all 951
spec 23 147 249
spec 952 67 953
spec 948 1 954
subst 946 915 907 924 955
= 890 13
= 542 1
spec 919 147 920
= 1 776
= 776 1
+ 67 0
s 962
+ 168 0
s 964
= 965 109
add0 67
law 967
refl 963
law 969
subst 966 962 67 968 970
addS 67 0
law 972
subst 961 963 300 971 973
refl 763
law 975
subst 960 763 300 974 976
subst 958 763 942 959 977
refl 301
law 979
subst 957 300 942 978 980
subst 891 943 907 956 981
subst 891 907 908 941 982
subst 901 109 5 905 983
subst 891 82 17 900 984
mp 302 889 985
intro 986
mp 888 249 987
intro 988
gen 989
mp 112 884 990
intro 991
dne 992
mp 305 249 993
intro 994
= 67 1
= 67 68
subst 707 1 0 249 726
= 1 962
add0 17
law 1000
refl 806
law 1002
subst 999 806 17 1001 1003
subst 997 0 1 998 1004
subst 996 25 5 249 1005
mp 32 249 1006
intro 1007
dne 1008
mp 305 249 1009
intro 1010
mp 108 995 1011
intro 1012
dne 1013
mp 305 249 1014
intro 1015
gen 1016
mp 62 249 1017
intro 1018
dne 1019
intro 1020
intro 1021
gen 1022
gen 1023
mp 132 882 1024
intro 1025
= 8 92
imp 1027 44
all 1028
imp 1029 44
imp 143 1030
all 1031
imp 122 1032
all 1033
imp 52 44
= 8 0
imp 1036 44
all 1037
imp 1038 44
imp 1035 1039
all 1040
ind 122
mp 52 249 317
intro 1043
dne 1044
intro 1045
gen 1046
mp 1041 1042 1047
= 25 300
imp 1049 44
all 1050
imp 1051 44
= 8 542
imp 1053 44
all 1054
imp 1055 44
spec 99 1 249
spec 98 17 1057
imp 357 44
= 8 168
imp 1060 44
all 1061
imp 1062 44
imp 1059 1063
spec 1064 1 249
= 547 6
imp 1066 44
all 1067
imp 1068 44
imp 357 1069
spec 99 17 249
spec 1070 1 1071
mp 76 1072 249
subst 551 109 5 905 1073
mp 305 249 1074
intro 1075
mp 711 1065 1076
mp 715 1058 1077
subst 1056 109 5 905 1078
mp 1052 249 1079
intro 1080
gen 1081
mp 112 884 1082
intro 1083
dne 1084
mp 1030 249 1085
intro 1086
= 8 300
imp 1088 44
all 1089
imp 1090 44
spec 52 6 249
subst 1091 0 1 998 1092
mp 1030 249 1093
intro 1094
mp 108 1087 1095
intro 1096
dne 1097
intro 1098
gen 1099
intro 1100
gen 1101
mp 1034 1048 1102
mp 123 1026 1103
intro 1104
= 109 0
imp 1106 44
= 6 109
imp 1108 44
all 1109
imp 1110 44
imp 1107 1111
imp 114 1112
all 1113
= 0 0
imp 1115 44
= 0 109
imp 1117 44
all 1118
imp 1119 44
imp 1116 1120
ind 114
refl 0
law 1123
mp 1115 249 1124
intro 1125
dne 1126
intro 1127
mp 1121 1122 1128
= 109 109
spec 1109 1 249
refl 109
law 1132
mp 1130 1131 1133
intro 1134
intro 1135
intro 1136
gen 1137
mp 1114 1129 1138
mp 115 1105 1139
intro 1140
nz 1
law 1142
+ 5 109
= 1144 804
+ 1 6
= 1146 860
= 6 0
imp 1147 1148
+ 1 92
= 1150 13
= 92 5
imp 1151 1152
all 1153
spec 41 109 249
spec 1154 0 1155
spec 1149 5 1156
+ 17 6
= 1158 1
+ 92 5
= 1160 1
= 1 806
refl 804
law 1163
subst 1162 804 5 810 1164
subst 1161 5 804 1165 249
+ 147 13
= 1 1160
+ 147 17
+ 1169 5
= 1170 1
+ 147 18
= 1172 148
spec 800 1 801
refl 950
law 1175
subst 1173 8 13 1174 1176
+ 1169 1
+ 147 25
= 1178 1179
spec 952 5 953
spec 1180 1 1181
subst 1171 950 1167 1177 1182
= 1160 13
refl 7
law 1185
subst 1184 6 797 820 1186
subst 1161 949 1167 1183 1187
subst 1168 7 1167 1188 1186
+ 5 148
+ 17 797
= 1191 1
+ 17 148
= 1193 1179
+ 67 8
+ 5 68
= 1195 1196
all 1197
spec 29 5 249
spec 1198 147 1199
spec 1194 1 1200
subst 1192 950 1167 1177 1201
= 1158 25
refl 1144
law 1204
subst 1203 109 148 872 1205
subst 1159 1190 1167 1202 1206
subst 1159 1167 7 1189 1207
subst 1159 7 804 1166 1208
mp 1145 1157 1209
mp 1106 1143 1210
mp 44 249 1211
intro 1212
gen 1213
mp 103 249 1214
intro 1215
dne 1216
intro 1217
gen 1218
mp 106 1141 1219
intro 1220
spec 832 1 249
+ 300 5
= 1223 109
= 1 82
refl 25
law 1226
subst 1225 25 5 249 1227
subst 902 5 25 1228 904
= 1223 1
+ 147 37
s 25
s 82
= 1 1233
= 1233 1
+ 37 147
+ 5 67
+ 1237 147
= 1238 1
+ 1 1169
= 1190 950
spec 29 1 249
spec 28 147 1242
spec 1241 17 1243
+ 1 737
+ 5 763
= 1246 8
= 68 906
spec 15 17 249
spec 1248 147 1249
refl 1245
law 1251
subst 1247 737 1169 1250 1252
+ 1237 1
= 1254 1196
spec 23 1 249
spec 22 17 1256
spec 1255 147 1257
subst 1239 1245 1240 1253 1258
subst 1239 1240 1231 1244 1259
s 37
= 1 1238
+ 37 0
s 1263
+ 1237 0
s 1265
= 1266 109
add0 37
law 1268
refl 1264
law 1270
subst 1267 1263 37 1269 1271
addS 37 0
law 1273
subst 1239 1264 1261 1272 1274
refl 1236
law 1276
subst 1262 1236 1261 1275 1277
= 1233 109
spec 1248 1 1249
refl 1232
law 1281
subst 1279 25 37 1280 1282
subst 1235 1261 1236 1278 1283
subst 1235 1236 1231 1260 1284
subst 1234 1232 1231 1285 1282
+ 942 5
= 1287 1
+ 147 82
= 1289 148
refl 1179
law 1291
subst 1290 25 37 1280 1292
= 943 915
spec 952 17 953
spec 1294 1 1295
subst 1288 1179 1231 1293 1296
= 1223 13
= 300 1
= 1 763
= 763 1
= 963 109
refl 807
law 1303
subst 1302 806 17 1001 1304
addS 17 0
law 1306
subst 1301 807 92 1305 1307
refl 737
law 1309
subst 1300 737 92 1308 1310
subst 1299 737 1169 1250 1311
refl 93
law 1313
subst 1298 92 1169 1312 1314
subst 1230 1178 1231 1297 1315
subst 1230 1231 1232 1286 1316
subst 1224 25 5 1229 1317
mp 94 1222 1318
intro 1319
mp 834 249 1320
intro 1321
gen 1322
mp 62 249 1323
intro 1324
dne 1325
intro 1326
gen 1327
gen 1328
mp 100 1221 1329
intro 1330
= 353 67
imp 1332 44
all 1333
imp 1334 44
spec 1333 1 249
+ 68 5
= 1337 18
= 745 68
= 744 67
imp 1339 1340
+ 215 17
+ 1342 1
= 1343 8
= 1342 5
imp 1344 1345
all 1346
spec 35 68 249
spec 1347 17 1348
spec 1341 5 1349
+ 744 17
= 1351 1
+ 1 1237
+ 893 5
= 1 1354
= 1354 1
+ 17 168
+ 1357 5
= 1358 1
+ 5 906
spec 1198 1 1199
spec 27 67 1361
+ 17 744
= 1363 25
refl 1196
law 1365
subst 1364 68 906 921 1366
+ 1357 1
+ 17 353
= 1368 1369
= 83 1195
all 1371
spec 23 5 249
spec 1372 67 1373
spec 1370 1 1374
subst 1359 1196 1360 1367 1375
subst 1359 1360 1353 1362 1376
= 1354 13
spec 919 5 920
refl 83
law 1380
subst 1378 82 1237 1379 1381
subst 1356 1254 1353 1377 1382
subst 1355 83 1353 1383 1381
+ 906 5
+ 5 168
+ 1386 17
= 1387 1
+ 1 82
+ 5 893
= 1390 8
refl 1389
law 1392
subst 1391 82 1237 1379 1393
+ 1386 1
+ 5 353
= 1395 1396
spec 22 67 1256
spec 1397 5 1398
subst 1388 1389 1353 1394 1399
= 1351 37
refl 1337
law 1402
subst 1401 68 906 921 1403
subst 1352 1385 1353 1400 1404
subst 1352 1353 83 1384 1405
subst 1352 83 18 249 1406
mp 1338 1350 1407
mp 69 1336 1408
intro 1409
mp 1335 249 1410
intro 1411
gen 1412
mp 86 249 1413
intro 1414
dne 1415
intro 1416
gen 1417
gen 1418
gen 1419
mp 91 1331 1420
intro 1421
= 554 67
imp 1423 44
all 1424
imp 1425 44
+ 168 8
= 1427 17
spec 1424 8 249
+ 215 18
= 1430 1
= 1 744
refl 68
law 1433
subst 1432 68 17 249 1434
subst 892 17 68 1435 899
= 1430 13
= 1 168
= 1 1342
refl 744
law 1440
subst 1439 744 67 249 1441
refl 67
law 1443
subst 1438 67 744 1442 1444
+ 1 1386
+ 1342 5
= 1 1447
= 1447 1
+ 17 215
+ 1450 5
= 1451 1
+ 5 918
spec 27 168 1361
+ 215 5
+ 17 1455
= 1456 25
+ 1 215
= 554 1458
spec 15 168 249
spec 1459 1 1460
refl 1396
law 1462
subst 1457 353 918 1461 1463
+ 1450 1
+ 17 554
= 1465 1466
spec 1372 168 1373
spec 1467 1 1468
subst 1452 1396 1453 1464 1469
subst 1452 1453 1446 1454 1470
= 1447 13
spec 1459 5 1460
refl 745
law 1474
subst 1472 744 1386 1473 1475
subst 1449 1395 1446 1471 1476
subst 1448 745 1446 1477 1475
+ 168 13
+ 5 17
+ 215 1480
= 1481 1
+ 1 744
+ 5 1342
= 1484 8
refl 1483
law 1486
subst 1485 744 1386 1473 1487
+ 175 8
+ 175 1
+ 5 1490
= 1489 1491
all 1492
spec 29 168 249
spec 1493 1 1494
spec 930 5 1495
subst 1482 1483 1446 1488 1496
= 1430 554
refl 1427
law 1499
subst 1498 8 13 1174 1500
subst 1431 1479 1446 1497 1501
subst 1431 1446 745 1478 1502
subst 1437 744 67 1445 1503
subst 1431 68 17 1436 1504
mp 1428 1429 1505
intro 1506
mp 1426 249 1507
intro 1508
gen 1509
mp 71 249 1510
intro 1511
dne 1512
mp 526 249 1513
intro 1514
gen 1515
mp 71 249 1516
intro 1517
dne 1518
intro 1519
intro 1520
gen 1521
gen 1522
gen 1523
mp 81 1422 1524
intro 1525
= 804 1
spec 61 0 249
= 806 1
subst 1529 5 1 249 810
mp 1527 1528 1530
intro 1531
intro 1532
gen 1533
gen 1534
mp 66 1526 1535
intro 1536
= 775 109
spec 55 147 249
= 1 6
subst 1540 109 148 872 1133
subst 859 148 109 1541 855
mp 1538 1539 1542
intro 1543
gen 1544
mp 58 1537 1545
intro 1546
spec 50 1 249
spec 3 1 249
mp 3 1548 1549
intro 1550
gen 1551
mp 53 1547 1552
intro 1553
= 860 1
spec 45 0 249
mp 1555 1556 864
intro 1557
gen 1558
mp 48 1554 1559
intro 1560
= 68 25
= 67 17
imp 1562 1563
= 353 8
= 168 5
imp 1565 1566
all 1567
spec 35 17 249
spec 1568 5 1569
spec 1564 1 1570
= 82 1
= 1237 1
spec 14 5 854
subst 1573 13 8 1574 249
subst 1572 37 8 1575 1280
mp 31 1571 1576
intro 1577
gen 1578
gen 1579
gen 1580
mp 42 1561 1581
intro 1582
+ 17 109
= 1584 1144
imp 1585 32
imp 33 1586
all 1587
= 804 860
imp 1589 59
ind 33
subst 1529 860 1 864 249
subst 721 804 1 1592 1165
intro 1593
mp 1590 1591 1594
= 1232 9
inj 25 8
law 1597
+ 67 6
= 1599 1
addS 5 1
law 1601
subst 1600 1144 9 1602 249
= 1 1599
addS 17 1
law 1605
refl 1584
law 1607
subst 1604 1584 1232 1606 1608
subst 1235 1584 9 1603 1609
mp 1596 1598 1610
mp 31 249 1611
intro 1612
intro 1613
gen 1614
mp 1588 1595 1615
gen 1616
gen 1617
mp 36 1583 1618
intro 1619
+ 67 18
= 1621 1
+ 67 17
+ 1623 5
= 1624 1
+ 1480 1
+ 17 67
+ 1627 1
+ 17 68
= 1628 1629
spec 1372 17 1373
spec 1630 1 1631
= 1624 13
spec 1248 5 1249
refl 19
law 1635
subst 1633 18 1480 1634 1636
subst 1625 1626 26 1632 1637
= 1 1624
+ 1623 1
+ 67 25
= 1640 1641
= 745 1427
all 1643
spec 23 17 249
spec 1644 5 1645
spec 1642 1 1646
subst 1639 19 20 1647 1636
subst 1622 19 26 1638 1648
gen 1649
gen 1650
gen 1651
mp 30 1620 1652
intro 1653
+ 18 109
+ 17 1144
= 1655 1656
imp 21 1657
all 1658
+ 8 0
+ 5 860
= 1660 1661
ind 21
+ 18 0
= 1664 1
= 18 25
= 1 804
refl 860
law 1668
subst 1667 860 1 864 1669
refl 8
law 1671
subst 1666 1 860 1670 1672
add0 8
law 1674
subst 1665 8 1661 1673 1675
mp 1662 1663 1676
+ 1623 6
= 1678 1
s 19
s 1624
= 1681 1
s 20
s 1621
= 1684 1
+ 17 9
s 18
+ 67 1687
= 1688 68
= 1 1158
subst 1690 1144 9 1602 1205
refl 1686
law 1692
subst 1689 9 1144 1691 1693
= 1 1688
addS 17 8
law 1696
subst 1695 1686 1683 1697 1693
subst 1685 1686 1656 1694 1698
= 1681 109
refl 1680
law 1701
subst 1700 19 20 249 1702
subst 1682 1683 1656 1699 1703
addS 18 1
law 1705
subst 1679 1680 1656 1704 1706
intro 1707
gen 1708
mp 1659 1677 1709
gen 1710
gen 1711
mp 24 1654 1712
intro 1713
+ 109 5
= 1144 1715
imp 14 1716
all 1717
= 860 2
ind 14
+ 0 5
= 1 1721
refl 2
law 1723
subst 1722 2 1 1549 1724
subst 1527 1 2 1725 864
mp 1719 1720 1726
= 1687 1
s 13
+ 6 17
= 1 1730
spec 11 1 249
spec 10 5 1732
refl 1715
law 1734
subst 1731 1715 1729 1733 1735
= 1687 109
refl 9
law 1738
subst 1737 8 13 249 1739
subst 1728 1729 1715 1736 1740
subst 1159 9 1715 1741 1602
intro 1742
gen 1743
mp 1718 1727 1744
gen 1745
mp 16 1714 1746
intro 1747
+ 6 109
s 1144
= 1749 1750
imp 10 1751
all 1752
+ 109 0
= 1754 861
ind 10
+ 6 0
= 1757 1
subst 1108 1 860 1670 1133
add0 109
law 1760
subst 1758 109 861 1759 1761
mp 1755 1756 1762
+ 92 6
= 1764 1
s 7
s 1160
= 1767 1
s 9
s 1687
= 1770 109
refl 1769
law 1772
subst 1771 9 1144 1691 1773
= 1767 109
refl 1766
law 1776
subst 1775 7 9 249 1777
subst 1768 1769 1750 1774 1778
addS 6 1
law 1780
subst 1765 1766 1750 1779 1781
intro 1782
gen 1783
mp 1753 1763 1784
gen 1785
mp 12 1748 1786
intro 1787
+ 0 109
= 1789 109
imp 3 1790
all 1791
+ 0 0
= 1793 0
ind 3
add0 0
law 1796
mp 1794 1795 1797
+ 0 6
= 1799 1
s 2
s 1721
= 1802 109
refl 1801
law 1804
subst 1803 2 1 249 1805
addS 0 1
law 1807
subst 1800 1801 109 1806 1808
intro 1809
gen 1810
mp 1792 1798 1811
mp 4 1788 1812"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = n1)) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0)))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ ((n4 * n4) = ((n0 * (n5 * n5)) + (Nat.succ 0))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))))) :=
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
