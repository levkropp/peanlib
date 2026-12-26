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
  peanis_table% "v n1
* 0 0
v n2
v n0
* 3 3
* 2 4
z
s 6
+ 5 7
= 1 8
* 6 6
+ 1 10
* 2 6
* 6 3
+ 12 13
* 14 3
* 2 3
+ 10 16
* 17 6
+ 15 18
+ 11 19
+ 20 6
* 6 0
* 0 6
+ 22 23
* 17 3
* 14 6
+ 25 26
+ 24 27
+ 28 7
= 21 29
* 0 3
+ 31 10
* 3 6
+ 22 33
+ 32 34
+ 35 6
+ 13 23
* 3 0
+ 38 10
+ 37 39
+ 40 6
= 36 41
+ 16 10
* 43 6
+ 13 12
* 45 3
+ 44 46
+ 11 47
+ 48 6
* 45 6
* 43 3
+ 50 51
+ 24 52
+ 53 7
= 49 54
+ 23 13
+ 56 39
+ 57 6
+ 10 31
+ 59 34
+ 60 6
= 58 61
bot
imp 62 63
imp 55 64
imp 65 63
imp 66 63
imp 42 67
imp 68 63
imp 69 63
imp 30 70
imp 71 63
imp 9 72
all 73
all 74
all 75"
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
* 0 1
= 42 0
all 43
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 56 1
* 17 46
= 63 64
all 65
all 66
all 67
v n5
+ 69 17
v n4
v n3
+ 71 72
= 70 73
+ 72 1
= 75 18
+ 69 1
+ 71 5
= 77 78
imp 76 79
imp 74 80
all 81
all 82
all 83
all 84
all 85
all 86
* 5 5
* 0 0
+ 88 89
* 1 1
+ 91 89
* 0 92
* 1 0
+ 42 94
* 17 95
+ 93 96
+ 90 97
+ 98 0
* 0 5
* 5 0
+ 100 101
* 17 92
* 0 95
+ 103 104
+ 102 105
s 0
+ 106 107
= 99 108
+ 46 89
+ 100 94
+ 110 111
+ 112 0
+ 42 101
+ 51 89
+ 114 115
+ 116 0
= 113 117
+ 57 89
* 119 0
* 17 0
+ 42 121
* 122 1
+ 120 123
+ 90 124
+ 125 0
* 122 0
* 119 1
+ 127 128
+ 102 129
+ 130 107
= 126 131
+ 101 42
+ 133 115
+ 134 0
+ 89 46
+ 136 111
+ 137 0
= 135 138
bot
imp 139 140
imp 132 141
imp 142 140
imp 143 140
imp 118 144
imp 145 140
+ 121 42
* 147 1
+ 89 57
* 149 0
+ 148 150
+ 90 151
+ 152 0
* 149 1
* 147 0
+ 154 155
+ 102 156
+ 157 107
= 153 158
hyp
+ 152 106
+ 157 98
= 161 162
* 17 17
+ 164 89
* 72 0
+ 166 100
* 167 5
* 72 5
+ 89 169
* 170 0
+ 168 171
+ 165 172
* 0 17
+ 174 121
* 72 90
* 0 102
+ 176 177
+ 175 178
+ 173 179
* 170 5
* 167 0
+ 181 182
+ 175 183
* 0 90
* 72 102
+ 185 186
+ 165 187
+ 184 188
= 180 189
+ 188 1
+ 179 107
= 191 192
+ 173 1
+ 184 107
= 194 195
imp 193 196
imp 190 197
* 72 72
+ 199 89
* 71 0
+ 201 174
* 202 17
* 71 17
+ 89 204
* 205 0
+ 203 206
+ 200 207
* 0 72
+ 209 166
* 71 165
* 0 175
+ 211 212
+ 210 213
+ 208 214
* 205 17
* 202 0
+ 216 217
+ 210 218
* 0 165
* 71 175
+ 220 221
+ 200 222
+ 219 223
= 215 224
+ 223 1
+ 214 5
= 226 227
+ 208 1
+ 219 5
= 229 230
imp 228 231
imp 225 232
all 233
* 71 71
+ 235 89
* 69 0
+ 237 209
* 238 72
* 69 72
+ 89 240
* 241 0
+ 239 242
+ 236 243
+ 244 17
* 0 71
+ 246 201
* 241 72
* 238 0
+ 248 249
+ 247 250
* 0 200
* 69 210
+ 252 253
+ 236 254
+ 251 255
= 245 256
+ 255 1
= 258 18
+ 244 1
+ 251 5
= 260 261
imp 259 262
imp 257 263
all 264
all 265
* 69 69
+ 267 89
v n6
* 269 0
+ 270 246
* 271 71
* 269 71
+ 89 273
* 274 0
+ 272 275
+ 268 276
+ 277 17
* 0 69
+ 279 237
* 274 71
* 271 0
+ 281 282
+ 280 283
+ 284 72
= 278 285
+ 277 1
+ 284 5
= 287 288
imp 76 289
imp 286 290
all 291
all 292
all 293
* 269 269
+ 295 89
v n7
* 297 0
+ 298 279
* 299 69
* 297 69
+ 89 301
* 302 0
+ 300 303
+ 296 304
+ 305 17
= 306 73
+ 305 1
= 308 78
imp 76 309
imp 307 310
all 311
all 312
all 313
all 314
spec 86 152 160
spec 315 157 316
spec 294 98 317
spec 266 106 318
spec 234 107 319
spec 198 0 320
= 180 1
* 1 17
* 1 323
+ 324 88
= 1 189
= 189 1
+ 324 98
* 5 72
* 5 329
+ 330 188
+ 330 1
= 331 332
= 188 1
+ 88 0
add0 88
law 336
+ 88 97
+ 164 187
+ 164 1
= 339 340
= 187 1
+ 0 0
add0 0
law 344
+ 0 96
+ 0 186
= 347 2
= 186 1
mul0 17
law 350
* 72 1
= 186 352
= 102 1
+ 0 94
+ 0 101
= 356 2
mul0 1
law 358
refl 355
law 360
subst 357 94 0 359 361
+ 1 101
= 102 363
spec 43 1 160
refl 95
law 366
subst 364 42 0 365 367
subst 354 355 343 362 368
subst 354 343 0 345 369
refl 96
law 371
subst 353 95 0 370 372
subst 349 121 0 351 373
refl 346
law 375
subst 348 96 0 374 376
+ 1 186
= 187 378
= 185 1
* 0 91
spec 43 91 160
= 185 42
= 90 1
+ 91 0
add0 91
law 386
+ 88 1
= 90 388
mul0 0
law 390
refl 92
law 392
subst 389 89 0 391 393
subst 384 385 91 387 394
refl 93
law 396
subst 383 92 91 395 397
subst 380 381 0 382 398
refl 97
law 400
subst 379 93 0 399 401
subst 342 346 343 377 402
subst 342 343 0 345 403
refl 338
law 405
subst 341 97 0 404 406
+ 1 187
= 188 408
= 165 1
= 165 340
refl 90
law 412
subst 411 89 0 391 413
subst 410 335 88 337 414
refl 98
law 416
subst 409 90 88 415 417
subst 334 338 335 407 418
subst 334 335 88 337 419
refl 328
law 421
subst 333 98 88 420 422
+ 1 188
= 189 424
= 184 1
+ 0 324
spec 3 324 160
+ 0 156
+ 0 183
= 430 2
= 183 1
+ 324 0
add0 324
law 434
+ 324 155
+ 330 182
= 437 332
= 182 1
= 182 94
= 167 1
+ 0 42
+ 0 100
= 443 2
refl 442
law 445
subst 444 42 0 365 446
+ 1 100
= 167 448
refl 147
law 450
subst 449 121 0 351 451
subst 441 442 343 447 452
subst 441 343 0 345 453
refl 155
law 455
subst 440 147 0 454 456
subst 439 89 0 391 457
refl 436
law 459
subst 438 155 0 458 460
+ 1 182
= 183 462
= 181 1
* 323 1
* 329 5
= 466 1
* 1 57
* 5 169
= 469 46
* 1 72
= 352 471
spec 53 17 160
spec 472 1 473
refl 468
law 475
subst 470 57 323 474 476
* 329 1
* 5 352
= 478 479
spec 67 1 160
spec 66 17 481
spec 480 1 482
subst 467 468 324 477 483
= 181 51
= 170 1
+ 0 323
spec 3 323 160
+ 0 57
+ 0 169
= 490 2
refl 489
law 492
subst 491 57 323 474 493
+ 1 169
= 170 495
refl 149
law 497
subst 496 89 0 391 498
subst 486 489 487 494 499
subst 486 487 323 488 500
refl 154
law 502
subst 485 149 323 501 503
subst 464 465 324 484 504
refl 156
law 506
subst 463 154 324 505 507
subst 432 436 433 461 508
subst 432 433 324 435 509
refl 429
law 511
subst 431 156 324 510 512
+ 1 183
= 184 514
= 175 1
+ 0 121
= 517 2
mul0 5
law 519
refl 356
law 521
subst 518 101 0 520 522
+ 1 121
= 175 524
spec 43 5 160
refl 102
law 527
subst 525 100 0 526 528
subst 516 356 343 523 529
subst 516 343 0 345 530
refl 157
law 532
subst 515 102 0 531 533
subst 426 429 427 513 534
subst 426 427 324 428 535
refl 162
law 537
subst 425 157 324 536 538
subst 327 328 325 423 539
subst 326 162 325 540 538
+ 88 324
+ 1 164
= 340 543
spec 15 88 160
spec 544 324 545
+ 88 106
+ 164 179
= 548 340
= 179 1
+ 0 105
+ 0 178
= 552 2
= 178 1
+ 324 104
+ 330 177
= 556 332
= 177 1
= 177 42
refl 104
law 560
subst 559 95 0 370 561
subst 558 89 0 391 562
refl 555
law 564
subst 557 104 0 563 565
+ 1 177
= 178 567
= 176 1
* 17 91
* 72 88
= 571 1
* 57 1
* 169 5
= 574 51
refl 573
law 576
subst 575 57 323 474 577
= 1 574
* 169 1
* 72 46
= 580 581
* 71 5
* 583 1
* 71 46
= 584 585
all 586
spec 67 17 160
spec 587 1 588
spec 582 1 589
subst 579 573 570 590 577
subst 572 573 465 578 591
subst 572 465 468 483 592
subst 572 468 324 477 593
= 176 352
refl 103
law 596
subst 595 92 91 395 597
subst 569 570 324 594 598
refl 105
law 600
subst 568 103 324 599 601
subst 554 555 433 566 602
subst 554 433 324 435 603
refl 551
law 605
subst 553 105 324 604 606
+ 1 178
= 179 608
refl 106
law 610
subst 609 102 0 531 611
subst 550 551 427 607 612
subst 550 427 324 428 613
refl 547
law 615
subst 549 106 324 614 616
+ 1 179
= 180 618
= 173 1
+ 88 151
+ 164 172
= 622 340
= 172 1
+ 0 150
+ 0 171
= 626 2
= 171 1
* 323 0
mul0 323
law 630
= 171 94
refl 150
law 633
subst 632 149 323 501 634
subst 628 629 0 631 635
refl 625
law 637
subst 627 150 0 636 638
+ 1 171
= 172 640
= 168 1
= 168 51
refl 148
law 644
subst 643 147 0 454 645
subst 642 42 0 365 646
refl 151
law 648
subst 641 148 0 647 649
subst 624 625 343 639 650
subst 624 343 0 345 651
refl 621
law 653
subst 623 151 0 652 654
+ 1 172
= 173 656
refl 152
law 658
subst 657 90 88 415 659
subst 620 621 335 655 660
subst 620 335 88 337 661
refl 161
law 663
subst 619 152 88 662 664
subst 322 547 542 617 665
subst 322 542 325 546 666
subst 322 325 162 541 667
mp 163 321 668
mp 109 669 160
mp 159 160 670
+ 56 89
+ 174 101
+ 672 673
+ 674 0
= 675 1
+ 100 121
* 5 17
+ 678 89
+ 677 679
+ 680 0
= 1 681
= 681 1
+ 51 0
add0 51
law 685
+ 1 0
= 681 687
= 680 1
+ 0 51
spec 3 51 160
+ 0 115
+ 0 679
= 693 2
= 679 1
+ 678 1
= 679 696
refl 115
law 698
subst 697 89 0 391 699
subst 695 684 51 686 700
refl 692
law 702
subst 694 115 51 701 703
+ 1 679
= 680 705
= 677 1
= 677 524
refl 114
law 709
subst 708 42 0 365 710
subst 707 356 343 523 711
subst 707 343 0 345 712
refl 116
law 714
subst 706 114 0 713 715
subst 689 692 690 704 716
subst 689 690 51 691 717
refl 117
law 719
subst 688 116 51 718 720
subst 683 684 51 686 721
subst 682 117 51 722 720
= 675 687
= 674 1
+ 51 111
+ 678 673
= 727 696
= 673 1
= 673 363
refl 111
law 731
subst 730 100 0 526 732
subst 729 355 343 362 733
subst 729 343 0 345 734
refl 726
law 736
subst 728 111 0 735 737
+ 1 673
= 674 739
= 672 1
+ 1 89
= 672 742
= 57 323
spec 53 5 160
spec 744 1 745
refl 110
law 747
subst 743 46 51 746 748
subst 741 115 684 700 749
subst 741 684 51 686 750
refl 112
law 752
subst 740 110 51 751 753
subst 725 726 684 738 754
subst 725 684 51 686 755
refl 113
law 757
subst 724 112 51 756 758
subst 676 684 51 686 759
subst 676 51 117 723 760
mp 118 160 761
+ 125 106
+ 130 98
= 763 764
+ 169 89
* 766 0
+ 100 166
* 768 5
+ 767 769
+ 165 770
+ 771 179
* 768 0
* 766 5
+ 773 774
+ 175 775
+ 776 188
= 772 777
+ 771 1
+ 776 107
= 779 780
imp 193 781
imp 778 782
+ 204 89
* 784 0
+ 174 201
* 786 17
+ 785 787
+ 200 788
+ 789 214
* 786 0
* 784 17
+ 791 792
+ 210 793
+ 794 223
= 790 795
+ 789 1
+ 794 5
= 797 798
imp 228 799
imp 796 800
all 801
+ 240 89
* 803 0
+ 209 237
* 805 72
+ 804 806
+ 236 807
+ 808 17
* 805 0
* 803 72
+ 810 811
+ 247 812
+ 813 255
= 809 814
+ 808 1
+ 813 5
= 816 817
imp 259 818
imp 815 819
all 820
all 821
+ 273 89
* 823 0
+ 246 270
* 825 71
+ 824 826
+ 268 827
+ 828 17
* 825 0
* 823 71
+ 830 831
+ 280 832
+ 833 72
= 829 834
+ 828 1
+ 833 5
= 836 837
imp 76 838
imp 835 839
all 840
all 841
all 842
+ 301 89
* 844 0
+ 279 298
* 846 69
+ 845 847
+ 296 848
+ 849 17
= 850 73
+ 849 1
= 852 78
imp 76 853
imp 851 854
all 855
all 856
all 857
all 858
spec 86 125 160
spec 859 130 860
spec 843 98 861
spec 822 106 862
spec 802 107 863
spec 783 0 864
= 772 1
= 1 777
= 777 1
= 777 424
= 776 1
+ 0 129
+ 0 775
= 872 2
= 775 1
+ 0 128
+ 0 774
= 876 2
= 774 1
= 774 51
= 766 1
+ 323 0
add0 323
law 882
+ 323 89
+ 329 89
+ 329 1
= 885 886
refl 884
law 888
subst 887 89 0 391 889
= 766 742
refl 119
law 892
subst 891 57 323 474 893
subst 880 884 881 890 894
subst 880 881 323 883 895
refl 128
law 897
subst 879 119 323 896 898
subst 878 465 324 484 899
refl 875
law 901
subst 877 128 324 900 902
+ 1 774
= 775 904
= 773 1
= 773 94
= 768 1
+ 0 166
= 909 2
refl 517
law 911
subst 910 121 0 351 912
+ 1 166
= 768 914
refl 122
law 916
subst 915 42 0 365 917
subst 908 517 343 913 918
subst 908 343 0 345 919
refl 127
law 921
subst 907 122 0 920 922
subst 906 89 0 391 923
refl 129
law 925
subst 905 127 0 924 926
subst 874 875 427 903 927
subst 874 427 324 428 928
refl 871
law 930
subst 873 129 324 929 931
+ 1 775
= 776 933
refl 130
law 935
subst 934 102 0 531 936
subst 870 871 427 932 937
subst 870 427 324 428 938
refl 764
law 940
subst 869 130 324 939 941
subst 868 328 325 423 942
subst 867 764 325 943 941
= 772 618
= 771 1
+ 88 124
+ 164 770
= 948 340
= 770 1
+ 0 123
+ 0 769
= 952 2
= 769 1
= 769 51
refl 123
law 956
subst 955 122 0 920 957
subst 954 42 0 365 958
refl 951
law 960
subst 953 123 0 959 961
+ 1 769
= 770 963
= 767 1
= 767 94
refl 120
law 967
subst 966 119 323 896 968
subst 965 629 0 631 969
refl 124
law 971
subst 964 120 0 970 972
subst 950 951 343 962 973
subst 950 343 0 345 974
refl 947
law 976
subst 949 124 0 975 977
+ 1 770
= 771 979
refl 125
law 981
subst 980 90 88 415 982
subst 946 947 335 978 983
subst 946 335 88 337 984
refl 763
law 986
subst 945 125 88 985 987
subst 866 547 542 617 988
subst 866 542 325 546 989
subst 866 325 764 944 990
mp 765 865 991
mp 109 992 160
mp 132 160 993
+ 121 100
+ 995 679
+ 996 0
= 997 1
+ 89 56
+ 999 673
+ 1000 0
= 1 1001
= 1001 1
= 1001 687
= 1000 1
= 1000 739
= 999 1
+ 0 46
+ 0 56
= 1009 2
refl 1008
law 1011
subst 1010 46 51 746 1012
+ 1 56
= 999 1014
refl 136
law 1016
subst 1015 89 0 391 1017
subst 1007 1008 690 1013 1018
subst 1007 690 51 691 1019
refl 137
law 1021
subst 1006 136 51 1020 1022
subst 1005 726 684 738 1023
subst 1005 684 51 686 1024
refl 138
law 1026
subst 1004 137 51 1025 1027
subst 1003 684 51 686 1028
subst 1002 138 51 1029 1027
= 997 687
= 996 1
= 996 705
= 995 1
= 995 448
refl 133
law 1036
subst 1035 101 0 520 1037
subst 1034 442 343 447 1038
subst 1034 343 0 345 1039
refl 134
law 1041
subst 1033 133 0 1040 1042
subst 1032 692 690 704 1043
subst 1032 690 51 691 1044
refl 135
law 1046
subst 1031 134 51 1045 1047
subst 998 684 51 686 1048
subst 998 51 138 1030 1049
mp 139 994 1050
intro 1051
mp 143 762 1052
intro 1053
mp 146 671 1054
intro 1055
intro 1056
+ 188 0
= 1058 1
= 164 1
+ 570 107
+ 571 107
= 1062 1
+ 107 324
= 1 192
= 192 1
+ 324 107
+ 1 330
= 332 1068
spec 15 324 160
spec 1069 107 1070
+ 1 107
= 192 1072
refl 108
law 1074
subst 1073 106 324 614 1075
subst 1066 1067 1064 1071 1076
subst 1065 108 1064 1077 1075
= 1062 1072
refl 1061
law 1080
subst 1079 570 324 594 1081
subst 1063 1067 1064 1071 1082
subst 1063 1064 108 1078 1083
subst 1060 1061 108 1084 160
= 1058 687
refl 99
law 1087
subst 1086 98 88 420 1088
subst 1059 335 88 337 1089
subst 1059 88 108 1085 1090
mp 109 1057 1091
intro 1092
gen 1093
gen 1094
gen 1095
intro 1096
+ 72 17
+ 77 1098
+ 78 1098
= 1099 1100
+ 269 5
+ 1102 1
+ 70 1
= 1103 1104
= 1102 70
imp 1105 1106
+ 297 17
+ 1108 1
= 1109 8
= 1108 5
imp 1110 1111
all 1112
spec 40 77 160
spec 1113 78 1114
spec 1107 1098 1115
mp 1101 1116 160
intro 1117
+ 1102 73
= 1119 1
+ 70 75
+ 269 72
+ 1122 78
= 1123 1
+ 73 18
+ 69 71
+ 1126 1098
= 1127 1
+ 72 71
+ 17 1129
+ 5 1130
+ 70 73
= 1 1132
= 1132 1
+ 5 71
+ 17 72
+ 1135 1136
+ 17 69
+ 1138 1129
= 1139 1
+ 71 1136
+ 5 1141
+ 69 1129
+ 17 1143
= 1144 25
= 1143 1
+ 17 73
+ 72 1126
= 1148 75
+ 1 69
= 77 1150
spec 15 71 160
spec 1151 72 1152
refl 1147
law 1154
subst 1149 73 1129 1153 1155
+ 69 75
+ 72 77
= 1157 1158
+ 269 8
+ 269 1
+ 5 1161
= 1160 1162
all 1163
spec 34 71 160
spec 1164 17 1165
spec 1159 72 1166
subst 1146 1147 1130 1156 1167
refl 1142
law 1169
subst 1145 1141 1130 1168 1170
+ 1138 1
+ 17 77
= 1172 1173
+ 72 5
+ 1175 1
+ 72 8
= 1176 1177
all 1178
spec 23 5 160
spec 1179 71 1180
spec 1174 1136 1181
subst 1140 1142 1131 1171 1182
+ 1135 1098
+ 1138 73
= 1185 1172
+ 71 1
+ 1 71
= 1187 1188
spec 15 72 160
spec 1189 17 1190
refl 1184
law 1192
subst 1186 1098 1136 1191 1193
+ 1 73
= 1132 1195
spec 1151 5 1152
refl 1100
law 1198
subst 1196 78 1135 1197 1199
subst 1134 1184 1137 1194 1200
subst 1134 1137 1131 1183 1201
subst 1133 1100 1131 1202 1199
+ 5 17
+ 1129 1204
+ 71 69
+ 1206 1136
= 1207 1
+ 17 71
+ 5 1209
+ 72 1210
+ 72 69
+ 17 1212
+ 71 1213
= 1214 1
+ 72 1209
+ 5 1216
+ 71 1212
+ 17 1218
= 1219 25
+ 71 75
+ 72 1187
= 1221 1222
+ 69 8
+ 5 77
= 1224 1225
all 1226
spec 34 72 160
spec 1227 17 1228
spec 1223 71 1229
refl 1217
law 1231
subst 1220 1216 1130 1230 1232
+ 71 25
+ 17 1187
= 1234 1235
spec 1227 5 1228
spec 1236 1209 1237
subst 1215 1217 1131 1233 1238
+ 71 1204
+ 72 1240
+ 69 1136
+ 71 1242
= 1243 1187
= 1242 1
+ 71 17
+ 5 1246
+ 69 72
+ 17 1248
= 1249 25
spec 1151 17 1152
refl 1247
law 1252
subst 1250 1246 1209 1251 1253
+ 69 25
= 1255 1173
spec 1164 5 1165
spec 1256 17 1257
subst 1245 1247 1210 1254 1258
refl 1241
law 1260
subst 1244 1240 1210 1259 1261
+ 1206 1
+ 71 77
= 1263 1264
+ 69 5
+ 1266 1
= 1267 1224
all 1268
spec 23 72 160
spec 1269 71 1270
spec 1265 1204 1271
subst 1208 1241 1211 1262 1272
subst 1208 1211 1131 1239 1273
+ 1129 18
+ 1206 1098
= 1276 1263
+ 1 72
= 75 1278
spec 15 17 160
spec 1279 5 1280
refl 1275
law 1282
subst 1277 18 1204 1281 1283
+ 1 1098
= 1127 1285
refl 1125
law 1287
subst 1286 73 1129 1153 1288
subst 1128 1275 1205 1284 1289
subst 1128 1205 1131 1274 1290
subst 1128 1131 1100 1203 1291
+ 1 78
= 1293 1127
= 1 1122
refl 70
law 1296
subst 1295 70 73 160 1297
+ 1126 1
= 1299 1127
= 1 78
refl 75
law 1302
subst 1301 75 18 160 1303
subst 1300 18 75 1304 1288
subst 1294 73 70 1298 1305
subst 1124 1125 1100 1292 1306
+ 1 1213
= 1 1123
+ 1138 1278
+ 72 269
+ 1311 1135
= 1312 1
+ 1 1212
+ 17 1314
+ 5 75
= 1177 1316
+ 71 8
+ 5 1187
= 1318 1319
all 1320
spec 34 17 160
spec 1321 1 1322
spec 1317 1212 1323
+ 69 1278
+ 17 1325
+ 269 1135
+ 72 1327
= 1328 75
= 1327 1
+ 1 1248
+ 269 71
+ 5 1332
= 1333 8
+ 1 269
= 1161 1335
spec 15 69 160
spec 1336 72 1337
refl 1331
law 1339
subst 1334 1248 1212 1338 1340
+ 297 8
+ 297 1
+ 5 1343
= 1342 1344
all 1345
spec 34 69 160
spec 1346 1 1347
spec 1163 72 1348
subst 1330 1331 1314 1341 1349
refl 1326
law 1351
subst 1329 1325 1314 1350 1352
+ 1311 1
+ 72 1161
= 1354 1355
+ 78 1
= 1357 1318
all 1358
spec 23 17 160
spec 1359 69 1360
spec 1356 1278 1361
subst 1313 1326 1315 1353 1362
subst 1313 1315 1308 1324 1363
+ 1138 75
+ 1311 78
= 1366 1354
spec 1189 1 1190
refl 1365
law 1369
subst 1367 75 1278 1368 1370
= 1123 1293
spec 1336 17 1337
refl 1121
law 1374
subst 1372 70 1138 1373 1375
subst 1124 1365 1310 1371 1376
subst 1124 1310 1308 1364 1377
subst 1309 1121 1308 1378 1375
+ 1150 1136
+ 5 269
+ 1381 1129
= 1382 1
+ 1 1242
+ 269 1129
+ 5 1385
= 1386 8
= 1385 1
+ 72 1332
= 1389 75
refl 1249
law 1391
subst 1390 1248 1212 1338 1392
+ 269 75
= 1394 1355
spec 1346 17 1347
spec 1395 72 1396
subst 1388 1249 1213 1393 1397
refl 1384
law 1399
subst 1387 1242 1213 1398 1400
+ 1381 1
= 1402 1162
spec 23 1 160
spec 22 69 1404
spec 1403 1136 1405
subst 1383 1384 1308 1401 1406
+ 1150 1098
+ 1381 73
= 1409 1402
refl 1408
law 1411
subst 1410 1098 1136 1191 1412
= 1119 1195
spec 1336 1 1337
refl 1099
law 1416
subst 1414 77 1150 1415 1417
subst 1120 1408 1380 1413 1418
subst 1120 1380 1308 1407 1419
subst 1120 1308 1121 1379 1420
subst 1120 1121 1100 1307 1421
mp 1101 1118 1422
intro 1423
intro 1424
gen 1425
gen 1426
gen 1427
gen 1428
gen 1429
gen 1430
mp 87 1097 1431
intro 1432
s 1
* 56 1434
* 5 1434
* 17 1436
= 1435 1437
imp 65 1438
all 1439
* 46 0
* 5 94
= 1441 1442
ind 65
* 56 0
= 1445 1
= 0 1
= 121 57
= 1 101
refl 94
law 1450
subst 1449 94 0 359 1451
refl 101
law 1453
subst 1448 0 94 1452 1454
= 1 121
subst 1456 101 0 520 1454
subst 1447 101 1442 1455 1457
mul0 46
law 1459
subst 1446 0 1442 1458 1460
mp 1443 1444 1461
* 72 17
* 1463 6
= 1464 1
+ 63 56
* 1463 5
+ 1467 1463
= 1468 1
+ 64 56
* 72 56
+ 1471 1463
= 1472 1
+ 46 5
* 17 1474
+ 56 17
* 72 1476
= 1477 352
* 17 6
= 1 1479
mulS 5 1
law 1481
refl 1436
law 1483
subst 1480 1436 1474 1482 1484
refl 1475
law 1486
subst 1478 1474 1436 1485 1487
= 1 1477
+ 56 1
* 72 1490
+ 1471 352
= 1491 1492
* 71 8
* 71 1
+ 583 1495
= 1494 1496
all 1497
spec 61 17 160
spec 1498 46 1499
spec 1493 5 1500
subst 1489 1475 1470 1501 1487
subst 1473 1475 1437 1488 1502
+ 1 1463
= 1468 1504
refl 1466
law 1506
subst 1505 63 64 160 1507
subst 1469 1470 1437 1503 1508
mulS 56 1
law 1510
subst 1465 1466 1437 1509 1511
intro 1512
gen 1513
mp 1440 1462 1514
gen 1515
gen 1516
mp 68 1433 1517
intro 1518
+ 5 1434
* 17 1520
* 17 1434
+ 56 1522
= 1521 1523
imp 59 1524
all 1525
* 5 687
+ 46 101
= 1527 1528
ind 59
+ 5 0
* 17 1531
= 1532 1
= 56 1
+ 46 0
+ 56 0
= 1536 1490
refl 1535
law 1538
subst 1537 0 101 1457 1539
= 1 1536
add0 46
law 1542
subst 1541 1535 46 1543 1539
subst 1534 1535 1528 1540 1544
= 1532 57
add0 1
law 1547
refl 1527
law 1549
subst 1546 687 1 1548 1550
subst 1533 46 1528 1545 1551
mp 1529 1530 1552
+ 17 6
* 72 1554
= 1555 1
* 17 9
s 18
* 72 1558
= 1559 1
+ 55 17
* 72 18
+ 1562 72
= 1563 1
+ 58 17
+ 1463 169
+ 1566 72
= 1567 1
+ 57 17
+ 56 1569
+ 169 72
+ 1463 1571
+ 1463 1
= 1572 1573
* 72 6
= 1 1575
mulS 17 1
law 1577
refl 1522
law 1579
subst 1576 1522 1569 1578 1580
refl 1570
law 1582
subst 1574 1569 1522 1581 1583
+ 1566 1
+ 169 1
+ 1463 1586
= 1585 1587
* 71 72
+ 1589 5
+ 1590 1
+ 1589 8
= 1591 1592
all 1593
spec 23 56 160
spec 1594 57 1595
spec 1588 17 1596
subst 1568 1570 1523 1584 1597
= 1563 1278
refl 1561
law 1600
subst 1599 55 58 160 1601
subst 1564 1565 1523 1598 1602
mulS 17 8
law 1604
subst 1560 1561 1523 1603 1605
= 1555 352
addS 5 1
law 1608
refl 1521
law 1610
subst 1607 1520 9 1609 1611
subst 1556 1557 1523 1606 1612
intro 1613
gen 1614
mp 1526 1553 1615
gen 1616
gen 1617
mp 62 1519 1618
intro 1619
* 1434 5
= 1436 1621
imp 52 1622
all 1623
= 94 42
ind 52
= 101 1
= 1 100
refl 42
law 1629
subst 1628 42 0 365 1630
subst 1627 0 42 1631 359
mp 1625 1626 1632
= 1479 1
= 1476 1
+ 51 5
* 6 17
= 1 1637
spec 49 1 160
spec 48 5 1639
refl 1621
law 1641
subst 1638 1621 1636 1640 1642
+ 1 17
= 1476 1644
refl 1474
law 1646
subst 1645 46 51 160 1647
subst 1635 1636 1621 1643 1648
subst 1634 1474 1621 1649 1482
intro 1650
gen 1651
mp 1624 1633 1652
gen 1653
mp 54 1620 1654
intro 1655
* 6 1434
+ 1436 1434
= 1657 1658
imp 48 1659
all 1660
* 1434 0
+ 94 0
= 1662 1663
ind 48
* 6 0
= 1666 1
+ 101 0
= 1 1668
add0 94
law 1670
refl 1663
law 1672
subst 1669 1663 94 1671 1673
subst 1447 94 1663 1674 1452
mul0 1434
law 1676
subst 1667 0 1663 1675 1677
mp 1664 1665 1678
s 17
* 1680 6
= 1681 1
+ 45 6
* 1680 5
+ 1684 1680
= 1685 1
+ 47 6
+ 56 5
+ 1688 1680
= 1689 1
+ 47 5
s 1691
+ 1688 17
s 1693
= 1694 1
+ 1474 1
s 1696
+ 1476 5
s 1698
= 1699 1
+ 1474 1434
+ 1476 6
+ 1 6
= 1702 1703
refl 1701
law 1705
subst 1704 1474 1436 1485 1706
= 1 1702
addS 1474 1
law 1709
subst 1708 1701 1697 1710 1706
subst 1700 1701 1658 1707 1711
= 1694 1434
+ 1688 1
+ 1490 5
= 1714 1715
+ 1463 5
+ 1717 1
+ 1573 5
= 1718 1719
all 1720
spec 29 46 160
spec 1721 1 1722
spec 1716 5 1723
refl 1692
law 1725
subst 1713 1691 1696 1724 1726
subst 1695 1697 1658 1712 1727
addS 47 5
law 1729
subst 1690 1692 1658 1728 1730
+ 1 1680
= 1685 1732
refl 1683
law 1734
subst 1733 45 47 160 1735
subst 1686 1687 1658 1731 1736
mulS 6 1
law 1738
subst 1682 1683 1658 1737 1739
intro 1740
gen 1741
mp 1661 1679 1742
gen 1743
mp 50 1656 1744
intro 1745
* 0 1434
= 1747 0
imp 43 1748
all 1749
= 89 0
ind 43
mp 1751 1752 391
* 0 6
= 1754 1
+ 42 0
+ 100 0
= 1757 1
add0 42
law 1759
subst 1758 42 0 160 1760
mulS 0 1
law 1762
subst 1755 1756 0 1761 1763
intro 1764
gen 1765
mp 1750 1753 1766
mp 44 1746 1767
intro 1768
+ 17 1434
= 1770 1520
imp 1771 37
imp 38 1772
all 1773
= 1531 687
= 5 1
imp 1775 1776
ind 38
= 17 1
+ 17 0
= 1780 1
subst 1781 687 1 1548 160
= 1 1780
add0 5
law 1784
refl 1531
law 1786
subst 1783 1531 5 1785 1787
subst 1779 1531 1 1782 1788
intro 1789
mp 1777 1778 1790
s 25
= 1792 9
inj 25 8
law 1794
s 1175
= 1796 1
+ 72 6
= 1798 1
subst 1799 1520 9 1609 160
= 1 1798
addS 17 1
law 1802
refl 1770
law 1804
subst 1801 1770 1792 1803 1805
subst 1797 1770 9 1800 1806
mp 1793 1795 1807
mp 36 160 1808
intro 1809
intro 1810
gen 1811
mp 1774 1791 1812
gen 1813
gen 1814
mp 41 1769 1815
intro 1816
+ 72 18
= 1818 1
+ 1098 5
= 1820 1
+ 1204 1
+ 1136 1
+ 17 75
= 1823 1824
spec 1179 17 1180
spec 1825 1 1826
= 1820 13
refl 19
law 1829
subst 1828 18 1204 1281 1830
subst 1821 1822 31 1827 1831
= 1 1820
+ 1098 1
+ 72 25
= 1834 1835
spec 1359 5 1360
spec 1836 1 1837
subst 1833 19 20 1838 1830
subst 1819 19 31 1832 1839
gen 1840
gen 1841
gen 1842
mp 35 1817 1843
intro 1844
+ 17 13
+ 1175 17
= 1 1847
spec 1359 1 1360
spec 1178 5 1849
refl 26
law 1851
subst 1848 26 1846 1850 1852
= 1818 75
= 25 1644
spec 15 5 160
spec 1855 1 1856
refl 20
law 1858
subst 1854 8 13 1857 1859
subst 1819 1846 26 1853 1860
subst 1821 20 26 1861 1838
gen 1862
gen 1863
gen 1864
mp 30 1845 1865
intro 1866
+ 18 1434
+ 17 1520
= 1868 1869
imp 21 1870
all 1871
+ 8 0
+ 5 687
= 1873 1874
ind 21
+ 18 0
= 1877 1
= 18 25
= 1 1531
refl 687
law 1881
subst 1880 687 1 1548 1882
refl 8
law 1884
subst 1879 1 687 1883 1885
add0 8
law 1887
subst 1878 8 1874 1886 1888
mp 1875 1876 1889
+ 1098 6
= 1891 1
s 19
s 1820
= 1894 1
s 20
s 1818
= 1897 1
+ 17 9
+ 72 1558
= 1900 75
= 1 1554
refl 1520
law 1903
subst 1902 1520 9 1609 1904
refl 1899
law 1906
subst 1901 9 1520 1905 1907
= 1 1900
addS 17 8
law 1910
subst 1909 1899 1896 1911 1907
subst 1898 1899 1869 1908 1912
= 1894 1434
refl 1893
law 1915
subst 1914 19 20 160 1916
subst 1895 1896 1869 1913 1917
addS 18 1
law 1919
subst 1892 1893 1869 1918 1920
intro 1921
gen 1922
mp 1872 1890 1923
gen 1924
gen 1925
mp 24 1867 1926
intro 1927
+ 1434 5
= 1520 1929
imp 14 1930
all 1931
= 687 2
ind 14
= 1531 1
+ 0 5
= 1 1936
spec 3 1 160
refl 2
law 1939
subst 1937 2 1 1938 1940
subst 1935 1 2 1941 1548
mp 1933 1934 1942
= 1554 1
= 1558 1
s 13
+ 6 17
= 1 1947
spec 11 1 160
spec 10 5 1949
refl 1929
law 1951
subst 1948 1929 1946 1950 1952
= 1558 1434
refl 9
law 1955
subst 1954 8 13 160 1956
subst 1945 1946 1929 1953 1957
subst 1944 9 1929 1958 1609
intro 1959
gen 1960
mp 1932 1943 1961
gen 1962
mp 16 1928 1963
intro 1964
+ 6 1434
s 1520
= 1966 1967
imp 10 1968
all 1969
+ 1434 0
s 687
= 1971 1972
ind 10
+ 6 0
= 1975 1
= 6 1434
refl 1434
law 1978
subst 1977 1 687 1883 1979
add0 1434
law 1981
subst 1976 1434 1972 1980 1982
mp 1973 1974 1983
+ 1680 6
= 1985 1
s 7
+ 1680 5
s 1988
= 1989 1
s 9
s 1558
= 1992 1434
refl 1991
law 1994
subst 1993 9 1520 1905 1995
= 1989 1434
refl 1987
law 1998
subst 1997 7 9 160 1999
subst 1990 1991 1967 1996 2000
addS 6 1
law 2002
subst 1986 1987 1967 2001 2003
intro 2004
gen 2005
mp 1970 1984 2006
gen 2007
mp 12 1965 2008
intro 2009
+ 0 1434
= 2011 1434
imp 3 2012
all 2013
= 343 0
ind 3
mp 2015 2016 345
+ 0 6
= 2018 1
s 2
s 1936
= 2021 1434
refl 2020
law 2023
subst 2022 2 1 160 2024
addS 0 1
law 2026
subst 2019 2020 1434 2025 2027
intro 2028
gen 2029
mp 2014 2017 2030
mp 4 2010 2031"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → (((((((n1 * n1) + (0 * 0)) + ((((n0 * 0) + (0 * n2)) * n2) + (((0 * 0) + (n0 * n2)) * 0))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * 0) + (n0 * n2)) * n2) + (((n0 * 0) + (0 * n2)) * 0))) + (Nat.succ 0))) → ((((((((n1 * n2) + (0 * 0)) + ((0 * n1) + (n2 * 0))) + 0) = ((((0 * n2) + (n1 * 0)) + ((n2 * n1) + (0 * 0))) + 0)) → ((((((((n1 * n1) + (0 * 0)) + ((((n0 * n2) + (0 * 0)) * 0) + (((0 * n2) + (n0 * 0)) * n2))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * n2) + (n0 * 0)) * 0) + (((n0 * n2) + (0 * 0)) * n2))) + (Nat.succ 0))) → ((((((n1 * 0) + (0 * n2)) + ((n2 * n1) + (0 * 0))) + 0) = ((((0 * 0) + (n1 * n2)) + ((0 * n1) + (n2 * 0))) + 0)) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → ((((((n1 * n1) + (0 * 0)) + ((((n0 * 0) + (0 * n2)) * n2) + (((0 * 0) + (n0 * n2)) * 0))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * 0) + (n0 * n2)) * n2) + (((n0 * 0) + (0 * n2)) * 0))) + (Nat.succ 0))) ∧ ((((((n1 * n2) + (0 * 0)) + ((0 * n1) + (n2 * 0))) + 0) = ((((0 * n2) + (n1 * 0)) + ((n2 * n1) + (0 * 0))) + 0)) ∧ ((((((n1 * n1) + (0 * 0)) + ((((n0 * n2) + (0 * 0)) * 0) + (((0 * n2) + (n0 * 0)) * n2))) + 0) = ((((0 * n1) + (n1 * 0)) + ((((0 * n2) + (n0 * 0)) * 0) + (((n0 * n2) + (0 * 0)) * n2))) + (Nat.succ 0))) ∧ (((((n1 * 0) + (0 * n2)) + ((n2 * n1) + (0 * 0))) + 0) = ((((0 * 0) + (n1 * n2)) + ((0 * n1) + (n2 * 0))) + 0))))))))) :=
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
