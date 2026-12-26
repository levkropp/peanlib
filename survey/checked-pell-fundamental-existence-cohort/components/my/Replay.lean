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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 11 6
all 12
imp 13 6
* 10 10
v n2
* 2 2
* 16 17
+ 18 1
= 15 19
imp 20 6
imp 14 21
imp 22 6
+ 10 2
= 24 16
imp 25 6
all 26
imp 27 6
imp 23 28
imp 9 29
all 30
all 31
all 32"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
* 116 17
+ 122 1
* 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 17
+ 135 1
= 136 6
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 7 5
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 1 0
imp 150 83
s 1
= 5 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 8 17
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 5
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
= 7 17
imp 176 83
all 177
imp 178 83
imp 159 179
all 180
all 181
imp 171 83
imp 183 163
all 184
all 185
* 5 5
s 187
+ 188 1
* 6 6
= 189 190
imp 191 83
all 192
imp 193 83
all 194
+ 51 1
= 196 5
imp 197 83
all 198
imp 199 83
* 1 1
* 17 201
+ 202 51
= 187 203
imp 204 83
imp 200 205
imp 206 83
+ 187 1
* 17 17
= 208 209
imp 210 83
all 211
imp 212 83
s 101
+ 214 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 83
= 8 101
imp 221 83
all 222
imp 223 83
imp 220 224
hyp
spec 185 5 226
spec 225 1 227
s 209
+ 229 1
= 230 209
imp 231 83
all 232
imp 233 83
spec 148 187 226
= 230 187
imp 236 83
all 237
imp 238 83
* 101 101
s 240
+ 241 1
= 242 209
imp 243 83
all 244
imp 245 83
+ 209 1
= 247 5
imp 248 83
all 249
imp 250 83
= 242 5
imp 252 83
all 253
imp 254 83
imp 251 255
imp 246 256
* 116 116
s 258
+ 259 1
= 260 17
imp 261 83
all 262
imp 263 83
= 260 5
imp 265 83
all 266
imp 267 83
imp 97 268
imp 264 269
all 270
spec 114 188 226
spec 271 201 272
spec 257 187 273
* 135 135
+ 275 1
= 276 187
imp 277 83
all 278
imp 279 83
= 230 275
imp 281 83
all 282
imp 283 83
* 214 214
= 242 285
imp 286 83
all 287
imp 288 83
+ 285 1
= 290 5
imp 291 83
all 292
imp 293 83
imp 294 255
imp 289 295
spec 271 190 272
spec 296 201 297
spec 194 5 226
mp 284 298 299
= 215 17
imp 301 83
all 302
imp 303 83
= 290 69
imp 305 83
all 306
imp 307 83
imp 219 308
imp 304 309
s 116
+ 311 1
= 312 101
imp 313 83
all 314
imp 315 83
* 311 17
+ 317 1
= 318 124
imp 319 83
all 320
imp 321 83
imp 97 322
imp 316 323
all 324
v n5
s 326
+ 327 1
= 328 101
imp 329 83
all 330
imp 331 83
* 327 17
+ 333 1
= 334 124
imp 335 83
all 336
imp 337 83
imp 97 338
imp 332 339
all 340
all 341
spec 133 6 226
spec 342 1 343
spec 325 6 344
spec 310 1 345
mp 171 346 226
mp 171 347 226
mp 280 300 348
mp 239 274 349
mp 213 350 226
mp 234 235 351
intro 352
mp 183 228 353
intro 354
* 101 187
+ 356 1
= 357 209
imp 358 83
all 359
imp 360 83
= 208 356
imp 362 83
all 363
imp 364 83
* 116 209
= 247 366
imp 367 83
all 368
imp 369 83
+ 366 1
= 371 5
imp 372 83
all 373
imp 374 83
imp 375 251
imp 370 376
+ 240 1
= 378 17
imp 379 83
all 380
imp 381 83
= 378 5
imp 383 83
all 384
imp 385 83
imp 97 386
imp 382 387
all 388
spec 114 201 226
spec 389 202 390
spec 377 187 391
* 51 187
+ 393 1
= 394 356
imp 395 83
all 396
imp 397 83
= 208 393
imp 399 83
all 400
imp 401 83
* 51 209
= 247 403
imp 404 83
all 405
imp 406 83
+ 403 1
= 408 5
imp 409 83
all 410
imp 411 83
imp 412 251
imp 407 413
* 51 201
spec 389 415 390
spec 414 202 416
= 201 415
= 187 1
imp 419 251
spec 99 201 226
spec 420 415 421
= 1 393
spec 56 201 226
refl 415
law 425
subst 423 415 201 424 426
mp 418 422 427
mp 402 417 428
= 357 356
imp 430 83
all 431
imp 432 83
= 408 366
imp 434 83
all 435
imp 436 83
imp 375 412
imp 437 438
* 51 240
+ 440 1
= 441 17
imp 442 83
all 443
imp 444 83
= 441 5
imp 446 83
all 447
imp 448 83
imp 97 449
imp 445 450
all 451
spec 114 415 226
spec 452 202 453
spec 439 202 454
= 208 187
imp 456 83
all 457
imp 458 83
= 196 101
imp 460 83
all 461
imp 462 83
= 196 116
imp 464 83
all 465
imp 466 83
* 116 5
= 408 468
imp 469 83
all 470
imp 471 83
imp 251 472
imp 467 473
= 196 326
imp 475 83
all 476
imp 477 83
* 51 17
+ 479 1
* 326 5
= 480 481
imp 482 83
all 483
imp 484 83
imp 97 485
imp 478 486
all 487
= 480 124
imp 489 83
all 490
imp 491 83
imp 97 492
imp 463 493
all 494
all 495
spec 133 51 226
spec 496 17 497
spec 488 201 498
spec 474 201 499
mp 463 500 226
spec 86 201 226
mp 459 501 502
mp 398 455 503
= 202 202
= 356 1
imp 506 375
spec 99 202 226
spec 507 202 508
refl 202
law 510
mp 505 509 511
mp 433 504 512
mp 398 429 513
mp 365 392 514
= 203 187
spec 359 51 226
= 1 209
refl 187
law 519
subst 518 187 203 226 520
mp 516 517 521
intro 522
mp 361 515 523
mp 213 355 524
intro 525
mp 204 226 226
intro 527
intro 528
mp 206 226 529
intro 530
dne 531
mp 204 526 532
intro 533
mp 200 226 226
intro 535
intro 536
mp 206 226 537
intro 538
dne 539
mp 200 534 540
intro 541
mp 207 542 226
intro 543
intro 544
gen 545
gen 546
gen 547
intro 548
s 201
+ 1 1
+ 550 551
* 152 152
= 552 553
spec 192 551 226
+ 5 5
+ 188 556
= 557 1
+ 1 201
+ 1 559
+ 51 560
= 1 190
= 190 1
* 196 196
+ 51 5
* 565 565
= 566 1
+ 196 559
+ 565 1
+ 51 8
= 569 570
all 571
spec 23 51 226
spec 572 1 573
spec 571 559 574
* 51 196
* 1 196
+ 576 577
* 51 565
* 5 565
+ 579 580
= 581 1
+ 196 577
+ 565 580
= 584 569
= 580 1
+ 52 201
* 5 51
+ 588 187
+ 1 187
= 589 590
spec 53 1 226
refl 587
law 593
subst 591 52 1 592 594
* 5 196
+ 588 59
= 596 597
spec 74 1 226
spec 73 51 599
spec 598 1 600
subst 586 587 559 595 601
refl 583
law 603
subst 585 577 559 602 604
+ 1 580
= 581 606
= 579 1
* 51 51
+ 609 55
* 51 5
+ 609 611
= 612 1
+ 51 55
+ 51 611
= 615 196
spec 56 1 226
refl 614
law 618
subst 616 55 1 617 619
+ 1 611
= 612 621
spec 56 51 226
refl 610
law 624
subst 622 609 51 623 625
subst 613 614 196 620 626
= 576 610
* 51 8
+ 611 55
= 629 630
all 631
spec 74 51 226
spec 632 51 633
spec 628 1 634
subst 608 610 196 627 635
refl 578
law 637
subst 607 576 196 636 638
subst 582 583 568 605 639
* 565 1
+ 55 59
= 641 642
all 643
spec 80 51 226
spec 644 1 645
spec 643 196 646
subst 567 578 568 640 647
subst 567 568 561 575 648
* 196 152
* 565 6
= 651 641
= 6 1
+ 1 51
spec 15 1 226
spec 14 51 655
+ 5 51
= 1 657
= 657 1
+ 1 0
s 660
+ 5 0
s 662
= 663 152
add0 1
law 665
refl 661
law 667
subst 664 660 1 666 668
addS 1 0
law 670
subst 659 661 152 669 671
refl 654
law 673
subst 658 654 152 672 674
subst 653 654 196 656 675
refl 650
law 677
subst 652 152 196 676 678
* 1 6
= 190 680
refl 553
law 682
subst 681 152 196 676 683
subst 563 650 564 679 684
subst 563 564 561 649 685
subst 562 553 561 686 683
+ 51 201
+ 688 551
+ 51 187
+ 690 556
= 691 1
+ 201 551
+ 51 693
+ 187 556
+ 51 695
= 696 196
= 695 1
+ 201 1
+ 1 699
+ 187 5
+ 5 701
= 702 8
= 208 590
spec 15 201 226
spec 704 1 705
refl 700
law 707
subst 703 699 559 706 708
+ 187 8
+ 5 208
= 710 711
+ 209 8
+ 5 247
= 713 714
all 715
spec 34 201 226
spec 716 1 717
spec 712 1 718
subst 698 700 560 709 719
refl 694
law 721
subst 697 693 560 720 722
+ 690 1
+ 51 208
= 724 725
spec 572 201 573
spec 726 551 727
subst 692 694 561 723 728
+ 1 556
= 557 730
= 188 1
+ 201 51
spec 704 51 705
+ 187 51
= 1 735
= 735 1
+ 201 0
s 738
+ 187 0
s 740
= 741 152
add0 201
law 743
refl 739
law 745
subst 742 738 201 744 746
addS 201 0
law 748
subst 737 739 550 747 749
refl 733
law 751
subst 736 733 550 750 752
subst 732 733 688 734 753
refl 552
law 755
subst 731 550 688 754 756
subst 558 689 561 729 757
subst 558 561 553 687 758
mp 554 555 759
intro 760
gen 761
mp 195 549 762
intro 763
imp 163 83
spec 181 1 226
spec 180 5 766
mp 765 767 226
mp 171 226 768
intro 769
dne 770
intro 771
gen 772
gen 773
mp 186 764 774
intro 775
= 1 5
imp 777 83
spec 174 1 226
spec 173 5 779
imp 110 83
imp 781 224
spec 165 5 226
spec 782 1 783
mp 159 784 226
mp 163 780 785
= 17 1
imp 787 110
spec 99 5 226
spec 788 1 789
refl 1
law 791
subst 777 1 5 226 792
mp 93 790 793
mp 97 226 794
intro 795
mp 778 786 796
intro 797
gen 798
gen 799
mp 182 776 800
intro 801
spec 157 1 226
mp 151 803 226
spec 314 1 226
+ 311 5
= 806 1
+ 101 5
= 1 101
+ 116 17
= 1 810
refl 808
law 812
subst 811 808 17 226 813
refl 17
law 815
subst 809 17 808 814 816
= 806 117
= 1 17
refl 5
law 820
subst 819 5 152 226 821
+ 1 101
+ 51 823
+ 101 152
+ 116 6
= 1 826
= 826 1
+ 101 196
+ 116 565
= 830 1
+ 51 102
+ 116 5
+ 51 833
= 834 196
+ 1 116
= 117 836
spec 15 101 226
spec 837 1 838
refl 832
law 840
subst 835 102 823 839 841
+ 116 196
+ 51 117
= 843 844
+ 326 8
+ 326 1
+ 5 847
= 846 848
all 849
spec 34 101 226
spec 850 51 851
spec 845 1 852
subst 831 832 824 842 853
= 826 117
refl 825
law 856
subst 855 152 196 676 857
subst 828 829 824 854 858
subst 827 825 824 859 857
+ 51 101
+ 861 1
+ 51 116
+ 863 5
= 864 1
+ 863 1
= 866 844
spec 572 101 573
spec 867 1 868
subst 865 832 824 842 869
= 806 13
= 311 1
+ 101 51
spec 837 51 838
+ 116 51
= 1 875
= 875 1
+ 101 0
s 878
+ 116 0
s 880
= 881 152
add0 101
law 883
refl 879
law 885
subst 882 878 101 884 886
addS 101 0
law 888
subst 877 879 214 887 889
refl 873
law 891
subst 876 873 214 890 892
subst 872 873 861 874 893
refl 215
law 895
subst 871 214 861 894 896
subst 807 862 824 870 897
subst 807 824 825 860 898
subst 818 152 5 822 899
subst 807 808 17 817 900
mp 301 805 901
intro 902
mp 316 226 903
intro 904
gen 905
mp 155 804 906
intro 907
dne 908
mp 304 226 909
intro 910
= 101 1
= 101 102
subst 777 1 0 226 792
= 1 878
+ 17 0
add0 17
law 917
refl 916
law 919
subst 915 916 17 918 920
subst 913 0 1 914 921
subst 912 25 5 226 922
mp 37 226 923
intro 924
dne 925
mp 304 226 926
intro 927
mp 151 911 928
intro 929
dne 930
mp 304 226 931
intro 932
gen 933
mp 96 226 934
intro 935
dne 936
intro 937
intro 938
gen 939
gen 940
mp 175 802 941
intro 942
= 8 135
imp 944 83
all 945
imp 946 83
imp 183 947
all 948
imp 165 949
all 950
imp 91 83
= 8 0
imp 953 83
all 954
imp 955 83
imp 952 956
all 957
ind 165
spec 91 1 226
mp 91 226 960
intro 961
dne 962
intro 963
gen 964
mp 958 959 965
= 25 214
imp 967 83
all 968
imp 969 83
= 8 311
imp 971 83
all 972
imp 973 83
spec 142 1 226
spec 141 17 975
= 117 5
imp 977 83
all 978
imp 979 83
imp 980 83
= 8 116
imp 982 83
all 983
imp 984 83
imp 981 985
spec 986 1 226
= 312 5
imp 988 83
all 989
imp 990 83
= 312 6
imp 992 83
all 993
imp 994 83
imp 980 995
spec 142 17 226
spec 996 1 997
mp 110 998 226
subst 991 152 5 822 999
mp 304 226 1000
intro 1001
mp 781 987 1002
mp 224 976 1003
subst 974 152 5 822 1004
mp 970 226 1005
intro 1006
gen 1007
mp 155 804 1008
intro 1009
dne 1010
mp 947 226 1011
intro 1012
= 8 214
imp 1014 83
all 1015
imp 1016 83
spec 91 6 226
subst 1017 0 1 914 1018
mp 947 226 1019
intro 1020
mp 151 1013 1021
intro 1022
dne 1023
intro 1024
gen 1025
intro 1026
gen 1027
mp 951 966 1028
mp 166 943 1029
intro 1030
= 152 0
imp 1032 83
= 6 152
imp 1034 83
all 1035
imp 1036 83
imp 1033 1037
imp 157 1038
all 1039
= 0 0
imp 1041 83
= 0 152
imp 1043 83
all 1044
imp 1045 83
imp 1042 1046
ind 157
refl 0
law 1049
mp 1041 226 1050
intro 1051
dne 1052
intro 1053
mp 1047 1048 1054
= 152 152
spec 1035 1 226
refl 152
law 1058
mp 1056 1057 1059
intro 1060
intro 1061
intro 1062
gen 1063
mp 1040 1055 1064
mp 158 1031 1065
intro 1066
nz 1
law 1068
+ 5 152
= 1070 662
+ 1 6
= 1072 660
= 6 0
imp 1073 1074
+ 1 135
= 1076 13
= 135 5
imp 1077 1078
all 1079
spec 46 152 226
spec 1080 0 1081
spec 1075 5 1082
+ 17 6
= 1084 1
+ 135 5
= 1086 1
= 1 916
add0 5
law 1089
refl 662
law 1091
subst 1088 662 5 1090 1092
subst 1087 5 662 1093 226
+ 51 13
= 1 1086
+ 51 17
+ 1097 5
= 1098 1
+ 51 18
= 1100 196
= 25 42
spec 15 5 226
spec 1102 1 1103
refl 570
law 1105
subst 1101 8 13 1104 1106
+ 1097 1
+ 51 25
= 1108 1109
spec 572 5 573
spec 1110 1 1111
subst 1099 570 1095 1107 1112
= 1086 13
= 135 1
spec 1102 51 1103
+ 17 51
= 1 1117
= 1117 1
s 916
= 1120 152
refl 663
law 1122
subst 1121 662 5 1090 1123
addS 5 0
law 1125
subst 1119 663 6 1124 1126
refl 657
law 1128
subst 1118 657 6 1127 1129
subst 1115 657 565 1116 1130
refl 7
law 1132
subst 1114 6 565 1131 1133
subst 1087 569 1095 1113 1134
subst 1096 7 1095 1135 1133
+ 5 196
+ 17 565
= 1138 1
+ 17 196
= 1140 1109
+ 101 8
+ 5 102
= 1142 1143
all 1144
spec 34 5 226
spec 1145 51 1146
spec 1141 1 1147
subst 1139 570 1095 1107 1148
= 1084 25
refl 1070
law 1151
subst 1150 152 196 676 1152
subst 1085 1137 1095 1149 1153
subst 1085 1095 7 1136 1154
subst 1085 7 662 1094 1155
mp 1071 1083 1156
mp 1032 1069 1157
mp 83 226 1158
intro 1159
gen 1160
mp 146 226 1161
intro 1162
dne 1163
intro 1164
gen 1165
mp 149 1067 1166
intro 1167
= 215 135
imp 1169 83
all 1170
imp 1171 83
spec 1170 1 226
+ 214 5
= 1174 152
= 1 808
refl 25
law 1177
subst 1176 25 5 226 1178
subst 819 5 25 1179 821
= 1174 1
+ 51 42
s 25
s 808
= 1 1184
= 1184 1
+ 42 51
+ 5 101
+ 1188 51
= 1189 1
+ 1 1097
= 1137 570
spec 34 1 226
spec 33 51 1193
spec 1192 17 1194
+ 1 1117
+ 5 873
= 1197 8
= 102 823
spec 15 17 226
spec 1199 51 1200
refl 1196
law 1202
subst 1198 1117 1097 1201 1203
+ 1188 1
= 1205 1143
spec 23 1 226
spec 22 17 1207
spec 1206 51 1208
subst 1190 1196 1191 1204 1209
subst 1190 1191 1182 1195 1210
s 42
= 1 1189
+ 42 0
s 1214
+ 1188 0
s 1216
= 1217 152
add0 42
law 1219
refl 1215
law 1221
subst 1218 1214 42 1220 1222
addS 42 0
law 1224
subst 1190 1215 1212 1223 1225
refl 1187
law 1227
subst 1213 1187 1212 1226 1228
= 1184 152
spec 1199 1 1200
refl 1183
law 1232
subst 1230 25 42 1231 1233
subst 1186 1212 1187 1229 1234
subst 1186 1187 1182 1211 1235
subst 1185 1183 1182 1236 1233
+ 861 5
= 1238 1
+ 51 808
= 1240 196
refl 1109
law 1242
subst 1241 25 42 1231 1243
= 862 832
spec 572 17 573
spec 1245 1 1246
subst 1239 1109 1182 1244 1247
= 1174 13
= 214 1
= 1 873
= 873 1
= 879 152
refl 1120
law 1254
subst 1253 916 17 918 1255
addS 17 0
law 1257
subst 1252 1120 135 1256 1258
refl 1117
law 1260
subst 1251 1117 135 1259 1261
subst 1250 1117 1097 1201 1262
refl 136
law 1264
subst 1249 135 1097 1263 1265
subst 1181 1108 1182 1248 1266
subst 1181 1182 1183 1237 1267
subst 1175 25 5 1180 1268
mp 137 1173 1269
intro 1270
mp 1172 226 1271
intro 1272
gen 1273
mp 96 226 1274
intro 1275
dne 1276
intro 1277
gen 1278
gen 1279
mp 143 1168 1280
intro 1281
* 326 101
+ 1283 1
= 1284 122
imp 1285 83
all 1286
imp 1287 83
v n6
* 1289 116
+ 1290 1
= 1291 1283
imp 1292 83
all 1293
imp 1294 83
* 5 101
* 116 1
+ 1296 1297
+ 1283 1298
= 1299 122
spec 1293 1298 226
* 17 116
+ 1302 64
+ 1290 1303
* 1 101
= 1304 1305
+ 326 5
= 1 326
+ 1289 17
= 1 1309
refl 1307
law 1311
subst 1310 1307 116 226 1312
refl 116
law 1314
subst 1308 116 1307 1313 1315
* 1309 5
+ 1302 1317
+ 1290 1318
* 1309 1
= 1319 1320
= 1 833
refl 102
law 1323
subst 1322 102 17 226 1324
subst 809 17 102 1325 816
= 1319 1
* 1 326
* 101 326
+ 1296 1329
+ 1328 1330
+ 64 1331
* 1307 102
* 1309 833
= 1 1334
= 1334 1
+ 5 326
* 1337 823
+ 17 1289
+ 5 116
* 1339 1340
= 1341 1
+ 64 1296
+ 1328 1329
+ 1343 1344
* 5 17
+ 1346 1302
* 5 1289
* 116 1289
+ 1348 1349
+ 1347 1350
= 1351 1
+ 1296 1344
+ 64 1353
+ 1302 1350
+ 1346 1355
+ 1346 1
= 1356 1357
+ 1348 1
+ 1302 1359
+ 1302 1
+ 1348 1361
= 1360 1362
+ 1329 8
+ 1329 1
+ 5 1365
= 1364 1366
all 1367
spec 34 1296 226
spec 1368 1328 1369
spec 1363 1329 1370
refl 1354
law 1372
subst 1358 1353 1331 1371 1373
+ 1347 1
+ 1346 1361
= 1375 1376
* 17 101
+ 1378 5
+ 1379 1
+ 1378 8
= 1380 1381
all 1382
spec 23 64 226
spec 1383 1296 1384
spec 1377 1344 1385
subst 1352 1354 1332 1374 1386
* 5 823
* 326 823
+ 1388 1389
* 17 1340
* 1289 1340
+ 1391 1392
= 1393 1
+ 1343 1389
+ 1347 1392
= 1396 1375
= 1392 1
* 326 1
+ 1399 1283
* 1289 5
+ 1401 1290
= 1402 1
+ 1328 1283
+ 1348 1290
= 1405 1359
* 1289 1
* 1 1289
= 1407 1408
spec 66 326 226
spec 1409 101 1410
refl 1404
law 1412
subst 1406 1283 1329 1411 1413
+ 1 1290
= 1402 1415
spec 1409 1 1410
refl 1400
law 1418
subst 1416 1399 1328 1417 1419
subst 1403 1404 1344 1414 1420
* 1289 8
+ 1401 1407
= 1422 1423
v n7
* 1425 8
* 1425 5
* 1425 1
+ 1427 1428
= 1426 1429
all 1430
spec 74 326 226
spec 1431 1 1432
spec 1424 101 1433
subst 1398 1400 1344 1421 1434
refl 1395
law 1436
subst 1397 1389 1344 1435 1437
+ 1 1392
= 1393 1439
= 1391 1
+ 59 1296
+ 69 1302
+ 1 1302
= 1443 1444
* 1 17
= 70 1446
spec 66 5 226
spec 1447 1 1448
refl 1442
law 1450
subst 1445 59 64 1449 1451
* 101 8
* 101 1
+ 124 1454
= 1453 1455
all 1456
spec 74 5 226
spec 1457 1 1458
spec 72 101 1459
subst 1441 1442 1343 1452 1460
refl 1390
law 1462
subst 1440 1388 1343 1461 1463
subst 1394 1395 1345 1438 1464
* 1339 1
+ 70 1407
= 1466 1467
* 808 1
+ 1454 59
= 1469 1470
all 1471
spec 80 5 226
spec 1472 326 1473
spec 1468 823 1474
subst 1342 1390 1345 1465 1475
subst 1342 1345 1332 1387 1476
* 1337 102
* 1339 833
= 1479 1466
refl 1478
law 1481
subst 1480 102 823 839 1482
* 1 833
= 1334 1484
+ 1289 1
+ 1 1289
= 1486 1487
spec 15 326 226
spec 1488 5 1489
refl 1333
law 1491
subst 1485 1307 1337 1490 1492
subst 1336 1478 1338 1483 1493
subst 1336 1338 1332 1477 1494
subst 1335 1333 1332 1495 1492
+ 1328 1296
+ 64 1497
+ 1329 1498
+ 1348 1302
+ 1346 1500
+ 1349 1501
= 1502 1
+ 1329 1497
+ 64 1504
+ 1349 1500
+ 1346 1506
= 1507 1357
= 1506 1
+ 1329 1296
+ 1328 1510
+ 1349 1302
+ 1348 1512
= 1513 1359
+ 1349 1
+ 1 1349
= 1515 1516
spec 15 1329 226
spec 1517 1296 1518
refl 1511
law 1520
subst 1514 1510 1330 1519 1521
+ 1349 1359
+ 1348 1515
= 1523 1524
* 326 1425
+ 1526 8
+ 1526 1
+ 5 1528
= 1527 1529
all 1530
spec 34 1329 226
spec 1531 1328 1532
spec 1525 1296 1533
subst 1509 1511 1331 1522 1534
refl 1505
law 1536
subst 1508 1504 1331 1535 1537
+ 1349 1357
+ 1346 1515
= 1539 1540
spec 1531 64 1532
spec 1541 1497 1542
subst 1503 1505 1332 1538 1543
* 1307 1
+ 1296 1545
+ 1329 1546
+ 1349 1318
= 1548 1515
= 1318 1
+ 64 1328
+ 1296 1551
+ 1346 1348
+ 1302 1553
= 1554 1
+ 1296 1328
+ 64 1556
+ 1302 1348
+ 1346 1558
= 1559 1357
= 1361 1444
spec 15 1296 226
spec 1561 1328 1562
refl 1557
law 1564
subst 1560 1556 1497 1563 1565
+ 1302 1357
= 1567 1376
spec 1368 64 1369
spec 1568 1328 1569
subst 1555 1557 1498 1566 1570
= 1318 1361
= 1317 1
* 1337 1
* 1339 5
= 1575 1
+ 59 1399
+ 69 1401
= 1578 1
+ 64 1399
+ 1346 1401
= 1581 1357
refl 1580
law 1583
subst 1582 1399 1328 1417 1584
+ 1 1401
= 1578 1586
refl 1577
law 1588
subst 1587 59 64 1449 1589
subst 1579 1580 1551 1585 1590
spec 1468 1 1474
subst 1576 1577 1551 1591 1592
= 1317 64
refl 1545
law 1595
subst 1594 1307 1337 1490 1596
subst 1573 1574 1551 1593 1597
refl 1546
law 1599
subst 1572 1545 1551 1598 1600
subst 1550 1552 1498 1571 1601
refl 1547
law 1603
subst 1549 1546 1498 1602 1604
+ 1 1318
= 1319 1606
+ 1283 1546
refl 1608
law 1609
subst 1607 1283 1329 1411 1610
subst 1327 1547 1499 1605 1611
subst 1327 1499 1332 1544 1612
subst 1327 1332 1333 1496 1613
subst 1321 102 17 1326 1614
subst 1306 1307 116 1316 1615
mp 1300 1301 1616
intro 1617
mp 1295 226 1618
intro 1619
gen 1620
mp 105 226 1621
intro 1622
dne 1623
mp 1288 226 1624
intro 1625
gen 1626
mp 120 226 1627
intro 1628
dne 1629
intro 1630
intro 1631
gen 1632
gen 1633
gen 1634
gen 1635
mp 134 1282 1636
intro 1637
= 117 17
imp 1639 83
all 1640
imp 1641 83
= 847 101
imp 1643 83
all 1644
imp 1645 83
+ 116 8
= 1647 17
spec 1644 8 226
+ 326 18
= 1650 1
= 1650 13
= 1 116
+ 326 17
= 1 1654
refl 833
law 1656
subst 1655 833 101 226 1657
refl 101
law 1659
subst 1653 101 833 1658 1660
+ 1 1340
+ 833 1
+ 1654 5
= 1 1664
= 1664 1
+ 1340 1
+ 17 326
+ 1668 5
= 1669 1
+ 5 836
spec 1145 1 1146
spec 32 116 1672
+ 5 117
+ 17 1307
= 1675 25
+ 1 326
= 847 1677
spec 15 116 226
spec 1678 1 1679
refl 1674
law 1681
subst 1676 117 836 1680 1682
+ 1668 1
+ 17 847
= 1684 1685
+ 808 1
= 1687 1142
all 1688
spec 23 5 226
spec 1689 116 1690
spec 1686 1 1691
subst 1670 1674 1671 1683 1692
subst 1670 1671 1662 1673 1693
= 1664 13
spec 1678 5 1679
refl 1663
law 1697
subst 1695 833 1340 1696 1698
subst 1666 1667 1662 1694 1699
subst 1665 1663 1662 1700 1698
+ 116 13
+ 5 17
+ 326 1703
= 1704 1
+ 1 833
+ 5 1654
= 1707 8
refl 1706
law 1709
subst 1708 833 1340 1696 1710
+ 1289 8
+ 5 1486
= 1712 1713
all 1714
spec 34 116 226
spec 1715 1 1716
spec 849 5 1717
subst 1705 1706 1662 1711 1718
= 1650 847
refl 1647
law 1721
subst 1720 8 13 1104 1722
subst 1651 1702 1662 1719 1723
subst 1651 1662 1663 1701 1724
subst 1652 833 101 1661 1725
subst 1651 102 17 1326 1726
mp 1648 1649 1727
intro 1728
mp 1646 226 1729
intro 1730
gen 1731
mp 105 226 1732
intro 1733
dne 1734
mp 1642 226 1735
intro 1736
gen 1737
mp 105 226 1738
intro 1739
dne 1740
intro 1741
intro 1742
gen 1743
gen 1744
gen 1745
mp 115 1638 1746
intro 1747
= 662 1
spec 95 0 226
= 916 1
subst 1751 5 1 226 1090
mp 1749 1750 1752
intro 1753
intro 1754
gen 1755
gen 1756
mp 100 1748 1757
intro 1758
spec 89 1 226
spec 3 1 226
mp 3 1760 1761
intro 1762
gen 1763
mp 92 1759 1764
intro 1765
= 660 1
spec 84 0 226
mp 1767 1768 666
intro 1769
gen 1770
mp 87 1766 1771
intro 1772
+ 101 17
* 1774 5
= 1775 1
* 1 18
* 5 1774
= 1778 1
+ 1446 64
+ 1296 1346
= 1781 1
+ 70 64
+ 124 1346
+ 124 1
= 1784 1785
spec 66 1 226
spec 65 5 1787
refl 1783
law 1789
subst 1786 64 59 1788 1790
+ 1 1346
= 1781 1792
spec 65 17 1787
refl 1780
law 1795
subst 1793 1446 70 1794 1796
subst 1782 1783 77 1791 1797
* 5 102
+ 1296 59
= 1799 1800
spec 73 17 599
spec 1801 5 1802
subst 1779 1780 77 1798 1803
* 1774 1
* 1 1774
= 1805 1806
spec 66 18 226
spec 1807 1 1808
subst 1776 1777 77 1804 1809
gen 1810
gen 1811
gen 1812
mp 81 1773 1813
intro 1814
* 17 1070
* 17 152
+ 69 1817
= 1816 1818
imp 72 1819
all 1820
* 5 660
* 5 0
+ 59 1823
= 1822 1824
ind 72
* 17 662
= 1827 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1831 1832
* 17 0
= 1 1834
mul0 5
law 1836
refl 1823
law 1838
subst 1835 1823 0 1837 1839
refl 1830
law 1841
subst 1833 0 1823 1840 1842
= 1 1831
add0 59
law 1845
subst 1844 1830 59 1846 1842
subst 1829 1830 1824 1843 1847
= 1827 70
refl 1822
law 1850
subst 1849 660 1 666 1851
subst 1828 59 1824 1848 1852
mp 1825 1826 1853
* 101 1084
= 1855 1
* 17 9
s 18
* 101 1858
= 1859 1
+ 68 17
* 101 18
+ 1862 101
= 1863 1
+ 71 17
* 101 17
+ 1866 124
+ 1867 101
= 1868 1
+ 70 17
+ 69 1870
+ 124 101
+ 1866 1872
+ 1866 1
= 1873 1874
* 101 6
= 1 1876
mulS 17 1
law 1878
refl 1817
law 1880
subst 1877 1817 1870 1879 1881
refl 1871
law 1883
subst 1875 1870 1817 1882 1884
+ 1867 1
+ 1866 1785
= 1886 1887
* 116 101
+ 1889 5
+ 1890 1
+ 1889 8
= 1891 1892
all 1893
spec 23 69 226
spec 1894 70 1895
spec 1888 17 1896
subst 1869 1871 1818 1885 1897
= 1863 823
refl 1861
law 1900
subst 1899 68 71 226 1901
subst 1864 1865 1818 1898 1902
mulS 17 8
law 1904
subst 1860 1861 1818 1903 1905
= 1855 1454
addS 5 1
law 1908
refl 1816
law 1910
subst 1907 1070 9 1909 1911
subst 1856 1857 1818 1906 1912
intro 1913
gen 1914
mp 1821 1854 1915
gen 1916
gen 1917
mp 75 1815 1918
intro 1919
* 5 152
* 152 5
= 1921 1922
imp 65 1923
all 1924
* 1 0
= 1926 48
ind 65
= 1823 1
* 0 5
= 1 1930
spec 49 1 226
refl 48
law 1933
subst 1931 48 0 1932 1934
mul0 1
law 1936
subst 1929 0 48 1935 1937
mp 1927 1928 1938
* 17 6
= 1940 1
+ 59 5
+ 69 17
= 1943 1
+ 64 5
* 6 17
= 1 1946
spec 62 1 226
spec 61 5 1948
refl 1922
law 1950
subst 1947 1922 1945 1949 1951
= 1943 42
refl 1942
law 1954
subst 1953 59 64 226 1955
subst 1944 1945 1922 1952 1956
mulS 5 1
law 1958
subst 1941 1942 1922 1957 1959
intro 1960
gen 1961
mp 1925 1939 1962
gen 1963
mp 67 1920 1964
intro 1965
* 6 152
+ 1921 152
= 1967 1968
imp 61 1969
all 1970
* 152 0
+ 1926 0
= 1972 1973
ind 61
* 6 0
= 1976 1
= 0 1
+ 1823 0
= 1 1979
add0 1926
law 1981
refl 1973
law 1983
subst 1980 1973 1926 1982 1984
= 1 1823
refl 1926
law 1987
subst 1986 1926 0 1937 1988
subst 1978 1926 1973 1985 1989
mul0 152
law 1991
subst 1977 0 1973 1990 1992
mp 1974 1975 1993
* 135 6
= 1995 1
+ 58 6
* 135 5
+ 1998 135
= 1999 1
+ 60 6
+ 69 5
+ 2002 135
= 2003 1
+ 60 5
s 2005
+ 2002 17
s 2007
= 2008 1
+ 1942 1
s 2010
+ 1943 5
s 2012
= 2013 1
+ 1942 152
+ 1943 6
= 2016 1072
= 1 1940
refl 1921
law 2019
subst 2018 1921 1942 1959 2020
refl 2015
law 2022
subst 2017 1942 1921 2021 2023
= 1 2016
addS 1942 1
law 2026
subst 2025 2015 2011 2027 2023
subst 2014 2015 1968 2024 2028
= 2008 152
+ 2002 1
+ 1832 5
= 2031 2032
+ 1866 5
+ 2034 1
+ 1874 5
= 2035 2036
all 2037
spec 29 59 226
spec 2038 1 2039
spec 2033 5 2040
refl 2006
law 2042
subst 2030 2005 2010 2041 2043
subst 2009 2011 1968 2029 2044
addS 60 5
law 2046
subst 2004 2006 1968 2045 2047
= 1999 1076
refl 1997
law 2050
subst 2049 58 60 226 2051
subst 2000 2001 1968 2048 2052
mulS 6 1
law 2054
subst 1996 1997 1968 2053 2055
intro 2056
gen 2057
mp 1971 1994 2058
gen 2059
mp 63 1966 2060
intro 2061
* 51 152
= 2063 152
imp 56 2064
all 2065
* 51 0
= 2067 0
ind 56
mul0 51
law 2070
mp 2068 2069 2071
* 51 6
= 2073 1
+ 55 51
+ 611 51
= 2076 1
+ 55 0
s 2078
+ 611 0
s 2080
= 2081 1
s 55
s 611
= 2084 152
refl 2083
law 2086
subst 2085 55 1 226 2087
= 2081 152
add0 55
law 2090
refl 2079
law 2092
subst 2089 2078 55 2091 2093
subst 2082 2083 152 2088 2094
addS 55 0
law 2096
subst 2077 2079 152 2095 2097
mulS 51 1
law 2099
subst 2074 2075 152 2098 2100
intro 2101
gen 2102
mp 2066 2072 2103
mp 57 2062 2104
intro 2105
= 588 1
+ 1926 1
+ 1823 5
= 2109 1
= 2109 13
refl 2108
law 2112
subst 2111 1926 0 1937 2113
subst 2110 2 1 1761 2114
mulS 1 0
law 2116
subst 2107 2108 1 2115 2117
gen 2118
mp 54 2106 2119
intro 2120
* 0 152
= 2122 0
imp 49 2123
all 2124
* 0 0
= 2126 0
ind 49
mul0 0
law 2129
mp 2127 2128 2130
* 0 6
= 2132 1
+ 48 0
+ 1930 0
= 2135 1
add0 48
law 2137
subst 2136 48 0 226 2138
mulS 0 1
law 2140
subst 2133 2134 0 2139 2141
intro 2142
gen 2143
mp 2125 2131 2144
mp 50 2121 2145
intro 2146
= 102 25
= 101 17
imp 2148 2149
= 117 8
= 116 5
imp 2151 2152
all 2153
spec 40 17 226
spec 2154 5 2155
spec 2150 1 2156
= 808 1
= 1188 1
spec 14 5 655
subst 2159 13 8 2160 226
subst 2158 42 8 2161 1231
mp 36 2157 2162
intro 2163
gen 2164
gen 2165
gen 2166
mp 47 2147 2167
intro 2168
+ 17 152
= 2170 1070
imp 2171 37
imp 38 2172
all 2173
= 662 660
imp 2175 93
ind 38
subst 1751 660 1 666 226
subst 787 662 1 2178 1093
intro 2179
mp 2176 2177 2180
= 1183 9
inj 25 8
law 2183
+ 101 6
= 2185 1
subst 2186 1070 9 1909 226
= 1 2185
addS 17 1
law 2189
refl 2170
law 2191
subst 2188 2170 1183 2190 2192
subst 1186 2170 9 2187 2193
mp 2182 2184 2194
mp 36 226 2195
intro 2196
intro 2197
gen 2198
mp 2174 2181 2199
gen 2200
gen 2201
mp 41 2169 2202
intro 2203
+ 101 18
= 2205 1
+ 1774 5
= 2207 1
+ 1703 1
+ 17 101
+ 2210 1
+ 17 102
= 2211 2212
spec 1689 17 1690
spec 2213 1 2214
= 2207 13
spec 1199 5 1200
refl 19
law 2218
subst 2216 18 1703 2217 2219
subst 2208 2209 31 2215 2220
= 1 2207
+ 1774 1
+ 101 25
= 2223 2224
= 1663 1647
all 2226
spec 23 17 226
spec 2227 5 2228
spec 2225 1 2229
subst 2222 19 20 2230 2219
subst 2206 19 31 2221 2231
gen 2232
gen 2233
gen 2234
mp 35 2204 2235
intro 2236
+ 17 13
+ 808 17
= 1 2239
spec 2227 1 2228
spec 1688 5 2241
refl 26
law 2243
subst 2240 26 2238 2242 2244
= 2205 102
refl 20
law 2247
subst 2246 8 13 1104 2248
subst 2206 2238 26 2245 2249
subst 2208 20 26 2250 2230
gen 2251
gen 2252
gen 2253
mp 30 2237 2254
intro 2255
+ 18 152
+ 17 1070
= 2257 2258
imp 21 2259
all 2260
+ 8 0
+ 5 660
= 2262 2263
ind 21
+ 18 0
= 2266 1
= 18 25
= 1 662
refl 660
law 2270
subst 2269 660 1 666 2271
refl 8
law 2273
subst 2268 1 660 2272 2274
add0 8
law 2276
subst 2267 8 2263 2275 2277
mp 2264 2265 2278
+ 1774 6
= 2280 1
s 19
s 2207
= 2283 1
s 20
s 2205
= 2286 1
+ 17 9
+ 101 1858
= 2289 102
= 1 1084
subst 2291 1070 9 1909 1152
refl 2288
law 2293
subst 2290 9 1070 2292 2294
= 1 2289
addS 17 8
law 2297
subst 2296 2288 2285 2298 2294
subst 2287 2288 2258 2295 2299
= 2283 152
refl 2282
law 2302
subst 2301 19 20 226 2303
subst 2284 2285 2258 2300 2304
addS 18 1
law 2306
subst 2281 2282 2258 2305 2307
intro 2308
gen 2309
mp 2261 2279 2310
gen 2311
gen 2312
mp 24 2256 2313
intro 2314
+ 152 5
= 1070 2316
imp 14 2317
all 2318
= 660 2
ind 14
+ 0 5
= 1 2322
refl 2
law 2324
subst 2323 2 1 1761 2325
subst 1749 1 2 2326 666
mp 2320 2321 2327
= 1858 1
s 13
+ 6 17
= 1 2331
spec 11 1 226
spec 10 5 2333
refl 2316
law 2335
subst 2332 2316 2330 2334 2336
= 1858 152
refl 9
law 2339
subst 2338 8 13 226 2340
subst 2329 2330 2316 2337 2341
subst 1085 9 2316 2342 1909
intro 2343
gen 2344
mp 2319 2328 2345
gen 2346
mp 16 2315 2347
intro 2348
+ 6 152
s 1070
= 2350 2351
imp 10 2352
all 2353
+ 152 0
= 2355 661
ind 10
+ 6 0
= 2358 1
subst 1034 1 660 2272 1059
add0 152
law 2361
subst 2359 152 661 2360 2362
mp 2356 2357 2363
+ 135 6
= 2365 1
s 7
s 1086
= 2368 1
s 9
s 1858
= 2371 152
refl 2370
law 2373
subst 2372 9 1070 2292 2374
= 2368 152
refl 2367
law 2377
subst 2376 7 9 226 2378
subst 2369 2370 2351 2375 2379
addS 6 1
law 2381
subst 2366 2367 2351 2380 2382
intro 2383
gen 2384
mp 2354 2364 2385
gen 2386
mp 12 2349 2387
intro 2388
+ 0 152
= 2390 152
imp 3 2391
all 2392
+ 0 0
= 2394 0
ind 3
add0 0
law 2397
mp 2395 2396 2398
+ 0 6
= 2400 1
s 2
s 2322
= 2403 152
refl 2402
law 2405
subst 2404 2 1 226 2406
addS 0 1
law 2408
subst 2401 2402 152 2407 2409
intro 2410
gen 2411
mp 2393 2399 2412
mp 4 2389 2413"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0)))) → (∃ n3 : Nat, ((n2 + n3) = n1))))))) :=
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
