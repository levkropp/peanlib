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
  peanis_table% "v n7
* 0 0
v n6
* 2 2
+ 1 3
v n8
v n5
* 6 6
v n4
* 8 8
+ 7 9
* 5 10
v n9
* 8 6
* 6 8
+ 13 14
* 12 15
+ 11 16
+ 4 17
z
+ 18 19
* 2 0
* 0 2
+ 21 22
* 12 10
* 5 15
+ 24 25
+ 23 26
s 19
+ 27 28
= 20 29
v n3
* 31 0
v n2
* 33 2
+ 32 34
v n1
* 36 8
v n0
* 38 6
+ 37 39
* 12 40
* 38 8
* 36 6
+ 42 43
* 5 44
+ 41 45
+ 35 46
* 47 0
* 33 0
* 31 2
+ 49 50
* 5 40
* 12 44
+ 52 53
+ 51 54
* 55 2
+ 48 56
* 31 8
* 33 6
+ 58 59
* 36 0
* 38 2
+ 61 62
+ 60 63
* 64 6
* 33 8
* 31 6
+ 66 67
* 38 0
* 36 2
+ 69 70
+ 68 71
* 72 8
+ 65 73
* 12 74
* 72 6
* 64 8
+ 76 77
* 5 78
+ 75 79
+ 57 80
+ 81 33
* 55 0
* 47 2
+ 83 84
* 5 74
* 12 78
+ 86 87
+ 85 88
+ 89 31
= 82 90
* 47 6
* 55 8
+ 92 93
* 64 0
* 72 2
+ 95 96
+ 94 97
+ 98 38
* 55 6
* 47 8
+ 100 101
* 72 0
* 64 2
+ 103 104
+ 102 105
+ 106 36
= 99 107
bot
imp 108 109
imp 91 110
imp 111 109
imp 30 112
all 113
all 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
v n13
v n12
* 124 125
= 126 19
v n11
v n10
* 128 129
= 130 19
* 12 5
= 132 19
* 128 128
* 129 129
+ 134 135
* 12 12
* 5 5
+ 137 138
* 125 139
* 5 12
+ 141 132
* 124 142
+ 140 143
+ 136 144
+ 145 19
* 129 128
+ 147 130
* 124 139
* 125 142
+ 149 150
+ 148 151
+ 152 28
= 146 153
+ 28 128
s 155
+ 156 38
= 157 125
imp 158 109
all 159
imp 160 109
s 12
+ 162 38
= 163 129
imp 164 109
all 165
imp 166 109
* 31 33
= 168 19
* 36 38
= 170 19
* 31 31
* 33 33
+ 172 173
v n16
* 36 36
* 38 38
+ 176 177
* 175 178
v n17
* 38 36
+ 181 170
* 180 182
+ 179 183
+ 174 184
+ 185 19
* 33 31
+ 187 168
* 180 178
* 175 182
+ 189 190
+ 188 191
+ 192 28
= 186 193
+ 28 31
s 195
+ 196 38
= 197 8
imp 198 109
all 199
imp 200 109
v n15
+ 175 202
+ 203 38
+ 8 31
= 204 205
imp 206 109
all 207
imp 208 109
imp 201 209
imp 194 210
imp 171 211
imp 169 212
all 213
all 214
all 215
all 216
imp 217 109
imp 167 218
imp 219 109
imp 220 109
imp 161 221
imp 222 109
= 22 19
= 14 19
* 125 10
* 124 15
+ 226 227
+ 4 228
+ 229 19
* 124 10
* 125 15
+ 231 232
+ 23 233
+ 234 28
= 230 235
+ 28 0
s 237
+ 238 38
= 239 5
imp 240 109
all 241
imp 242 109
s 6
+ 244 38
= 245 2
imp 246 109
all 247
imp 248 109
* 0 128
* 2 129
+ 250 251
* 6 5
* 8 12
+ 253 254
* 124 255
* 8 5
* 6 12
+ 257 258
* 125 259
+ 256 260
+ 252 261
+ 262 33
* 2 128
* 0 129
+ 264 265
* 125 255
* 124 259
+ 267 268
+ 266 269
+ 270 31
= 263 271
* 0 5
* 2 12
+ 273 274
* 6 128
* 8 129
+ 276 277
+ 275 278
+ 279 38
* 2 5
* 0 12
+ 281 282
* 8 128
* 6 129
+ 284 285
+ 283 286
+ 287 36
= 280 288
* 31 128
* 33 129
+ 290 291
* 36 12
* 38 5
+ 293 294
* 124 295
* 38 12
* 36 5
+ 297 298
* 125 299
+ 296 300
+ 292 301
+ 302 2
* 33 128
* 31 129
+ 304 305
* 125 295
* 124 299
+ 307 308
+ 306 309
+ 310 0
= 303 311
* 31 12
* 33 5
+ 313 314
* 36 128
* 38 129
+ 316 317
+ 315 318
+ 319 8
* 33 12
* 31 5
+ 321 322
* 38 128
* 36 129
+ 324 325
+ 323 326
+ 327 6
= 320 328
imp 329 109
imp 225 330
imp 331 109
imp 332 109
imp 312 333
imp 334 109
imp 335 109
imp 224 336
imp 337 109
imp 289 338
imp 171 339
imp 272 340
imp 169 341
imp 249 342
imp 243 343
imp 236 344
imp 225 345
imp 224 346
imp 223 347
imp 154 348
imp 133 349
imp 131 350
imp 127 351
all 352
all 353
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
all 364
all 365
imp 123 366"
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
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
v n7
* 69 69
v n6
* 71 71
+ 70 72
v n8
v n5
* 75 75
v n4
* 77 77
+ 76 78
* 74 79
v n9
* 77 75
* 75 77
+ 82 83
* 81 84
+ 80 85
+ 73 86
+ 87 0
* 71 69
* 69 71
+ 89 90
* 81 79
* 74 84
+ 92 93
+ 91 94
s 0
+ 95 96
= 88 97
v n3
* 99 69
* 17 71
+ 100 101
* 5 77
* 1 75
+ 103 104
* 81 105
* 1 77
* 5 75
+ 107 108
* 74 109
+ 106 110
+ 102 111
* 112 69
* 17 69
* 99 71
+ 114 115
* 74 105
* 81 109
+ 117 118
+ 116 119
* 120 71
+ 113 121
* 99 77
* 17 75
+ 123 124
* 5 69
* 1 71
+ 126 127
+ 125 128
* 129 75
* 17 77
* 99 75
+ 131 132
* 1 69
* 5 71
+ 134 135
+ 133 136
* 137 77
+ 130 138
* 81 139
* 137 75
* 129 77
+ 141 142
* 74 143
+ 140 144
+ 122 145
+ 146 17
* 120 69
* 112 71
+ 148 149
* 74 139
* 81 143
+ 151 152
+ 150 153
+ 154 99
= 147 155
* 112 75
* 120 77
+ 157 158
* 129 69
* 137 71
+ 160 161
+ 159 162
+ 163 1
* 120 75
* 112 77
+ 165 166
* 137 69
* 129 71
+ 168 169
+ 167 170
+ 171 5
= 164 172
bot
imp 173 174
imp 156 175
imp 176 174
imp 98 177
all 178
all 179
all 180
all 181
all 182
all 183
all 184
all 185
all 186
all 187
imp 188 188
+ 75 17
+ 77 99
= 190 191
+ 99 1
= 193 18
+ 75 1
+ 77 5
= 195 196
imp 194 197
imp 192 198
all 199
all 200
all 201
all 202
all 203
all 204
+ 69 77
+ 71 75
= 206 207
+ 69 99
+ 77 1
+ 209 210
+ 71 17
+ 75 5
+ 212 213
= 211 214
imp 194 215
imp 208 216
all 217
all 218
all 219
all 220
all 221
all 222
all 223
all 224
* 75 5
* 77 1
+ 226 227
* 99 1
+ 56 229
+ 228 230
* 77 5
* 75 1
+ 232 233
* 99 5
+ 235 57
+ 234 236
= 231 237
imp 192 238
all 239
all 240
all 241
all 242
all 243
all 244
* 69 99
* 71 17
+ 246 247
+ 248 234
* 71 99
* 69 17
+ 250 251
+ 252 228
= 249 253
imp 194 254
imp 208 255
all 256
all 257
all 258
all 259
all 260
all 261
all 262
all 263
+ 5 17
+ 1 99
= 265 266
imp 194 267
all 268
all 269
all 270
all 271
v n11
* 69 273
v n10
* 71 275
+ 274 276
v n13
* 75 74
* 77 81
+ 279 280
* 278 281
v n12
* 77 74
* 75 81
+ 284 285
* 283 286
+ 282 287
+ 277 288
* 289 273
* 71 273
* 69 275
+ 291 292
* 283 281
* 278 286
+ 294 295
+ 293 296
* 297 275
+ 290 298
* 69 74
* 71 81
+ 300 301
* 75 273
* 77 275
+ 303 304
+ 302 305
* 306 81
* 71 74
* 69 81
+ 308 309
* 77 273
* 75 275
+ 311 312
+ 310 313
* 314 74
+ 307 315
* 278 316
* 314 81
* 306 74
+ 318 319
* 283 320
+ 317 321
+ 299 322
+ 323 71
* 297 273
* 289 275
+ 325 326
* 283 316
* 278 320
+ 328 329
+ 327 330
+ 331 69
= 324 332
* 289 81
* 297 74
+ 334 335
* 306 273
* 314 275
+ 337 338
+ 336 339
+ 340 77
* 297 81
* 289 74
+ 342 343
* 314 273
* 306 275
+ 345 346
+ 344 347
+ 348 75
= 341 349
imp 350 174
imp 333 351
imp 352 174
* 99 273
* 17 275
+ 354 355
* 5 81
* 1 74
+ 357 358
* 278 359
* 1 81
* 5 74
+ 361 362
* 283 363
+ 360 364
+ 356 365
+ 366 71
* 17 273
* 99 275
+ 368 369
* 283 359
* 278 363
+ 371 372
+ 370 373
+ 374 69
= 367 375
= 83 0
* 99 81
* 17 74
+ 378 379
* 5 273
* 1 275
+ 381 382
+ 380 383
+ 384 77
* 17 81
* 99 74
+ 386 387
* 1 273
* 5 275
+ 389 390
+ 388 391
+ 392 75
= 385 393
imp 394 174
imp 377 395
imp 396 174
imp 397 174
imp 376 398
imp 399 174
= 90 0
hyp
mp 401 402 402
+ 366 331
+ 374 323
= 404 405
* 77 283
+ 407 354
v n14
+ 355 357
* 409 410
+ 390 386
* 278 412
+ 411 413
+ 408 414
* 69 283
* 74 273
+ 416 417
+ 301 312
* 278 419
+ 285 276
* 409 421
+ 420 422
+ 418 423
* 424 283
* 74 283
+ 426 274
* 409 419
* 278 421
+ 428 429
+ 427 430
* 431 273
+ 425 432
* 74 81
+ 434 292
* 71 283
+ 436 303
+ 435 437
* 438 275
* 74 275
+ 309 440
* 75 283
+ 442 291
+ 441 443
* 444 81
+ 439 445
* 278 446
* 444 275
* 438 81
+ 448 449
* 409 450
+ 447 451
+ 433 452
+ 415 453
* 99 283
+ 455 311
* 278 410
* 409 412
+ 457 458
+ 456 459
* 431 283
* 424 273
+ 461 462
* 409 446
* 278 450
+ 464 465
+ 463 466
+ 460 467
= 454 468
+ 467 1
+ 453 74
= 470 471
+ 415 1
+ 460 74
= 473 474
imp 472 475
imp 469 476
* 75 278
+ 478 407
v n15
* 480 356
* 409 370
+ 481 482
+ 479 483
* 74 278
* 81 283
+ 485 486
+ 292 291
* 409 488
+ 276 274
* 480 490
+ 489 491
+ 487 492
* 493 278
* 81 278
+ 495 426
* 480 488
* 409 490
+ 497 498
+ 496 499
* 500 283
+ 494 501
* 81 275
+ 503 417
* 69 278
+ 505 436
+ 504 506
* 507 273
* 81 273
+ 440 509
* 71 278
+ 511 416
+ 510 512
* 513 275
+ 508 514
* 409 515
* 513 273
* 507 275
+ 517 518
* 480 519
+ 516 520
+ 502 521
+ 484 522
* 77 278
+ 524 442
* 409 356
* 480 370
+ 526 527
+ 525 528
* 500 278
* 493 283
+ 530 531
* 480 515
* 409 519
+ 533 534
+ 532 535
+ 529 536
= 523 537
+ 536 1
+ 522 5
= 539 540
+ 484 1
+ 529 5
= 542 543
imp 541 544
imp 538 545
all 546
* 71 409
+ 548 478
v n16
* 550 408
* 480 456
+ 551 552
+ 549 553
+ 554 17
* 75 409
+ 556 511
* 480 408
* 550 456
+ 558 559
+ 557 560
* 275 409
+ 562 495
+ 417 416
* 550 564
+ 274 426
* 480 566
+ 565 567
+ 563 568
* 569 409
* 81 409
* 275 278
+ 571 572
* 480 564
* 550 566
+ 574 575
+ 573 576
* 577 278
+ 570 578
* 275 273
+ 580 486
* 74 409
+ 582 505
+ 581 583
* 584 283
* 275 283
+ 509 586
* 69 409
+ 588 485
+ 587 589
* 590 273
+ 585 591
* 550 592
* 590 283
* 584 273
+ 594 595
* 480 596
+ 593 597
+ 579 598
+ 561 599
= 555 600
+ 599 1
= 602 18
+ 554 1
+ 561 5
= 604 605
imp 603 606
imp 601 607
all 608
all 609
* 69 480
+ 611 548
v n17
* 613 479
* 550 525
+ 614 615
+ 612 616
+ 617 17
* 71 480
+ 619 588
* 550 479
* 613 525
+ 621 622
+ 620 623
+ 624 99
= 618 625
+ 617 1
+ 624 5
= 627 628
imp 194 629
imp 626 630
all 631
all 632
all 633
* 74 550
+ 635 611
v n18
* 637 549
* 613 557
+ 638 639
+ 636 640
+ 641 17
= 642 191
+ 641 1
= 644 196
imp 194 645
imp 643 646
all 647
all 648
all 649
all 650
spec 204 366 402
spec 651 374 652
spec 634 323 653
spec 610 331 654
spec 547 69 655
spec 477 71 656
+ 365 330
+ 373 322
= 658 659
+ 356 327
+ 370 299
= 661 662
+ 408 433
+ 456 463
= 664 665
+ 414 1
+ 459 466
= 667 668
+ 433 1
+ 415 670
= 671 468
imp 669 672
imp 666 673
+ 479 502
+ 525 532
= 675 676
+ 483 1
+ 528 5
= 678 679
+ 502 1
+ 484 681
+ 532 5
+ 529 683
= 682 684
imp 680 685
imp 677 686
all 687
* 577 409
* 569 278
+ 689 690
+ 549 691
+ 557 579
= 692 693
+ 553 1
= 695 18
+ 691 1
+ 554 697
+ 557 17
+ 579 5
+ 699 700
= 698 701
imp 696 702
imp 694 703
all 704
all 705
* 275 480
* 273 409
+ 707 708
+ 486 485
* 550 710
+ 426 495
* 613 712
+ 711 713
+ 709 714
* 715 480
* 273 480
+ 717 562
* 613 710
* 550 712
+ 719 720
+ 718 721
* 722 409
+ 716 723
+ 612 724
* 722 480
* 715 409
+ 726 727
+ 620 728
= 725 729
+ 612 99
+ 724 1
+ 731 732
+ 620 17
+ 728 5
+ 734 735
= 733 736
imp 194 737
imp 730 738
all 739
all 740
all 741
+ 636 77
* 69 550
* 74 480
+ 744 745
* 283 550
+ 747 717
+ 572 571
* 637 749
+ 495 562
* 613 751
+ 750 752
+ 748 753
* 754 550
* 273 550
* 283 480
+ 756 757
* 613 749
* 637 751
+ 759 760
+ 758 761
* 762 480
+ 755 763
+ 746 764
= 743 765
+ 636 99
+ 767 210
+ 746 17
+ 764 5
+ 769 770
= 768 771
imp 194 772
imp 766 773
all 774
all 775
all 776
all 777
* 81 613
+ 779 635
+ 780 77
* 74 613
* 81 550
+ 782 783
+ 784 75
= 781 785
+ 780 99
+ 787 210
+ 784 17
+ 789 213
= 788 790
imp 194 791
imp 786 792
all 793
all 794
all 795
all 796
all 797
* 275 637
+ 799 779
+ 800 77
= 801 207
+ 800 99
+ 803 210
= 804 214
imp 194 805
imp 802 806
all 807
all 808
all 809
all 810
all 811
all 812
spec 224 356 402
spec 813 370 814
spec 798 299 815
spec 778 327 816
spec 742 365 817
spec 706 373 818
spec 688 322 819
spec 674 330 820
+ 273 275
+ 275 273
= 822 823
+ 99 297
+ 17 289
= 825 826
+ 77 424
+ 99 431
= 828 829
+ 283 1
+ 273 283
= 831 832
* 431 1
+ 425 834
+ 408 835
* 424 1
+ 461 837
+ 456 838
= 836 839
imp 833 840
imp 830 841
+ 75 493
+ 77 500
= 843 844
+ 278 1
+ 283 5
= 846 847
* 493 5
* 500 1
+ 849 850
+ 479 851
* 500 5
* 493 1
+ 853 854
+ 525 855
= 852 856
imp 848 857
imp 845 858
all 859
+ 71 577
+ 75 569
= 861 862
+ 409 1
= 864 18
* 75 17
+ 548 866
* 577 5
* 569 1
+ 868 869
+ 867 870
+ 556 247
* 569 5
* 577 1
+ 873 874
+ 872 875
= 871 876
imp 865 877
imp 863 878
all 879
all 880
+ 69 715
+ 71 722
= 882 883
* 715 5
* 722 1
+ 885 886
+ 248 887
* 722 5
* 715 1
+ 889 890
+ 252 891
= 888 892
imp 194 893
imp 884 894
all 895
all 896
all 897
+ 74 77
+ 69 754
= 899 900
* 74 99
+ 902 251
* 754 1
+ 232 904
+ 903 905
* 74 17
+ 246 907
* 754 5
+ 909 227
+ 908 910
= 906 911
imp 194 912
imp 901 913
all 914
all 915
all 916
all 917
+ 81 77
+ 74 75
= 919 920
* 81 99
+ 922 907
+ 923 234
* 81 17
+ 902 925
+ 926 228
= 924 927
imp 194 928
imp 921 929
all 930
all 931
all 932
all 933
all 934
+ 275 77
= 936 207
* 275 99
+ 938 247
+ 939 234
* 275 17
+ 250 941
+ 942 228
= 940 943
imp 194 944
imp 937 945
all 946
all 947
all 948
all 949
all 950
all 951
spec 263 99 402
spec 952 17 953
spec 935 289 954
spec 918 297 955
spec 898 273 956
spec 881 275 957
spec 860 273 958
spec 842 275 959
+ 289 17
+ 297 99
= 961 962
+ 431 1
+ 424 77
= 964 965
+ 1 431
= 828 967
imp 966 968
+ 500 1
+ 493 5
= 970 971
+ 5 493
+ 1 500
= 973 974
imp 972 975
all 976
+ 569 1
= 978 18
+ 1 569
= 265 980
imp 979 981
all 982
all 983
spec 271 289 402
spec 984 297 985
spec 977 99 986
spec 969 17 987
mp 963 988 402
mp 827 960 989
+ 1 283
= 831 991
spec 15 273 402
spec 992 275 993
mp 824 990 994
mp 663 821 995
+ 359 320
+ 363 316
= 997 998
+ 278 283
+ 283 278
= 1000 1001
+ 409 278
+ 278 409
= 1003 1004
+ 410 1
+ 412 446
= 1006 1007
* 409 1
+ 447 1009
+ 414 1010
* 278 1
+ 464 1012
+ 459 1013
= 1011 1014
imp 1008 1015
imp 1005 1016
+ 480 409
+ 409 480
= 1018 1019
+ 356 1
+ 370 5
= 1021 1022
* 409 5
* 480 1
+ 1024 1025
+ 483 1026
* 480 5
+ 1028 1009
+ 528 1029
= 1027 1030
imp 1023 1031
imp 1020 1032
all 1033
+ 550 480
+ 480 550
= 1035 1036
+ 408 1
= 1038 18
* 480 17
+ 551 1040
* 550 1
+ 1028 1042
+ 1041 1043
* 550 17
+ 558 1045
* 550 5
+ 1047 1025
+ 1046 1048
= 1044 1049
imp 1039 1050
imp 1037 1051
all 1052
all 1053
+ 613 550
+ 550 613
= 1055 1056
* 613 99
+ 1058 1045
* 613 1
+ 1047 1060
+ 1059 1061
* 550 99
* 613 17
+ 1063 1064
* 613 5
+ 1066 1042
+ 1065 1067
= 1062 1068
imp 194 1069
imp 1057 1070
all 1071
all 1072
all 1073
+ 637 77
+ 613 637
= 1075 1076
* 637 99
+ 1078 1064
* 637 1
+ 232 1080
+ 1079 1081
* 637 17
+ 1058 1083
* 637 5
+ 1085 227
+ 1084 1086
= 1082 1087
imp 194 1088
imp 1077 1089
all 1090
all 1091
all 1092
all 1093
v n19
+ 1095 77
+ 637 75
= 1096 1097
* 1095 99
+ 1099 1083
+ 1100 234
* 1095 17
+ 1078 1102
+ 1103 228
= 1101 1104
imp 194 1105
imp 1098 1106
all 1107
all 1108
all 1109
all 1110
all 1111
v n20
+ 1113 77
= 1114 207
* 1113 99
+ 1116 247
+ 1117 234
* 1113 17
+ 250 1119
+ 1120 228
= 1118 1121
imp 194 1122
imp 1115 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
spec 263 278 402
spec 1130 283 1131
spec 1112 278 1132
spec 1094 283 1133
spec 1074 359 1134
spec 1054 363 1135
spec 1034 316 1136
spec 1017 320 1137
+ 1 409
= 864 1139
spec 15 278 402
spec 1140 283 1141
mp 1002 1138 1142
+ 81 74
+ 74 81
= 1144 1145
+ 5 314
+ 1 306
= 1147 1148
+ 17 444
+ 5 438
= 1150 1151
+ 275 1
+ 81 275
= 1153 1154
* 438 1
+ 448 1156
+ 410 1157
* 444 1
+ 439 1159
+ 412 1160
= 1158 1161
imp 1155 1162
imp 1152 1163
+ 99 513
+ 17 507
= 1165 1166
+ 273 1
+ 275 5
= 1168 1169
* 513 5
* 507 1
+ 1171 1172
+ 356 1173
* 507 5
* 513 1
+ 1175 1176
+ 370 1177
= 1174 1178
imp 1170 1179
imp 1167 1180
all 1181
+ 77 590
+ 99 584
= 1183 1184
= 831 18
* 99 17
+ 407 1187
* 590 5
* 584 1
+ 1189 1190
+ 1188 1191
* 77 17
+ 455 1193
* 584 5
* 590 1
+ 1195 1196
+ 1194 1197
= 1192 1198
imp 1186 1199
imp 1185 1200
all 1201
all 1202
* 273 278
+ 586 1204
+ 745 571
+ 1205 1206
+ 75 1207
* 273 283
+ 1209 572
* 81 480
+ 1211 582
+ 1210 1212
+ 77 1213
= 1208 1214
* 75 99
+ 1216 1193
* 1207 5
* 1213 1
+ 1218 1219
+ 1217 1220
* 77 99
+ 1222 866
* 1213 5
* 1207 1
+ 1224 1225
+ 1223 1226
= 1221 1227
imp 194 1228
imp 1215 1229
all 1230
all 1231
all 1232
+ 71 77
* 283 278
+ 1235 708
* 275 550
+ 1237 1211
+ 1236 1238
+ 75 1239
= 1234 1240
+ 250 866
* 1239 1
+ 232 1243
+ 1242 1244
+ 1216 247
* 1239 5
+ 1247 227
+ 1246 1248
= 1245 1249
imp 194 1250
imp 1241 1251
all 1252
all 1253
all 1254
all 1255
= 899 207
+ 902 247
+ 1258 234
+ 250 907
+ 1260 228
= 1259 1261
imp 194 1262
imp 1257 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
spec 263 5 402
spec 1270 1 1271
spec 261 306 1272
spec 1256 314 1273
spec 1233 81 1274
spec 1203 74 1275
spec 1182 81 1276
spec 1164 74 1277
+ 306 1
+ 314 5
= 1279 1280
+ 438 1
+ 444 17
= 1282 1283
+ 1 438
= 1150 1285
imp 1284 1286
+ 507 1
+ 513 5
= 1288 1289
+ 5 513
+ 1 507
= 1291 1292
imp 1290 1293
all 1294
+ 584 1
= 1296 18
+ 1 584
= 265 1298
imp 1297 1299
all 1300
all 1301
spec 271 306 402
spec 1302 314 1303
spec 1295 5 1304
spec 1287 1 1305
mp 1281 1306 402
mp 1149 1278 1307
+ 1 275
= 1153 1309
spec 15 81 402
spec 1310 74 1311
mp 1146 1308 1312
mp 999 1143 1313
mp 660 996 1314
mp 406 657 1315
mp 333 1316 402
mp 376 402 1317
mp 377 402 402
+ 384 348
+ 392 340
= 1320 1321
+ 304 378
* 17 283
+ 1324 381
+ 1323 1325
* 424 275
* 431 81
+ 1327 1328
* 444 283
* 438 273
+ 1330 1331
+ 1329 1332
+ 1326 1333
+ 369 280
* 5 283
+ 1336 368
+ 1335 1337
* 431 275
* 424 81
+ 1339 1340
* 438 283
* 444 273
+ 1342 1343
+ 1341 1344
+ 1338 1345
= 1334 1346
+ 1345 1
+ 1333 71
= 1348 1349
+ 1326 1
+ 1338 71
= 1351 1352
imp 1350 1353
imp 1347 1354
* 99 278
+ 1356 1324
+ 305 1357
* 493 273
* 500 275
+ 1359 1360
* 513 278
* 507 283
+ 1362 1363
+ 1361 1364
+ 1358 1365
* 17 278
+ 1367 455
+ 313 1368
* 500 273
* 493 275
+ 1370 1371
* 507 278
* 513 283
+ 1373 1374
+ 1372 1375
+ 1369 1376
= 1366 1377
+ 1376 1
+ 1365 5
= 1379 1380
+ 1358 1
+ 1369 5
= 1382 1383
imp 1381 1384
imp 1378 1385
all 1386
* 77 409
+ 1388 1356
+ 437 1389
+ 1390 17
* 99 409
+ 1392 524
+ 443 1393
* 569 283
* 577 273
+ 1395 1396
* 584 409
* 590 278
+ 1398 1399
+ 1397 1400
+ 1394 1401
= 1391 1402
+ 1401 1
= 1404 18
+ 1390 1
+ 1394 5
= 1406 1407
imp 1405 1408
imp 1403 1409
all 1410
all 1411
* 75 480
+ 1413 1388
+ 506 1414
+ 1415 17
* 77 480
+ 1417 556
+ 512 1418
+ 1419 99
= 1416 1420
+ 1415 1
+ 1419 5
= 1422 1423
imp 194 1424
imp 1421 1425
all 1426
all 1427
all 1428
* 71 550
+ 1430 1413
+ 583 1431
+ 1432 17
= 1433 191
+ 1432 1
= 1435 196
imp 194 1436
imp 1434 1437
all 1438
all 1439
all 1440
all 1441
spec 204 384 402
spec 1442 392 1443
spec 1429 340 1444
spec 1412 348 1445
spec 1387 75 1446
spec 1355 77 1447
+ 383 347
+ 391 339
= 1449 1450
+ 380 344
+ 388 336
= 1452 1453
+ 1323 1329
+ 1335 1341
= 1455 1456
+ 1325 1
+ 1337 1344
= 1458 1459
+ 1329 1
+ 1326 1461
= 1462 1346
imp 1460 1463
imp 1457 1464
+ 305 1361
+ 313 1372
= 1466 1467
+ 1357 1
+ 1368 5
= 1469 1470
+ 1361 1
+ 1358 1472
+ 1372 5
+ 1369 1474
= 1473 1475
imp 1471 1476
imp 1468 1477
all 1478
* 577 283
* 569 273
+ 1480 1481
+ 437 1482
+ 443 1397
= 1483 1484
+ 1389 1
= 1486 18
+ 1482 1
+ 1390 1488
+ 443 17
+ 1397 5
+ 1490 1491
= 1489 1492
imp 1487 1493
imp 1485 1494
all 1495
all 1496
* 715 278
* 722 283
+ 1498 1499
+ 506 1500
* 722 278
* 715 283
+ 1502 1503
+ 512 1504
= 1501 1505
+ 506 99
+ 1500 1
+ 1507 1508
+ 512 17
+ 1504 5
+ 1510 1511
= 1509 1512
imp 194 1513
imp 1506 1514
all 1515
all 1516
all 1517
+ 583 77
* 754 409
* 762 278
+ 1520 1521
+ 589 1522
= 1519 1523
+ 583 99
+ 1525 210
+ 589 17
+ 1522 5
+ 1527 1528
= 1526 1529
imp 194 1530
imp 1524 1531
all 1532
all 1533
all 1534
all 1535
+ 1212 77
+ 1206 75
= 1537 1538
+ 1212 99
+ 1540 210
+ 1206 17
+ 1542 213
= 1541 1543
imp 194 1544
imp 1539 1545
all 1546
all 1547
all 1548
all 1549
all 1550
+ 1238 77
= 1552 207
+ 1238 99
+ 1554 210
= 1555 214
imp 194 1556
imp 1553 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
spec 224 380 402
spec 1564 388 1565
spec 1551 336 1566
spec 1536 344 1567
spec 1518 383 1568
spec 1497 391 1569
spec 1479 339 1570
spec 1465 347 1571
+ 1327 834
+ 1323 1573
+ 1339 837
+ 1335 1575
= 1574 1576
imp 1155 1577
imp 830 1578
+ 305 851
+ 313 855
= 1580 1581
imp 1170 1582
imp 845 1583
all 1584
+ 436 866
+ 1586 870
+ 442 247
+ 1588 875
= 1587 1589
imp 1186 1590
imp 863 1591
all 1592
all 1593
spec 898 81 956
spec 1594 74 1595
spec 1585 81 1596
spec 1579 74 1597
mp 827 1598 989
mp 1146 1599 1312
mp 1454 1572 1600
+ 1330 1156
+ 1325 1602
+ 1342 1159
+ 1337 1604
= 1603 1605
imp 833 1606
imp 1152 1607
+ 1357 1173
+ 1368 1177
= 1609 1610
imp 848 1611
imp 1167 1612
all 1613
+ 1388 1187
+ 1615 1191
+ 1392 1193
+ 1617 1197
= 1616 1618
imp 865 1619
imp 1185 1620
all 1621
all 1622
spec 1233 273 1274
spec 1623 275 1624
spec 1614 273 1625
spec 1608 275 1626
mp 1149 1627 1307
mp 824 1628 994
mp 1451 1601 1629
mp 1322 1448 1630
mp 350 1631 402
mp 394 1319 1632
intro 1633
mp 397 1318 1634
intro 1635
mp 400 403 1636
intro 1637
intro 1638
mp 350 402 402
intro 1640
intro 1641
mp 352 402 1642
intro 1643
dne 1644
mp 350 1639 1645
intro 1646
mp 333 402 402
intro 1648
intro 1649
mp 352 402 1650
intro 1651
dne 1652
mp 333 1647 1653
intro 1654
* 273 273
* 275 275
+ 1656 1657
* 81 81
* 74 74
+ 1659 1660
* 283 1661
* 81 74
+ 434 1663
* 278 1664
+ 1662 1665
+ 1658 1666
+ 1667 0
* 273 275
+ 580 1669
* 278 1661
* 283 1664
+ 1671 1672
+ 1670 1673
+ 1674 96
= 1668 1675
* 283 283
+ 1677 1656
+ 1657 1659
* 278 1679
* 275 81
+ 503 1681
* 409 1682
+ 1680 1683
+ 1678 1684
+ 1685 0
* 283 273
+ 1209 1687
* 409 1679
* 278 1682
+ 1689 1690
+ 1688 1691
+ 1692 96
= 1686 1693
+ 301 382
* 409 1695
+ 361 276
* 278 1697
+ 1696 1698
+ 427 1699
* 1700 283
* 278 1695
* 409 1697
+ 1702 1703
+ 418 1704
* 1705 273
+ 1701 1706
+ 436 389
+ 435 1708
* 1709 275
* 1 283
+ 1711 291
+ 441 1712
* 1713 81
+ 1710 1714
* 409 1715
* 1713 275
* 1709 81
+ 1717 1718
* 278 1719
+ 1716 1720
+ 1707 1721
+ 1722 69
* 1705 283
* 1700 273
+ 1724 1725
* 278 1715
* 409 1719
+ 1727 1728
+ 1726 1729
+ 1730 74
= 1723 1731
* 1700 275
* 1705 81
+ 1733 1734
* 1709 283
* 1713 273
+ 1736 1737
+ 1735 1738
+ 1739 1
* 1705 275
* 1700 81
+ 1741 1742
* 1713 283
* 1709 273
+ 1744 1745
+ 1743 1746
+ 1747 71
= 1740 1748
imp 1749 174
imp 1732 1750
imp 1751 174
imp 1694 1752
* 278 278
+ 1754 1677
* 409 1658
* 480 1670
+ 1756 1757
+ 1755 1758
+ 1759 0
* 278 283
+ 1235 1761
* 480 1658
* 409 1670
+ 1763 1764
+ 1762 1765
+ 1766 96
= 1760 1767
+ 390 389
* 480 1769
+ 382 381
* 409 1771
+ 1770 1772
+ 496 1773
* 1774 278
* 409 1769
* 480 1771
+ 1776 1777
+ 487 1778
* 1779 283
+ 1775 1780
* 5 278
+ 1782 1711
+ 504 1783
* 1784 273
* 1 278
+ 1786 1336
+ 510 1787
* 1788 275
+ 1785 1789
* 480 1790
* 1788 273
* 1784 275
+ 1792 1793
* 409 1794
+ 1791 1795
+ 1781 1796
+ 1797 74
* 1779 278
* 1774 283
+ 1799 1800
* 409 1790
* 480 1794
+ 1802 1803
+ 1801 1804
+ 1805 81
= 1798 1806
* 1774 273
* 1779 275
+ 1808 1809
* 1784 278
* 1788 283
+ 1811 1812
+ 1810 1813
+ 1814 1
* 1779 273
* 1774 275
+ 1816 1817
* 1788 278
* 1784 283
+ 1819 1820
+ 1818 1821
+ 1822 5
= 1815 1823
imp 1824 174
imp 1807 1825
imp 1826 174
imp 1768 1827
all 1828
* 409 409
+ 1830 1754
* 480 1678
* 550 1688
+ 1832 1833
+ 1831 1834
+ 1835 0
* 278 409
* 409 278
+ 1837 1838
* 550 1678
* 480 1688
+ 1840 1841
+ 1839 1842
+ 1843 96
= 1836 1844
+ 562 1367
+ 381 1711
* 550 1847
+ 389 1336
* 480 1849
+ 1848 1850
+ 1846 1851
* 1852 409
* 17 409
+ 1854 572
* 480 1847
* 550 1849
+ 1856 1857
+ 1855 1858
* 1859 278
+ 1853 1860
+ 580 1324
* 5 409
+ 1863 1786
+ 1862 1864
* 1865 283
+ 368 586
* 1 409
+ 1868 1782
+ 1867 1869
* 1870 273
+ 1866 1871
* 550 1872
* 1870 283
* 1865 273
+ 1874 1875
* 480 1876
+ 1873 1877
+ 1861 1878
+ 1879 17
* 1859 409
* 1852 278
+ 1881 1882
* 480 1872
* 550 1876
+ 1884 1885
+ 1883 1886
+ 1887 275
= 1880 1888
* 1852 283
* 1859 273
+ 1890 1891
* 1865 409
* 1870 278
+ 1893 1894
+ 1892 1895
+ 1896 1
* 1859 283
* 1852 273
+ 1898 1899
* 1870 409
* 1865 278
+ 1901 1902
+ 1900 1903
+ 1904 5
= 1897 1905
imp 1906 174
imp 1889 1907
imp 1908 174
imp 1845 1909
all 1910
all 1911
* 480 480
+ 1913 1830
* 550 1755
* 613 1762
+ 1915 1916
+ 1914 1917
+ 1918 0
* 409 480
* 480 409
+ 1920 1921
* 613 1755
* 550 1762
+ 1923 1924
+ 1922 1925
+ 1926 96
= 1919 1927
* 99 480
+ 1929 1854
+ 1336 1786
* 613 1931
+ 1711 1782
* 550 1933
+ 1932 1934
+ 1930 1935
* 1936 480
* 17 480
+ 1938 1392
* 550 1931
* 613 1933
+ 1940 1941
+ 1939 1942
* 1943 409
+ 1937 1944
+ 455 1367
* 5 480
+ 1947 1868
+ 1946 1948
* 1949 278
+ 1324 1356
* 1 480
+ 1952 1863
+ 1951 1953
* 1954 283
+ 1950 1955
* 613 1956
* 1954 278
* 1949 283
+ 1958 1959
* 550 1960
+ 1957 1961
+ 1945 1962
+ 1963 17
* 1943 480
* 1936 409
+ 1965 1966
* 550 1956
* 613 1960
+ 1968 1969
+ 1967 1970
+ 1971 99
= 1964 1972
* 1936 278
* 1943 283
+ 1974 1975
* 1949 480
* 1954 409
+ 1977 1978
+ 1976 1979
+ 1980 1
* 1943 278
* 1936 283
+ 1982 1983
* 1954 480
* 1949 409
+ 1985 1986
+ 1984 1987
+ 1988 5
= 1981 1989
imp 1990 174
imp 1973 1991
imp 1992 174
imp 1928 1993
all 1994
all 1995
all 1996
* 550 550
+ 1998 1913
+ 1830 78
* 613 2000
* 409 77
+ 1388 2002
* 637 2003
+ 2001 2004
+ 1999 2005
+ 2006 0
* 480 550
* 550 480
+ 2008 2009
* 637 2000
* 613 2003
+ 2011 2012
+ 2010 2013
+ 2014 96
= 2007 2015
* 99 550
+ 2017 1938
+ 103 1868
* 637 2019
+ 107 1863
* 613 2021
+ 2020 2022
+ 2018 2023
* 2024 550
* 17 550
+ 2026 1929
* 613 2019
* 637 2021
+ 2028 2029
+ 2027 2030
* 2031 480
+ 2025 2032
+ 123 1854
* 5 550
+ 2035 1952
+ 2034 2036
* 2037 409
+ 131 1392
* 1 550
+ 2040 1947
+ 2039 2041
* 2042 77
+ 2038 2043
* 637 2044
* 2042 409
* 2037 77
+ 2046 2047
* 613 2048
+ 2045 2049
+ 2033 2050
+ 2051 17
* 2031 550
* 2024 480
+ 2053 2054
* 613 2044
* 637 2048
+ 2056 2057
+ 2055 2058
+ 2059 99
= 2052 2060
* 2024 409
* 2031 77
+ 2062 2063
* 2037 550
* 2042 480
+ 2065 2066
+ 2064 2067
+ 2068 1
* 2031 409
* 2024 77
+ 2070 2071
* 2042 550
* 2037 480
+ 2073 2074
+ 2072 2075
+ 2076 5
= 2069 2077
imp 2078 174
imp 2061 2079
imp 2080 174
imp 2016 2081
all 2082
all 2083
all 2084
all 2085
* 613 613
+ 2087 1998
* 637 79
* 1095 84
+ 2089 2090
+ 2088 2091
+ 2092 0
* 550 613
* 613 550
+ 2094 2095
* 1095 79
* 637 84
+ 2097 2098
+ 2096 2099
+ 2100 96
= 2093 2101
* 99 613
+ 2103 2026
* 1095 105
* 637 109
+ 2105 2106
+ 2104 2107
* 2108 613
* 17 613
+ 2110 2017
* 637 105
* 1095 109
+ 2112 2113
+ 2111 2114
* 2115 550
+ 2109 2116
* 5 613
+ 2118 2040
+ 125 2119
* 2120 75
* 1 613
+ 2122 2035
+ 133 2123
* 2124 77
+ 2121 2125
* 1095 2126
* 2124 75
* 2120 77
+ 2128 2129
* 637 2130
+ 2127 2131
+ 2117 2132
+ 2133 17
* 2115 613
* 2108 550
+ 2135 2136
* 637 2126
* 1095 2130
+ 2138 2139
+ 2137 2140
+ 2141 99
= 2134 2142
* 2108 75
* 2115 77
+ 2144 2145
* 2120 613
* 2124 550
+ 2147 2148
+ 2146 2149
+ 2150 1
* 2115 75
* 2108 77
+ 2152 2153
* 2124 613
* 2120 550
+ 2155 2156
+ 2154 2157
+ 2158 5
= 2151 2159
imp 2160 174
imp 2143 2161
imp 2162 174
imp 2102 2163
all 2164
all 2165
all 2166
all 2167
all 2168
* 637 637
+ 2170 72
* 1113 84
+ 2097 2172
+ 2171 2173
+ 2174 0
* 71 637
* 637 71
+ 2176 2177
* 1113 79
+ 2179 2090
+ 2178 2180
+ 2181 96
= 2175 2182
* 99 637
+ 2184 101
* 1113 105
+ 2186 2113
+ 2185 2187
* 2188 637
* 17 637
+ 2190 115
* 1113 109
+ 2105 2192
+ 2191 2193
* 2194 71
+ 2189 2195
* 5 637
+ 2197 127
+ 125 2198
* 2199 75
* 1 637
+ 2201 135
+ 133 2202
* 2203 77
+ 2200 2204
* 1113 2205
* 2203 75
* 2199 77
+ 2207 2208
* 1095 2209
+ 2206 2210
+ 2196 2211
+ 2212 17
* 2194 637
* 2188 71
+ 2214 2215
* 1095 2205
* 1113 2209
+ 2217 2218
+ 2216 2219
+ 2220 99
= 2213 2221
* 2188 75
* 2194 77
+ 2223 2224
* 2199 637
* 2203 71
+ 2226 2227
+ 2225 2228
+ 2229 1
* 2194 75
* 2188 77
+ 2231 2232
* 2203 637
* 2199 71
+ 2234 2235
+ 2233 2236
+ 2237 5
= 2230 2238
imp 2239 174
imp 2222 2240
imp 2241 174
imp 2183 2242
all 2243
all 2244
all 2245
all 2246
all 2247
all 2248
v n21
* 2250 84
+ 2179 2251
+ 73 2252
+ 2253 0
* 2250 79
+ 2255 2172
+ 91 2256
+ 2257 96
= 2254 2258
* 2250 105
+ 2260 2192
+ 102 2261
* 2262 69
* 2250 109
+ 2186 2264
+ 116 2265
* 2266 71
+ 2263 2267
* 2250 139
* 1113 143
+ 2269 2270
+ 2268 2271
+ 2272 17
* 2266 69
* 2262 71
+ 2274 2275
* 1113 139
* 2250 143
+ 2277 2278
+ 2276 2279
+ 2280 99
= 2273 2281
* 2262 75
* 2266 77
+ 2283 2284
+ 2285 162
+ 2286 1
* 2266 75
* 2262 77
+ 2288 2289
+ 2290 170
+ 2291 5
= 2287 2292
imp 2293 174
imp 2282 2294
imp 2295 174
imp 2259 2296
all 2297
all 2298
all 2299
all 2300
all 2301
all 2302
all 2303
v n22
* 2305 84
+ 80 2306
+ 73 2307
+ 2308 0
* 2305 79
+ 2310 93
+ 91 2311
+ 2312 96
= 2309 2313
* 2305 105
+ 2315 110
+ 102 2316
* 2317 69
* 2305 109
+ 117 2319
+ 116 2320
* 2321 71
+ 2318 2322
* 2305 139
+ 2324 144
+ 2323 2325
+ 2326 17
* 2321 69
* 2317 71
+ 2328 2329
* 2305 143
+ 151 2331
+ 2330 2332
+ 2333 99
= 2327 2334
* 2317 75
* 2321 77
+ 2336 2337
+ 2338 162
+ 2339 1
* 2321 75
* 2317 77
+ 2341 2342
+ 2343 170
+ 2344 5
= 2340 2345
imp 2346 174
imp 2335 2347
imp 2348 174
imp 2314 2349
all 2350
all 2351
all 2352
all 2353
all 2354
all 2355
all 2356
all 2357
mp 188 402 402
spec 187 278 2359
spec 2358 283 2360
spec 2304 273 2361
spec 2249 275 2362
spec 2169 81 2363
spec 2086 74 2364
spec 1997 69 2365
spec 1912 71 2366
spec 1829 75 2367
spec 1753 77 2368
mp 1676 2369 402
mp 353 1655 2370
intro 2371
intro 2372
intro 2373
intro 2374
intro 2375
intro 2376
intro 2377
intro 2378
intro 2379
intro 2380
intro 2381
intro 2382
intro 2383
intro 2384
gen 2385
gen 2386
gen 2387
gen 2388
gen 2389
gen 2390
gen 2391
gen 2392
gen 2393
gen 2394
gen 2395
gen 2396
gen 2397
gen 2398
intro 2399
intro 2400
+ 17 99
= 2402 1
+ 99 17
= 2404 1
+ 1 77
= 210 2406
spec 15 99 402
spec 2407 1 2408
= 1 196
refl 193
law 2411
subst 2410 193 18 402 2412
subst 2405 193 266 2409 2413
= 1 2404
= 193 266
spec 15 17 402
spec 2416 5 2417
refl 18
law 2419
subst 2415 18 265 2418 2420
subst 2403 18 266 2414 2421
intro 2422
gen 2423
gen 2424
gen 2425
gen 2426
mp 272 2401 2427
intro 2428
+ 1217 234
+ 1223 228
= 2430 2431
+ 248 1223
+ 252 1217
= 2433 2434
* 74 77
+ 2436 246
+ 83 250
+ 2437 2438
* 69 77
+ 2440 902
* 71 77
+ 2442 1216
+ 2441 2443
= 2439 2444
+ 2443 1
+ 247 226
+ 2438 2447
= 2446 2448
+ 2437 1
+ 2441 2447
= 2450 2451
imp 2449 2452
imp 2445 2453
* 81 75
+ 2455 2436
* 71 75
+ 2457 2440
+ 2456 2458
* 74 75
* 81 77
+ 2460 2461
* 69 75
+ 2463 2442
+ 2462 2464
= 2459 2465
+ 2464 1
+ 2458 5
= 2467 2468
+ 2456 1
+ 2462 5
= 2470 2471
imp 2469 2472
imp 2466 2473
all 2474
* 275 71
+ 2476 2455
+ 2477 17
* 81 71
* 275 75
+ 2479 2480
* 74 71
+ 2482 2463
+ 2481 2483
= 2478 2484
+ 2483 1
= 2486 18
+ 2477 1
+ 2481 5
= 2488 2489
imp 2487 2490
imp 2485 2491
all 2492
all 2493
* 273 69
+ 2495 2476
+ 2496 17
* 275 69
* 273 71
+ 2498 2499
+ 2500 99
= 2497 2501
+ 2496 1
+ 2500 5
= 2503 2504
imp 194 2505
imp 2502 2506
all 2507
all 2508
all 2509
* 283 74
+ 2511 2495
+ 2512 17
= 2513 191
+ 2512 1
= 2515 196
imp 194 2516
imp 2514 2517
all 2518
all 2519
all 2520
all 2521
spec 204 248 402
spec 2522 252 2523
spec 2510 1217 2524
spec 2494 1223 2525
spec 2475 228 2526
spec 2454 234 2527
+ 69 71
= 920 2529
* 69 1
+ 2436 2531
* 71 1
+ 83 2533
+ 2532 2534
* 74 1
+ 2440 2536
+ 2442 233
+ 2537 2538
= 2535 2539
imp 2530 2540
+ 81 71
+ 74 69
= 2542 2543
* 81 5
+ 2545 2536
* 71 5
+ 2547 2531
+ 2546 2548
* 74 5
* 81 1
+ 2550 2551
* 69 5
+ 2553 2533
+ 2552 2554
= 2549 2555
imp 2544 2556
all 2557
+ 275 17
= 2559 1144
* 275 5
+ 2561 2551
+ 56 2536
+ 2562 2563
* 275 1
+ 2545 2565
+ 2550 57
+ 2566 2567
= 2564 2568
imp 2560 2569
all 2570
all 2571
+ 273 17
+ 275 99
= 2573 2574
* 273 5
+ 2576 2565
+ 2577 230
* 273 1
+ 2561 2579
+ 2580 236
= 2578 2581
imp 2575 2582
all 2583
all 2584
all 2585
+ 283 17
= 2587 191
* 283 5
+ 2589 227
+ 2590 230
* 283 1
+ 232 2592
+ 2593 236
= 2591 2594
imp 2588 2595
all 2596
all 2597
all 2598
all 2599
spec 244 69 402
spec 2600 71 2601
spec 2586 75 2602
spec 2572 77 2603
spec 2558 99 2604
spec 2541 17 2605
mp 208 2606 402
mp 2435 2528 2607
+ 132 131
+ 2609 234
+ 124 123
+ 2611 228
= 2610 2612
+ 1217 2611
+ 1223 2609
= 2614 2615
+ 115 82
+ 2443 2617
* 77 71
+ 2619 132
+ 2438 2620
= 2618 2621
+ 2620 1
+ 2617 2447
= 2623 2624
imp 2625 2449
imp 2622 2626
* 77 69
* 75 71
+ 2628 2629
+ 2464 2630
* 75 69
+ 2632 2619
+ 2458 2633
= 2631 2634
+ 2633 1
+ 2630 5
= 2636 2637
imp 2638 2469
imp 2635 2639
all 2640
+ 2483 17
+ 90 2460
+ 308 2632
+ 2643 2644
= 2642 2645
+ 2644 1
= 2647 18
+ 2643 5
= 2486 2649
imp 2648 2650
imp 2646 2651
all 2652
all 2653
* 81 69
+ 2655 2482
+ 2656 17
* 74 69
+ 2658 2479
+ 2659 99
= 2657 2660
+ 2656 1
+ 2659 5
= 2662 2663
imp 194 2664
imp 2661 2665
all 2666
all 2667
all 2668
* 275 74
+ 2670 2655
+ 2671 17
= 2672 191
+ 2671 1
= 2674 196
imp 194 2675
imp 2673 2676
all 2677
all 2678
all 2679
all 2680
spec 204 1217 402
spec 2681 1223 2682
spec 2669 2609 2683
spec 2654 2611 2684
spec 2641 228 2685
spec 2627 234 2686
= 2618 1
+ 123 132
+ 124 2689
+ 131 2690
= 1 2621
= 2621 1
+ 2611 133
+ 132 2619
+ 2617 2695
= 2696 1
+ 131 2689
+ 124 2698
+ 132 1
+ 115 2700
+ 115 1
+ 132 2702
= 2701 2703
+ 2628 8
+ 2628 1
+ 5 2706
= 2705 2707
all 2708
spec 34 124 402
spec 2709 131 2710
spec 2704 2689 2711
+ 123 133
+ 124 2713
+ 82 2695
+ 115 2715
= 2716 2702
+ 82 2700
+ 82 1
+ 132 2719
= 2718 2720
+ 2629 8
+ 2629 1
+ 5 2723
= 2722 2724
all 2725
spec 34 123 402
spec 2726 131 2727
spec 2721 132 2728
refl 2714
law 2730
subst 2717 2713 2698 2729 2731
+ 2617 1
+ 115 2719
= 2733 2734
+ 2628 5
+ 2736 1
= 2737 2705
all 2738
spec 23 124 402
spec 2739 123 2740
spec 2735 133 2741
subst 2697 2714 2699 2732 2742
subst 2697 2699 2691 2712 2743
+ 2611 2609
+ 2617 2620
= 2746 2733
+ 2619 1
+ 1 2619
= 2748 2749
spec 15 132 402
spec 2750 131 2751
refl 2745
law 2753
subst 2747 2609 133 2752 2754
+ 1 2620
= 2621 2756
= 2438 1
+ 1 82
= 2719 2759
spec 15 123 402
spec 2760 124 2761
+ 123 866
+ 82 250
= 2764 2719
= 2533 127
spec 53 75 402
spec 2766 17 2767
refl 2763
law 2769
subst 2765 866 124 2768 2770
+ 1 250
= 2438 2772
= 233 104
spec 53 77 402
spec 2774 99 2775
refl 1223
law 2777
subst 2773 1222 123 2776 2778
subst 2758 2763 125 2771 2779
subst 2758 125 2611 2762 2780
refl 2615
law 2782
subst 2757 1223 2611 2781 2783
subst 2693 2745 2694 2755 2784
subst 2693 2694 2691 2744 2785
subst 2692 2615 2691 2786 2783
+ 133 2611
+ 2695 2617
= 2789 1
+ 132 2611
+ 131 2791
+ 2619 2617
+ 132 2793
= 2794 2700
= 2793 1
+ 132 123
+ 124 2797
+ 2619 82
+ 115 2799
= 2800 2702
spec 2750 123 2751
refl 2798
law 2803
subst 2801 2797 2689 2802 2804
+ 2619 2702
+ 115 2748
= 2806 2807
+ 2632 8
+ 2632 1
+ 5 2810
= 2809 2811
all 2812
spec 34 132 402
spec 2813 124 2814
spec 2808 123 2815
subst 2796 2798 2690 2805 2816
refl 2792
law 2818
subst 2795 2791 2690 2817 2819
+ 2695 1
+ 132 2748
= 2821 2822
+ 2619 5
+ 2824 1
+ 2619 8
= 2825 2826
all 2827
spec 23 131 402
spec 2828 132 2829
spec 2823 2611 2830
subst 2790 2792 2691 2820 2831
+ 1 2617
= 2618 2833
= 2443 1
+ 132 1193
+ 2619 1216
= 2837 2748
spec 2774 17 2775
refl 2836
law 2840
subst 2838 1193 131 2839 2841
+ 1 1216
= 2443 2843
spec 2766 99 2767
refl 1217
law 2846
subst 2844 1216 132 2845 2847
subst 2835 2836 2609 2842 2848
subst 2835 2609 133 2752 2849
refl 2614
law 2851
subst 2834 1217 133 2850 2852
subst 2688 2788 2691 2832 2853
subst 2688 2691 2615 2787 2854
mp 2616 2687 2855
+ 108 107
+ 2857 234
+ 104 103
+ 2859 228
= 2858 2860
+ 2609 2859
+ 2611 2857
= 2862 2863
+ 135 124
+ 2620 2865
+ 101 108
+ 2617 2867
= 2866 2868
+ 2867 1
+ 2865 2447
= 2870 2871
imp 2872 2625
imp 2869 2873
+ 2633 116
+ 2630 102
= 2875 2876
+ 102 1
+ 116 5
= 2878 2879
imp 2880 2638
imp 2877 2881
all 2882
+ 2644 17
+ 279 89
+ 284 100
+ 2885 2886
= 2884 2887
+ 2886 1
= 2889 18
+ 2885 5
= 2647 2891
imp 2890 2892
imp 2888 2893
all 2894
all 2895
+ 309 308
+ 2897 17
+ 301 300
+ 2899 99
= 2898 2900
+ 2897 1
+ 2899 5
= 2902 2903
imp 194 2904
imp 2901 2905
all 2906
all 2907
all 2908
+ 440 309
+ 2910 17
= 2911 191
+ 2910 1
= 2913 196
imp 194 2914
imp 2912 2915
all 2916
all 2917
all 2918
all 2919
spec 204 2609 402
spec 2920 2611 2921
spec 2909 2857 2922
spec 2896 2859 2923
spec 2883 228 2924
spec 2874 234 2925
= 196 2404
+ 2619 229
+ 135 57
+ 2928 2929
+ 115 227
+ 101 46
+ 2931 2932
= 2930 2933
imp 2927 2934
+ 75 77
= 212 2936
+ 2547 233
+ 56 227
+ 2938 2939
+ 226 2533
+ 232 57
+ 2941 2942
= 2940 2943
imp 2937 2944
all 2945
all 2946
+ 69 17
+ 71 99
= 2948 2949
+ 2554 230
+ 2548 236
= 2951 2952
imp 2950 2953
all 2954
all 2955
all 2956
+ 74 17
= 2958 191
+ 2550 227
+ 2960 230
+ 232 2536
+ 2962 236
= 2961 2963
imp 2959 2964
all 2965
all 2966
all 2967
all 2968
spec 244 99 402
spec 2969 17 2970
spec 2957 5 2971
spec 2947 1 2972
spec 240 75 2973
spec 2935 77 2974
mp 194 2975 402
mp 2864 2926 2976
+ 866 2547
+ 2867 2978
= 2979 1
+ 103 108
+ 104 2981
+ 107 2982
= 1 2871
= 2871 1
+ 2859 109
+ 108 101
+ 2865 2987
= 2988 1
+ 107 2981
+ 104 2990
+ 108 1
+ 135 2992
+ 135 1
+ 108 2994
= 2993 2995
+ 114 8
+ 114 1
+ 5 2998
= 2997 2999
all 3000
spec 34 104 402
spec 3001 107 3002
spec 2996 2981 3003
+ 103 109
+ 104 3005
+ 124 2987
+ 135 3007
= 3008 2994
+ 124 2992
+ 124 1
+ 108 3011
= 3010 3012
+ 115 8
+ 5 2702
= 3014 3015
all 3016
spec 34 103 402
spec 3017 107 3018
spec 3013 108 3019
refl 3006
law 3021
subst 3009 3005 2990 3020 3022
+ 2865 1
+ 135 3011
= 3024 3025
+ 114 5
+ 3027 1
= 3028 2997
all 3029
spec 23 104 402
spec 3030 103 3031
spec 3026 109 3032
subst 2989 3006 2991 3023 3033
subst 2989 2991 2983 3004 3034
= 2871 3024
= 2447 1
+ 101 1
+ 1 101
= 3038 3039
spec 15 108 402
spec 3040 107 3041
+ 108 227
+ 101 226
= 3044 3038
spec 2774 1 2775
refl 3043
law 3047
subst 3045 227 107 3046 3048
+ 1 226
= 2447 3050
spec 2766 5 2767
refl 228
law 3053
subst 3051 226 108 3052 3054
subst 3037 3043 2857 3049 3055
subst 3037 2857 109 3042 3056
refl 2860
law 3058
subst 3036 228 109 3057 3059
subst 2985 2986 2983 3035 3060
subst 2984 2860 2983 3061 3059
+ 109 2859
+ 2987 2865
= 3064 1
+ 108 2859
+ 107 3066
+ 101 2865
+ 108 3068
= 3069 2992
= 3068 1
+ 108 103
+ 104 3072
+ 101 124
+ 135 3074
= 3075 2994
spec 3040 103 3041
refl 3073
law 3078
subst 3076 3072 2981 3077 3079
+ 101 2994
+ 135 3038
= 3081 3082
+ 100 8
+ 100 1
+ 5 3085
= 3084 3086
all 3087
spec 34 108 402
spec 3088 104 3089
spec 3083 103 3090
subst 3071 3073 2982 3080 3091
refl 3067
law 3093
subst 3070 3066 2982 3092 3094
+ 2987 1
+ 108 3038
= 3096 3097
+ 101 5
+ 3099 1
+ 101 8
= 3100 3101
all 3102
spec 23 107 402
spec 3103 108 3104
spec 3098 2859 3105
subst 3065 3067 2983 3095 3106
+ 109 234
+ 2987 2978
= 3109 3096
= 2978 1
+ 1 124
= 3011 3112
spec 15 103 402
spec 3113 104 3114
+ 103 233
+ 124 2547
= 3117 3011
spec 2766 1 2767
refl 3116
law 3120
subst 3118 233 104 3119 3121
+ 1 2547
= 2978 3123
spec 2774 5 2775
refl 234
law 3126
subst 3124 232 103 3125 3127
subst 3111 3116 105 3122 3128
subst 3111 105 2859 3115 3129
refl 3108
law 3131
subst 3110 234 2859 3130 3132
+ 1 2978
= 2979 3134
refl 2858
law 3136
subst 3135 2857 109 3042 3137
subst 2980 3108 3063 3133 3138
subst 2980 3063 2983 3107 3139
subst 2980 2983 2860 3062 3140
mp 2861 2977 3141
mp 2613 2856 3142
mp 2432 2608 3143
intro 3144
intro 3145
gen 3146
gen 3147
gen 3148
gen 3149
gen 3150
gen 3151
gen 3152
gen 3153
mp 264 2429 3154
intro 3155
+ 1187 232
+ 2447 3157
= 3158 1
* 190 5
* 191 1
+ 3160 3161
* 2949 17
* 2936 5
+ 3163 3164
= 3165 1
* 191 5
+ 3167 3161
* 2936 17
+ 3169 3164
= 3170 1
* 190 1
+ 3167 3172
* 2949 5
+ 3169 3174
= 3175 1
* 1 17
* 5 99
+ 3178 103
+ 104 3179
+ 3177 3180
+ 1193 235
+ 2978 3182
= 1 3183
= 3183 1
+ 3177 3178
+ 2859 3186
+ 3178 131
+ 2865 3188
= 3189 1
+ 3177 3179
+ 104 3191
+ 3178 1
+ 135 3193
+ 3178 2994
= 3194 3195
spec 3001 3177 3002
spec 3196 3179 3197
+ 103 3186
+ 104 3199
+ 124 3188
+ 135 3201
= 3202 2994
= 3201 1
+ 103 3178
+ 3177 3205
+ 124 131
+ 3178 3207
= 3208 3193
spec 3113 3178 3114
refl 3206
law 3211
subst 3209 3205 3179 3210 3212
+ 124 3193
+ 3178 3011
= 3214 3215
spec 3017 3177 3018
spec 3216 3178 3217
subst 3204 3206 3191 3213 3218
refl 3200
law 3220
subst 3203 3199 3191 3219 3221
spec 3026 3186 3032
subst 3190 3200 3192 3222 3223
subst 3190 3192 3181 3198 3224
+ 2859 236
+ 2865 3182
= 3227 3024
= 3182 1
+ 3178 3177
+ 131 1
+ 1 131
= 3231 3232
spec 15 3178 402
spec 3233 3177 3234
+ 3178 57
+ 131 235
= 3237 3231
* 1 99
= 229 3239
spec 53 17 402
spec 3240 1 3241
refl 3236
law 3243
subst 3238 57 3177 3242 3244
+ 1 235
= 3182 3246
= 227 107
spec 53 99 402
spec 3248 5 3249
refl 236
law 3251
subst 3247 235 3178 3250 3252
subst 3229 3236 3230 3245 3253
subst 3229 3230 3186 3235 3254
refl 3226
law 3256
subst 3228 236 3186 3255 3257
+ 1 3182
= 3183 3259
refl 237
law 3261
subst 3260 234 2859 3130 3262
subst 3185 3226 3187 3258 3263
subst 3185 3187 3181 3225 3264
subst 3184 237 3181 3265 3262
+ 3177 104
+ 3179 3267
+ 131 124
+ 3178 135
+ 3269 3270
= 3271 1
+ 3177 2859
+ 3178 3273
+ 3178 2865
+ 131 3275
= 3276 1
+ 3178 2859
+ 3177 3278
+ 131 2865
+ 3178 3280
= 3281 3193
+ 131 2994
+ 135 3231
= 3283 3284
+ 132 8
+ 5 2700
= 3286 3287
all 3288
spec 34 3178 402
spec 3289 104 3290
spec 3285 103 3291
refl 3279
law 3293
subst 3282 3278 3180 3292 3294
+ 131 3193
+ 3178 3231
= 3296 3297
spec 3289 3177 3290
spec 3298 2859 3299
subst 3277 3279 3181 3295 3300
+ 103 3267
+ 3178 3302
+ 124 3270
+ 131 3304
= 3305 3231
= 3304 1
+ 3177 105
+ 124 135
+ 3178 3309
= 3310 3193
refl 3308
law 3312
subst 3311 105 2859 3115 3313
spec 3216 104 3217
subst 3307 3308 3273 3314 3315
refl 3303
law 3317
subst 3306 3302 3273 3316 3318
+ 3269 1
+ 131 3011
= 3320 3321
+ 132 5
+ 3323 1
= 3324 3286
all 3325
spec 23 3178 402
spec 3326 103 3327
spec 3322 3267 3328
subst 3272 3303 3274 3319 3329
subst 3272 3274 3181 3301 3330
+ 3179 3172
+ 3269 3174
= 3333 3320
= 3174 1
+ 17 75
* 3336 1
+ 99 71
* 3338 5
= 3339 1
+ 57 233
+ 235 2547
= 3342 1
+ 3177 233
+ 3178 2547
= 3345 3193
refl 3344
law 3347
subst 3346 233 104 3119 3348
= 3342 3123
refl 3341
law 3351
subst 3350 57 3177 3242 3352
subst 3343 3344 3267 3349 3353
* 3338 1
+ 229 2533
= 3355 3356
* 196 1
+ 227 46
= 3358 3359
all 3360
spec 67 17 402
spec 3361 75 3362
spec 3357 1 3363
subst 3340 3341 3267 3354 3364
= 3174 51
+ 71 1
+ 1 71
= 3367 3368
spec 15 75 402
spec 3369 17 3370
refl 3172
law 3372
subst 3366 190 3336 3371 3373
subst 3335 3337 3267 3365 3374
refl 3332
law 3376
subst 3334 3172 3267 3375 3377
+ 1 3174
= 3175 3379
= 3169 1
+ 99 77
* 3382 5
+ 77 75
* 3384 17
= 3385 1
+ 235 232
+ 1193 866
= 3388 1
+ 3178 232
+ 131 866
= 3391 3231
refl 3390
law 3393
subst 3392 232 103 3125 3394
+ 1 866
= 3388 3396
refl 3387
law 3398
subst 3397 235 3178 3250 3399
subst 3389 3390 3179 3395 3400
* 3384 1
+ 227 233
= 3402 3403
* 213 1
+ 233 46
= 3405 3406
all 3407
spec 67 99 402
spec 3408 77 3409
spec 3404 5 3410
subst 3386 3387 3179 3401 3411
= 3169 3177
+ 1 75
= 195 3414
spec 15 77 402
spec 3415 99 3416
refl 3167
law 3418
subst 3413 191 3382 3417 3419
subst 3381 3383 3179 3412 3420
refl 3173
law 3422
subst 3380 3167 3179 3421 3423
subst 3176 3332 3268 3378 3424
subst 3176 3268 3181 3331 3425
subst 3176 3181 237 3266 3426
+ 3169 51
= 3170 3428
= 1 2949
refl 190
law 3431
subst 3430 190 191 402 3432
refl 3168
law 3434
subst 3429 191 190 3433 3435
subst 3171 3173 237 3427 3436
+ 3177 3164
= 3165 3438
refl 3162
law 3440
subst 3439 190 191 402 3441
subst 3166 3168 237 3437 3442
* 5 17
+ 3444 108
+ 107 3445
+ 3239 3446
= 1 3165
+ 3239 107
+ 3445 3449
* 17 99
+ 3451 101
+ 3452 2981
= 3453 1
+ 3239 109
+ 3444 3455
+ 103 2987
+ 3451 3457
= 3458 1
+ 3444 109
+ 3239 3460
+ 3451 2987
+ 103 3462
+ 103 1
= 3463 3464
+ 3451 2992
+ 3451 1
+ 108 3467
= 3466 3468
+ 123 8
+ 123 1
+ 5 3471
= 3470 3472
all 3473
spec 34 3444 402
spec 3474 107 3475
spec 3469 108 3476
refl 3461
law 3478
subst 3465 3460 3446 3477 3479
+ 3451 3464
+ 103 3467
= 3481 3482
spec 3474 3239 3475
spec 3483 109 3484
subst 3459 3461 3447 3480 3485
+ 108 3449
+ 3444 3487
+ 101 2981
+ 3451 3489
= 3490 3467
= 3489 1
+ 3239 2857
+ 103 2867
= 3494 3464
refl 3493
law 3496
subst 3495 2857 109 3042 3497
+ 101 3464
+ 103 3038
= 3499 3500
spec 3088 3239 3089
spec 3501 107 3502
subst 3492 3493 3455 3498 3503
refl 3488
law 3505
subst 3491 3487 3455 3504 3506
+ 3452 1
+ 3451 3038
= 3508 3509
+ 123 5
+ 3511 1
= 3512 3470
all 3513
spec 23 3444 402
spec 3514 108 3515
spec 3510 3449 3516
subst 3454 3488 3456 3507 3517
subst 3454 3456 3447 3486 3518
+ 3445 3161
+ 3452 3164
= 3521 3508
= 3164 1
* 3382 1
* 3384 5
= 3525 1
+ 229 227
+ 232 226
= 3528 1
+ 3239 227
+ 103 226
= 3531 3464
refl 3530
law 3533
subst 3532 227 107 3046 3534
= 3528 3050
spec 3248 1 3249
refl 3527
law 3538
subst 3536 229 3239 3537 3539
subst 3529 3530 3449 3535 3540
spec 3404 1 3410
subst 3526 3527 3449 3541 3542
= 3164 51
refl 3161
law 3545
subst 3544 191 3382 3417 3546
subst 3523 3524 3449 3543 3547
refl 3520
law 3549
subst 3522 3161 3449 3548 3550
+ 1 3164
= 3165 3552
= 3163 1
* 3336 5
* 3338 17
= 3556 1
+ 56 226
+ 1187 247
= 3559 1
+ 3444 226
+ 3451 247
= 3562 3467
refl 3561
law 3564
subst 3563 226 108 3052 3565
+ 1 247
= 3559 3567
spec 3240 5 3241
refl 3558
law 3570
subst 3568 56 3444 3569 3571
subst 3560 3561 3445 3566 3572
spec 3357 5 3363
subst 3557 3558 3445 3573 3574
= 3163 3177
refl 3160
law 3577
subst 3576 190 3336 3371 3578
subst 3554 3555 3445 3575 3579
subst 3553 3160 3445 3580 3441
subst 3166 3520 3450 3551 3581
subst 3166 3450 3447 3519 3582
subst 3448 3162 3447 3583 3441
+ 3239 3444
+ 109 3585
+ 103 3451
+ 2987 3587
= 3588 1
+ 3239 3445
+ 107 3590
+ 108 3464
+ 103 2992
= 3592 3593
+ 5 3038
= 3101 3595
all 3596
spec 34 107 402
spec 3597 3239 3598
spec 3594 3445 3599
+ 108 3585
+ 107 3601
+ 101 3587
+ 108 3603
= 3604 2992
= 3603 1
+ 108 3444
+ 3239 3607
+ 101 3451
+ 103 3609
= 3610 3464
spec 3040 3444 3041
refl 3608
law 3613
subst 3611 3607 3445 3612 3614
spec 3501 3444 3502
subst 3606 3608 3590 3615 3616
refl 3602
law 3618
subst 3605 3601 3590 3617 3619
spec 3098 3585 3105
subst 3589 3602 3591 3620 3621
subst 3589 3591 3447 3600 3622
+ 109 230
+ 2987 3157
= 3625 3096
= 3157 1
+ 3444 3239
+ 1 3451
= 3467 3629
spec 15 3444 402
spec 3630 3239 3631
+ 3444 229
+ 3451 232
= 3634 3467
refl 3633
law 3636
subst 3635 229 3239 3537 3637
+ 1 232
= 3157 3639
refl 230
law 3641
subst 3640 56 3444 3569 3642
subst 3627 3633 3628 3638 3643
subst 3627 3628 3585 3632 3644
refl 3624
law 3646
subst 3626 230 3585 3645 3647
+ 1 3157
= 3158 3649
refl 231
law 3651
subst 3650 228 109 3057 3652
subst 3159 3624 3586 3648 3653
subst 3159 3586 3447 3623 3654
subst 3159 3447 3162 3584 3655
subst 3159 3162 237 3443 3656
intro 3657
gen 3658
gen 3659
gen 3660
gen 3661
gen 3662
gen 3663
mp 245 3156 3664
intro 3665
+ 899 213
= 3667 1
+ 206 193
+ 920 196
= 3670 1
+ 207 193
+ 2529 196
= 3673 1
+ 207 18
+ 2529 2404
= 3676 1
+ 75 71
+ 17 3678
+ 5 3679
+ 209 212
= 1 3681
= 3681 1
+ 17 71
+ 5 75
+ 3684 3685
+ 99 69
+ 3687 3684
= 3688 1
+ 5 3678
+ 17 3690
+ 99 25
+ 17 193
= 3692 3693
+ 77 8
+ 5 210
= 3695 3696
all 3697
spec 34 17 402
spec 3698 5 3699
spec 3694 3678 3700
+ 71 3685
+ 17 3702
+ 69 3684
+ 99 3704
= 3705 193
= 3704 1
+ 5 207
+ 17 2529
= 3709 25
+ 69 1
+ 1 69
= 3711 3712
spec 15 71 402
spec 3713 75 3714
refl 3708
law 3716
subst 3710 207 3678 3715 3717
+ 69 25
+ 17 3711
= 3719 3720
+ 74 8
+ 74 1
+ 5 3723
= 3722 3724
all 3725
spec 34 71 402
spec 3726 5 3727
spec 3721 75 3728
subst 3707 3708 3690 3718 3729
refl 3703
law 3731
subst 3706 3702 3690 3730 3732
+ 3687 1
+ 99 3711
= 3734 3735
+ 196 1
= 3737 3695
all 3738
spec 23 17 402
spec 3739 71 3740
spec 3736 3685 3741
subst 3689 3703 3691 3733 3742
subst 3689 3691 3680 3701 3743
+ 3684 213
+ 3687 212
= 3746 3734
spec 3369 5 3370
refl 3745
law 3749
subst 3747 213 3685 3748 3750
+ 1 212
= 3681 3752
spec 3713 17 3714
refl 214
law 3755
subst 3753 212 3684 3754 3756
subst 3683 3745 3686 3751 3757
subst 3683 3686 3680 3744 3758
subst 3682 214 3680 3759 3756
+ 3678 265
+ 71 69
+ 3762 2402
= 3763 1
+ 5 3684
+ 75 3765
+ 17 3687
+ 71 3767
= 3768 1
+ 75 3684
+ 5 3770
+ 71 3687
+ 17 3772
= 3773 25
+ 71 193
+ 99 3367
= 3775 3776
+ 69 8
+ 5 3711
= 3778 3779
all 3780
spec 34 75 402
spec 3781 17 3782
spec 3777 71 3783
refl 3771
law 3785
subst 3774 3770 3679 3784 3786
+ 71 25
+ 17 3367
= 3788 3789
spec 3781 5 3782
spec 3790 3684 3791
subst 3769 3771 3680 3787 3792
+ 71 265
+ 75 3794
+ 69 2402
+ 71 3796
= 3797 3367
= 3796 1
+ 5 212
+ 17 209
= 3801 25
refl 3800
law 3803
subst 3802 212 3684 3754 3804
spec 3721 17 3728
subst 3799 3800 3765 3805 3806
refl 3795
law 3808
subst 3798 3794 3765 3807 3809
+ 3762 1
+ 71 3711
= 3811 3812
+ 69 5
+ 3814 1
= 3815 3778
all 3816
spec 23 75 402
spec 3817 71 3818
spec 3813 265 3819
subst 3764 3795 3766 3810 3820
subst 3764 3766 3680 3793 3821
+ 3678 18
+ 3762 2404
= 3824 3811
refl 3823
law 3826
subst 3825 18 265 2418 3827
+ 1 2404
= 3676 3829
refl 3675
law 3831
subst 3830 207 3678 3715 3832
subst 3677 3823 3761 3828 3833
subst 3677 3761 3680 3822 3834
subst 3677 3680 214 3760 3835
+ 2529 1
= 3837 3676
subst 3838 18 193 2413 3832
subst 3674 3675 214 3836 3839
+ 1 196
= 3841 3673
= 1 920
refl 206
law 3844
subst 3843 206 207 402 3845
refl 3672
law 3847
subst 3842 207 206 3846 3848
subst 3671 3672 214 3840 3849
+ 77 69
+ 99 3851
+ 1 3852
= 1 3670
+ 3851 266
+ 75 74
+ 5 77
+ 3856 3857
= 3858 1
+ 1 3687
+ 77 3860
+ 77 74
+ 5 3862
+ 75 3863
= 3864 1
+ 77 3687
+ 1 3866
+ 75 3862
+ 5 3868
= 3869 8
+ 75 210
+ 77 195
= 3871 3872
+ 71 8
+ 5 3367
= 3874 3875
all 3876
spec 34 77 402
spec 3877 99 3878
spec 3873 69 3879
refl 3867
law 3881
subst 3870 3866 3852 3880 3882
+ 75 8
+ 5 195
= 3884 3885
spec 3877 1 3878
spec 3886 3687 3887
subst 3865 3867 3853 3883 3888
+ 69 266
+ 77 3890
+ 74 3857
+ 75 3892
= 3893 195
= 3892 1
+ 1 209
+ 5 899
= 3897 8
+ 1 74
= 3723 3899
spec 15 69 402
spec 3900 99 3901
refl 3896
law 3903
subst 3898 209 3687 3902 3904
+ 81 8
+ 81 1
+ 5 3907
= 3906 3908
all 3909
spec 34 69 402
spec 3910 1 3911
spec 3725 99 3912
subst 3895 3896 3860 3905 3913
refl 3891
law 3915
subst 3894 3890 3860 3914 3916
+ 3856 1
+ 75 3723
= 3918 3919
+ 71 5
+ 3921 1
= 3922 3874
all 3923
spec 23 77 402
spec 3924 69 3925
spec 3920 266 3926
subst 3859 3891 3861 3917 3927
subst 3859 3861 3853 3889 3928
+ 3851 193
+ 3856 196
= 3931 3918
refl 3930
law 3933
subst 3932 193 266 2409 3934
= 3670 3841
spec 3900 77 3901
refl 3669
law 3938
subst 3936 206 3851 3937 3939
subst 3671 3930 3855 3935 3940
subst 3671 3855 3853 3929 3941
subst 3854 3669 3853 3942 3939
+ 3687 2406
+ 3862 3685
= 3945 1
+ 1 3851
+ 99 3947
all 3886
spec 34 99 402
spec 3949 1 3950
spec 3697 3851 3951
+ 69 2406
+ 99 3953
+ 74 3685
+ 77 3955
= 3956 210
= 3955 1
+ 1 206
+ 5 920
= 3960 8
refl 3959
law 3962
subst 3961 206 3851 3937 3963
spec 3725 77 3912
subst 3958 3959 3947 3964 3965
refl 3954
law 3967
subst 3957 3953 3947 3966 3968
+ 3862 1
+ 77 3723
= 3970 3971
+ 213 1
= 3973 3884
all 3974
spec 23 99 402
spec 3975 69 3976
spec 3972 2406 3977
subst 3946 3954 3948 3969 3978
subst 3946 3948 3853 3952 3979
+ 3687 210
+ 3862 213
= 3982 3970
spec 3415 1 3416
refl 3981
law 3985
subst 3983 210 2406 3984 3986
+ 1 213
= 3667 3988
refl 211
law 3990
subst 3989 209 3687 3902 3991
subst 3668 3981 3944 3987 3992
subst 3668 3944 3853 3980 3993
subst 3668 3853 3669 3943 3994
subst 3668 3669 214 3850 3995
intro 3996
intro 3997
gen 3998
gen 3999
gen 4000
gen 4001
gen 4002
gen 4003
gen 4004
gen 4005
mp 225 3666 4006
intro 4007
+ 195 2404
+ 196 2404
= 4009 4010
+ 190 1
= 3922 4012
= 3921 190
imp 4013 4014
+ 2948 1
= 4016 8
= 2948 5
imp 4017 4018
all 4019
spec 40 195 402
spec 4020 196 4021
spec 4015 2404 4022
mp 4011 4023 402
intro 4024
+ 3921 191
= 4026 1
+ 190 193
+ 2949 196
= 4029 1
+ 191 18
+ 2936 2404
= 4032 1
+ 17 3382
+ 5 4034
+ 190 191
= 1 4036
= 4036 1
+ 3857 2402
+ 3336 3382
= 4040 1
+ 77 2402
+ 5 4042
+ 75 3382
+ 17 4044
= 4045 25
= 4044 1
+ 17 191
+ 99 2936
= 4049 193
refl 4048
law 4051
subst 4050 191 3382 3417 4052
+ 75 193
+ 99 195
= 4054 4055
spec 3877 17 3878
spec 4056 99 4057
subst 4047 4048 4034 4053 4058
refl 4043
law 4060
subst 4046 4042 4034 4059 4061
+ 3336 1
+ 17 195
= 4063 4064
+ 99 5
+ 4066 1
+ 99 8
= 4067 4068
all 4069
spec 23 5 402
spec 4070 77 4071
spec 4065 2402 4072
subst 4041 4043 4035 4062 4073
+ 3857 2404
+ 3336 191
= 4076 4063
spec 2407 17 2408
refl 4075
law 4079
subst 4077 2404 2402 4078 4080
+ 1 191
= 4036 4082
spec 3415 5 3416
refl 4010
law 4085
subst 4083 196 3857 4084 4086
subst 4038 4075 4039 4081 4087
subst 4038 4039 4035 4074 4088
subst 4037 4010 4035 4089 4086
+ 3382 265
+ 3384 2402
= 4092 1
+ 17 77
+ 5 4094
+ 99 4095
+ 99 75
+ 17 4097
+ 77 4098
= 4099 1
+ 99 4094
+ 5 4101
+ 77 4097
+ 17 4103
= 4104 25
+ 77 193
+ 99 210
= 4106 4107
spec 3949 17 3950
spec 4108 77 4109
refl 4102
law 4111
subst 4105 4101 4034 4110 4112
+ 77 25
+ 17 210
= 4114 4115
spec 3949 5 3950
spec 4116 4094 4117
subst 4100 4102 4035 4113 4118
+ 77 265
+ 99 4120
+ 75 2402
+ 77 4122
= 4123 210
= 4122 1
+ 77 17
+ 5 4126
+ 75 99
+ 17 4128
= 4129 25
spec 3415 17 3416
refl 4127
law 4132
subst 4130 4126 4094 4131 4133
+ 75 25
= 4135 4064
spec 3877 5 3878
spec 4136 17 4137
subst 4125 4127 4095 4134 4138
refl 4121
law 4140
subst 4124 4120 4095 4139 4141
+ 3384 1
= 4143 3872
spec 3975 77 3976
spec 4144 265 4145
subst 4093 4121 4096 4142 4146
subst 4093 4096 4035 4119 4147
+ 3382 18
+ 3384 2404
= 4150 4143
refl 4149
law 4152
subst 4151 18 265 2418 4153
= 4032 3829
refl 4031
law 4156
subst 4155 191 3382 3417 4157
subst 4033 4149 4091 4154 4158
subst 4033 4091 4035 4148 4159
subst 4033 4035 4010 4090 4160
= 3841 4032
+ 2936 1
= 4163 4032
subst 4164 18 193 2413 4157
subst 4162 191 190 3433 4165
subst 4030 4031 4010 4161 4166
+ 1 4098
= 1 4029
+ 3336 266
+ 3338 3857
= 4171 1
+ 1 4097
+ 17 4173
+ 5 193
= 4068 4175
spec 3698 1 3699
spec 4176 4097 4177
+ 75 266
+ 17 4179
+ 71 3857
+ 99 4181
= 4182 193
= 4181 1
+ 1 4128
+ 5 1234
= 4186 8
spec 3369 99 3370
refl 4185
law 4189
subst 4187 4128 4097 4188 4190
spec 3781 1 3782
spec 3876 99 4192
subst 4184 4185 4173 4191 4193
refl 4180
law 4195
subst 4183 4179 4173 4194 4196
+ 3338 1
= 4198 3776
spec 3739 75 3740
spec 4199 266 4200
subst 4172 4180 4174 4197 4201
subst 4172 4174 4168 4178 4202
+ 3336 193
+ 3338 196
= 4205 4198
refl 4204
law 4207
subst 4206 193 266 2409 4208
= 4029 3841
refl 4028
law 4211
subst 4210 190 3336 3371 4212
subst 4030 4204 4170 4209 4213
subst 4030 4170 4168 4203 4214
subst 4169 4028 4168 4215 4212
+ 3414 2402
+ 5 71
+ 4218 3382
= 4219 1
+ 1 4122
+ 71 3382
+ 5 4222
= 4223 8
= 4222 1
+ 99 1234
= 4226 193
refl 4129
law 4228
subst 4227 4128 4097 4188 4229
spec 3777 99 3783
subst 4225 4129 4098 4230 4231
refl 4221
law 4233
subst 4224 4122 4098 4232 4234
+ 4218 1
= 4236 3875
spec 23 1 402
spec 22 75 4238
spec 4237 2402 4239
subst 4220 4221 4168 4235 4240
+ 3414 2404
+ 4218 191
= 4243 4236
refl 4242
law 4245
subst 4244 2404 2402 4078 4246
= 4026 4082
spec 3369 1 3370
refl 4009
law 4250
subst 4248 195 3414 4249 4251
subst 4027 4242 4217 4247 4252
subst 4027 4217 4168 4241 4253
subst 4027 4168 4028 4216 4254
subst 4027 4028 4010 4167 4255
mp 4011 4025 4256
intro 4257
intro 4258
gen 4259
gen 4260
gen 4261
gen 4262
gen 4263
gen 4264
mp 205 4008 4265
intro 4266
intro 402
mp 189 4267 4268
intro 4269
* 2404 5
= 4271 1
* 1 18
* 5 2404
= 4274 1
+ 3177 51
+ 3178 3444
= 4277 1
+ 57 51
+ 235 3444
+ 235 1
= 4280 4281
spec 53 1 402
spec 52 5 4283
refl 4279
law 4285
subst 4282 51 46 4284 4286
+ 1 3444
= 4277 4288
spec 52 17 4283
refl 4276
law 4291
subst 4289 3177 57 4290 4292
subst 4278 4279 64 4287 4293
* 5 193
+ 3178 46
= 4295 4296
spec 61 1 402
spec 60 17 4298
spec 4297 5 4299
subst 4275 4276 64 4294 4300
* 2404 1
* 1 2404
= 4302 4303
spec 53 18 402
spec 4304 1 4305
subst 4272 4273 64 4301 4306
gen 4307
gen 4308
gen 4309
mp 68 4270 4310
intro 4311
s 1
+ 5 4313
* 17 4314
* 17 4313
+ 56 4316
= 4315 4317
imp 59 4318
all 4319
+ 1 0
* 5 4321
* 5 0
+ 46 4323
= 4322 4324
ind 59
+ 5 0
* 17 4327
= 4328 1
= 56 1
+ 46 0
+ 56 0
+ 56 1
= 4332 4333
* 17 0
= 1 4335
mul0 5
law 4337
refl 4323
law 4339
subst 4336 4323 0 4338 4340
refl 4331
law 4342
subst 4334 0 4323 4341 4343
= 1 4332
add0 46
law 4346
subst 4345 4331 46 4347 4343
subst 4330 4331 4324 4344 4348
= 4328 57
add0 1
law 4351
refl 4322
law 4353
subst 4350 4321 1 4352 4354
subst 4329 46 4324 4349 4355
mp 4325 4326 4356
+ 17 6
* 99 4358
= 4359 1
* 17 9
s 18
* 99 4362
= 4363 1
+ 55 17
* 99 18
+ 4366 99
= 4367 1
+ 58 17
+ 1187 235
+ 4370 99
= 4371 1
+ 57 17
+ 56 4373
+ 235 99
+ 1187 4375
+ 1187 1
= 4376 4377
* 99 6
= 1 4379
mulS 17 1
law 4381
refl 4316
law 4383
subst 4380 4316 4373 4382 4384
refl 4374
law 4386
subst 4378 4373 4316 4385 4387
+ 4370 1
+ 1187 4281
= 4389 4390
+ 1222 5
+ 4392 1
+ 1222 8
= 4393 4394
all 4395
spec 23 56 402
spec 4396 57 4397
spec 4391 17 4398
subst 4372 4374 4317 4388 4399
= 4367 266
refl 4365
law 4402
subst 4401 55 58 402 4403
subst 4368 4369 4317 4400 4404
mulS 17 8
law 4406
subst 4364 4365 4317 4405 4407
= 4359 229
addS 5 1
law 4410
refl 4315
law 4412
subst 4409 4314 9 4411 4413
subst 4360 4361 4317 4408 4414
intro 4415
gen 4416
mp 4320 4357 4417
gen 4418
gen 4419
mp 62 4312 4420
intro 4421
* 5 4313
* 4313 5
= 4423 4424
imp 52 4425
all 4426
* 1 0
= 4428 42
ind 52
= 4323 1
* 0 5
= 1 4432
spec 43 1 402
refl 42
law 4435
subst 4433 42 0 4434 4436
mul0 1
law 4438
subst 4431 0 42 4437 4439
mp 4429 4430 4440
* 17 6
= 4442 1
+ 46 5
+ 56 17
= 4445 1
+ 51 5
* 6 17
= 1 4448
spec 49 1 402
spec 48 5 4450
refl 4424
law 4452
subst 4449 4424 4447 4451 4453
+ 1 17
= 4445 4455
refl 4444
law 4457
subst 4456 46 51 402 4458
subst 4446 4447 4424 4454 4459
mulS 5 1
law 4461
subst 4443 4444 4424 4460 4462
intro 4463
gen 4464
mp 4427 4441 4465
gen 4466
mp 54 4422 4467
intro 4468
* 6 4313
+ 4423 4313
= 4470 4471
imp 48 4472
all 4473
* 4313 0
+ 4428 0
= 4475 4476
ind 48
* 6 0
= 4479 1
= 0 1
+ 4323 0
= 1 4482
add0 4428
law 4484
refl 4476
law 4486
subst 4483 4476 4428 4485 4487
= 1 4323
refl 4428
law 4490
subst 4489 4428 0 4439 4491
subst 4481 4428 4476 4488 4492
mul0 4313
law 4494
subst 4480 0 4476 4493 4495
mp 4477 4478 4496
s 17
* 4498 6
= 4499 1
+ 45 6
* 4498 5
+ 4502 4498
= 4503 1
+ 47 6
+ 56 5
+ 4506 4498
= 4507 1
+ 47 5
s 4509
+ 4506 17
s 4511
= 4512 1
+ 4444 1
s 4514
+ 4445 5
s 4516
= 4517 1
+ 4444 4313
+ 4445 6
+ 1 6
= 4520 4521
= 1 4442
refl 4423
law 4524
subst 4523 4423 4444 4462 4525
refl 4519
law 4527
subst 4522 4444 4423 4526 4528
= 1 4520
addS 4444 1
law 4531
subst 4530 4519 4515 4532 4528
subst 4518 4519 4471 4529 4533
= 4512 4313
+ 4506 1
+ 4333 5
= 4536 4537
+ 1187 5
+ 4539 1
+ 4377 5
= 4540 4541
all 4542
spec 29 46 402
spec 4543 1 4544
spec 4538 5 4545
refl 4510
law 4547
subst 4535 4509 4514 4546 4548
subst 4513 4515 4471 4534 4549
addS 47 5
law 4551
subst 4508 4510 4471 4550 4552
+ 1 4498
= 4503 4554
refl 4501
law 4556
subst 4555 45 47 402 4557
subst 4504 4505 4471 4553 4558
mulS 6 1
law 4560
subst 4500 4501 4471 4559 4561
intro 4562
gen 4563
mp 4474 4497 4564
gen 4565
mp 50 4469 4566
intro 4567
* 0 4313
= 4569 0
imp 43 4570
all 4571
* 0 0
= 4573 0
ind 43
mul0 0
law 4576
mp 4574 4575 4577
* 0 6
= 4579 1
+ 42 0
+ 4432 0
= 4582 1
add0 42
law 4584
subst 4583 42 0 402 4585
mulS 0 1
law 4587
subst 4580 4581 0 4586 4588
intro 4589
gen 4590
mp 4572 4578 4591
mp 44 4568 4592
intro 4593
+ 17 4313
= 4595 4314
imp 4596 37
imp 38 4597
all 4598
= 4327 4321
= 5 1
imp 4600 4601
ind 38
= 17 1
+ 17 0
= 4605 1
subst 4606 4321 1 4352 402
= 1 4605
add0 5
law 4609
refl 4327
law 4611
subst 4608 4327 5 4610 4612
subst 4604 4327 1 4607 4613
intro 4614
mp 4602 4603 4615
s 25
= 4617 9
inj 25 8
law 4619
s 4066
= 4621 1
+ 99 6
= 4623 1
subst 4624 4314 9 4411 402
= 1 4623
addS 17 1
law 4627
refl 4595
law 4629
subst 4626 4595 4617 4628 4630
subst 4622 4595 9 4625 4631
mp 4618 4620 4632
mp 36 402 4633
intro 4634
intro 4635
gen 4636
mp 4599 4616 4637
gen 4638
gen 4639
mp 41 4594 4640
intro 4641
+ 99 18
= 4643 1
+ 2404 5
= 4645 1
+ 265 1
+ 2402 1
= 4648 3693
spec 4070 17 4071
spec 4649 1 4650
= 4645 13
refl 19
law 4653
subst 4652 18 265 2418 4654
subst 4646 4647 31 4651 4655
= 1 4645
+ 2404 1
= 4658 3692
spec 3739 5 3740
spec 4659 1 4660
subst 4657 19 20 4661 4654
subst 4644 19 31 4656 4662
gen 4663
gen 4664
gen 4665
mp 35 4642 4666
intro 4667
+ 17 13
+ 4066 17
= 1 4670
spec 3739 1 3740
spec 4069 5 4672
refl 26
law 4674
subst 4671 26 4669 4673 4675
= 4643 193
= 25 4455
spec 15 5 402
spec 4678 1 4679
refl 20
law 4681
subst 4677 8 13 4680 4682
subst 4644 4669 26 4676 4683
subst 4646 20 26 4684 4661
gen 4685
gen 4686
gen 4687
mp 30 4668 4688
intro 4689
+ 18 4313
+ 17 4314
= 4691 4692
imp 21 4693
all 4694
+ 8 0
+ 5 4321
= 4696 4697
ind 21
+ 18 0
= 4700 1
= 18 25
= 1 4327
refl 4321
law 4704
subst 4703 4321 1 4352 4705
refl 8
law 4707
subst 4702 1 4321 4706 4708
add0 8
law 4710
subst 4701 8 4697 4709 4711
mp 4698 4699 4712
+ 2404 6
= 4714 1
s 19
s 4645
= 4717 1
s 20
s 4643
= 4720 1
+ 17 9
+ 99 4362
= 4723 193
= 1 4358
refl 4314
law 4726
subst 4725 4314 9 4411 4727
refl 4722
law 4729
subst 4724 9 4314 4728 4730
= 1 4723
addS 17 8
law 4733
subst 4732 4722 4719 4734 4730
subst 4721 4722 4692 4731 4735
= 4717 4313
refl 4716
law 4738
subst 4737 19 20 402 4739
subst 4718 4719 4692 4736 4740
addS 18 1
law 4742
subst 4715 4716 4692 4741 4743
intro 4744
gen 4745
mp 4695 4713 4746
gen 4747
gen 4748
mp 24 4690 4749
intro 4750
+ 4313 5
= 4314 4752
imp 14 4753
all 4754
= 4321 2
ind 14
= 4327 1
+ 0 5
= 1 4759
spec 3 1 402
refl 2
law 4762
subst 4760 2 1 4761 4763
subst 4758 1 2 4764 4352
mp 4756 4757 4765
= 4358 1
= 4362 1
s 13
+ 6 17
= 1 4770
spec 11 1 402
spec 10 5 4772
refl 4752
law 4774
subst 4771 4752 4769 4773 4775
= 4362 4313
refl 9
law 4778
subst 4777 8 13 402 4779
subst 4768 4769 4752 4776 4780
subst 4767 9 4752 4781 4411
intro 4782
gen 4783
mp 4755 4766 4784
gen 4785
mp 16 4751 4786
intro 4787
+ 6 4313
s 4314
= 4789 4790
imp 10 4791
all 4792
+ 4313 0
s 4321
= 4794 4795
ind 10
+ 6 0
= 4798 1
= 6 4313
refl 4313
law 4801
subst 4800 1 4321 4706 4802
add0 4313
law 4804
subst 4799 4313 4795 4803 4805
mp 4796 4797 4806
+ 4498 6
= 4808 1
s 7
+ 4498 5
s 4811
= 4812 1
s 9
s 4362
= 4815 4313
refl 4814
law 4817
subst 4816 9 4314 4728 4818
= 4812 4313
refl 4810
law 4821
subst 4820 7 9 402 4822
subst 4813 4814 4790 4819 4823
addS 6 1
law 4825
subst 4809 4810 4790 4824 4826
intro 4827
gen 4828
mp 4793 4807 4829
gen 4830
mp 12 4788 4831
intro 4832
+ 0 4313
= 4834 4313
imp 3 4835
all 4836
+ 0 0
= 4838 0
ind 3
add0 0
law 4841
mp 4839 4840 4842
+ 0 6
= 4844 1
s 2
s 4759
= 4847 4313
refl 4846
law 4849
subst 4848 2 1 402 4850
addS 0 1
law 4852
subst 4845 4846 4313 4851 4853
intro 4854
gen 4855
mp 4837 4843 4856
mp 4 4833 4857"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n2) + ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n3)) + ((n0 * (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n4) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n5))) + (n1 * (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n4) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n5))))) + n7) = (((((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n2) + ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n3)) + ((n1 * (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n4) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n5))) + (n0 * (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n4) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n5))))) + n6)) → (((((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n4) + ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n5)) + (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n2) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n3))) + n9) = (((((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n4) + ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n5)) + (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n2) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n3))) + n8)) → False)) → False)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = n4) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → (((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14) → False)) → False) → ((∀ n18 : Nat, ((((n2 + n3) + n18) = (n14 + n15)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n8) → False)) → False) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → ((((n6 * n7) = 0) → ((((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n7) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n6)) → (((((n8 * n9) = 0) → ((((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n9) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n8)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n2) + ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n3)) + ((n0 * (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n4) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n5))) + (n1 * (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n4) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n5))))) + n7) = (((((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n2) + ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n3)) + ((n1 * (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n4) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n5))) + (n0 * (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n4) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n5))))) + n6)) ∧ ((((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n4) + ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n5)) + (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n2) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n3))) + n9) = (((((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n4) + ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n5)) + (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n2) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n3))) + n8)))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2)) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = n4)) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14)) → (∃ n18 : Nat, (((n2 + n3) + n18) = (n14 + n15))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6)) → ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n8)) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → (((n6 * n7) = 0) ∧ ((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n7) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n6)) ∧ (((n8 * n9) = 0) ∧ (((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n9) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n8)))))))))))))))))))))))))))))))))) :=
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
