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
v n3
v n2
* 13 14
= 15 3
v n1
v n0
* 17 18
= 19 3
* 5 5
* 6 6
+ 21 22
* 9 9
* 10 10
+ 24 25
* 1 26
* 10 9
+ 28 11
* 0 29
+ 27 30
+ 23 31
+ 32 3
* 6 5
+ 34 7
* 0 26
* 1 29
+ 36 37
+ 35 38
s 3
+ 39 40
= 33 41
* 13 13
* 14 14
+ 43 44
* 17 17
* 18 18
+ 46 47
* 1 48
* 18 17
+ 50 19
* 0 51
+ 49 52
+ 45 53
+ 54 3
* 14 13
+ 56 15
* 0 48
* 1 51
+ 58 59
+ 57 60
+ 61 40
= 55 62
* 5 13
* 6 14
+ 64 65
* 9 17
* 10 18
+ 67 68
* 0 69
* 10 17
* 9 18
+ 71 72
* 1 73
+ 70 74
+ 66 75
* 76 76
* 6 13
* 5 14
+ 78 79
* 1 69
* 0 73
+ 81 82
+ 80 83
* 84 84
+ 77 85
* 5 17
* 6 18
+ 87 88
* 9 13
* 10 14
+ 90 91
+ 89 92
* 93 93
* 6 17
* 5 18
+ 95 96
* 10 13
* 9 14
+ 98 99
+ 97 100
* 101 101
+ 94 102
* 1 103
* 101 93
* 93 101
+ 105 106
* 0 107
+ 104 108
+ 86 109
+ 110 3
* 84 76
* 76 84
+ 112 113
* 0 103
* 1 107
+ 115 116
+ 114 117
+ 118 40
= 111 119
imp 63 120
imp 42 121
imp 20 122
imp 16 123
imp 12 124
imp 8 125
imp 4 126
all 127
all 128
all 129
all 130
all 131
all 132
all 133
all 134
all 135
all 136
v n13
v n12
* 138 139
= 140 3
v n11
v n10
* 142 143
= 144 3
* 142 142
* 143 143
+ 146 147
* 0 0
* 1 1
+ 149 150
* 139 151
* 1 0
+ 153 2
* 138 154
+ 152 155
+ 148 156
+ 157 3
* 143 142
+ 159 144
* 138 151
* 139 154
+ 161 162
+ 160 163
+ 164 40
= 158 165
+ 40 142
s 167
+ 168 18
= 169 139
bot
imp 170 171
all 172
imp 173 171
s 0
+ 175 18
= 176 143
imp 177 171
all 178
imp 179 171
v n16
* 181 48
v n17
* 183 51
+ 182 184
+ 45 185
+ 186 3
* 183 48
* 181 51
+ 188 189
+ 57 190
+ 191 40
= 187 192
+ 40 13
s 194
+ 195 18
= 196 10
imp 197 171
all 198
imp 199 171
v n15
+ 181 201
+ 202 18
+ 10 13
= 203 204
imp 205 171
all 206
imp 207 171
imp 200 208
imp 193 209
imp 20 210
imp 16 211
all 212
all 213
all 214
all 215
imp 216 171
imp 180 217
imp 218 171
imp 219 171
imp 174 220
imp 221 171
* 139 26
* 138 29
+ 223 224
+ 23 225
+ 226 3
* 138 26
* 139 29
+ 228 229
+ 35 230
+ 231 40
= 227 232
+ 40 5
s 234
+ 235 18
= 236 1
imp 237 171
all 238
imp 239 171
s 9
+ 241 18
= 242 6
imp 243 171
all 244
imp 245 171
* 5 142
* 6 143
+ 247 248
* 9 1
* 10 0
+ 250 251
* 138 252
* 10 1
* 9 0
+ 254 255
* 139 256
+ 253 257
+ 249 258
+ 259 14
* 6 142
* 5 143
+ 261 262
* 139 252
* 138 256
+ 264 265
+ 263 266
+ 267 13
= 260 268
* 5 1
* 6 0
+ 270 271
* 9 142
* 10 143
+ 273 274
+ 272 275
+ 276 18
* 6 1
* 5 0
+ 278 279
* 10 142
* 9 143
+ 281 282
+ 280 283
+ 284 17
= 277 285
* 139 48
* 138 51
+ 287 288
+ 45 289
+ 290 3
* 138 48
* 139 51
+ 292 293
+ 57 294
+ 295 40
= 291 296
imp 286 297
imp 20 298
imp 269 299
imp 16 300
imp 246 301
imp 240 302
imp 233 303
imp 12 304
imp 8 305
imp 222 306
imp 166 307
imp 4 308
imp 145 309
imp 141 310
all 311
all 312
all 313
all 314
all 315
all 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
imp 137 325"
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
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n5
+ 75 17
v n4
v n3
+ 77 78
= 76 79
+ 78 1
= 81 18
+ 75 1
+ 77 5
= 83 84
imp 82 85
imp 80 86
all 87
all 88
all 89
all 90
all 91
all 92
v n7
+ 94 77
v n6
+ 96 75
= 95 97
+ 94 78
+ 77 1
+ 99 100
+ 96 17
+ 75 5
+ 102 103
= 101 104
imp 82 105
imp 98 106
all 107
all 108
all 109
all 110
all 111
all 112
all 113
all 114
* 75 5
* 77 1
+ 116 117
* 78 1
+ 56 119
+ 118 120
* 77 5
* 75 1
+ 122 123
* 78 5
+ 125 57
+ 124 126
= 121 127
imp 80 128
all 129
all 130
all 131
all 132
all 133
all 134
* 94 78
* 96 17
+ 136 137
+ 138 124
* 96 78
* 94 17
+ 140 141
+ 142 118
= 139 143
imp 82 144
imp 98 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153
+ 5 17
+ 1 78
= 155 156
imp 82 157
all 158
all 159
all 160
all 161
= 18 81
imp 82 163
all 164
all 165
all 166
all 167
v n9
v n8
* 169 170
= 171 0
* 94 96
= 173 0
* 75 77
= 175 0
* 78 17
= 177 0
= 46 0
* 94 94
* 96 96
+ 180 181
* 75 75
* 77 77
+ 183 184
* 170 185
* 77 75
+ 187 175
* 169 188
+ 186 189
+ 182 190
+ 191 0
* 96 94
+ 193 173
* 169 185
* 170 188
+ 195 196
+ 194 197
s 0
+ 198 199
= 192 200
* 78 78
* 17 17
+ 202 203
* 5 5
* 1 1
+ 205 206
* 170 207
+ 51 46
* 169 209
+ 208 210
+ 204 211
+ 212 0
* 17 78
+ 214 177
* 169 207
* 170 209
+ 216 217
+ 215 218
+ 219 199
= 213 220
* 169 118
* 170 124
+ 222 223
+ 138 224
* 225 225
* 170 118
* 169 124
+ 227 228
+ 142 229
* 230 230
+ 226 231
* 94 5
* 96 1
+ 233 234
* 75 78
* 77 17
+ 236 237
+ 235 238
* 239 239
* 96 5
* 94 1
+ 241 242
* 77 78
* 75 17
+ 244 245
+ 243 246
* 247 247
+ 240 248
* 170 249
* 247 239
* 239 247
+ 251 252
* 169 253
+ 250 254
+ 232 255
+ 256 0
* 230 225
* 225 230
+ 258 259
* 169 249
* 170 253
+ 261 262
+ 260 263
+ 264 199
= 257 265
imp 221 266
imp 201 267
imp 179 268
imp 178 269
imp 176 270
imp 174 271
imp 172 272
all 273
all 274
all 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
imp 283 283
* 77 207
* 75 209
+ 285 286
+ 204 287
+ 288 0
* 75 207
* 77 209
+ 290 291
+ 215 292
+ 293 199
= 289 294
+ 206 205
* 77 296
+ 46 51
* 75 298
+ 297 299
+ 204 300
+ 301 0
* 75 296
* 77 298
+ 303 304
+ 215 305
+ 306 199
= 302 307
imp 295 308
all 309
all 310
all 311
all 312
all 313
all 314
v n11
* 94 316
v n10
* 96 318
+ 317 319
v n13
* 75 170
* 77 169
+ 322 323
* 321 324
v n12
* 77 170
* 75 169
+ 327 328
* 326 329
+ 325 330
+ 320 331
* 332 332
* 96 316
* 94 318
+ 334 335
* 326 324
* 321 329
+ 337 338
+ 336 339
* 340 340
+ 333 341
* 94 170
* 96 169
+ 343 344
* 75 316
* 77 318
+ 346 347
+ 345 348
* 349 349
* 96 170
* 94 169
+ 351 352
* 77 316
* 75 318
+ 354 355
+ 353 356
* 357 357
+ 350 358
* 326 359
* 357 349
* 349 357
+ 361 362
* 321 363
+ 360 364
+ 342 365
+ 366 0
* 340 332
* 332 340
+ 368 369
* 321 359
* 326 363
+ 371 372
+ 370 373
+ 374 199
= 367 375
* 326 207
* 321 209
+ 377 378
+ 204 379
+ 380 374
* 321 207
* 326 209
+ 382 383
+ 215 384
+ 385 366
= 381 386
+ 184 202
+ 203 205
* 321 389
v n14
* 5 17
+ 392 56
* 391 393
+ 390 394
+ 388 395
* 94 326
* 170 316
+ 397 398
+ 344 355
* 321 400
+ 328 319
* 391 402
+ 401 403
+ 399 404
* 170 326
+ 406 317
* 391 400
* 321 402
+ 408 409
+ 407 410
* 405 411
* 411 405
+ 412 413
* 170 169
+ 415 335
* 96 326
+ 417 346
+ 416 418
* 419 419
* 170 318
+ 352 421
* 75 326
+ 423 334
+ 422 424
* 425 425
+ 420 426
* 391 427
* 425 419
* 419 425
+ 429 430
* 321 431
+ 428 432
+ 414 433
+ 396 434
* 78 77
+ 436 244
* 391 389
* 321 393
+ 438 439
+ 437 440
* 411 411
* 405 405
+ 442 443
* 321 427
* 391 431
+ 445 446
+ 444 447
+ 441 448
= 435 449
+ 448 1
+ 434 199
= 451 452
+ 396 1
+ 441 199
= 454 455
imp 453 456
imp 450 457
* 391 204
v n15
* 460 215
+ 459 461
+ 185 462
* 170 321
* 169 326
+ 464 465
+ 335 334
* 391 467
+ 319 317
* 460 469
+ 468 470
+ 466 471
* 169 321
+ 473 406
* 460 467
* 391 469
+ 475 476
+ 474 477
* 472 478
* 478 472
+ 479 480
* 169 318
+ 482 398
* 94 321
+ 484 417
+ 483 485
* 486 486
* 169 316
+ 421 488
* 96 321
+ 490 397
+ 489 491
* 492 492
+ 487 493
* 460 494
* 492 486
* 486 492
+ 496 497
* 391 498
+ 495 499
+ 481 500
+ 463 501
* 460 204
* 391 215
+ 503 504
+ 188 505
* 478 478
* 472 472
+ 507 508
* 391 494
* 460 498
+ 510 511
+ 509 512
+ 506 513
= 502 514
+ 513 1
+ 501 5
= 516 517
+ 463 1
+ 506 5
= 519 520
imp 518 521
imp 515 522
all 523
+ 181 183
* 460 388
v n16
* 527 437
+ 526 528
+ 525 529
+ 530 17
* 75 96
* 96 75
+ 532 533
* 527 388
* 460 437
+ 535 536
+ 534 537
* 318 391
+ 539 473
+ 398 397
* 527 541
+ 317 406
* 460 543
+ 542 544
+ 540 545
* 546 546
* 169 391
* 318 321
+ 548 549
* 460 541
* 527 543
+ 551 552
+ 550 553
* 554 554
+ 547 555
* 318 316
+ 557 465
* 170 391
+ 559 484
+ 558 560
* 561 561
* 318 326
+ 488 563
* 94 391
+ 565 464
+ 564 566
* 567 567
+ 562 568
* 460 569
* 567 561
* 561 567
+ 571 572
* 527 573
+ 570 574
+ 556 575
+ 538 576
= 531 577
+ 576 1
= 579 18
+ 530 1
+ 538 5
= 581 582
imp 580 583
imp 578 584
all 585
all 586
* 527 185
v n17
* 589 188
+ 588 590
+ 182 591
+ 592 17
* 589 185
* 527 188
+ 594 595
+ 194 596
+ 597 78
= 593 598
+ 592 1
+ 597 5
= 600 601
imp 82 602
imp 599 603
all 604
all 605
all 606
* 170 170
+ 608 180
* 589 525
v n18
* 611 534
+ 610 612
+ 609 613
+ 614 17
= 615 79
+ 614 1
= 617 84
imp 82 618
imp 616 619
all 620
all 621
all 622
all 623
hyp
spec 92 380 625
spec 624 385 626
spec 607 366 627
spec 587 374 628
spec 524 199 629
spec 458 0 630
+ 379 373
+ 384 365
= 632 633
+ 204 370
+ 215 342
= 635 636
+ 388 414
+ 437 444
= 638 639
+ 395 1
+ 440 447
= 641 642
+ 414 1
+ 396 644
= 645 449
imp 643 646
imp 640 647
+ 185 481
+ 188 509
= 649 650
+ 462 1
+ 505 5
= 652 653
+ 481 1
+ 463 655
+ 509 5
+ 506 657
= 656 658
imp 654 659
imp 651 660
all 661
* 554 546
* 546 554
+ 663 664
+ 525 665
+ 534 556
= 666 667
+ 529 1
= 669 18
+ 665 1
+ 530 671
+ 534 17
+ 556 5
+ 673 674
= 672 675
imp 670 676
imp 668 677
all 678
all 679
* 318 460
* 316 391
+ 681 682
+ 465 464
* 527 684
+ 406 473
* 589 686
+ 685 687
+ 683 688
* 316 460
+ 690 539
* 589 684
* 527 686
+ 692 693
+ 691 694
* 689 695
* 695 689
+ 696 697
+ 182 698
* 695 695
* 689 689
+ 700 701
+ 194 702
= 699 703
+ 182 78
+ 698 1
+ 705 706
+ 194 17
+ 702 5
+ 708 709
= 707 710
imp 82 711
imp 704 712
all 713
all 714
all 715
+ 609 77
* 170 94
+ 343 718
* 326 527
+ 720 690
+ 549 548
* 611 722
+ 473 539
* 589 724
+ 723 725
+ 721 726
* 727 727
* 316 527
* 326 460
+ 729 730
* 589 722
* 611 724
+ 732 733
+ 731 734
* 735 735
+ 728 736
+ 719 737
= 717 738
+ 609 78
+ 740 100
+ 719 17
+ 737 5
+ 742 743
= 741 744
imp 82 745
imp 739 746
all 747
all 748
all 749
all 750
* 169 169
+ 752 608
+ 753 77
+ 415 171
+ 755 75
= 754 756
+ 753 78
+ 758 100
+ 755 17
+ 760 103
= 759 761
imp 82 762
imp 757 763
all 764
all 765
all 766
all 767
all 768
* 318 318
+ 770 752
+ 771 77
= 772 97
+ 771 78
+ 774 100
= 775 104
imp 82 776
imp 773 777
all 778
all 779
all 780
all 781
all 782
all 783
spec 114 204 625
spec 784 215 785
spec 769 342 786
spec 751 370 787
spec 716 379 788
spec 680 384 789
spec 662 365 790
spec 648 373 791
+ 78 340
+ 17 332
= 793 794
+ 77 405
+ 78 411
= 796 797
= 100 797
* 411 1
+ 412 800
+ 388 801
* 405 1
+ 442 803
+ 437 804
= 802 805
imp 799 806
imp 798 807
+ 75 472
+ 77 478
= 809 810
* 472 5
* 478 1
+ 812 813
+ 185 814
* 478 5
* 472 1
+ 816 817
+ 188 818
= 815 819
imp 85 820
imp 811 821
all 822
+ 96 554
+ 75 546
= 824 825
+ 96 1
= 827 18
+ 181 245
* 554 5
* 546 1
+ 830 831
+ 829 832
+ 532 137
* 546 5
* 554 1
+ 835 836
+ 834 837
= 833 838
imp 828 839
imp 826 840
all 841
all 842
+ 94 689
+ 96 695
= 844 845
* 689 5
* 695 1
+ 847 848
+ 138 849
* 695 5
* 689 1
+ 851 852
+ 142 853
= 850 854
imp 82 855
imp 846 856
all 857
all 858
all 859
+ 170 77
+ 94 727
= 861 862
* 170 78
+ 864 141
* 727 1
+ 122 866
+ 865 867
* 170 17
+ 136 869
* 727 5
+ 871 117
+ 870 872
= 868 873
imp 82 874
imp 863 875
all 876
all 877
all 878
all 879
+ 169 77
+ 170 75
= 881 882
* 169 78
+ 884 869
+ 885 124
* 169 17
+ 864 887
+ 888 118
= 886 889
imp 82 890
imp 883 891
all 892
all 893
all 894
all 895
all 896
+ 318 77
= 898 97
* 318 78
+ 900 137
+ 901 124
* 318 17
+ 140 903
+ 904 118
= 902 905
imp 82 906
imp 899 907
all 908
all 909
all 910
all 911
all 912
all 913
spec 153 78 625
spec 914 17 915
spec 897 332 916
spec 880 340 917
spec 860 78 918
spec 843 17 919
spec 823 332 920
spec 808 340 921
+ 332 17
+ 340 78
= 923 924
+ 411 1
+ 405 77
= 926 927
+ 1 411
= 796 929
imp 928 930
+ 478 1
+ 472 5
= 932 933
+ 5 472
+ 1 478
= 935 936
imp 934 937
all 938
+ 546 1
= 940 18
+ 1 546
= 155 942
imp 941 943
all 944
all 945
spec 161 332 625
spec 946 340 947
spec 939 78 948
spec 931 17 949
mp 925 950 625
mp 795 922 951
mp 795 952 951
mp 637 792 953
= 633 632
+ 440 1
+ 395 433
= 956 957
= 957 956
imp 958 959
+ 505 1
+ 462 5
= 961 962
= 962 961
imp 963 964
all 965
+ 537 1
= 967 18
= 18 967
imp 968 969
all 970
all 971
spec 167 384 625
spec 972 379 973
spec 966 373 974
spec 960 365 975
+ 207 363
+ 209 359
= 977 978
+ 321 326
+ 326 321
= 980 981
+ 391 321
+ 321 391
= 983 984
+ 389 1
+ 393 427
= 986 987
* 391 1
+ 445 989
+ 440 990
* 321 1
+ 428 992
+ 395 993
= 991 994
imp 988 995
imp 985 996
+ 460 391
+ 391 460
= 998 999
+ 204 1
+ 215 5
= 1001 1002
* 391 5
* 460 1
+ 1004 1005
+ 505 1006
* 460 5
+ 1008 989
+ 462 1009
= 1007 1010
imp 1003 1011
imp 1000 1012
all 1013
+ 527 460
+ 460 527
= 1015 1016
+ 388 1
= 1018 18
* 460 17
+ 535 1020
* 527 1
+ 1008 1022
+ 1021 1023
* 527 17
+ 526 1025
* 527 5
+ 1027 1005
+ 1026 1028
= 1024 1029
imp 1019 1030
imp 1017 1031
all 1032
all 1033
+ 589 527
+ 527 589
= 1035 1036
* 589 78
+ 1038 1025
* 589 1
+ 1027 1040
+ 1039 1041
* 527 78
* 589 17
+ 1043 1044
* 589 5
+ 1046 1022
+ 1045 1047
= 1042 1048
imp 82 1049
imp 1037 1050
all 1051
all 1052
all 1053
+ 611 77
+ 589 611
= 1055 1056
* 611 78
+ 1058 1044
* 611 1
+ 122 1060
+ 1059 1061
* 611 17
+ 1038 1063
* 611 5
+ 1065 117
+ 1064 1066
= 1062 1067
imp 82 1068
imp 1057 1069
all 1070
all 1071
all 1072
all 1073
v n19
+ 1075 77
+ 611 75
= 1076 1077
* 1075 78
+ 1079 1063
+ 1080 124
* 1075 17
+ 1058 1082
+ 1083 118
= 1081 1084
imp 82 1085
imp 1078 1086
all 1087
all 1088
all 1089
all 1090
all 1091
v n20
+ 1093 77
= 1094 97
* 1093 78
+ 1096 137
+ 1097 124
* 1093 17
+ 140 1099
+ 1100 118
= 1098 1101
imp 82 1102
imp 1095 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
spec 153 321 625
spec 1110 326 1111
spec 1092 321 1112
spec 1074 326 1113
spec 1054 207 1114
spec 1034 209 1115
spec 1014 359 1116
spec 997 363 1117
+ 391 1
+ 1 391
= 1119 1120
spec 15 321 625
spec 1121 326 1122
mp 982 1118 1123
+ 5 357
+ 1 349
= 1125 1126
+ 17 425
+ 5 419
= 1128 1129
= 25 1129
* 419 1
+ 429 1132
+ 389 1133
* 425 1
+ 420 1135
+ 393 1136
= 1134 1137
imp 1131 1138
imp 1130 1139
+ 78 492
+ 17 486
= 1141 1142
* 492 5
* 486 1
+ 1144 1145
+ 204 1146
* 486 5
* 492 1
+ 1148 1149
+ 215 1150
= 1147 1151
imp 82 1152
imp 1143 1153
all 1154
+ 77 567
+ 78 561
= 1156 1157
= 100 18
+ 184 177
* 567 5
* 561 1
+ 1161 1162
+ 1160 1163
+ 436 237
* 561 5
* 567 1
+ 1166 1167
+ 1165 1168
= 1164 1169
imp 1159 1170
imp 1158 1171
all 1172
all 1173
* 316 321
+ 563 1175
* 170 460
+ 1177 548
+ 1176 1178
+ 75 1179
* 316 326
+ 1181 549
* 169 460
+ 1183 559
+ 1182 1184
+ 77 1185
= 1180 1186
* 1179 5
* 1185 1
+ 1188 1189
+ 238 1190
* 1185 5
* 1179 1
+ 1192 1193
+ 246 1194
= 1191 1195
imp 82 1196
imp 1187 1197
all 1198
all 1199
all 1200
+ 96 77
* 326 321
+ 1203 682
* 318 527
+ 1205 1183
+ 1204 1206
+ 75 1207
= 1202 1208
+ 140 245
* 1207 1
+ 122 1211
+ 1210 1212
+ 236 137
* 1207 5
+ 1215 117
+ 1214 1216
= 1213 1217
imp 82 1218
imp 1209 1219
all 1220
all 1221
all 1222
all 1223
= 861 97
+ 864 137
+ 1226 124
+ 140 869
+ 1228 118
= 1227 1229
imp 82 1230
imp 1225 1231
all 1232
all 1233
all 1234
all 1235
all 1236
all 1237
spec 153 5 625
spec 1238 1 1239
spec 151 349 1240
spec 1224 357 1241
spec 1201 5 1242
spec 1174 1 1243
spec 1155 349 1244
spec 1140 357 1245
+ 349 1
+ 357 5
= 1247 1248
+ 419 1
+ 425 17
= 1250 1251
+ 1 419
= 1128 1253
imp 1252 1254
+ 486 1
+ 492 5
= 1256 1257
+ 5 492
+ 1 486
= 1259 1260
imp 1258 1261
all 1262
+ 561 1
= 1264 18
+ 1 561
= 155 1266
imp 1265 1267
all 1268
all 1269
spec 161 349 625
spec 1270 357 1271
spec 1263 5 1272
spec 1255 1 1273
mp 1249 1274 625
mp 1127 1246 1275
mp 1127 1276 1275
mp 979 1124 1277
mp 955 976 1278
mp 634 954 1279
mp 387 631 1280
* 316 316
+ 1282 770
+ 608 752
* 326 1284
+ 171 415
* 321 1286
+ 1285 1287
+ 1283 1288
+ 1289 0
* 316 318
+ 557 1291
* 321 1284
* 326 1286
+ 1293 1294
+ 1292 1295
+ 1296 199
= 1290 1297
* 326 185
* 321 188
+ 1299 1300
+ 182 1301
+ 1302 0
* 321 185
* 326 188
+ 1304 1305
+ 194 1306
+ 1307 199
= 1303 1308
= 415 0
= 1291 0
* 321 326
= 1312 0
* 391 321
= 1314 0
= 718 0
= 533 0
* 326 316
= 1318 0
* 169 1
= 1320 0
* 321 525
* 391 534
+ 1322 1323
+ 609 1324
+ 1325 0
* 391 525
* 321 534
+ 1327 1328
+ 719 1329
+ 1330 199
= 1326 1331
* 326 326
+ 1333 1282
+ 752 206
* 321 1335
* 1 169
+ 1337 1320
* 391 1338
+ 1336 1339
+ 1334 1340
+ 1341 0
+ 1181 1318
* 391 1335
* 321 1338
+ 1344 1345
+ 1343 1346
+ 1347 199
= 1342 1348
+ 344 123
* 391 1350
+ 328 234
* 321 1352
+ 1351 1353
+ 407 1354
* 1355 1355
* 321 1350
* 391 1352
+ 1357 1358
+ 399 1359
* 1360 1360
+ 1356 1361
+ 415 242
+ 1363 418
* 1364 1364
* 170 1
+ 352 1366
+ 1367 424
* 1368 1368
+ 1365 1369
* 321 1370
* 1368 1364
* 1364 1368
+ 1372 1373
* 391 1374
+ 1371 1375
+ 1362 1376
+ 1377 0
* 1360 1355
* 1355 1360
+ 1379 1380
* 391 1370
* 321 1374
+ 1382 1383
+ 1381 1384
+ 1385 199
= 1378 1386
imp 1349 1387
imp 1332 1388
imp 1321 1389
imp 1319 1390
imp 1317 1391
imp 1316 1392
imp 1315 1393
* 460 391
= 1395 0
* 391 182
* 460 194
+ 1397 1398
+ 753 1399
+ 1400 0
* 460 182
* 391 194
+ 1402 1403
+ 755 1404
+ 1405 199
= 1401 1406
* 321 321
+ 1408 1333
* 391 207
* 460 209
+ 1410 1411
+ 1409 1412
+ 1413 0
+ 1203 1312
* 460 207
* 391 209
+ 1416 1417
+ 1415 1418
+ 1419 199
= 1414 1420
* 460 235
* 391 243
+ 1422 1423
+ 474 1424
* 1425 1425
* 391 235
* 460 243
+ 1427 1428
+ 466 1429
* 1430 1430
+ 1426 1431
* 169 5
+ 1433 1366
+ 1434 485
* 1435 1435
* 170 5
+ 1437 1320
+ 1438 491
* 1439 1439
+ 1436 1440
* 391 1441
* 1439 1435
* 1435 1439
+ 1443 1444
* 460 1445
+ 1442 1446
+ 1432 1447
+ 1448 0
* 1430 1425
* 1425 1430
+ 1450 1451
* 460 1441
* 391 1445
+ 1453 1454
+ 1452 1455
+ 1456 199
= 1449 1457
imp 1421 1458
imp 1407 1459
imp 179 1460
imp 1313 1461
imp 174 1462
imp 172 1463
imp 1396 1464
all 1465
* 527 460
= 1467 0
* 318 169
= 1469 0
* 391 17
= 1471 0
* 460 609
* 527 719
+ 1473 1474
+ 771 1475
+ 1476 0
+ 482 1469
* 527 609
* 460 719
+ 1479 1480
+ 1478 1481
+ 1482 199
= 1477 1483
* 391 391
+ 1485 203
* 527 209
+ 1416 1487
+ 1486 1488
+ 1489 0
* 17 391
+ 1491 1471
* 527 207
+ 1493 1411
+ 1492 1494
+ 1495 199
= 1490 1496
+ 539 887
+ 1437 242
* 527 1499
+ 233 1366
* 460 1501
+ 1500 1502
+ 1498 1503
* 1504 1504
+ 548 903
* 460 1499
* 527 1501
+ 1507 1508
+ 1506 1509
* 1510 1510
+ 1505 1511
* 318 5
+ 1513 1320
+ 559 141
+ 1514 1515
* 1516 1516
* 318 1
+ 1433 1518
+ 565 869
+ 1519 1520
* 1521 1521
+ 1517 1522
* 460 1523
* 1521 1516
* 1516 1521
+ 1525 1526
* 527 1527
+ 1524 1528
+ 1512 1529
+ 1530 0
* 1510 1504
* 1504 1510
+ 1532 1533
* 527 1523
* 460 1527
+ 1535 1536
+ 1534 1537
+ 1538 199
= 1531 1539
imp 1497 1540
imp 1484 1541
imp 179 1542
imp 1472 1543
imp 1316 1544
imp 1470 1545
imp 1468 1546
all 1547
all 1548
* 589 527
= 1550 0
* 527 753
* 589 755
+ 1552 1553
+ 1283 1554
+ 1555 0
* 589 753
* 527 755
+ 1557 1558
+ 1292 1559
+ 1560 199
= 1556 1561
* 589 209
+ 1493 1563
+ 204 1564
+ 1565 0
* 589 207
+ 1567 1487
+ 215 1568
+ 1569 199
= 1566 1570
* 316 78
+ 1572 903
* 589 1434
* 527 1438
+ 1574 1575
+ 1573 1576
* 1577 1577
* 316 17
+ 900 1579
* 527 1434
* 589 1438
+ 1581 1582
+ 1580 1583
* 1584 1584
+ 1578 1585
* 316 5
+ 1587 1518
+ 1588 885
* 1589 1589
* 316 1
+ 1513 1591
+ 1592 888
* 1593 1593
+ 1590 1594
* 527 1595
* 1593 1589
* 1589 1593
+ 1597 1598
* 589 1599
+ 1596 1600
+ 1586 1601
+ 1602 0
* 1584 1577
* 1577 1584
+ 1604 1605
* 589 1595
* 527 1599
+ 1607 1608
+ 1606 1609
+ 1610 199
= 1603 1611
imp 1571 1612
imp 1562 1613
imp 179 1614
imp 178 1615
imp 172 1616
imp 1311 1617
imp 1551 1618
all 1619
all 1620
all 1621
* 611 589
= 1623 0
* 318 77
= 1625 0
+ 770 184
* 589 1627
+ 347 1625
* 611 1629
+ 1628 1630
+ 1334 1631
+ 1632 0
* 611 1627
* 589 1629
+ 1634 1635
+ 1343 1636
+ 1637 199
= 1633 1638
* 611 209
+ 1567 1640
+ 204 1641
+ 1642 0
* 611 207
+ 1644 1563
+ 215 1645
+ 1646 199
= 1643 1647
* 326 78
+ 1649 1579
+ 1513 117
* 611 1651
+ 122 1518
* 589 1653
+ 1652 1654
+ 1650 1655
* 1656 1656
* 326 17
+ 1572 1658
* 589 1651
* 611 1653
+ 1660 1661
+ 1659 1662
* 1663 1663
+ 1657 1664
* 326 5
+ 1666 1591
+ 900 237
+ 1667 1668
* 1669 1669
* 326 1
+ 1587 1671
+ 244 903
+ 1672 1673
* 1674 1674
+ 1670 1675
* 589 1676
* 1674 1669
* 1669 1674
+ 1678 1679
* 611 1680
+ 1677 1681
+ 1665 1682
+ 1683 0
* 1663 1656
* 1656 1663
+ 1685 1686
* 611 1676
* 589 1680
+ 1688 1689
+ 1687 1690
+ 1691 199
= 1684 1692
imp 1648 1693
imp 1639 1694
imp 179 1695
imp 178 1696
imp 1626 1697
imp 1319 1698
imp 1624 1699
all 1700
all 1701
all 1702
all 1703
* 1075 611
= 1705 0
* 611 185
* 1075 188
+ 1707 1708
+ 1409 1709
+ 1710 0
* 1075 185
* 611 188
+ 1712 1713
+ 1415 1714
+ 1715 199
= 1711 1716
* 1075 209
+ 1644 1718
+ 204 1719
+ 1720 0
* 1075 207
+ 1722 1640
+ 215 1723
+ 1724 199
= 1721 1725
* 321 78
+ 1727 1658
* 1075 118
* 611 124
+ 1729 1730
+ 1728 1731
* 1732 1732
* 321 17
+ 1649 1734
* 611 118
* 1075 124
+ 1736 1737
+ 1735 1738
* 1739 1739
+ 1733 1740
* 321 5
+ 1742 1671
+ 1743 238
* 1744 1744
+ 1666 992
+ 1746 246
* 1747 1747
+ 1745 1748
* 611 1749
* 1747 1744
* 1744 1747
+ 1751 1752
* 1075 1753
+ 1750 1754
+ 1741 1755
+ 1756 0
* 1739 1732
* 1732 1739
+ 1758 1759
* 1075 1749
* 611 1753
+ 1761 1762
+ 1760 1763
+ 1764 199
= 1757 1765
imp 1726 1766
imp 1717 1767
imp 179 1768
imp 178 1769
imp 176 1770
imp 1313 1771
imp 1706 1772
all 1773
all 1774
all 1775
all 1776
all 1777
* 1093 1075
= 1779 0
* 391 96
= 1781 0
+ 1485 181
* 1093 188
+ 1712 1784
+ 1783 1785
+ 1786 0
* 96 391
+ 1788 1781
* 1093 185
+ 1790 1708
+ 1789 1791
+ 1792 199
= 1787 1793
* 1093 209
+ 1722 1795
+ 204 1796
+ 1797 0
* 1093 207
+ 1799 1718
+ 215 1800
+ 1801 199
= 1798 1802
* 391 78
+ 1804 137
* 1093 118
+ 1806 1737
+ 1805 1807
* 1808 1808
+ 140 1471
* 1093 124
+ 1729 1811
+ 1810 1812
* 1813 1813
+ 1809 1814
+ 1004 234
+ 1816 238
* 1817 1817
+ 241 989
+ 1819 246
* 1820 1820
+ 1818 1821
* 1075 1822
* 1820 1817
* 1817 1820
+ 1824 1825
* 1093 1826
+ 1823 1827
+ 1815 1828
+ 1829 0
* 1813 1808
* 1808 1813
+ 1831 1832
* 1093 1822
* 1075 1826
+ 1834 1835
+ 1833 1836
+ 1837 199
= 1830 1838
imp 1803 1839
imp 1794 1840
imp 179 1841
imp 178 1842
imp 176 1843
imp 1782 1844
imp 1780 1845
all 1846
all 1847
all 1848
all 1849
all 1850
all 1851
v n21
* 1853 1093
= 1854 0
* 1853 188
+ 1790 1856
+ 182 1857
+ 1858 0
* 1853 185
+ 1860 1784
+ 194 1861
+ 1862 199
= 1859 1863
* 1853 209
+ 1799 1865
+ 204 1866
+ 1867 0
* 1853 207
+ 1869 1795
+ 215 1870
+ 1871 199
= 1868 1872
* 1853 118
+ 1874 1811
+ 138 1875
* 1876 1876
* 1853 124
+ 1806 1878
+ 142 1879
* 1880 1880
+ 1877 1881
* 1093 249
* 1853 253
+ 1883 1884
+ 1882 1885
+ 1886 0
* 1880 1876
* 1876 1880
+ 1888 1889
* 1853 249
* 1093 253
+ 1891 1892
+ 1890 1893
+ 1894 199
= 1887 1895
imp 1873 1896
imp 1864 1897
imp 179 1898
imp 178 1899
imp 176 1900
imp 174 1901
imp 1855 1902
all 1903
all 1904
all 1905
all 1906
all 1907
all 1908
all 1909
v n22
* 1911 170
= 1912 0
* 1911 188
+ 186 1914
+ 182 1915
+ 1916 0
* 1911 185
+ 1918 196
+ 194 1919
+ 1920 199
= 1917 1921
* 1911 209
+ 208 1923
+ 204 1924
+ 1925 0
* 1911 207
+ 1927 217
+ 215 1928
+ 1929 199
= 1926 1930
* 1911 118
+ 1932 223
+ 138 1933
* 1934 1934
* 1911 124
+ 227 1936
+ 142 1937
* 1938 1938
+ 1935 1939
* 1911 253
+ 250 1941
+ 1940 1942
+ 1943 0
* 1938 1934
* 1934 1938
+ 1945 1946
* 1911 249
+ 1948 262
+ 1947 1949
+ 1950 199
= 1944 1951
imp 1931 1952
imp 1922 1953
imp 179 1954
imp 178 1955
imp 176 1956
imp 174 1957
imp 1913 1958
all 1959
all 1960
all 1961
all 1962
all 1963
all 1964
all 1965
all 1966
mp 283 625 625
spec 282 321 1968
spec 1967 326 1969
spec 1910 94 1970
spec 1852 96 1971
spec 1778 75 1972
spec 1704 77 1973
spec 1622 316 1974
spec 1549 318 1975
spec 1466 170 1976
spec 1394 169 1977
mp 1313 1978 625
mp 174 1979 625
mp 176 1980 625
mp 1311 1981 625
= 1 0
= 1 482
= 1 1469
* 1 318
= 1518 1986
spec 53 169 625
spec 1987 170 1988
refl 171
law 1990
subst 1985 171 415 1989 1991
refl 415
law 1993
subst 1984 415 171 1992 1994
subst 1983 171 415 1995 625
mp 1310 1982 1996
mp 1309 1997 625
* 326 753
* 321 755
+ 1999 2000
+ 1283 2001
+ 2002 0
* 321 753
* 326 755
+ 2004 2005
+ 1292 2006
+ 2007 199
= 2003 2008
+ 770 206
* 321 2010
+ 1986 1518
* 391 2012
+ 2011 2013
+ 1334 2014
+ 2015 0
* 391 2010
* 321 2012
+ 2017 2018
+ 1343 2019
+ 2020 199
= 2016 2021
+ 206 770
* 321 2023
+ 1518 1986
* 391 2025
+ 2024 2026
+ 1334 2027
+ 2028 0
* 391 2023
* 321 2025
+ 2030 2031
+ 1343 2032
+ 2033 199
= 2029 2034
imp 2022 2035
* 391 296
* 460 298
+ 2037 2038
+ 1409 2039
+ 2040 0
* 460 296
* 391 298
+ 2042 2043
+ 1415 2044
+ 2045 199
= 2041 2046
imp 1421 2047
all 2048
* 527 298
+ 2042 2050
+ 1486 2051
+ 2052 0
* 527 296
+ 2054 2038
+ 1492 2055
+ 2056 199
= 2053 2057
imp 1497 2058
all 2059
all 2060
* 589 298
+ 2054 2062
+ 204 2063
+ 2064 0
* 589 296
+ 2066 2050
+ 215 2067
+ 2068 199
= 2065 2069
imp 1571 2070
all 2071
all 2072
all 2073
+ 285 1640
+ 204 2075
+ 2076 0
+ 1644 291
+ 215 2078
+ 2079 199
= 2077 2080
* 611 298
+ 297 2082
+ 204 2083
+ 2084 0
* 611 296
+ 2086 304
+ 215 2087
+ 2088 199
= 2085 2089
imp 2081 2090
all 2091
all 2092
all 2093
all 2094
spec 314 321 625
spec 2095 326 2096
spec 2074 316 2097
spec 2061 318 2098
spec 2049 169 2099
spec 2036 170 2100
mp 2009 2101 625
mp 1298 1998 2102
mp 376 1281 2103
intro 2104
intro 2105
intro 2106
intro 2107
intro 2108
intro 2109
intro 2110
intro 2111
intro 2112
intro 2113
intro 2114
intro 2115
intro 2116
intro 2117
gen 2118
gen 2119
gen 2120
gen 2121
gen 2122
gen 2123
gen 2124
gen 2125
gen 2126
gen 2127
gen 2128
gen 2129
gen 2130
gen 2131
intro 2132
intro 2133
+ 301 293
+ 306 288
= 2135 2136
+ 205 203
* 75 2138
+ 56 392
* 96 2140
+ 2139 2141
+ 388 2142
* 96 389
* 75 393
+ 2144 2145
+ 437 2146
+ 2143 2147
* 96 2138
* 75 2140
+ 2149 2150
+ 437 2151
* 75 389
* 96 393
+ 2153 2154
+ 388 2155
+ 2152 2156
= 2148 2157
+ 2156 1
+ 2147 199
= 2159 2160
+ 2143 1
+ 2152 199
= 2162 2163
imp 2161 2164
imp 2158 2165
+ 203 202
* 96 2167
+ 177 214
* 94 2169
+ 2168 2170
+ 185 2171
* 94 204
* 96 215
+ 2173 2174
+ 188 2175
+ 2172 2176
* 94 2167
* 96 2169
+ 2178 2179
+ 188 2180
* 96 204
* 94 215
+ 2182 2183
+ 185 2184
+ 2181 2185
= 2177 2186
+ 2185 1
+ 2176 5
= 2188 2189
+ 2172 1
+ 2181 5
= 2191 2192
imp 2190 2193
imp 2187 2194
all 2195
+ 202 184
* 94 2197
+ 244 436
* 170 2199
+ 2198 2200
+ 525 2201
+ 2202 17
* 170 2197
* 94 2199
+ 2204 2205
+ 534 2206
* 94 388
* 170 437
+ 2208 2209
+ 525 2210
+ 2207 2211
= 2203 2212
+ 2211 1
= 2214 18
+ 2202 1
+ 2207 5
= 2216 2217
imp 2215 2218
imp 2213 2219
all 2220
all 2221
+ 184 183
* 170 2223
+ 175 187
* 169 2225
+ 2224 2226
+ 182 2227
+ 2228 17
* 169 2223
* 170 2225
+ 2230 2231
+ 194 2232
+ 2233 78
= 2229 2234
+ 2228 1
+ 2233 5
= 2236 2237
imp 82 2238
imp 2235 2239
all 2240
all 2241
all 2242
+ 183 181
* 169 2244
+ 533 532
* 318 2246
+ 2245 2247
+ 609 2248
+ 2249 17
= 2250 79
+ 2249 1
= 2252 84
imp 82 2253
imp 2251 2254
all 2255
all 2256
all 2257
all 2258
spec 92 301 625
spec 2259 306 2260
spec 2243 288 2261
spec 2222 293 2262
spec 2196 199 2263
spec 2166 0 2264
= 2148 1
* 1 77
* 1 2267
* 1 75
* 1 2269
* 5 77
* 1 2271
* 5 75
* 1 2273
* 5 2271
* 5 2273
+ 214 202
+ 214 2277
+ 203 2278
+ 2276 2279
+ 2275 2280
+ 2274 2281
+ 2274 2282
+ 2272 2283
+ 2272 2284
+ 2270 2285
+ 2268 2286
= 1 2157
= 2157 1
+ 214 214
+ 2276 2290
+ 2272 2291
+ 2272 2292
+ 2270 2293
+ 2275 2167
+ 2274 2295
+ 2274 2296
+ 2268 2297
+ 2294 2298
* 5 96
* 5 2300
* 17 75
* 5 2302
* 17 96
* 17 2304
+ 436 436
+ 2305 2306
+ 2303 2307
+ 2303 2308
+ 2301 2309
* 5 2304
* 17 2302
+ 2312 2197
+ 2311 2313
+ 2311 2314
+ 2276 2315
+ 2310 2316
= 2317 1
+ 2268 2285
+ 2270 2319
+ 2276 1
+ 2301 2321
+ 2301 1
+ 2276 2323
= 2322 2324
* 17 94
* 17 2326
+ 2327 8
+ 2327 1
+ 5 2329
= 2328 2330
all 2331
spec 34 2270 625
spec 2332 2268 2333
spec 2325 2285 2334
+ 2293 2298
+ 2270 2336
+ 2309 2316
+ 2301 2338
= 2339 2323
= 2338 1
+ 2268 2284
+ 2272 2342
+ 2303 2321
+ 2303 1
+ 2276 2345
= 2344 2346
* 78 96
* 17 2348
+ 2349 8
+ 2349 1
+ 5 2351
= 2350 2352
all 2353
spec 34 2272 625
spec 2354 2268 2355
spec 2347 2284 2356
+ 2292 2298
+ 2272 2358
+ 2308 2316
+ 2303 2360
= 2361 2345
= 2360 1
+ 2268 2283
+ 2272 2364
spec 2347 2283 2356
+ 2291 2298
+ 2272 2367
+ 2307 2316
+ 2303 2369
= 2370 2345
= 2369 1
+ 2275 2279
+ 2274 2373
+ 2274 2374
+ 2268 2375
+ 2276 2376
+ 436 184
+ 436 2378
+ 202 2379
+ 2312 2380
+ 2311 2381
+ 2311 2382
+ 2276 2383
+ 2305 2384
= 2385 1
+ 2276 2375
+ 2268 2387
+ 2305 2383
+ 2276 2389
= 2390 2321
= 2389 1
+ 2276 2374
+ 2274 2393
+ 2305 2382
+ 2311 2395
+ 2311 1
= 2396 2397
= 2395 1
+ 2276 2373
+ 2274 2400
+ 2305 2381
+ 2311 2402
= 2403 2397
+ 2312 1
+ 2305 2405
+ 2305 1
+ 2312 2407
= 2406 2408
* 78 94
* 78 2410
+ 2411 8
+ 2411 1
+ 5 2413
= 2412 2414
all 2415
spec 34 2276 625
spec 2416 2275 2417
spec 2409 2279 2418
refl 2401
law 2420
subst 2404 2400 2281 2419 2421
+ 2305 2397
+ 2311 2407
= 2423 2424
spec 2416 2274 2417
spec 2425 2373 2426
subst 2399 2401 2282 2422 2427
refl 2394
law 2429
subst 2398 2393 2282 2428 2430
spec 2425 2374 2426
subst 2392 2394 2283 2431 2432
refl 2388
law 2434
subst 2391 2387 2283 2433 2435
+ 2305 2321
+ 2276 2407
= 2437 2438
spec 2416 2268 2417
spec 2439 2375 2440
subst 2386 2388 2364 2436 2441
+ 2290 2298
+ 2276 2443
+ 2306 2316
+ 2305 2445
= 2446 2407
= 2445 1
+ 203 2277
+ 2275 2449
+ 2274 2450
+ 2274 2451
+ 2268 2452
+ 214 2453
+ 202 2378
+ 2312 2455
+ 2311 2456
+ 2311 2457
+ 2276 2458
+ 436 2459
= 2460 1
+ 214 2452
+ 2268 2462
+ 436 2458
+ 2276 2464
= 2465 2321
= 2464 1
+ 214 2451
+ 2274 2468
+ 436 2457
+ 2311 2470
= 2471 2397
= 2470 1
+ 214 2450
+ 2274 2474
+ 436 2456
+ 2311 2476
= 2477 2397
= 2476 1
+ 214 2449
+ 2275 2480
+ 436 2455
+ 2312 2482
= 2483 2405
+ 202 1
+ 436 2485
+ 436 1
+ 202 2487
= 2486 2488
+ 187 8
+ 187 1
+ 5 2491
= 2490 2492
all 2493
spec 34 214 625
spec 2494 203 2495
spec 2489 2277 2496
refl 2481
law 2498
subst 2484 2480 2279 2497 2499
+ 436 2405
+ 2312 2487
= 2501 2502
spec 2494 2275 2495
spec 2503 2449 2504
subst 2479 2481 2373 2500 2505
refl 2475
law 2507
subst 2478 2474 2373 2506 2508
+ 436 2397
+ 2311 2487
= 2510 2511
spec 2494 2274 2495
spec 2512 2450 2513
subst 2473 2475 2374 2509 2514
refl 2469
law 2516
subst 2472 2468 2374 2515 2517
spec 2512 2451 2513
subst 2467 2469 2375 2518 2519
refl 2463
law 2521
subst 2466 2462 2375 2520 2522
+ 436 2321
+ 2276 2487
= 2524 2525
spec 2494 2268 2495
spec 2526 2452 2527
subst 2461 2463 2376 2523 2528
+ 214 2298
+ 214 2530
+ 436 2316
+ 436 2532
= 2533 2487
= 2532 1
+ 214 2297
+ 2268 2536
+ 436 2315
+ 2276 2538
= 2539 2321
= 2538 1
+ 214 2296
+ 2274 2542
+ 436 2314
+ 2311 2544
= 2545 2397
= 2544 1
+ 214 2295
+ 2274 2548
+ 436 2313
+ 2311 2550
= 2551 2397
= 2550 1
+ 214 2167
+ 2275 2554
+ 436 2197
+ 2312 2556
= 2557 2405
spec 2489 202 2496
refl 2555
law 2560
subst 2558 2554 2449 2559 2561
spec 2503 2167 2504
subst 2553 2555 2450 2562 2563
refl 2549
law 2565
subst 2552 2548 2450 2564 2566
spec 2512 2295 2513
subst 2547 2549 2451 2567 2568
refl 2543
law 2570
subst 2546 2542 2451 2569 2571
spec 2512 2296 2513
subst 2541 2543 2452 2572 2573
refl 2537
law 2575
subst 2540 2536 2452 2574 2576
spec 2526 2297 2527
subst 2535 2537 2453 2577 2578
refl 2531
law 2580
subst 2534 2530 2453 2579 2581
+ 2306 1
+ 436 2487
= 2583 2584
+ 187 5
+ 2586 1
= 2587 2490
all 2588
spec 23 214 625
spec 2589 214 2590
spec 2585 2298 2591
subst 2448 2531 2454 2582 2592
subst 2448 2454 2376 2529 2593
refl 2444
law 2595
subst 2447 2443 2376 2594 2596
+ 2307 1
+ 2305 2583
= 2598 2599
+ 2411 5
+ 2601 1
= 2602 2412
all 2603
spec 23 2276 625
spec 2604 2290 2605
spec 2600 2298 2606
subst 2372 2444 2377 2597 2607
subst 2372 2377 2364 2442 2608
refl 2368
law 2610
subst 2371 2367 2364 2609 2611
+ 2308 1
+ 2303 2598
= 2613 2614
+ 2349 5
+ 2616 1
= 2617 2350
all 2618
spec 23 2272 625
spec 2619 2291 2620
spec 2615 2298 2621
subst 2363 2368 2365 2612 2622
subst 2363 2365 2342 2366 2623
refl 2359
law 2625
subst 2362 2358 2342 2624 2626
+ 2309 1
+ 2303 2613
= 2628 2629
spec 2619 2292 2620
spec 2630 2298 2631
subst 2341 2359 2343 2627 2632
subst 2341 2343 2319 2357 2633
refl 2337
law 2635
subst 2340 2336 2319 2634 2636
+ 2310 1
+ 2301 2628
= 2638 2639
+ 2327 5
+ 2641 1
= 2642 2328
all 2643
spec 23 2270 625
spec 2644 2293 2645
spec 2640 2298 2646
subst 2318 2337 2320 2637 2647
subst 2318 2320 2287 2335 2648
+ 2294 288
+ 2310 2156
= 2651 2638
= 2156 1
+ 2274 2275
+ 2274 2654
+ 2268 2655
+ 2167 2656
+ 2311 2312
+ 2311 2658
+ 2276 2659
+ 2197 2660
= 2661 1
+ 2275 202
+ 2274 2663
+ 2274 2664
+ 2268 2665
+ 203 2666
+ 2312 184
+ 2311 2668
+ 2311 2669
+ 2276 2670
+ 202 2671
= 2672 1
+ 203 2665
+ 2268 2674
+ 202 2670
+ 2276 2676
= 2677 2321
= 2676 1
+ 203 2664
+ 2274 2680
+ 202 2669
+ 2311 2682
= 2683 2397
= 2682 1
+ 203 2663
+ 2274 2686
+ 202 2668
+ 2311 2688
= 2689 2397
+ 202 2405
+ 2312 2485
= 2691 2692
+ 184 8
+ 184 1
+ 5 2695
= 2694 2696
all 2697
spec 34 203 625
spec 2698 2275 2699
spec 2693 202 2700
refl 2687
law 2702
subst 2690 2686 2295 2701 2703
+ 202 2397
+ 2311 2485
= 2705 2706
spec 2698 2274 2699
spec 2707 2663 2708
subst 2685 2687 2296 2704 2709
refl 2681
law 2711
subst 2684 2680 2296 2710 2712
spec 2707 2664 2708
subst 2679 2681 2297 2713 2714
refl 2675
law 2716
subst 2678 2674 2297 2715 2717
+ 202 2321
+ 2276 2485
= 2719 2720
spec 2698 2268 2699
spec 2721 2665 2722
subst 2673 2675 2298 2718 2723
+ 202 2656
+ 203 2725
+ 184 2660
+ 202 2727
= 2728 2485
= 2727 1
+ 202 2655
+ 2268 2731
+ 184 2659
+ 2276 2733
= 2734 2321
= 2733 1
+ 202 2654
+ 2274 2737
+ 184 2658
+ 2311 2739
= 2740 2397
= 2739 1
+ 202 2275
+ 2274 2743
+ 184 2312
+ 2311 2745
= 2746 2397
+ 1 184
= 2695 2748
spec 15 202 625
spec 2749 2275 2750
refl 2744
law 2752
subst 2747 2743 2663 2751 2753
+ 184 2397
+ 2311 2695
= 2755 2756
+ 183 8
+ 183 1
+ 5 2759
= 2758 2760
all 2761
spec 34 202 625
spec 2762 2274 2763
spec 2757 2275 2764
subst 2742 2744 2664 2754 2765
refl 2738
law 2767
subst 2741 2737 2664 2766 2768
spec 2757 2654 2764
subst 2736 2738 2665 2769 2770
refl 2732
law 2772
subst 2735 2731 2665 2771 2773
+ 184 2321
+ 2276 2695
= 2775 2776
spec 2762 2268 2763
spec 2777 2655 2778
subst 2730 2732 2666 2774 2779
refl 2726
law 2781
subst 2729 2725 2666 2780 2782
+ 2197 1
+ 202 2695
= 2784 2785
+ 184 5
+ 2787 1
= 2788 2694
all 2789
spec 23 203 625
spec 2790 202 2791
spec 2786 2656 2792
subst 2662 2726 2667 2783 2793
subst 2662 2667 2298 2724 2794
+ 2167 287
+ 2197 2155
= 2797 2784
= 2155 1
+ 2268 2275
+ 2274 2274
+ 2800 2801
+ 2276 2312
+ 2311 2311
+ 2803 2804
= 2805 1
+ 2275 2801
+ 2268 2807
+ 2312 2804
+ 2276 2809
= 2810 2321
= 2809 1
+ 2275 2274
+ 2274 2813
+ 2312 2311
+ 2311 2815
= 2816 2397
+ 1 2312
= 2405 2818
spec 15 2275 625
spec 2819 2274 2820
refl 2814
law 2822
subst 2817 2813 2654 2821 2823
+ 2312 2397
+ 2311 2405
= 2825 2826
* 78 2348
+ 2828 8
+ 2828 1
+ 5 2830
= 2829 2831
all 2832
spec 34 2275 625
spec 2833 2274 2834
spec 2827 2274 2835
subst 2812 2814 2655 2824 2836
refl 2808
law 2838
subst 2811 2807 2655 2837 2839
+ 2803 1
+ 2276 2405
= 2841 2842
+ 2305 5
+ 2844 1
+ 2305 8
= 2845 2846
all 2847
spec 23 2268 625
spec 2848 2275 2849
spec 2843 2801 2850
subst 2806 2808 2656 2840 2851
+ 2800 286
+ 2803 2154
= 2854 2841
= 2154 1
+ 51 51
* 75 2857
+ 392 392
* 96 2859
= 2860 1
* 75 51
+ 2862 2862
* 96 392
+ 2864 2864
= 2865 1
+ 2274 2862
+ 2311 2864
= 2868 2397
= 2864 1
* 1 116
* 5 137
= 2872 46
* 1 96
= 234 2874
spec 53 75 625
spec 2875 5 2876
refl 2871
law 2878
subst 2873 116 2273 2877 2879
* 2269 5
* 2300 1
* 5 234
= 2882 2883
spec 73 1 625
spec 72 75 2885
spec 2884 5 2886
* 123 5
* 241 17
* 1 17
= 2889 2890
spec 2875 1 2876
refl 2888
law 2893
subst 2891 123 2269 2892 2894
= 1 2889
* 241 1
* 96 46
= 2897 2898
* 233 1
* 94 46
= 2900 2901
all 2902
spec 73 75 625
spec 2903 1 2904
spec 2899 5 2905
subst 2896 2888 2862 2906 2894
subst 2870 2888 2881 2895 2907
subst 2870 2881 2871 2887 2908
subst 2870 2871 2274 2880 2909
refl 2867
law 2911
subst 2869 2862 2274 2910 2912
+ 1 2864
= 2865 2914
refl 2863
law 2916
subst 2915 2862 2274 2910 2917
subst 2866 2867 2801 2913 2918
+ 392 1
* 96 2920
+ 2864 234
= 2921 2922
* 94 8
+ 233 242
= 2924 2925
all 2926
spec 61 75 625
spec 2927 51 2928
spec 2923 51 2929
subst 2861 2863 2801 2919 2930
= 2154 234
= 393 2920
= 57 2890
spec 53 5 625
spec 2934 1 2935
refl 209
law 2937
subst 2933 46 51 2936 2938
refl 286
law 2940
subst 2932 209 2857 2939 2941
subst 2856 2858 2801 2931 2942
refl 2853
law 2944
subst 2855 286 2801 2943 2945
+ 1 2154
= 2155 2947
= 2153 1
= 2139 1
* 77 206
* 77 205
+ 2951 2952
* 75 205
* 75 203
+ 2954 2955
= 2956 1
+ 2268 2952
+ 2276 2955
= 2959 2321
= 2955 1
* 5 122
* 17 245
= 2963 57
= 123 2269
spec 53 77 625
spec 2965 5 2966
refl 2962
law 2968
subst 2964 122 2271 2967 2969
* 2271 5
* 2302 1
* 17 123
= 2972 2973
* 125 1
* 78 46
= 2975 2976
all 2977
spec 73 5 625
spec 2978 77 2979
spec 2974 5 2980
* 122 5
* 245 17
= 2983 2890
refl 2982
law 2985
subst 2984 122 2271 2967 2986
= 1 2983
* 245 1
* 75 57
= 2989 2990
all 2899
spec 73 77 625
spec 2992 5 2993
spec 2991 5 2994
subst 2988 2982 2952 2995 2986
subst 2961 2982 2971 2987 2996
subst 2961 2971 2962 2981 2997
subst 2961 2962 2275 2970 2998
refl 2958
law 3000
subst 2960 2952 2275 2999 3001
+ 1 2955
= 2956 3003
= 2954 1
* 1 117
* 5 116
= 3007 46
spec 2965 1 2966
refl 3006
law 3010
subst 3008 117 2267 3009 3011
* 2267 1
* 2273 1
* 5 123
= 3014 3015
spec 72 77 2885
spec 3016 1 3017
* 117 1
* 116 5
= 3020 51
refl 3019
law 3022
subst 3021 117 2267 3009 3023
= 1 3020
* 116 1
* 75 46
= 3026 3027
spec 2992 1 2993
spec 3028 1 3029
subst 3025 3019 2951 3030 3023
subst 3005 3019 3013 3024 3031
subst 3005 3013 3006 3018 3032
subst 3005 3006 2268 3012 3033
refl 2953
law 3035
subst 3004 2951 2268 3034 3036
subst 2957 2958 2800 3002 3037
+ 205 1
* 75 3039
+ 2954 123
= 3040 3041
* 96 8
+ 241 234
= 3043 3044
all 3045
spec 61 77 625
spec 3046 206 3047
spec 3042 205 3048
subst 2950 2953 2800 3038 3049
= 2153 123
+ 203 1
+ 1 203
= 3052 3053
spec 15 205 625
spec 3054 206 3055
refl 285
law 3057
subst 3051 207 296 3056 3058
subst 2949 297 2800 3050 3059
refl 287
law 3061
subst 2948 285 2800 3060 3062
subst 2799 2853 2802 2946 3063
subst 2799 2802 2656 2852 3064
refl 2796
law 3066
subst 2798 287 2656 3065 3067
+ 1 2155
= 2156 3069
spec 2749 203 2750
refl 288
law 3072
subst 3070 204 2167 3071 3073
subst 2653 2796 2657 3068 3074
subst 2653 2657 2298 2795 3075
refl 2650
law 3077
subst 2652 288 2298 3076 3078
+ 1 2156
= 2157 3080
= 2152 1
+ 2272 2276
+ 2272 3083
+ 2270 3084
+ 2290 3085
+ 2303 2305
+ 2303 3087
+ 2301 3088
+ 2306 3089
= 3090 1
+ 2276 214
+ 2272 3092
+ 2272 3093
+ 2270 3094
+ 214 3095
+ 2305 436
+ 2303 3097
+ 2303 3098
+ 2301 3099
+ 436 3100
= 3101 1
+ 214 3094
+ 2270 3103
+ 436 3099
+ 2301 3105
= 3106 2323
= 3105 1
+ 214 3093
+ 2272 3109
+ 436 3098
+ 2303 3111
= 3112 2345
= 3111 1
+ 214 3092
+ 2272 3115
+ 436 3097
+ 2303 3117
= 3118 2345
+ 436 2407
+ 2305 2487
= 3120 3121
spec 2494 2276 2495
spec 3122 214 3123
refl 3116
law 3125
subst 3119 3115 2291 3124 3126
+ 436 2345
+ 2303 2487
= 3128 3129
spec 2494 2272 2495
spec 3130 3092 3131
subst 3114 3116 2292 3127 3132
refl 3110
law 3134
subst 3113 3109 2292 3133 3135
spec 3130 3093 3131
subst 3108 3110 2293 3136 3137
refl 3104
law 3139
subst 3107 3103 2293 3138 3140
+ 436 2323
+ 2301 2487
= 3142 3143
spec 2494 2270 2495
spec 3144 3094 3145
subst 3102 3104 2294 3141 3146
+ 214 3085
+ 214 3148
+ 436 3089
+ 436 3150
= 3151 2487
= 3150 1
+ 214 3084
+ 2270 3154
+ 436 3088
+ 2301 3156
= 3157 2323
= 3156 1
+ 214 3083
+ 2272 3160
+ 436 3087
+ 2303 3162
= 3163 2345
= 3162 1
+ 214 2276
+ 2272 3166
+ 436 2305
+ 2303 3168
= 3169 2345
+ 1 436
= 2487 3171
spec 15 214 625
spec 3172 2276 3173
refl 3167
law 3175
subst 3170 3166 3092 3174 3176
spec 3130 2276 3131
subst 3165 3167 3093 3177 3178
refl 3161
law 3180
subst 3164 3160 3093 3179 3181
spec 3130 3083 3131
subst 3159 3161 3094 3182 3183
refl 3155
law 3185
subst 3158 3154 3094 3184 3186
spec 3144 3084 3145
subst 3153 3155 3095 3187 3188
refl 3149
law 3190
subst 3152 3148 3095 3189 3191
spec 2585 3085 2591
subst 3091 3149 3096 3192 3193
subst 3091 3096 2294 3147 3194
+ 2290 305
+ 2306 2151
= 3197 2583
= 2151 1
+ 2270 2276
+ 2272 2272
+ 3200 3201
+ 2301 2305
+ 2303 2303
+ 3203 3204
= 3205 1
+ 2276 3201
+ 2270 3207
+ 2305 3204
+ 2301 3209
= 3210 2323
= 3209 1
+ 2276 2272
+ 2272 3213
+ 2305 2303
+ 2303 3215
= 3216 2345
+ 1 2305
= 2407 3218
spec 15 2276 625
spec 3219 2272 3220
refl 3214
law 3222
subst 3217 3213 3083 3221 3223
+ 2305 2345
+ 2303 2407
= 3225 3226
spec 2416 2272 2417
spec 3227 2272 3228
subst 3212 3214 3084 3224 3229
refl 3208
law 3231
subst 3211 3207 3084 3230 3232
+ 3203 1
+ 2301 2407
= 3234 3235
spec 2644 2276 2645
spec 3236 3201 3237
subst 3206 3208 3085 3233 3238
+ 3200 304
+ 3203 2150
= 3241 3234
= 2150 1
* 77 2857
* 75 2859
= 3245 1
* 77 51
+ 3247 3247
* 75 392
+ 3249 3249
= 3250 1
+ 2272 3247
+ 2303 3249
= 3253 2345
= 3249 1
* 1 122
* 5 245
= 3257 46
refl 3256
law 3259
subst 3258 122 2271 2967 3260
* 2267 5
spec 3016 5 3017
* 117 5
* 116 17
= 3265 2890
refl 3264
law 3267
subst 3266 117 2267 3009 3268
= 1 3265
spec 3028 5 3029
subst 3270 3264 3247 3271 3268
subst 3255 3264 3262 3269 3272
subst 3255 3262 3256 3263 3273
subst 3255 3256 2272 3261 3274
refl 3252
law 3276
subst 3254 3247 2272 3275 3277
+ 1 3249
= 3250 3279
refl 3248
law 3281
subst 3280 3247 2272 3275 3282
subst 3251 3252 3201 3278 3283
* 75 2920
+ 3249 123
= 3285 3286
spec 3046 51 3047
spec 3287 51 3288
subst 3246 3248 3201 3284 3289
= 2150 123
+ 1 392
= 2140 3292
refl 298
law 3294
subst 3293 46 51 2936 3295
refl 304
law 3297
subst 3291 298 2857 3296 3298
subst 3243 3244 3201 3290 3299
refl 3240
law 3301
subst 3242 304 3201 3300 3302
+ 1 2150
= 2151 3304
= 2149 1
* 75 206
+ 3307 2954
* 96 205
* 96 203
+ 3309 3310
= 3311 1
+ 2270 2954
+ 2301 3310
= 3314 2323
= 3310 1
* 17 137
= 3317 57
refl 3007
law 3319
subst 3318 116 2273 2877 3320
* 2273 5
* 2304 1
* 17 234
= 3323 3324
spec 2978 75 2979
spec 3325 5 3326
* 137 17
= 3328 2890
refl 3020
law 3330
subst 3329 116 2273 2877 3331
= 1 3328
* 137 1
* 96 57
= 3334 3335
spec 2903 5 2904
spec 3336 5 3337
subst 3333 3020 2954 3338 3331
subst 3316 3020 3322 3332 3339
subst 3316 3322 3007 3327 3340
subst 3316 3007 2276 3321 3341
refl 3313
law 3343
subst 3315 2954 2276 3342 3344
+ 1 3310
= 3311 3346
= 3309 1
* 1 123
* 5 241
= 3350 46
refl 3349
law 3352
subst 3351 123 2269 2892 3353
* 2269 1
spec 2884 1 2886
* 123 1
* 241 5
= 3358 51
refl 3357
law 3360
subst 3359 123 2269 2892 3361
= 1 3358
spec 2899 1 2905
subst 3363 3357 3307 3364 3361
subst 3348 3357 3355 3362 3365
subst 3348 3355 3349 3356 3366
subst 3348 3349 2270 3354 3367
refl 3308
law 3369
subst 3347 3307 2270 3368 3370
subst 3312 3313 3200 3345 3371
* 96 3039
+ 3309 234
= 3373 3374
spec 2927 206 2928
spec 3375 205 3376
subst 3306 3308 3200 3372 3377
refl 305
law 3379
subst 3305 303 3200 3378 3380
subst 3199 3240 3202 3303 3381
subst 3199 3202 3085 3239 3382
refl 3196
law 3384
subst 3198 305 3085 3383 3385
+ 1 2151
= 2152 3387
= 437 2487
= 117 2267
spec 53 78 625
spec 3390 17 3391
refl 215
law 3393
subst 3389 177 214 3392 3394
refl 306
law 3396
subst 3388 215 2290 3395 3397
subst 3082 3196 3086 3386 3398
subst 3082 3086 2294 3195 3399
refl 2136
law 3401
subst 3081 306 2294 3400 3402
subst 2289 2650 2299 3079 3403
subst 2289 2299 2287 2649 3404
subst 2288 2136 2287 3405 3402
+ 2298 2294
+ 2316 2310
= 3408 1
+ 2297 2294
+ 2268 3410
+ 2315 2310
+ 2276 3412
= 3413 2321
= 3412 1
+ 2272 2282
+ 2272 3416
+ 2270 3417
+ 2274 3418
+ 2305 2380
+ 2312 3420
+ 2311 3421
+ 2303 3422
+ 2303 3423
+ 2301 3424
+ 2311 3425
= 3426 1
+ 2274 3417
+ 2270 3428
+ 2311 3424
+ 2301 3430
= 3431 2323
= 3430 1
+ 2274 3416
+ 2272 3434
+ 2311 3423
+ 2303 3436
= 3437 2345
+ 2311 2345
+ 2303 2397
= 3439 3440
* 17 2410
+ 3442 8
+ 3442 1
+ 5 3444
= 3443 3445
all 3446
spec 34 2274 625
spec 3447 2272 3448
spec 3441 2282 3449
refl 3435
law 3451
subst 3438 3434 2284 3450 3452
spec 3441 3416 3449
subst 3433 3435 2285 3453 3454
refl 3429
law 3456
subst 3432 3428 2285 3455 3457
+ 2311 2323
+ 2301 2397
= 3459 3460
spec 3447 2270 3448
spec 3461 3417 3462
subst 3427 3429 2286 3458 3463
+ 2296 2294
+ 2274 3465
+ 2314 2310
+ 2311 3467
= 3468 2397
= 3467 1
+ 2272 2281
+ 2272 3471
+ 2270 3472
+ 2274 3473
+ 2303 3421
+ 2303 3475
+ 2301 3476
+ 2311 3477
= 3478 1
+ 2274 3472
+ 2270 3480
+ 2311 3476
+ 2301 3482
= 3483 2323
= 3482 1
+ 2274 3471
+ 2272 3486
+ 2311 3475
+ 2303 3488
= 3489 2345
spec 3441 2281 3449
refl 3487
law 3492
subst 3490 3486 3416 3491 3493
spec 3441 3471 3449
subst 3485 3487 3417 3494 3495
refl 3481
law 3497
subst 3484 3480 3417 3496 3498
spec 3461 3472 3462
subst 3479 3481 3418 3499 3500
+ 2295 2294
+ 2274 3502
+ 2313 2310
+ 2311 3504
= 3505 2397
= 3504 1
+ 2272 2280
+ 2272 3508
+ 2270 3509
+ 2275 3510
+ 2303 3420
+ 2303 3512
+ 2301 3513
+ 2312 3514
= 3515 1
+ 2275 3509
+ 2270 3517
+ 2312 3513
+ 2301 3519
= 3520 2323
= 3519 1
+ 2275 3508
+ 2272 3523
+ 2312 3512
+ 2303 3525
= 3526 2345
+ 2312 2345
+ 2303 2405
= 3528 3529
spec 2833 2272 2834
spec 3530 2280 3531
refl 3524
law 3533
subst 3527 3523 3471 3532 3534
spec 3530 3508 3531
subst 3522 3524 3472 3535 3536
refl 3518
law 3538
subst 3521 3517 3472 3537 3539
+ 2312 2323
+ 2301 2405
= 3541 3542
spec 2833 2270 2834
spec 3543 3509 3544
subst 3516 3518 3473 3540 3545
+ 2167 2294
+ 2275 3547
+ 2197 2310
+ 2312 3549
= 3550 2405
= 3549 1
+ 2276 2278
+ 2272 3553
+ 2272 3554
+ 2270 3555
+ 203 3556
+ 2305 2379
+ 2303 3558
+ 2303 3559
+ 2301 3560
+ 202 3561
= 3562 1
+ 203 3555
+ 2270 3564
+ 202 3560
+ 2301 3566
= 3567 2323
= 3566 1
+ 203 3554
+ 2272 3570
+ 202 3559
+ 2303 3572
= 3573 2345
= 3572 1
+ 203 3553
+ 2272 3576
+ 202 3558
+ 2303 3578
= 3579 2345
+ 202 2407
+ 2305 2485
= 3581 3582
spec 2698 2276 2699
spec 3583 2278 3584
refl 3577
law 3586
subst 3580 3576 2280 3585 3587
+ 202 2345
+ 2303 2485
= 3589 3590
spec 2698 2272 2699
spec 3591 3553 3592
subst 3575 3577 3508 3588 3593
refl 3571
law 3595
subst 3574 3570 3508 3594 3596
spec 3591 3554 3592
subst 3569 3571 3509 3597 3598
refl 3565
law 3600
subst 3568 3564 3509 3599 3601
+ 202 2323
+ 2301 2485
= 3603 3604
spec 2698 2270 2699
spec 3605 3555 3606
subst 3563 3565 3510 3602 3607
+ 202 2294
+ 203 3609
+ 184 2310
+ 202 3611
= 3612 2485
= 3611 1
+ 202 2293
+ 2270 3615
+ 184 2309
+ 2301 3617
= 3618 2323
= 3617 1
+ 202 2292
+ 2272 3621
+ 184 2308
+ 2303 3623
= 3624 2345
= 3623 1
+ 202 2291
+ 2272 3627
+ 184 2307
+ 2303 3629
= 3630 2345
= 3629 1
+ 202 2290
+ 2276 3633
+ 184 2306
+ 2305 3635
= 3636 2407
= 3635 1
+ 202 214
+ 214 3639
+ 184 436
+ 436 3641
= 3642 2487
spec 2749 214 2750
refl 3640
law 3645
subst 3643 3639 2277 3644 3646
+ 184 2487
+ 436 2695
= 3648 3649
spec 2762 214 2763
spec 3650 214 3651
subst 3638 3640 2278 3647 3652
refl 3634
law 3654
subst 3637 3633 2278 3653 3655
+ 184 2407
+ 2305 2695
= 3657 3658
spec 2762 2276 2763
spec 3659 2290 3660
subst 3632 3634 3553 3656 3661
refl 3628
law 3663
subst 3631 3627 3553 3662 3664
+ 184 2345
+ 2303 2695
= 3666 3667
spec 2762 2272 2763
spec 3668 2291 3669
subst 3626 3628 3554 3665 3670
refl 3622
law 3672
subst 3625 3621 3554 3671 3673
spec 3668 2292 3669
subst 3620 3622 3555 3674 3675
refl 3616
law 3677
subst 3619 3615 3555 3676 3678
+ 184 2323
+ 2301 2695
= 3680 3681
spec 2762 2270 2763
spec 3682 2293 3683
subst 3614 3616 3556 3679 3684
refl 3610
law 3686
subst 3613 3609 3556 3685 3687
spec 2786 2294 2792
subst 3552 3610 3557 3688 3689
subst 3552 3557 3510 3608 3690
refl 3548
law 3692
subst 3551 3547 3510 3691 3693
+ 2313 1
+ 2312 2784
= 3695 3696
+ 2828 5
+ 3698 1
= 3699 2829
all 3700
spec 23 2275 625
spec 3701 2167 3702
spec 3697 2294 3703
subst 3507 3548 3511 3694 3704
subst 3507 3511 3473 3546 3705
refl 3503
law 3707
subst 3506 3502 3473 3706 3708
+ 2314 1
+ 2311 3695
= 3710 3711
+ 3442 5
+ 3713 1
= 3714 3443
all 3715
spec 23 2274 625
spec 3716 2295 3717
spec 3712 2294 3718
subst 3470 3503 3474 3709 3719
subst 3470 3474 3418 3501 3720
refl 3466
law 3722
subst 3469 3465 3418 3721 3723
+ 2315 1
+ 2311 3710
= 3725 3726
spec 3716 2296 3717
spec 3727 2294 3728
subst 3415 3466 3419 3724 3729
subst 3415 3419 2286 3464 3730
refl 3411
law 3732
subst 3414 3410 2286 3731 3733
+ 2316 1
+ 2276 3725
= 3735 3736
spec 2848 2297 2849
spec 3737 2294 3738
subst 3409 3411 2287 3734 3739
+ 2298 293
+ 2316 2147
= 3742 3735
= 2147 1
+ 2290 292
+ 2306 2146
= 3746 2583
= 2146 1
+ 3200 291
+ 3203 2145
= 3750 3234
= 2145 1
= 2145 123
refl 291
law 3754
subst 3753 209 2857 2939 3755
subst 3752 3244 3201 3290 3756
refl 3749
law 3758
subst 3751 291 3201 3757 3759
+ 1 2145
= 2146 3761
= 2144 1
= 2144 234
refl 290
law 3765
subst 3764 207 296 3056 3766
subst 3763 303 3200 3378 3767
refl 292
law 3769
subst 3762 290 3200 3768 3770
subst 3748 3749 3202 3760 3771
subst 3748 3202 3085 3239 3772
refl 3745
law 3774
subst 3747 292 3085 3773 3775
+ 1 2146
= 2147 3777
refl 293
law 3779
subst 3778 215 2290 3395 3780
subst 3744 3745 3086 3776 3781
subst 3744 3086 2294 3195 3782
refl 3741
law 3784
subst 3743 293 2294 3783 3785
+ 1 2147
= 2148 3787
= 2143 1
+ 2167 300
+ 2197 2142
= 3791 2784
= 2142 1
+ 2800 299
+ 2803 2141
= 3795 2841
= 2141 1
= 2141 234
refl 299
law 3799
subst 3798 298 2857 3296 3800
subst 3797 2858 2801 2931 3801
refl 3794
law 3803
subst 3796 299 2801 3802 3804
+ 1 2141
= 2142 3806
refl 300
law 3808
subst 3807 297 2800 3050 3809
subst 3793 3794 2802 3805 3810
subst 3793 2802 2656 2852 3811
refl 3790
law 3813
subst 3792 300 2656 3812 3814
+ 1 2142
= 2143 3816
refl 301
law 3818
subst 3817 204 2167 3071 3819
subst 3789 3790 2657 3815 3820
subst 3789 2657 2298 2795 3821
refl 2135
law 3823
subst 3788 301 2298 3822 3824
subst 2266 3741 3407 3786 3825
subst 2266 3407 2287 3740 3826
subst 2266 2287 2136 3406 3827
mp 2137 2265 3828
mp 295 3829 625
intro 3830
gen 3831
gen 3832
gen 3833
gen 3834
gen 3835
gen 3836
mp 315 2134 3837
intro 3838
intro 625
mp 284 3839 3840
intro 3841
+ 78 17
= 3843 1
refl 81
law 3845
= 1 84
subst 3847 81 18 625 3846
subst 3844 81 81 3846 3848
refl 18
law 3850
subst 3844 18 81 3849 3851
intro 3852
gen 3853
gen 3854
gen 3855
gen 3856
mp 168 3842 3857
intro 3858
+ 17 78
= 3860 1
+ 1 77
= 100 3862
spec 15 78 625
spec 3863 1 3864
subst 3844 81 156 3865 3848
= 1 3843
= 81 156
spec 15 17 625
spec 3868 5 3869
subst 3867 18 155 3870 3851
subst 3861 18 156 3866 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
mp 162 3859 3877
intro 3878
+ 238 124
+ 246 118
= 3880 3881
+ 138 246
+ 142 238
= 3883 3884
* 170 77
+ 3886 136
+ 175 140
+ 3887 3888
* 94 77
+ 3890 864
* 96 77
+ 3892 236
+ 3891 3893
= 3889 3894
+ 3893 1
+ 137 116
+ 3888 3897
= 3896 3898
+ 3887 1
+ 3891 3897
= 3900 3901
imp 3899 3902
imp 3895 3903
* 169 75
+ 3905 3886
+ 533 3890
+ 3906 3907
* 170 75
* 169 77
+ 3909 3910
* 94 75
+ 3912 3892
+ 3911 3913
= 3908 3914
+ 3913 1
+ 3907 5
= 3916 3917
+ 3906 1
+ 3911 5
= 3919 3920
imp 3918 3921
imp 3915 3922
all 3923
* 318 96
+ 3925 3905
+ 3926 17
* 169 96
* 318 75
+ 3928 3929
* 170 96
+ 3931 3912
+ 3930 3932
= 3927 3933
+ 3932 1
= 3935 18
+ 3926 1
+ 3930 5
= 3937 3938
imp 3936 3939
imp 3934 3940
all 3941
all 3942
* 316 94
+ 3944 3925
+ 3945 17
* 318 94
* 316 96
+ 3947 3948
+ 3949 78
= 3946 3950
+ 3945 1
+ 3949 5
= 3952 3953
imp 82 3954
imp 3951 3955
all 3956
all 3957
all 3958
* 326 170
+ 3960 3944
+ 3961 17
= 3962 79
+ 3961 1
= 3964 84
imp 82 3965
imp 3963 3966
all 3967
all 3968
all 3969
all 3970
spec 92 138 625
spec 3971 142 3972
spec 3959 238 3973
spec 3943 246 3974
spec 3924 118 3975
spec 3904 124 3976
+ 94 96
= 882 3978
+ 3886 242
+ 175 234
+ 3980 3981
+ 3890 1366
+ 3892 123
+ 3983 3984
= 3982 3985
imp 3979 3986
+ 169 96
+ 170 94
= 3988 3989
+ 1434 243
+ 1438 235
= 3991 3992
imp 3990 3993
all 3994
+ 318 17
+ 169 170
= 3996 3997
+ 56 1366
+ 1514 3999
+ 1437 57
+ 1519 4001
= 4000 4002
imp 3998 4003
all 4004
all 4005
+ 316 17
+ 318 78
= 4007 4008
+ 1588 120
+ 1592 126
= 4010 4011
imp 4009 4012
all 4013
all 4014
all 4015
+ 326 17
= 4017 79
+ 1666 117
+ 4019 120
+ 122 1671
+ 4021 126
= 4020 4022
imp 4018 4023
all 4024
all 4025
all 4026
all 4027
spec 134 94 625
spec 4028 96 4029
spec 4016 75 4030
spec 4006 77 4031
spec 3995 78 4032
spec 3987 17 4033
mp 98 4034 625
mp 3885 3977 4035
* 78 75
* 17 77
+ 4037 4038
+ 4039 124
+ 2302 436
+ 4041 118
= 4040 4042
+ 238 4041
+ 246 4039
= 4044 4045
+ 2348 187
+ 3893 4047
* 77 96
+ 4049 4037
+ 3888 4050
= 4048 4051
+ 4050 1
+ 4047 3897
= 4053 4054
imp 4055 3899
imp 4052 4056
* 77 94
+ 4058 532
+ 3913 4059
* 75 94
+ 4061 4049
+ 3907 4062
= 4060 4063
+ 4062 1
+ 4059 5
= 4065 4066
imp 4067 3918
imp 4064 4068
all 4069
+ 3932 17
+ 173 3909
+ 351 4061
+ 4072 4073
= 4071 4074
+ 4073 1
= 4076 18
+ 4072 5
= 3935 4078
imp 4077 4079
imp 4075 4080
all 4081
all 4082
* 169 94
+ 4084 3931
+ 4085 17
+ 718 3928
+ 4087 78
= 4086 4088
+ 4085 1
+ 4087 5
= 4090 4091
imp 82 4092
imp 4089 4093
all 4094
all 4095
all 4096
* 318 170
+ 4098 4084
+ 4099 17
= 4100 79
+ 4099 1
= 4102 84
imp 82 4103
imp 4101 4104
all 4105
all 4106
all 4107
all 4108
spec 92 238 625
spec 4109 246 4110
spec 4097 4039 4111
spec 4083 4041 4112
spec 4070 118 4113
spec 4057 124 4114
= 4048 1
+ 436 4037
+ 2302 4117
+ 4038 4118
= 1 4051
= 4051 1
+ 4038 4037
+ 4041 4122
+ 4037 4049
+ 4047 4124
= 4125 1
+ 4038 4117
+ 2302 4127
+ 4037 1
+ 2348 4129
+ 2348 1
+ 4037 4131
= 4130 4132
+ 4058 8
+ 4058 1
+ 5 4135
= 4134 4136
all 4137
spec 34 2302 625
spec 4138 4038 4139
spec 4133 4117 4140
+ 436 4122
+ 2302 4142
+ 187 4124
+ 2348 4144
= 4145 4131
+ 187 4129
+ 4037 2491
= 4147 4148
+ 532 8
+ 532 1
+ 5 4151
= 4150 4152
all 4153
spec 34 436 625
spec 4154 4038 4155
spec 4149 4037 4156
refl 4143
law 4158
subst 4146 4142 4127 4157 4159
+ 4047 1
+ 2348 2491
= 4161 4162
+ 4058 5
+ 4164 1
= 4165 4134
all 4166
spec 23 2302 625
spec 4167 436 4168
spec 4163 4122 4169
subst 4126 4143 4128 4160 4170
subst 4126 4128 4119 4141 4171
+ 4041 4039
+ 4047 4050
= 4174 4161
+ 4049 1
+ 1 4049
= 4176 4177
spec 15 4037 625
spec 4178 4038 4179
refl 4173
law 4181
subst 4175 4039 4122 4180 4182
+ 1 4050
= 4051 4184
= 3888 1
+ 436 2302
+ 1 187
= 2491 4188
spec 15 436 625
spec 4189 2302 4190
+ 436 245
+ 187 140
= 4193 2491
spec 2875 17 2876
refl 4192
law 4196
subst 4194 245 2302 4195 4197
+ 1 140
= 3888 4199
spec 2965 78 2966
refl 246
law 4202
subst 4200 244 436 4201 4203
subst 4186 4192 4187 4198 4204
subst 4186 4187 4041 4191 4205
refl 4045
law 4207
subst 4185 246 4041 4206 4208
subst 4121 4173 4123 4183 4209
subst 4121 4123 4119 4172 4210
subst 4120 4045 4119 4211 4208
+ 4122 4041
+ 4124 4047
= 4214 1
+ 4037 4041
+ 4038 4216
+ 4049 4047
+ 4037 4218
= 4219 4129
= 4218 1
+ 4037 436
+ 2302 4222
+ 4049 187
+ 2348 4224
= 4225 4131
spec 4178 436 4179
refl 4223
law 4228
subst 4226 4222 4117 4227 4229
+ 4049 4131
+ 2348 4176
= 4231 4232
+ 4061 8
+ 4061 1
+ 5 4235
= 4234 4236
all 4237
spec 34 4037 625
spec 4238 2302 4239
spec 4233 436 4240
subst 4221 4223 4118 4230 4241
refl 4217
law 4243
subst 4220 4216 4118 4242 4244
+ 4124 1
+ 4037 4176
= 4246 4247
+ 4049 5
+ 4249 1
+ 4049 8
= 4250 4251
all 4252
spec 23 4038 625
spec 4253 4037 4254
spec 4248 4041 4255
subst 4215 4217 4119 4245 4256
+ 1 4047
= 4048 4258
= 3893 1
+ 4037 237
+ 4049 236
= 4262 4176
spec 2965 17 2966
refl 4261
law 4265
subst 4263 237 4038 4264 4266
+ 1 236
= 3893 4268
spec 2875 78 2876
refl 238
law 4271
subst 4269 236 4037 4270 4272
subst 4260 4261 4039 4267 4273
subst 4260 4039 4122 4180 4274
refl 4044
law 4276
subst 4259 238 4122 4275 4277
subst 4116 4213 4119 4257 4278
subst 4116 4119 4045 4212 4279
mp 4046 4115 4280
+ 2273 2267
+ 4282 124
+ 2269 2271
+ 4284 118
= 4283 4285
+ 4039 4284
+ 4041 4282
= 4287 4288
+ 2300 2302
+ 4050 4290
+ 2304 2273
+ 4047 4292
= 4291 4293
+ 4292 1
+ 4290 3897
= 4295 4296
imp 4297 4055
imp 4294 4298
+ 2326 2348
+ 4062 4300
+ 2410 2304
+ 4059 4302
= 4301 4303
+ 4302 1
+ 4300 5
= 4305 4306
imp 4307 4067
imp 4304 4308
all 4309
+ 4073 17
+ 322 193
+ 327 2410
+ 4312 4313
= 4311 4314
+ 4313 1
= 4316 18
+ 4312 5
= 4076 4318
imp 4317 4319
imp 4315 4320
all 4321
all 4322
+ 352 351
+ 4324 17
+ 344 343
+ 4326 78
= 4325 4327
+ 4324 1
+ 4326 5
= 4329 4330
imp 82 4331
imp 4328 4332
all 4333
all 4334
all 4335
+ 421 352
+ 4337 17
= 4338 79
+ 4337 1
= 4340 84
imp 82 4341
imp 4339 4342
all 4343
all 4344
all 4345
all 4346
spec 92 4039 625
spec 4347 4041 4348
spec 4336 4282 4349
spec 4323 4284 4350
spec 4310 118 4351
spec 4299 124 4352
= 84 3843
+ 4049 119
+ 2300 57
+ 4355 4356
+ 2348 117
+ 2304 46
+ 4358 4359
= 4357 4360
imp 4354 4361
+ 75 77
= 102 4363
+ 241 123
+ 56 117
+ 4365 4366
+ 116 234
+ 122 57
+ 4368 4369
= 4367 4370
imp 4364 4371
all 4372
all 4373
+ 94 17
+ 96 78
= 4375 4376
+ 235 120
+ 243 126
= 4378 4379
imp 4377 4380
all 4381
all 4382
all 4383
+ 170 17
= 4385 79
+ 1437 117
+ 4387 120
+ 122 1366
+ 4389 126
= 4388 4390
imp 4386 4391
all 4392
all 4393
all 4394
all 4395
spec 134 78 625
spec 4396 17 4397
spec 4384 5 4398
spec 4374 1 4399
spec 130 75 4400
spec 4362 77 4401
mp 82 4402 625
mp 4289 4353 4403
+ 245 241
+ 4292 4405
= 4406 1
+ 2271 2273
+ 2269 4408
+ 2267 4409
= 1 4296
= 4296 1
+ 2267 2273
+ 4284 4413
+ 2273 2304
+ 4290 4415
= 4416 1
+ 2267 4408
+ 2269 4418
+ 2273 1
+ 2300 4420
+ 2300 1
+ 2273 4422
= 4421 4423
+ 2326 8
+ 2326 1
+ 5 4426
= 4425 4427
all 4428
spec 34 2269 625
spec 4429 2267 4430
spec 4424 4408 4431
+ 2271 4413
+ 2269 4433
+ 2302 4415
+ 2300 4435
= 4436 4422
+ 2302 4420
+ 2302 1
+ 2273 4439
= 4438 4440
+ 2348 8
+ 5 4131
= 4442 4443
all 4444
spec 34 2271 625
spec 4445 2267 4446
spec 4441 2273 4447
refl 4434
law 4449
subst 4437 4433 4418 4448 4450
+ 4290 1
+ 2300 4439
= 4452 4453
+ 2326 5
+ 4455 1
= 4456 4425
all 4457
spec 23 2269 625
spec 4458 2271 4459
spec 4454 4413 4460
subst 4417 4434 4419 4451 4461
subst 4417 4419 4410 4432 4462
= 4296 4452
= 3897 1
+ 2304 1
+ 1 2304
= 4466 4467
spec 15 2273 625
spec 4468 2267 4469
+ 2273 117
+ 2304 116
= 4472 4466
refl 4471
law 4474
subst 4473 117 2267 3009 4475
+ 1 116
= 3897 4477
refl 118
law 4479
subst 4478 116 2273 2877 4480
subst 4465 4471 4282 4476 4481
subst 4465 4282 4413 4470 4482
refl 4285
law 4484
subst 4464 118 4413 4483 4485
subst 4412 4414 4410 4463 4486
subst 4411 4285 4410 4487 4485
+ 4413 4284
+ 4415 4290
= 4490 1
+ 2273 4284
+ 2267 4492
+ 2304 4290
+ 2273 4494
= 4495 4420
= 4494 1
+ 2273 2271
+ 2269 4498
+ 2304 2302
+ 2300 4500
= 4501 4422
spec 4468 2271 4469
refl 4499
law 4504
subst 4502 4498 4408 4503 4505
+ 2304 4422
+ 2300 4466
= 4507 4508
+ 2410 8
+ 2410 1
+ 5 4511
= 4510 4512
all 4513
spec 34 2273 625
spec 4514 2269 4515
spec 4509 2271 4516
subst 4497 4499 4409 4506 4517
refl 4493
law 4519
subst 4496 4492 4409 4518 4520
+ 4415 1
+ 2273 4466
= 4522 4523
+ 2304 5
+ 4525 1
+ 2304 8
= 4526 4527
all 4528
spec 23 2267 625
spec 4529 2273 4530
spec 4524 4284 4531
subst 4491 4493 4410 4521 4532
+ 4413 124
+ 4415 4405
= 4535 4522
= 4405 1
+ 2271 2269
+ 1 2302
= 4439 4539
spec 15 2271 625
spec 4540 2269 4541
+ 2271 123
+ 2302 241
= 4544 4439
refl 4543
law 4546
subst 4545 123 2269 2892 4547
+ 1 241
= 4405 4549
refl 124
law 4551
subst 4550 122 2271 2967 4552
subst 4537 4543 4538 4548 4553
subst 4537 4538 4284 4542 4554
refl 4534
law 4556
subst 4536 124 4284 4555 4557
+ 1 4405
= 4406 4559
refl 4283
law 4561
subst 4560 4282 4413 4470 4562
subst 4407 4534 4489 4558 4563
subst 4407 4489 4410 4533 4564
subst 4407 4410 4285 4488 4565
mp 4286 4404 4566
mp 4043 4281 4567
mp 3882 4036 4568
intro 4569
intro 4570
gen 4571
gen 4572
gen 4573
gen 4574
gen 4575
gen 4576
gen 4577
gen 4578
mp 154 3879 4579
intro 4580
+ 177 122
+ 3897 4582
= 4583 1
* 76 5
* 79 1
+ 4585 4586
* 4376 17
* 4363 5
+ 4588 4589
= 4590 1
* 79 5
+ 4592 4586
* 4363 17
+ 4594 4589
= 4595 1
* 76 1
+ 4592 4597
* 4376 5
+ 4594 4599
= 4600 1
* 5 78
+ 4602 2271
+ 2269 4603
+ 2890 4604
+ 237 125
+ 4405 4606
= 1 4607
= 4607 1
+ 2890 4602
+ 4284 4610
+ 4602 4038
+ 4290 4612
= 4613 1
+ 2890 4603
+ 2269 4615
+ 4602 1
+ 2300 4617
+ 4602 4422
= 4618 4619
spec 4429 2890 4430
spec 4620 4603 4621
+ 2271 4610
+ 2269 4623
+ 2302 4612
+ 2300 4625
= 4626 4422
= 4625 1
+ 2271 4602
+ 2890 4629
+ 2302 4038
+ 4602 4631
= 4632 4617
spec 4540 4602 4541
refl 4630
law 4635
subst 4633 4629 4603 4634 4636
+ 2302 4617
+ 4602 4439
= 4638 4639
spec 4445 2890 4446
spec 4640 4602 4641
subst 4628 4630 4615 4637 4642
refl 4624
law 4644
subst 4627 4623 4615 4643 4645
spec 4454 4610 4460
subst 4614 4624 4616 4646 4647
subst 4614 4616 4605 4622 4648
+ 4284 126
+ 4290 4606
= 4651 4452
= 4606 1
+ 4602 2890
+ 4038 1
+ 1 4038
= 4655 4656
spec 15 4602 625
spec 4657 2890 4658
+ 4602 57
+ 4038 125
= 4661 4655
* 1 78
= 119 4663
spec 53 17 625
spec 4664 1 4665
refl 4660
law 4667
subst 4662 57 2890 4666 4668
+ 1 125
= 4606 4670
spec 3390 5 3391
refl 126
law 4673
subst 4671 125 4602 4672 4674
subst 4653 4660 4654 4669 4675
subst 4653 4654 4610 4659 4676
refl 4650
law 4678
subst 4652 126 4610 4677 4679
+ 1 4606
= 4607 4681
refl 127
law 4683
subst 4682 124 4284 4555 4684
subst 4609 4650 4611 4680 4685
subst 4609 4611 4605 4649 4686
subst 4608 127 4605 4687 4684
+ 2890 2269
+ 4603 4689
+ 4038 2302
+ 4602 2300
+ 4691 4692
= 4693 1
+ 2890 4284
+ 4602 4695
+ 4602 4290
+ 4038 4697
= 4698 1
+ 4602 4284
+ 2890 4700
+ 4038 4290
+ 4602 4702
= 4703 4617
+ 4038 4422
+ 2300 4655
= 4705 4706
+ 4037 8
+ 5 4129
= 4708 4709
all 4710
spec 34 4602 625
spec 4711 2269 4712
spec 4707 2271 4713
refl 4701
law 4715
subst 4704 4700 4604 4714 4716
+ 4038 4617
+ 4602 4655
= 4718 4719
spec 4711 2890 4712
spec 4720 4284 4721
subst 4699 4701 4605 4717 4722
+ 2271 4689
+ 4602 4724
+ 2302 4692
+ 4038 4726
= 4727 4655
= 4726 1
+ 2890 4538
+ 2302 2300
+ 4602 4731
= 4732 4617
refl 4730
law 4734
subst 4733 4538 4284 4542 4735
spec 4640 2269 4641
subst 4729 4730 4695 4736 4737
refl 4725
law 4739
subst 4728 4724 4695 4738 4740
+ 4691 1
+ 4038 4439
= 4742 4743
+ 4037 5
+ 4745 1
= 4746 4708
all 4747
spec 23 4602 625
spec 4748 2271 4749
spec 4744 4689 4750
subst 4694 4725 4696 4741 4751
subst 4694 4696 4605 4723 4752
+ 4603 4597
+ 4691 4599
= 4755 4742
= 4599 1
+ 17 75
* 4758 1
+ 78 96
* 4760 5
= 4761 1
+ 57 123
+ 125 241
= 4764 1
+ 2890 123
+ 4602 241
= 4767 4617
refl 4766
law 4769
subst 4768 123 2269 2892 4770
= 4764 4549
refl 4763
law 4773
subst 4772 57 2890 4666 4774
subst 4765 4766 4689 4771 4775
* 4760 1
+ 119 234
= 4777 4778
* 84 1
+ 117 46
= 4780 4781
all 4782
spec 67 17 625
spec 4783 75 4784
spec 4779 1 4785
subst 4762 4763 4689 4776 4786
= 4599 51
+ 1 96
= 827 4789
spec 15 75 625
spec 4790 17 4791
refl 4597
law 4793
subst 4788 76 4758 4792 4794
subst 4757 4759 4689 4787 4795
refl 4754
law 4797
subst 4756 4597 4689 4796 4798
+ 1 4599
= 4600 4800
= 4594 1
+ 78 77
* 4803 5
+ 77 75
* 4805 17
= 4806 1
+ 125 122
+ 237 245
= 4809 1
+ 4602 122
+ 4038 245
= 4812 4655
refl 4811
law 4814
subst 4813 122 2271 2967 4815
+ 1 245
= 4809 4817
refl 4808
law 4819
subst 4818 125 4602 4672 4820
subst 4810 4811 4603 4816 4821
* 4805 1
+ 117 123
= 4823 4824
* 103 1
+ 123 46
= 4826 4827
all 4828
spec 67 78 625
spec 4829 77 4830
spec 4825 5 4831
subst 4807 4808 4603 4822 4832
= 4594 2890
+ 1 75
= 83 4835
spec 15 77 625
spec 4836 78 4837
refl 4592
law 4839
subst 4834 79 4803 4838 4840
subst 4802 4804 4603 4833 4841
refl 4598
law 4843
subst 4801 4592 4603 4842 4844
subst 4601 4754 4690 4799 4845
subst 4601 4690 4605 4753 4846
subst 4601 4605 127 4688 4847
+ 4594 51
= 4595 4849
= 1 4376
refl 76
law 4852
subst 4851 76 79 625 4853
refl 4593
law 4855
subst 4850 79 76 4854 4856
subst 4596 4598 127 4848 4857
+ 2890 4589
= 4590 4859
refl 4587
law 4861
subst 4860 76 79 625 4862
subst 4591 4593 127 4858 4863
+ 392 2273
+ 2267 4865
+ 4663 4866
= 1 4590
+ 4663 2267
+ 4865 4869
+ 214 2304
+ 4871 4408
= 4872 1
+ 4663 4413
+ 392 4874
+ 2271 4415
+ 214 4876
= 4877 1
+ 392 4413
+ 4663 4879
+ 214 4415
+ 2271 4881
+ 2271 1
= 4882 4883
+ 214 4420
+ 214 1
+ 2273 4886
= 4885 4887
+ 436 8
+ 5 2487
= 4889 4890
all 4891
spec 34 392 625
spec 4892 2267 4893
spec 4888 2273 4894
refl 4880
law 4896
subst 4884 4879 4866 4895 4897
+ 214 4883
+ 2271 4886
= 4899 4900
spec 4892 4663 4893
spec 4901 4413 4902
subst 4878 4880 4867 4898 4903
+ 2273 4869
+ 392 4905
+ 2304 4408
+ 214 4907
= 4908 4886
= 4907 1
+ 4663 4282
+ 2271 4292
= 4912 4883
refl 4911
law 4914
subst 4913 4282 4413 4470 4915
+ 2304 4883
+ 2271 4466
= 4917 4918
spec 4514 4663 4515
spec 4919 2267 4920
subst 4910 4911 4874 4916 4921
refl 4906
law 4923
subst 4909 4905 4874 4922 4924
+ 4871 1
+ 214 4466
= 4926 4927
+ 436 5
+ 4929 1
= 4930 4889
all 4931
spec 23 392 625
spec 4932 2273 4933
spec 4928 4869 4934
subst 4873 4906 4875 4925 4935
subst 4873 4875 4867 4904 4936
+ 4865 4586
+ 4871 4589
= 4939 4926
= 4589 1
* 4803 1
* 4805 5
= 4943 1
+ 119 117
+ 122 116
= 4946 1
+ 4663 117
+ 2271 116
= 4949 4883
refl 4948
law 4951
subst 4950 117 2267 3009 4952
= 4946 4477
spec 3390 1 3391
refl 4945
law 4956
subst 4954 119 4663 4955 4957
subst 4947 4948 4869 4953 4958
spec 4825 1 4831
subst 4944 4945 4869 4959 4960
= 4589 51
refl 4586
law 4963
subst 4962 79 4803 4838 4964
subst 4941 4942 4869 4961 4965
refl 4938
law 4967
subst 4940 4586 4869 4966 4968
+ 1 4589
= 4590 4970
= 4588 1
* 4758 5
* 4760 17
= 4974 1
+ 56 116
+ 177 137
= 4977 1
+ 392 116
+ 214 137
= 4980 4886
refl 4979
law 4982
subst 4981 116 2273 2877 4983
+ 1 137
= 4977 4985
spec 4664 5 4665
refl 4976
law 4988
subst 4986 56 392 4987 4989
subst 4978 4979 4865 4984 4990
spec 4779 5 4785
subst 4975 4976 4865 4991 4992
= 4588 2890
refl 4585
law 4995
subst 4994 76 4758 4792 4996
subst 4972 4973 4865 4993 4997
subst 4971 4585 4865 4998 4862
subst 4591 4938 4870 4969 4999
subst 4591 4870 4867 4937 5000
subst 4868 4587 4867 5001 4862
+ 4663 392
+ 4413 5003
+ 2271 214
+ 4415 5005
= 5006 1
+ 4663 4865
+ 2267 5008
+ 2273 4883
+ 2271 4420
= 5010 5011
+ 5 4466
= 4527 5013
all 5014
spec 34 2267 625
spec 5015 4663 5016
spec 5012 4865 5017
+ 2273 5003
+ 2267 5019
+ 2304 5005
+ 2273 5021
= 5022 4420
= 5021 1
+ 2273 392
+ 4663 5025
+ 2304 214
+ 2271 5027
= 5028 4883
spec 4468 392 4469
refl 5026
law 5031
subst 5029 5025 4865 5030 5032
spec 4919 392 4920
subst 5024 5026 5008 5033 5034
refl 5020
law 5036
subst 5023 5019 5008 5035 5037
spec 4524 5003 4531
subst 5007 5020 5009 5038 5039
subst 5007 5009 4867 5018 5040
+ 4413 120
+ 4415 4582
= 5043 4522
= 4582 1
+ 392 4663
+ 1 214
= 4886 5047
spec 15 392 625
spec 5048 4663 5049
+ 392 119
+ 214 122
= 5052 4886
refl 5051
law 5054
subst 5053 119 4663 4955 5055
+ 1 122
= 4582 5057
refl 120
law 5059
subst 5058 56 392 4987 5060
subst 5045 5051 5046 5056 5061
subst 5045 5046 5003 5050 5062
refl 5042
law 5064
subst 5044 120 5003 5063 5065
+ 1 4582
= 4583 5067
refl 121
law 5069
subst 5068 118 4413 4483 5070
subst 4584 5042 5004 5066 5071
subst 4584 5004 4867 5041 5072
subst 4584 4867 4587 5002 5073
subst 4584 4587 127 4864 5074
intro 5075
gen 5076
gen 5077
gen 5078
gen 5079
gen 5080
gen 5081
mp 135 4581 5082
intro 5083
+ 861 103
= 5085 1
+ 95 81
+ 882 84
= 5088 1
+ 97 81
+ 3978 84
= 5091 1
+ 97 18
+ 3978 3843
= 5094 1
+ 75 96
+ 17 5096
+ 5 5097
+ 99 102
= 1 5099
= 5099 1
+ 17 96
+ 5 75
+ 5102 5103
+ 78 94
+ 5105 5102
= 5106 1
+ 5 5096
+ 17 5108
+ 78 25
+ 17 81
= 5110 5111
+ 77 8
+ 5 100
= 5113 5114
all 5115
spec 34 17 625
spec 5116 5 5117
spec 5112 5096 5118
+ 96 5103
+ 17 5120
+ 94 5102
+ 78 5122
= 5123 81
= 5122 1
+ 5 97
+ 17 3978
= 5127 25
+ 94 1
+ 1 94
= 5129 5130
spec 15 96 625
spec 5131 75 5132
refl 5126
law 5134
subst 5128 97 5096 5133 5135
+ 94 25
+ 17 5129
= 5137 5138
+ 170 8
+ 170 1
+ 5 5141
= 5140 5142
all 5143
spec 34 96 625
spec 5144 5 5145
spec 5139 75 5146
subst 5125 5126 5108 5136 5147
refl 5121
law 5149
subst 5124 5120 5108 5148 5150
+ 5105 1
+ 78 5129
= 5152 5153
+ 84 1
= 5155 5113
all 5156
spec 23 17 625
spec 5157 96 5158
spec 5154 5103 5159
subst 5107 5121 5109 5151 5160
subst 5107 5109 5098 5119 5161
+ 5102 103
+ 5105 102
= 5164 5152
spec 4790 5 4791
refl 5163
law 5167
subst 5165 103 5103 5166 5168
+ 1 102
= 5099 5170
spec 5131 17 5132
refl 104
law 5173
subst 5171 102 5102 5172 5174
subst 5101 5163 5104 5169 5175
subst 5101 5104 5098 5162 5176
subst 5100 104 5098 5177 5174
+ 5096 155
+ 96 94
+ 5180 3860
= 5181 1
+ 5 5102
+ 75 5183
+ 17 5105
+ 96 5185
= 5186 1
+ 75 5102
+ 5 5188
+ 96 5105
+ 17 5190
= 5191 25
+ 96 81
+ 78 827
= 5193 5194
+ 94 8
+ 5 5129
= 5196 5197
all 5198
spec 34 75 625
spec 5199 17 5200
spec 5195 96 5201
refl 5189
law 5203
subst 5192 5188 5097 5202 5204
+ 96 25
+ 17 827
= 5206 5207
spec 5199 5 5200
spec 5208 5102 5209
subst 5187 5189 5098 5205 5210
+ 96 155
+ 75 5212
+ 94 3860
+ 96 5214
= 5215 827
= 5214 1
+ 5 102
+ 17 99
= 5219 25
refl 5218
law 5221
subst 5220 102 5102 5172 5222
spec 5139 17 5146
subst 5217 5218 5183 5223 5224
refl 5213
law 5226
subst 5216 5212 5183 5225 5227
+ 5180 1
+ 96 5129
= 5229 5230
+ 94 5
+ 5232 1
= 5233 5196
all 5234
spec 23 75 625
spec 5235 96 5236
spec 5231 155 5237
subst 5182 5213 5184 5228 5238
subst 5182 5184 5098 5211 5239
+ 5096 18
+ 5180 3843
= 5242 5229
refl 5241
law 5244
subst 5243 18 155 3870 5245
+ 1 3843
= 5094 5247
refl 5093
law 5249
subst 5248 97 5096 5133 5250
subst 5095 5241 5179 5246 5251
subst 5095 5179 5098 5240 5252
subst 5095 5098 104 5178 5253
+ 3978 1
= 5255 5094
subst 5256 18 81 3848 5250
subst 5092 5093 104 5254 5257
+ 1 84
= 5259 5091
= 1 882
refl 95
law 5262
subst 5261 95 97 625 5263
refl 5090
law 5265
subst 5260 97 95 5264 5266
subst 5089 5090 104 5258 5267
+ 77 94
+ 78 5269
+ 1 5270
= 1 5088
+ 5269 156
+ 75 170
+ 5 77
+ 5274 5275
= 5276 1
+ 1 5105
+ 77 5278
+ 77 170
+ 5 5280
+ 75 5281
= 5282 1
+ 77 5105
+ 1 5284
+ 75 5280
+ 5 5286
= 5287 8
+ 75 100
+ 77 83
= 5289 5290
+ 96 8
+ 5 827
= 5292 5293
all 5294
spec 34 77 625
spec 5295 78 5296
spec 5291 94 5297
refl 5285
law 5299
subst 5288 5284 5270 5298 5300
+ 75 8
+ 5 83
= 5302 5303
spec 5295 1 5296
spec 5304 5105 5305
subst 5283 5285 5271 5301 5306
+ 94 156
+ 77 5308
+ 170 5275
+ 75 5310
= 5311 83
= 5310 1
+ 1 99
+ 5 861
= 5315 8
+ 1 170
= 5141 5317
spec 15 94 625
spec 5318 78 5319
refl 5314
law 5321
subst 5316 99 5105 5320 5322
+ 169 8
+ 169 1
+ 5 5325
= 5324 5326
all 5327
spec 34 94 625
spec 5328 1 5329
spec 5143 78 5330
subst 5313 5314 5278 5323 5331
refl 5309
law 5333
subst 5312 5308 5278 5332 5334
+ 5274 1
+ 75 5141
= 5336 5337
+ 96 5
+ 5339 1
= 5340 5292
all 5341
spec 23 77 625
spec 5342 94 5343
spec 5338 156 5344
subst 5277 5309 5279 5335 5345
subst 5277 5279 5271 5307 5346
+ 5269 81
+ 5274 84
= 5349 5336
refl 5348
law 5351
subst 5350 81 156 3865 5352
= 5088 5259
spec 5318 77 5319
refl 5087
law 5356
subst 5354 95 5269 5355 5357
subst 5089 5348 5273 5353 5358
subst 5089 5273 5271 5347 5359
subst 5272 5087 5271 5360 5357
+ 5105 3862
+ 5280 5103
= 5363 1
+ 1 5269
+ 78 5365
all 5304
spec 34 78 625
spec 5367 1 5368
spec 5115 5269 5369
+ 94 3862
+ 78 5371
+ 170 5103
+ 77 5373
= 5374 100
= 5373 1
+ 1 95
+ 5 882
= 5378 8
refl 5377
law 5380
subst 5379 95 5269 5355 5381
spec 5143 77 5330
subst 5376 5377 5365 5382 5383
refl 5372
law 5385
subst 5375 5371 5365 5384 5386
+ 5280 1
+ 77 5141
= 5388 5389
+ 103 1
= 5391 5302
all 5392
spec 23 78 625
spec 5393 94 5394
spec 5390 3862 5395
subst 5364 5372 5366 5387 5396
subst 5364 5366 5271 5370 5397
+ 5105 100
+ 5280 103
= 5400 5388
spec 4836 1 4837
refl 5399
law 5403
subst 5401 100 3862 5402 5404
+ 1 103
= 5085 5406
refl 101
law 5408
subst 5407 99 5105 5320 5409
subst 5086 5399 5362 5405 5410
subst 5086 5362 5271 5398 5411
subst 5086 5271 5087 5361 5412
subst 5086 5087 104 5268 5413
intro 5414
intro 5415
gen 5416
gen 5417
gen 5418
gen 5419
gen 5420
gen 5421
gen 5422
gen 5423
mp 115 5084 5424
intro 5425
+ 83 3843
+ 84 3843
= 5427 5428
+ 76 1
= 5340 5430
= 5339 76
imp 5431 5432
+ 4375 1
= 5434 8
= 4375 5
imp 5435 5436
all 5437
spec 40 83 625
spec 5438 84 5439
spec 5433 3843 5440
mp 5429 5441 625
intro 5442
+ 5339 79
= 5444 1
+ 76 81
+ 4376 84
= 5447 1
+ 79 18
+ 4363 3843
= 5450 1
+ 17 4803
+ 5 5452
+ 76 79
= 1 5454
= 5454 1
+ 5275 3860
+ 4758 4803
= 5458 1
+ 77 3860
+ 5 5460
+ 75 4803
+ 17 5462
= 5463 25
= 5462 1
+ 17 79
+ 78 4363
= 5467 81
refl 5466
law 5469
subst 5468 79 4803 4838 5470
+ 75 81
+ 78 83
= 5472 5473
spec 5295 17 5296
spec 5474 78 5475
subst 5465 5466 5452 5471 5476
refl 5461
law 5478
subst 5464 5460 5452 5477 5479
+ 4758 1
+ 17 83
= 5481 5482
+ 78 5
+ 5484 1
+ 78 8
= 5485 5486
all 5487
spec 23 5 625
spec 5488 77 5489
spec 5483 3860 5490
subst 5459 5461 5453 5480 5491
+ 5275 3843
+ 4758 79
= 5494 5481
spec 3863 17 3864
refl 5493
law 5497
subst 5495 3843 3860 5496 5498
+ 1 79
= 5454 5500
spec 4836 5 4837
refl 5428
law 5503
subst 5501 84 5275 5502 5504
subst 5456 5493 5457 5499 5505
subst 5456 5457 5453 5492 5506
subst 5455 5428 5453 5507 5504
+ 4803 155
+ 4805 3860
= 5510 1
+ 17 77
+ 5 5512
+ 78 5513
+ 78 75
+ 17 5515
+ 77 5516
= 5517 1
+ 78 5512
+ 5 5519
+ 77 5515
+ 17 5521
= 5522 25
+ 77 81
+ 78 100
= 5524 5525
spec 5367 17 5368
spec 5526 77 5527
refl 5520
law 5529
subst 5523 5519 5452 5528 5530
+ 77 25
+ 17 100
= 5532 5533
spec 5367 5 5368
spec 5534 5512 5535
subst 5518 5520 5453 5531 5536
+ 77 155
+ 78 5538
+ 75 3860
+ 77 5540
= 5541 100
= 5540 1
+ 77 17
+ 5 5544
+ 75 78
+ 17 5546
= 5547 25
spec 4836 17 4837
refl 5545
law 5550
subst 5548 5544 5512 5549 5551
+ 75 25
= 5553 5482
spec 5295 5 5296
spec 5554 17 5555
subst 5543 5545 5513 5552 5556
refl 5539
law 5558
subst 5542 5538 5513 5557 5559
+ 4805 1
= 5561 5290
spec 5393 77 5394
spec 5562 155 5563
subst 5511 5539 5514 5560 5564
subst 5511 5514 5453 5537 5565
+ 4803 18
+ 4805 3843
= 5568 5561
refl 5567
law 5570
subst 5569 18 155 3870 5571
= 5450 5247
refl 5449
law 5574
subst 5573 79 4803 4838 5575
subst 5451 5567 5509 5572 5576
subst 5451 5509 5453 5566 5577
subst 5451 5453 5428 5508 5578
= 5259 5450
+ 4363 1
= 5581 5450
subst 5582 18 81 3848 5575
subst 5580 79 76 4854 5583
subst 5448 5449 5428 5579 5584
+ 1 5516
= 1 5447
+ 4758 156
+ 4760 5275
= 5589 1
+ 1 5515
+ 17 5591
+ 5 81
= 5486 5593
spec 5116 1 5117
spec 5594 5515 5595
+ 75 156
+ 17 5597
+ 96 5275
+ 78 5599
= 5600 81
= 5599 1
+ 1 5546
+ 5 1202
= 5604 8
spec 4790 78 4791
refl 5603
law 5607
subst 5605 5546 5515 5606 5608
spec 5199 1 5200
spec 5294 78 5610
subst 5602 5603 5591 5609 5611
refl 5598
law 5613
subst 5601 5597 5591 5612 5614
+ 4760 1
= 5616 5194
spec 5157 75 5158
spec 5617 156 5618
subst 5590 5598 5592 5615 5619
subst 5590 5592 5586 5596 5620
+ 4758 81
+ 4760 84
= 5623 5616
refl 5622
law 5625
subst 5624 81 156 3865 5626
= 5447 5259
refl 5446
law 5629
subst 5628 76 4758 4792 5630
subst 5448 5622 5588 5627 5631
subst 5448 5588 5586 5621 5632
subst 5587 5446 5586 5633 5630
+ 4835 3860
+ 5 96
+ 5636 4803
= 5637 1
+ 1 5540
+ 96 4803
+ 5 5640
= 5641 8
= 5640 1
+ 78 1202
= 5644 81
refl 5547
law 5646
subst 5645 5546 5515 5606 5647
spec 5195 78 5201
subst 5643 5547 5516 5648 5649
refl 5639
law 5651
subst 5642 5540 5516 5650 5652
+ 5636 1
= 5654 5293
spec 23 1 625
spec 22 75 5656
spec 5655 3860 5657
subst 5638 5639 5586 5653 5658
+ 4835 3843
+ 5636 79
= 5661 5654
refl 5660
law 5663
subst 5662 3843 3860 5496 5664
= 5444 5500
spec 4790 1 4791
refl 5427
law 5668
subst 5666 83 4835 5667 5669
subst 5445 5660 5635 5665 5670
subst 5445 5635 5586 5659 5671
subst 5445 5586 5446 5634 5672
subst 5445 5446 5428 5585 5673
mp 5429 5443 5674
intro 5675
intro 5676
gen 5677
gen 5678
gen 5679
gen 5680
gen 5681
gen 5682
mp 93 5426 5683
intro 5684
s 1
* 56 5686
* 5 5686
* 17 5688
= 5687 5689
imp 71 5690
all 5691
* 46 0
* 1 0
* 5 5694
= 5693 5695
ind 71
* 56 0
= 5698 1
= 0 1
* 5 0
* 17 0
= 5702 57
= 1 5701
mul0 1
law 5705
refl 5694
law 5707
subst 5704 5694 0 5706 5708
refl 5701
law 5710
subst 5703 0 5694 5709 5711
= 1 5702
mul0 5
law 5714
subst 5713 5701 0 5715 5711
subst 5700 5701 5695 5712 5716
mul0 46
law 5718
subst 5699 0 5695 5717 5719
mp 5696 5697 5720
* 177 6
= 5722 1
+ 69 56
* 177 5
+ 5725 177
= 5726 1
+ 70 56
* 78 56
+ 5729 177
= 5730 1
+ 46 5
* 17 5732
+ 56 17
* 78 5734
= 5735 119
* 17 6
= 1 5737
mulS 5 1
law 5739
refl 5688
law 5741
subst 5738 5688 5732 5740 5742
refl 5733
law 5744
subst 5736 5732 5688 5743 5745
= 1 5735
+ 56 1
* 78 5748
+ 5729 119
= 5749 5750
* 77 8
+ 122 117
= 5752 5753
all 5754
spec 61 17 625
spec 5755 46 5756
spec 5751 5 5757
subst 5747 5733 5728 5758 5745
subst 5731 5733 5689 5746 5759
+ 1 177
= 5726 5761
refl 5724
law 5763
subst 5762 69 70 625 5764
subst 5727 5728 5689 5760 5765
mulS 56 1
law 5767
subst 5723 5724 5689 5766 5768
intro 5769
gen 5770
mp 5692 5721 5771
gen 5772
gen 5773
mp 74 5685 5774
intro 5775
* 3843 5
= 5777 1
* 1 18
* 5 3843
= 5780 1
+ 2890 51
+ 4602 392
= 5783 1
+ 57 51
+ 125 392
+ 125 1
= 5786 5787
spec 53 1 625
spec 52 5 5789
refl 5785
law 5791
subst 5788 51 46 5790 5792
= 5783 3292
spec 52 17 5789
refl 5782
law 5796
subst 5794 2890 57 5795 5797
subst 5784 5785 64 5793 5798
* 5 81
+ 4602 46
= 5800 5801
spec 61 1 625
spec 60 17 5803
spec 5802 5 5804
subst 5781 5782 64 5799 5805
* 3843 1
* 1 3843
= 5807 5808
spec 53 18 625
spec 5809 1 5810
subst 5778 5779 64 5806 5811
gen 5812
gen 5813
gen 5814
mp 68 5776 5815
intro 5816
+ 5 5686
* 17 5818
* 17 5686
+ 56 5820
= 5819 5821
imp 59 5822
all 5823
+ 1 0
* 5 5825
+ 46 5701
= 5826 5827
ind 59
+ 5 0
* 17 5830
= 5831 1
= 56 1
+ 46 0
+ 56 0
= 5835 5748
refl 5834
law 5837
subst 5836 0 5701 5716 5838
= 1 5835
add0 46
law 5841
subst 5840 5834 46 5842 5838
subst 5833 5834 5827 5839 5843
= 5831 57
add0 1
law 5846
refl 5826
law 5848
subst 5845 5825 1 5847 5849
subst 5832 46 5827 5844 5850
mp 5828 5829 5851
+ 17 6
* 78 5853
= 5854 1
* 17 9
s 18
* 78 5857
= 5858 1
+ 55 17
* 78 18
+ 5861 78
= 5862 1
+ 58 17
+ 177 125
+ 5865 78
= 5866 1
+ 57 17
+ 56 5868
+ 125 78
+ 177 5870
+ 177 1
= 5871 5872
* 78 6
= 1 5874
mulS 17 1
law 5876
refl 5820
law 5878
subst 5875 5820 5868 5877 5879
refl 5869
law 5881
subst 5873 5868 5820 5880 5882
+ 5865 1
+ 177 5787
= 5884 5885
+ 244 5
+ 5887 1
+ 244 8
= 5888 5889
all 5890
spec 23 56 625
spec 5891 57 5892
spec 5886 17 5893
subst 5867 5869 5821 5883 5894
= 5862 156
refl 5860
law 5897
subst 5896 55 58 625 5898
subst 5863 5864 5821 5895 5899
mulS 17 8
law 5901
subst 5859 5860 5821 5900 5902
= 5854 119
addS 5 1
law 5905
refl 5819
law 5907
subst 5904 5818 9 5906 5908
subst 5855 5856 5821 5903 5909
intro 5910
gen 5911
mp 5824 5852 5912
gen 5913
gen 5914
mp 62 5817 5915
intro 5916
* 5686 5
= 5688 5918
imp 52 5919
all 5920
= 5694 42
ind 52
= 5701 1
* 0 5
= 1 5925
spec 43 1 625
refl 42
law 5928
subst 5926 42 0 5927 5929
subst 5924 0 42 5930 5706
mp 5922 5923 5931
= 5737 1
= 5734 1
+ 51 5
* 6 17
= 1 5936
spec 49 1 625
spec 48 5 5938
refl 5918
law 5940
subst 5937 5918 5935 5939 5941
+ 1 17
= 5734 5943
refl 5732
law 5945
subst 5944 46 51 625 5946
subst 5934 5935 5918 5942 5947
subst 5933 5732 5918 5948 5740
intro 5949
gen 5950
mp 5921 5932 5951
gen 5952
mp 54 5917 5953
intro 5954
* 6 5686
+ 5688 5686
= 5956 5957
imp 48 5958
all 5959
* 5686 0
+ 5694 0
= 5961 5962
ind 48
* 6 0
= 5965 1
+ 5701 0
= 1 5967
add0 5694
law 5969
refl 5962
law 5971
subst 5968 5962 5694 5970 5972
subst 5700 5694 5962 5973 5709
mul0 5686
law 5975
subst 5966 0 5962 5974 5976
mp 5963 5964 5977
s 17
* 5979 6
= 5980 1
+ 45 6
* 5979 5
+ 5983 5979
= 5984 1
+ 47 6
+ 56 5
+ 5987 5979
= 5988 1
+ 47 5
s 5990
+ 5987 17
s 5992
= 5993 1
+ 5732 1
s 5995
+ 5734 5
s 5997
= 5998 1
+ 5732 5686
+ 5734 6
+ 1 6
= 6001 6002
refl 6000
law 6004
subst 6003 5732 5688 5743 6005
= 1 6001
addS 5732 1
law 6008
subst 6007 6000 5996 6009 6005
subst 5999 6000 5957 6006 6010
= 5993 5686
+ 5987 1
+ 5748 5
= 6013 6014
+ 177 5
+ 6016 1
+ 5872 5
= 6017 6018
all 6019
spec 29 46 625
spec 6020 1 6021
spec 6015 5 6022
refl 5991
law 6024
subst 6012 5990 5995 6023 6025
subst 5994 5996 5957 6011 6026
addS 47 5
law 6028
subst 5989 5991 5957 6027 6029
+ 1 5979
= 5984 6031
refl 5982
law 6033
subst 6032 45 47 625 6034
subst 5985 5986 5957 6030 6035
mulS 6 1
law 6037
subst 5981 5982 5957 6036 6038
intro 6039
gen 6040
mp 5960 5978 6041
gen 6042
mp 50 5955 6043
intro 6044
* 0 5686
= 6046 0
imp 43 6047
all 6048
* 0 0
= 6050 0
ind 43
mul0 0
law 6053
mp 6051 6052 6054
* 0 6
= 6056 1
+ 42 0
+ 5925 0
= 6059 1
add0 42
law 6061
subst 6060 42 0 625 6062
mulS 0 1
law 6064
subst 6057 6058 0 6063 6065
intro 6066
gen 6067
mp 6049 6055 6068
mp 44 6045 6069
intro 6070
+ 17 5686
= 6072 5818
imp 6073 37
imp 38 6074
all 6075
= 5830 5825
= 5 1
imp 6077 6078
ind 38
= 17 1
+ 17 0
= 6082 1
subst 6083 5825 1 5847 625
= 1 6082
add0 5
law 6086
refl 5830
law 6088
subst 6085 5830 5 6087 6089
subst 6081 5830 1 6084 6090
intro 6091
mp 6079 6080 6092
s 25
= 6094 9
inj 25 8
law 6096
s 5484
= 6098 1
+ 78 6
= 6100 1
subst 6101 5818 9 5906 625
= 1 6100
addS 17 1
law 6104
refl 6072
law 6106
subst 6103 6072 6094 6105 6107
subst 6099 6072 9 6102 6108
mp 6095 6097 6109
mp 36 625 6110
intro 6111
intro 6112
gen 6113
mp 6076 6093 6114
gen 6115
gen 6116
mp 41 6071 6117
intro 6118
+ 78 18
= 6120 1
+ 3843 5
= 6122 1
+ 155 1
+ 3860 1
= 6125 5111
spec 5488 17 5489
spec 6126 1 6127
= 6122 13
refl 19
law 6130
subst 6129 18 155 3870 6131
subst 6123 6124 31 6128 6132
= 1 6122
+ 3843 1
= 6135 5110
spec 5157 5 5158
spec 6136 1 6137
subst 6134 19 20 6138 6131
subst 6121 19 31 6133 6139
gen 6140
gen 6141
gen 6142
mp 35 6119 6143
intro 6144
+ 17 13
+ 5484 17
= 1 6147
spec 5157 1 5158
spec 5487 5 6149
refl 26
law 6151
subst 6148 26 6146 6150 6152
= 6120 81
= 25 5943
spec 15 5 625
spec 6155 1 6156
refl 20
law 6158
subst 6154 8 13 6157 6159
subst 6121 6146 26 6153 6160
subst 6123 20 26 6161 6138
gen 6162
gen 6163
gen 6164
mp 30 6145 6165
intro 6166
+ 18 5686
+ 17 5818
= 6168 6169
imp 21 6170
all 6171
+ 8 0
+ 5 5825
= 6173 6174
ind 21
+ 18 0
= 6177 1
= 18 25
= 1 5830
refl 5825
law 6181
subst 6180 5825 1 5847 6182
refl 8
law 6184
subst 6179 1 5825 6183 6185
add0 8
law 6187
subst 6178 8 6174 6186 6188
mp 6175 6176 6189
+ 3843 6
= 6191 1
s 19
s 6122
= 6194 1
s 20
s 6120
= 6197 1
+ 17 9
+ 78 5857
= 6200 81
= 1 5853
refl 5818
law 6203
subst 6202 5818 9 5906 6204
refl 6199
law 6206
subst 6201 9 5818 6205 6207
= 1 6200
addS 17 8
law 6210
subst 6209 6199 6196 6211 6207
subst 6198 6199 6169 6208 6212
= 6194 5686
refl 6193
law 6215
subst 6214 19 20 625 6216
subst 6195 6196 6169 6213 6217
addS 18 1
law 6219
subst 6192 6193 6169 6218 6220
intro 6221
gen 6222
mp 6172 6190 6223
gen 6224
gen 6225
mp 24 6167 6226
intro 6227
+ 5686 5
= 5818 6229
imp 14 6230
all 6231
= 5825 2
ind 14
= 5830 1
+ 0 5
= 1 6236
spec 3 1 625
refl 2
law 6239
subst 6237 2 1 6238 6240
subst 6235 1 2 6241 5847
mp 6233 6234 6242
= 5853 1
= 5857 1
s 13
+ 6 17
= 1 6247
spec 11 1 625
spec 10 5 6249
refl 6229
law 6251
subst 6248 6229 6246 6250 6252
= 5857 5686
refl 9
law 6255
subst 6254 8 13 625 6256
subst 6245 6246 6229 6253 6257
subst 6244 9 6229 6258 5906
intro 6259
gen 6260
mp 6232 6243 6261
gen 6262
mp 16 6228 6263
intro 6264
+ 6 5686
s 5818
= 6266 6267
imp 10 6268
all 6269
+ 5686 0
s 5825
= 6271 6272
ind 10
+ 6 0
= 6275 1
= 6 5686
refl 5686
law 6278
subst 6277 1 5825 6183 6279
add0 5686
law 6281
subst 6276 5686 6272 6280 6282
mp 6273 6274 6283
+ 5979 6
= 6285 1
s 7
+ 5979 5
s 6288
= 6289 1
s 9
s 5857
= 6292 5686
refl 6291
law 6294
subst 6293 9 5818 6205 6295
= 6289 5686
refl 6287
law 6298
subst 6297 7 9 625 6299
subst 6290 6291 6267 6296 6300
addS 6 1
law 6302
subst 6286 6287 6267 6301 6303
intro 6304
gen 6305
mp 6270 6284 6306
gen 6307
mp 12 6265 6308
intro 6309
+ 0 5686
= 6311 5686
imp 3 6312
all 6313
+ 0 0
= 6315 0
ind 3
add0 0
law 6318
mp 6316 6317 6319
+ 0 6
= 6321 1
s 2
s 6236
= 6324 5686
refl 6323
law 6326
subst 6325 2 1 625 6327
addS 0 1
law 6329
subst 6322 6323 5686 6328 6330
intro 6331
gen 6332
mp 6314 6320 6333
mp 4 6310 6334"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((((((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n1 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n0 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + 0) = (((((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n0 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n1 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + (Nat.succ 0)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = n4) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → (((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14) → False)) → False) → ((∀ n18 : Nat, ((((n2 + n3) + n18) = (n14 + n15)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n8) → False)) → False) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → (((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0)))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((((((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n1 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n0 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + 0) = (((((((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))) * (((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9)))))) + ((((n2 * n6) + (n3 * n7)) + ((n0 * ((n4 * n8) + (n5 * n9))) + (n1 * ((n5 * n8) + (n4 * n9))))) * (((n3 * n6) + (n2 * n7)) + ((n1 * ((n4 * n8) + (n5 * n9))) + (n0 * ((n5 * n8) + (n4 * n9))))))) + ((n0 * (((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (n1 * (((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + ((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))))) + (Nat.succ 0)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2)) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = n4)) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14)) → (∃ n18 : Nat, (((n2 + n3) + n18) = (n14 + n15))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6)) → ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n8)) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → (((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0)))))))))))))))))))))))))))))))) :=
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
