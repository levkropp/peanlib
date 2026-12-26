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
  peanis_table% "v n6
v n5
* 0 1
z
= 2 3
v n4
v n3
* 5 6
= 7 3
v n2
v n1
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
* 6 9
= 50 3
* 10 37
= 52 3
+ 14 16
v n9
* 37 37
+ 17 56
* 55 57
v n10
* 37 10
+ 60 52
* 59 61
+ 58 62
+ 54 63
+ 64 3
* 9 6
+ 66 50
* 59 57
* 55 61
+ 68 69
+ 67 70
+ 71 32
= 65 72
+ 32 6
s 74
+ 75 37
= 76 5
imp 77 40
all 78
imp 79 40
v n8
+ 55 81
+ 82 37
+ 5 6
= 83 84
imp 85 40
all 86
imp 87 40
imp 80 88
imp 73 89
imp 53 90
imp 51 91
all 92
all 93
all 94
all 95
imp 96 40
imp 49 97
imp 98 40
imp 99 40
imp 43 100
imp 101 40
s 10
+ 103 37
= 104 9
imp 105 40
all 106
imp 107 40
v n11
* 109 61
+ 68 110
+ 54 111
+ 112 3
* 109 57
+ 114 62
+ 67 115
+ 116 32
= 113 117
s 6
+ 119 37
= 120 5
imp 121 40
all 122
imp 123 40
+ 10 37
= 125 9
imp 126 40
all 127
imp 128 40
+ 6 9
= 130 5
+ 1 5
= 125 132
imp 133 40
all 134
imp 135 40
+ 32 3
* 137 137
+ 138 32
+ 3 3
* 140 140
+ 141 3
+ 139 142
* 143 143
+ 144 139
s 145
+ 146 37
* 32 10
s 148
= 147 149
imp 150 40
all 151
imp 152 40
* 37 149
+ 154 145
= 9 155
imp 156 40
all 157
imp 158 40
imp 159 40
imp 153 160
imp 161 40
v n7
+ 163 0
* 164 164
+ 165 163
* 132 132
+ 167 1
+ 166 168
* 169 169
+ 170 166
s 171
+ 172 37
* 119 10
s 174
= 173 175
imp 176 40
all 177
imp 178 40
* 37 175
+ 180 171
= 9 181
imp 182 40
all 183
imp 184 40
imp 185 40
imp 179 186
imp 187 40
= 120 0
imp 189 40
all 190
imp 191 40
* 119 5
s 193
= 45 194
imp 195 40
all 196
imp 197 40
* 37 194
+ 199 9
= 1 200
imp 201 40
all 202
imp 203 40
imp 204 40
imp 198 205
imp 206 40
s 119
* 208 5
s 209
= 104 210
imp 211 40
all 212
imp 213 40
* 37 210
+ 215 10
= 1 216
imp 217 40
all 218
imp 219 40
imp 220 40
imp 214 221
imp 222 40
= 55 171
* 130 130
+ 225 6
* 125 125
+ 227 10
+ 226 228
* 229 229
+ 230 226
= 81 231
v n23
* 163 233
v n22
* 0 235
+ 234 236
v n25
v n21
* 1 239
v n20
* 5 241
+ 240 242
* 238 243
v n24
* 5 239
* 1 241
+ 246 247
* 245 248
+ 244 249
+ 237 250
+ 251 9
* 0 233
* 163 235
+ 253 254
* 245 243
* 238 248
+ 256 257
+ 255 258
+ 259 6
= 252 260
* 163 239
* 0 241
+ 262 263
* 1 233
* 5 235
+ 265 266
+ 264 267
+ 268 37
* 0 239
* 163 241
+ 270 271
* 5 233
* 1 235
+ 273 274
+ 272 275
+ 276 10
= 269 277
imp 278 40
imp 53 279
imp 280 40
imp 281 40
imp 261 282
imp 283 40
imp 284 40
imp 51 285
imp 286 40
imp 287 40
imp 232 288
imp 289 40
imp 290 40
imp 224 291
imp 292 40
imp 293 40
all 294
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
imp 223 317
imp 207 318
imp 192 319
all 320
all 321
all 322
imp 323 40
imp 188 324
imp 325 40
imp 326 40
imp 162 327
imp 328 40
imp 329 40
all 330
imp 331 40
imp 332 40
all 333
imp 334 40
imp 335 40
imp 136 336
imp 337 40
imp 338 40
all 339
imp 340 40
imp 131 341
imp 129 342
imp 124 343
imp 118 344
imp 53 345
imp 51 346
all 347
all 348
all 349
all 350
imp 108 351
all 352
+ 254 270
v n19
* 5 355
+ 247 356
* 245 357
* 1 355
+ 242 359
* 233 360
+ 358 361
+ 354 362
+ 363 9
+ 236 262
* 233 357
* 245 360
+ 366 367
+ 365 368
+ 369 6
= 364 370
* 0 355
+ 271 372
+ 274 246
+ 373 374
+ 375 37
* 163 355
+ 263 377
+ 266 240
+ 378 379
+ 380 10
= 376 381
imp 382 40
imp 53 383
imp 384 40
imp 385 40
imp 371 386
imp 387 40
imp 388 40
imp 51 389
imp 390 40
imp 391 40
imp 232 392
imp 393 40
imp 394 40
imp 224 395
imp 396 40
imp 397 40
all 398
imp 399 40
imp 400 40
all 401
imp 402 40
imp 403 40
all 404
imp 405 40
imp 406 40
all 407
imp 408 40
imp 409 40
all 410
imp 411 40
imp 412 40
all 413
imp 414 40
imp 415 40
all 416
imp 417 40
imp 418 40
all 419
imp 420 40
imp 223 421
imp 207 422
imp 192 423
all 424
all 425
all 426
imp 427 40
imp 188 428
imp 429 40
imp 430 40
imp 162 431
imp 432 40
imp 433 40
all 434
imp 435 40
imp 436 40
all 437
imp 438 40
imp 439 40
imp 136 440
imp 441 40
imp 442 40
all 443
imp 444 40
imp 131 445
imp 129 446
imp 124 447
imp 73 448
imp 53 449
imp 51 450
all 451
all 452
all 453
all 454
imp 353 455
imp 102 456
imp 34 457
imp 12 458
imp 8 459
imp 4 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
* 55 81
= 469 3
* 163 0
= 471 3
* 1 5
= 473 3
* 163 163
* 0 0
+ 475 476
* 1 1
+ 478 13
* 81 479
* 5 1
+ 481 473
* 55 482
+ 480 483
+ 477 484
+ 485 3
* 0 163
+ 487 471
* 55 479
* 81 482
+ 489 490
+ 488 491
+ 492 32
= 486 493
+ 32 163
s 495
+ 496 37
= 497 81
imp 498 40
all 499
imp 500 40
s 1
+ 502 37
= 503 0
imp 504 40
all 505
imp 506 40
v n12
* 508 57
v n13
* 510 61
+ 509 511
+ 54 512
+ 513 3
* 510 57
* 508 61
+ 515 516
+ 67 517
+ 518 32
= 514 519
+ 508 109
+ 521 37
= 522 84
imp 523 40
all 524
imp 525 40
imp 80 526
imp 520 527
imp 53 528
imp 51 529
all 530
all 531
all 532
all 533
imp 534 40
imp 507 535
imp 536 40
imp 537 40
imp 501 538
imp 539 40
* 81 57
+ 541 69
+ 54 542
+ 543 3
* 81 61
+ 58 545
+ 67 546
+ 547 32
= 544 548
v n18
* 5 550
+ 359 551
* 233 552
* 1 550
+ 356 554
* 235 555
+ 553 556
+ 264 557
+ 558 9
* 235 552
* 233 555
+ 560 561
+ 272 562
+ 563 6
= 559 564
* 0 550
+ 377 566
+ 567 243
+ 568 37
* 163 550
+ 372 570
+ 571 248
+ 572 10
= 569 573
imp 574 40
imp 53 575
imp 576 40
imp 577 40
imp 565 578
imp 579 40
imp 580 40
imp 51 581
imp 582 40
imp 583 40
imp 232 584
imp 585 40
imp 586 40
imp 224 587
imp 588 40
imp 589 40
all 590
imp 591 40
imp 592 40
all 593
imp 594 40
imp 595 40
all 596
imp 597 40
imp 598 40
all 599
imp 600 40
imp 601 40
all 602
imp 603 40
imp 604 40
all 605
imp 606 40
imp 607 40
all 608
imp 609 40
imp 610 40
all 611
imp 612 40
imp 223 613
imp 207 614
imp 192 615
all 616
all 617
all 618
imp 619 40
imp 188 620
imp 621 40
imp 622 40
imp 162 623
imp 624 40
imp 625 40
all 626
imp 627 40
imp 628 40
all 629
imp 630 40
imp 631 40
imp 136 632
imp 633 40
imp 634 40
all 635
imp 636 40
imp 129 637
imp 124 638
imp 549 639
imp 53 640
imp 51 641
imp 540 642
imp 494 643
imp 474 644
imp 472 645
imp 470 646
all 647
all 648
all 649
all 650
all 651
all 652
all 653
all 654
all 655
all 656
imp 468 657"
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
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
+ 62 5
+ 77 1
= 78 18
imp 79 44
all 80
imp 81 44
imp 82 67
all 83
all 84
all 85
= 7 5
imp 87 44
all 88
imp 89 44
imp 90 44
all 91
s 17
+ 93 1
= 94 6
imp 95 44
all 96
imp 97 44
imp 98 58
all 99
all 100
v n6
v n5
* 102 103
= 104 0
v n4
* 106 62
= 107 0
* 17 5
= 109 0
* 106 106
* 62 62
+ 111 112
* 17 17
* 5 5
+ 114 115
* 103 116
* 5 17
+ 118 109
* 102 119
+ 117 120
+ 113 121
+ 122 0
* 62 106
+ 124 107
* 102 116
* 103 119
+ 126 127
+ 125 128
s 0
+ 129 130
= 123 131
+ 130 106
s 133
+ 134 1
= 135 103
imp 136 44
all 137
imp 138 44
= 94 62
imp 140 44
all 141
imp 142 44
* 62 17
= 144 0
* 5 1
= 146 0
+ 112 114
v n9
* 1 1
+ 115 150
* 149 151
v n10
* 1 5
+ 154 146
* 153 155
+ 152 156
+ 148 157
+ 158 0
* 17 62
+ 160 144
* 153 151
* 149 155
+ 162 163
+ 161 164
+ 165 130
= 159 166
+ 130 62
s 168
+ 169 1
= 170 106
imp 171 44
all 172
imp 173 44
v n8
+ 149 175
+ 176 1
+ 106 62
= 177 178
imp 179 44
all 180
imp 181 44
imp 174 182
imp 167 183
imp 147 184
imp 145 185
all 186
all 187
all 188
all 189
imp 190 44
imp 143 191
imp 192 44
imp 193 44
imp 139 194
imp 195 44
= 7 17
imp 197 44
all 198
imp 199 44
v n11
* 201 155
+ 162 202
+ 148 203
+ 204 0
* 201 151
+ 206 156
+ 161 207
+ 208 130
= 205 209
s 62
+ 211 1
= 212 106
imp 213 44
all 214
imp 215 44
= 8 17
imp 217 44
all 218
imp 219 44
+ 62 17
= 221 106
+ 103 106
= 8 223
imp 224 44
all 225
imp 226 44
+ 130 0
* 228 228
+ 229 130
+ 0 0
* 231 231
+ 232 0
+ 230 233
* 234 234
+ 235 230
s 236
+ 237 1
* 130 5
s 239
= 238 240
imp 241 44
all 242
imp 243 44
* 1 240
+ 245 236
= 17 246
imp 247 44
all 248
imp 249 44
imp 250 44
imp 244 251
imp 252 44
v n7
+ 254 102
* 255 255
+ 256 254
* 223 223
+ 258 103
+ 257 259
* 260 260
+ 261 257
s 262
+ 263 1
* 211 5
s 265
= 264 266
imp 267 44
all 268
imp 269 44
* 1 266
+ 271 262
= 17 272
imp 273 44
all 274
imp 275 44
imp 276 44
imp 270 277
imp 278 44
= 212 102
imp 280 44
all 281
imp 282 44
* 211 106
s 284
= 94 285
imp 286 44
all 287
imp 288 44
* 1 285
+ 290 17
= 103 291
imp 292 44
all 293
imp 294 44
imp 295 44
imp 289 296
imp 297 44
s 211
* 299 106
s 300
= 7 301
imp 302 44
all 303
imp 304 44
* 1 301
+ 306 5
= 103 307
imp 308 44
all 309
imp 310 44
imp 311 44
imp 305 312
imp 313 44
= 149 262
* 221 221
+ 316 62
* 8 8
+ 318 5
+ 317 319
* 320 320
+ 321 317
= 175 322
v n23
* 254 324
v n22
* 102 326
+ 325 327
v n25
v n21
* 103 330
v n20
* 106 332
+ 331 333
* 329 334
v n24
* 106 330
* 103 332
+ 337 338
* 336 339
+ 335 340
+ 328 341
+ 342 17
* 102 324
* 254 326
+ 344 345
* 336 334
* 329 339
+ 347 348
+ 346 349
+ 350 62
= 343 351
* 254 330
* 102 332
+ 353 354
* 103 324
* 106 326
+ 356 357
+ 355 358
+ 359 1
* 102 330
* 254 332
+ 361 362
* 106 324
* 103 326
+ 364 365
+ 363 366
+ 367 5
= 360 368
imp 369 44
imp 147 370
imp 371 44
imp 372 44
imp 352 373
imp 374 44
imp 375 44
imp 145 376
imp 377 44
imp 378 44
imp 323 379
imp 380 44
imp 381 44
imp 315 382
imp 383 44
imp 384 44
all 385
imp 386 44
imp 387 44
all 388
imp 389 44
imp 390 44
all 391
imp 392 44
imp 393 44
all 394
imp 395 44
imp 396 44
all 397
imp 398 44
imp 399 44
all 400
imp 401 44
imp 402 44
all 403
imp 404 44
imp 405 44
all 406
imp 407 44
imp 314 408
imp 298 409
imp 283 410
all 411
all 412
all 413
imp 414 44
imp 279 415
imp 416 44
imp 417 44
imp 253 418
imp 419 44
imp 420 44
all 421
imp 422 44
imp 423 44
all 424
imp 425 44
imp 426 44
imp 227 427
imp 428 44
imp 429 44
all 430
imp 431 44
imp 222 432
imp 220 433
imp 216 434
imp 210 435
imp 147 436
imp 145 437
all 438
all 439
all 440
all 441
imp 200 442
all 443
+ 345 361
v n19
* 106 446
+ 338 447
* 336 448
* 103 446
+ 333 450
* 324 451
+ 449 452
+ 445 453
+ 454 17
+ 327 353
* 324 448
* 336 451
+ 457 458
+ 456 459
+ 460 62
= 455 461
* 102 446
+ 362 463
+ 365 337
+ 464 465
+ 466 1
* 254 446
+ 354 468
+ 357 331
+ 469 470
+ 471 5
= 467 472
imp 473 44
imp 147 474
imp 475 44
imp 476 44
imp 462 477
imp 478 44
imp 479 44
imp 145 480
imp 481 44
imp 482 44
imp 323 483
imp 484 44
imp 485 44
imp 315 486
imp 487 44
imp 488 44
all 489
imp 490 44
imp 491 44
all 492
imp 493 44
imp 494 44
all 495
imp 496 44
imp 497 44
all 498
imp 499 44
imp 500 44
all 501
imp 502 44
imp 503 44
all 504
imp 505 44
imp 506 44
all 507
imp 508 44
imp 509 44
all 510
imp 511 44
imp 314 512
imp 298 513
imp 283 514
all 515
all 516
all 517
imp 518 44
imp 279 519
imp 520 44
imp 521 44
imp 253 522
imp 523 44
imp 524 44
all 525
imp 526 44
imp 527 44
all 528
imp 529 44
imp 530 44
imp 227 531
imp 532 44
imp 533 44
all 534
imp 535 44
imp 222 536
imp 220 537
imp 216 538
imp 167 539
imp 147 540
imp 145 541
all 542
all 543
all 544
all 545
imp 444 546
imp 196 547
imp 132 548
imp 110 549
imp 108 550
imp 105 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
imp 559 559
* 103 106
= 561 0
* 106 151
* 103 155
+ 563 564
+ 148 565
+ 566 0
* 103 151
* 106 155
+ 568 569
+ 161 570
+ 571 130
= 567 572
* 175 151
+ 574 163
+ 148 575
+ 576 0
* 175 155
+ 152 578
+ 161 579
+ 580 130
= 577 581
+ 175 254
+ 583 1
= 584 178
imp 585 44
all 586
imp 587 44
imp 174 588
imp 582 589
imp 147 590
imp 145 591
all 592
all 593
all 594
all 595
imp 596 44
imp 200 597
imp 598 44
imp 599 44
imp 174 600
imp 601 44
all 546
imp 602 603
imp 573 604
imp 147 605
imp 145 606
imp 562 607
all 608
all 609
all 610
all 611
all 612
all 613
imp 559 614
= 221 221
* 17 1
= 617 0
+ 114 150
* 149 619
* 1 17
+ 621 617
* 153 622
+ 620 623
+ 113 624
+ 625 0
* 153 619
* 149 622
+ 627 628
+ 125 629
+ 630 130
= 626 631
s 106
+ 633 1
= 634 103
imp 635 44
all 636
imp 637 44
= 8 62
imp 639 44
all 640
imp 641 44
= 178 178
+ 102 103
= 8 644
imp 645 44
all 646
imp 647 44
* 583 583
+ 649 175
+ 102 106
* 651 651
+ 652 102
+ 650 653
* 654 654
+ 655 650
s 656
+ 657 1
= 658 266
imp 659 44
all 660
imp 661 44
+ 271 656
= 17 663
imp 664 44
all 665
imp 666 44
imp 667 44
imp 662 668
imp 669 44
imp 670 519
imp 671 44
imp 672 44
imp 253 673
imp 674 44
imp 675 44
all 676
imp 677 44
imp 678 44
all 679
imp 680 44
imp 681 44
imp 648 682
imp 683 44
imp 684 44
all 685
imp 686 44
imp 643 687
imp 642 688
imp 638 689
imp 632 690
imp 618 691
imp 108 692
* 103 103
+ 694 111
+ 695 203
+ 696 0
* 106 103
+ 698 561
+ 699 207
+ 700 130
= 697 701
s 103
+ 703 1
= 704 102
imp 705 44
all 706
imp 707 44
= 223 223
= 8 255
imp 710 44
all 711
imp 712 44
* 176 176
+ 714 149
+ 715 259
* 716 716
+ 717 715
s 718
+ 719 1
= 720 266
imp 721 44
all 722
imp 723 44
+ 271 718
= 17 725
imp 726 44
all 727
imp 728 44
imp 729 44
imp 724 730
imp 731 44
imp 732 415
imp 733 44
imp 734 44
imp 253 735
imp 736 44
imp 737 44
all 738
imp 739 44
imp 740 44
all 741
imp 742 44
imp 743 44
imp 713 744
imp 745 44
imp 746 44
all 747
imp 748 44
imp 709 749
imp 220 750
imp 708 751
imp 702 752
imp 147 753
imp 562 754
all 755
* 102 17
= 757 0
* 102 102
+ 759 114
v n12
* 761 155
+ 206 762
+ 760 763
+ 764 0
* 17 102
+ 766 757
* 761 151
+ 768 202
+ 767 769
+ 770 130
= 765 771
= 212 254
imp 773 44
all 774
imp 775 44
+ 102 17
= 777 644
+ 175 106
= 8 779
imp 780 44
all 781
imp 782 44
+ 153 102
* 784 784
+ 785 153
+ 786 259
* 787 787
+ 788 786
s 789
+ 790 1
= 791 266
imp 792 44
all 793
imp 794 44
+ 271 789
= 17 796
imp 797 44
all 798
imp 799 44
imp 800 44
imp 795 801
imp 802 44
* 254 336
+ 804 344
v n26
* 806 465
* 329 470
+ 807 808
+ 805 809
+ 810 17
* 102 336
+ 812 325
* 329 465
* 806 470
+ 814 815
+ 813 816
+ 817 62
= 811 818
* 103 336
+ 820 364
+ 445 821
+ 822 1
* 106 336
+ 824 356
+ 456 825
+ 826 5
= 823 827
imp 828 44
imp 147 829
imp 830 44
imp 831 44
imp 819 832
imp 833 44
imp 834 44
imp 145 835
imp 836 44
imp 837 44
imp 323 838
imp 839 44
imp 840 44
imp 315 841
imp 842 44
imp 843 44
all 844
imp 845 44
imp 846 44
all 847
imp 848 44
imp 849 44
all 850
imp 851 44
imp 852 44
all 853
imp 854 44
imp 855 44
all 856
imp 857 44
imp 858 44
all 859
imp 860 44
imp 861 44
all 862
imp 863 44
imp 864 44
all 865
imp 866 44
imp 314 867
imp 298 868
imp 283 869
all 870
all 871
all 872
imp 873 44
imp 803 874
imp 875 44
imp 876 44
imp 253 877
imp 878 44
imp 879 44
all 880
imp 881 44
imp 882 44
all 883
imp 884 44
imp 885 44
imp 783 886
imp 887 44
imp 888 44
all 889
imp 890 44
imp 778 891
imp 220 892
imp 776 893
imp 772 894
imp 147 895
imp 758 896
all 897
all 898
v n13
* 900 155
+ 768 901
+ 148 902
+ 903 0
* 900 151
+ 905 762
+ 161 906
+ 907 130
= 904 908
= 221 255
* 254 329
+ 911 812
v n27
* 913 358
* 806 366
+ 914 915
+ 912 916
+ 917 17
* 102 329
+ 919 804
* 806 358
* 913 366
+ 921 922
+ 920 923
+ 924 62
= 918 925
* 103 329
+ 927 824
+ 328 928
+ 929 1
* 106 329
+ 931 820
+ 346 932
+ 933 5
= 930 934
imp 935 44
imp 147 936
imp 937 44
imp 938 44
imp 926 939
imp 940 44
imp 941 44
imp 145 942
imp 943 44
imp 944 44
imp 323 945
imp 946 44
imp 947 44
imp 315 948
imp 949 44
imp 950 44
all 951
imp 952 44
imp 953 44
all 954
imp 955 44
imp 956 44
all 957
imp 958 44
imp 959 44
all 960
imp 961 44
imp 962 44
all 963
imp 964 44
imp 965 44
all 966
imp 967 44
imp 968 44
all 969
imp 970 44
imp 971 44
all 972
imp 973 44
imp 314 974
imp 298 975
imp 283 976
all 977
all 978
all 979
imp 980 44
imp 279 981
imp 982 44
imp 983 44
imp 253 984
imp 985 44
imp 986 44
all 987
imp 988 44
imp 989 44
all 990
imp 991 44
imp 992 44
imp 227 993
imp 994 44
imp 995 44
all 996
imp 997 44
imp 910 998
imp 220 999
imp 216 1000
imp 909 1001
imp 147 1002
imp 145 1003
all 1004
all 1005
all 1006
v n14
* 1008 155
+ 905 1009
+ 148 1010
+ 1011 0
* 1008 151
+ 1013 901
+ 161 1014
+ 1015 130
= 1012 1016
* 254 806
+ 1018 919
v n28
* 1020 821
* 913 825
+ 1021 1022
+ 1019 1023
+ 1024 17
* 102 806
+ 1026 911
* 913 821
* 1020 825
+ 1028 1029
+ 1027 1030
+ 1031 62
= 1025 1032
* 103 806
+ 1034 931
+ 805 1035
+ 1036 1
* 106 806
+ 1038 927
+ 813 1039
+ 1040 5
= 1037 1041
imp 1042 44
imp 147 1043
imp 1044 44
imp 1045 44
imp 1033 1046
imp 1047 44
imp 1048 44
imp 145 1049
imp 1050 44
imp 1051 44
imp 323 1052
imp 1053 44
imp 1054 44
imp 315 1055
imp 1056 44
imp 1057 44
all 1058
imp 1059 44
imp 1060 44
all 1061
imp 1062 44
imp 1063 44
all 1064
imp 1065 44
imp 1066 44
all 1067
imp 1068 44
imp 1069 44
all 1070
imp 1071 44
imp 1072 44
all 1073
imp 1074 44
imp 1075 44
all 1076
imp 1077 44
imp 1078 44
all 1079
imp 1080 44
imp 314 1081
imp 298 1082
imp 283 1083
all 1084
all 1085
all 1086
imp 1087 44
imp 279 1088
imp 1089 44
imp 1090 44
imp 253 1091
imp 1092 44
imp 1093 44
all 1094
imp 1095 44
imp 1096 44
all 1097
imp 1098 44
imp 1099 44
imp 227 1100
imp 1101 44
imp 1102 44
all 1103
imp 1104 44
imp 222 1105
imp 220 1106
imp 216 1107
imp 1017 1108
imp 147 1109
imp 145 1110
all 1111
all 1112
all 1113
all 1114
+ 130 254
s 1116
+ 1117 1
= 1118 175
imp 1119 44
all 1120
imp 1121 44
+ 761 201
+ 1123 1
= 1124 178
imp 1125 44
all 1126
imp 1127 44
imp 174 1128
imp 909 1129
imp 147 1130
imp 145 1131
all 1132
all 1133
all 1134
all 1135
imp 1136 44
imp 708 1137
imp 1138 44
imp 1139 44
imp 1122 1140
imp 1141 44
* 254 254
+ 1143 759
* 175 695
* 149 699
+ 1145 1146
+ 1144 1147
+ 1148 0
* 102 254
* 254 102
+ 1150 1151
* 149 695
* 175 699
+ 1153 1154
+ 1152 1155
+ 1156 130
= 1149 1157
= 1151 0
* 149 175
= 1160 0
* 153 149
= 1162 0
* 175 254
= 1164 0
* 102 1
= 1166 0
* 175 175
+ 1168 1143
+ 759 150
* 149 1170
* 1 102
+ 1172 1166
* 153 1173
+ 1171 1174
+ 1169 1175
+ 1176 0
* 254 175
+ 1178 1164
* 153 1170
* 149 1173
+ 1180 1181
+ 1179 1182
+ 1183 130
= 1177 1184
+ 130 175
s 1186
+ 1187 1
= 1188 149
imp 1189 44
all 1190
imp 1191 44
= 7 254
imp 1193 44
all 1194
imp 1195 44
+ 900 761
+ 1197 1
= 1198 178
imp 1199 44
all 1200
imp 1201 44
imp 174 1202
imp 1017 1203
imp 147 1204
imp 145 1205
all 1206
all 1207
all 1208
all 1209
imp 1210 44
imp 1196 1211
imp 1212 44
imp 1213 44
imp 1192 1214
imp 1215 44
v n15
* 1217 155
+ 1013 1218
+ 148 1219
+ 1220 0
* 1217 151
+ 1222 1009
+ 161 1223
+ 1224 130
= 1221 1225
* 254 913
+ 1227 1026
v n29
+ 927 447
* 1229 1230
+ 931 450
* 1020 1232
+ 1231 1233
+ 1228 1234
+ 1235 17
* 102 913
+ 1237 1018
* 1020 1230
* 1229 1232
+ 1239 1240
+ 1238 1241
+ 1242 62
= 1236 1243
+ 911 463
* 103 913
+ 1246 1038
+ 1245 1247
+ 1248 1
+ 919 468
* 106 913
+ 1251 1034
+ 1250 1252
+ 1253 5
= 1249 1254
imp 1255 44
imp 147 1256
imp 1257 44
imp 1258 44
imp 1244 1259
imp 1260 44
imp 1261 44
imp 145 1262
imp 1263 44
imp 1264 44
imp 323 1265
imp 1266 44
imp 1267 44
imp 315 1268
imp 1269 44
imp 1270 44
all 1271
imp 1272 44
imp 1273 44
all 1274
imp 1275 44
imp 1276 44
all 1277
imp 1278 44
imp 1279 44
all 1280
imp 1281 44
imp 1282 44
all 1283
imp 1284 44
imp 1285 44
all 1286
imp 1287 44
imp 1288 44
all 1289
imp 1290 44
imp 1291 44
all 1292
imp 1293 44
imp 314 1294
imp 298 1295
imp 283 1296
all 1297
all 1298
all 1299
imp 1300 44
imp 279 1301
imp 1302 44
imp 1303 44
imp 253 1304
imp 1305 44
imp 1306 44
all 1307
imp 1308 44
imp 1309 44
all 1310
imp 1311 44
imp 1312 44
imp 227 1313
imp 1314 44
imp 1315 44
all 1316
imp 1317 44
imp 222 1318
imp 220 1319
imp 216 1320
imp 1226 1321
imp 147 1322
imp 145 1323
all 1324
all 1325
all 1326
all 1327
all 1328
imp 1216 1329
imp 1185 1330
imp 1167 1331
imp 1165 1332
imp 1163 1333
* 201 153
= 1335 0
* 149 149
+ 1337 1168
+ 1338 203
+ 1339 0
* 175 149
+ 1341 1160
+ 1342 207
+ 1343 130
= 1340 1344
+ 130 149
s 1346
+ 1347 1
= 1348 153
imp 1349 44
all 1350
imp 1351 44
+ 1008 900
+ 1353 1
= 1354 178
imp 1355 44
all 1356
imp 1357 44
imp 174 1358
imp 1226 1359
imp 147 1360
imp 145 1361
all 1362
all 1363
all 1364
all 1365
imp 1366 44
imp 200 1367
imp 1368 44
imp 1369 44
imp 1352 1370
imp 1371 44
v n16
* 1373 155
+ 1222 1374
+ 148 1375
+ 1376 0
* 1373 151
+ 1378 1218
+ 161 1379
+ 1380 130
= 1377 1381
* 254 1020
+ 1383 1237
v n30
* 1385 448
* 1229 451
+ 1386 1387
+ 1384 1388
+ 1389 17
* 102 1020
+ 1391 1227
* 1229 448
* 1385 451
+ 1393 1394
+ 1392 1395
+ 1396 62
= 1390 1397
* 103 1020
+ 1399 1251
+ 464 1400
+ 1401 1
* 106 1020
+ 1403 1246
+ 469 1404
+ 1405 5
= 1402 1406
imp 1407 44
imp 147 1408
imp 1409 44
imp 1410 44
imp 1398 1411
imp 1412 44
imp 1413 44
imp 145 1414
imp 1415 44
imp 1416 44
imp 323 1417
imp 1418 44
imp 1419 44
imp 315 1420
imp 1421 44
imp 1422 44
all 1423
imp 1424 44
imp 1425 44
all 1426
imp 1427 44
imp 1428 44
all 1429
imp 1430 44
imp 1431 44
all 1432
imp 1433 44
imp 1434 44
all 1435
imp 1436 44
imp 1437 44
all 1438
imp 1439 44
imp 1440 44
all 1441
imp 1442 44
imp 1443 44
all 1444
imp 1445 44
imp 314 1446
imp 298 1447
imp 283 1448
all 1449
all 1450
all 1451
imp 1452 44
imp 279 1453
imp 1454 44
imp 1455 44
imp 253 1456
imp 1457 44
imp 1458 44
all 1459
imp 1460 44
imp 1461 44
all 1462
imp 1463 44
imp 1464 44
imp 227 1465
imp 1466 44
imp 1467 44
all 1468
imp 1469 44
imp 222 1470
imp 220 1471
imp 216 1472
imp 1382 1473
imp 147 1474
imp 145 1475
all 1476
all 1477
all 1478
all 1479
all 1480
imp 1372 1481
imp 1345 1482
imp 147 1483
imp 1161 1484
imp 1336 1485
all 1486
* 761 201
= 1488 0
* 153 17
= 1490 0
* 153 153
+ 1492 114
+ 1493 763
+ 1494 0
* 17 153
+ 1496 1490
+ 1497 769
+ 1498 130
= 1495 1499
= 170 201
imp 1501 44
all 1502
imp 1503 44
+ 1217 254
+ 1505 1
= 1506 178
imp 1507 44
all 1508
imp 1509 44
imp 174 1510
imp 1382 1511
imp 147 1512
imp 145 1513
all 1514
all 1515
all 1516
all 1517
imp 1518 44
imp 200 1519
imp 1520 44
imp 1521 44
imp 1504 1522
imp 1523 44
v n17
* 1525 155
+ 1378 1526
+ 148 1527
+ 1528 0
* 1525 151
+ 1530 1374
+ 161 1531
+ 1532 130
= 1529 1533
* 254 1229
+ 1535 361
v n31
* 1537 448
+ 1538 1394
+ 1536 1539
+ 1540 17
* 102 1229
+ 1542 353
* 1537 451
+ 1386 1544
+ 1543 1545
+ 1546 62
= 1541 1547
* 103 1229
+ 1549 337
+ 464 1550
+ 1551 1
* 106 1229
+ 1553 331
+ 469 1554
+ 1555 5
= 1552 1556
imp 1557 44
imp 147 1558
imp 1559 44
imp 1560 44
imp 1548 1561
imp 1562 44
imp 1563 44
imp 145 1564
imp 1565 44
imp 1566 44
imp 323 1567
imp 1568 44
imp 1569 44
imp 315 1570
imp 1571 44
imp 1572 44
all 1573
imp 1574 44
imp 1575 44
all 1576
imp 1577 44
imp 1578 44
all 1579
imp 1580 44
imp 1581 44
all 1582
imp 1583 44
imp 1584 44
all 1585
imp 1586 44
imp 1587 44
all 1588
imp 1589 44
imp 1590 44
all 1591
imp 1592 44
imp 1593 44
all 1594
imp 1595 44
imp 314 1596
imp 298 1597
imp 283 1598
all 1599
all 1600
all 1601
imp 1602 44
imp 279 1603
imp 1604 44
imp 1605 44
imp 253 1606
imp 1607 44
imp 1608 44
all 1609
imp 1610 44
imp 1611 44
all 1612
imp 1613 44
imp 1614 44
imp 227 1615
imp 1616 44
imp 1617 44
all 1618
imp 1619 44
imp 222 1620
imp 220 1621
imp 216 1622
imp 1534 1623
imp 147 1624
imp 145 1625
all 1626
all 1627
all 1628
all 1629
all 1630
imp 1524 1631
imp 1500 1632
imp 147 1633
imp 1491 1634
imp 1489 1635
all 1636
all 1637
* 900 761
= 1639 0
imp 1534 589
imp 147 1641
imp 145 1642
all 1643
all 1644
all 1645
all 1646
imp 1647 44
imp 200 1648
imp 1649 44
imp 1650 44
imp 174 1651
imp 1652 44
v n18
* 1654 155
+ 1530 1655
+ 148 1656
+ 1657 0
* 1654 151
+ 1659 1526
+ 161 1660
+ 1661 130
= 1658 1662
v n32
* 1664 448
+ 1665 1544
+ 445 1666
+ 1667 17
* 1664 451
+ 1538 1669
+ 456 1670
+ 1671 62
= 1668 1672
imp 1673 477
imp 1674 44
imp 1675 44
imp 145 1676
imp 1677 44
imp 1678 44
imp 323 1679
imp 1680 44
imp 1681 44
imp 315 1682
imp 1683 44
imp 1684 44
all 1685
imp 1686 44
imp 1687 44
all 1688
imp 1689 44
imp 1690 44
all 1691
imp 1692 44
imp 1693 44
all 1694
imp 1695 44
imp 1696 44
all 1697
imp 1698 44
imp 1699 44
all 1700
imp 1701 44
imp 1702 44
all 1703
imp 1704 44
imp 1705 44
all 1706
imp 1707 44
imp 314 1708
imp 298 1709
imp 283 1710
all 1711
all 1712
all 1713
imp 1714 44
imp 279 1715
imp 1716 44
imp 1717 44
imp 253 1718
imp 1719 44
imp 1720 44
all 1721
imp 1722 44
imp 1723 44
all 1724
imp 1725 44
imp 1726 44
imp 227 1727
imp 1728 44
imp 1729 44
all 1730
imp 1731 44
imp 222 1732
imp 220 1733
imp 216 1734
imp 1663 1735
imp 147 1736
imp 145 1737
all 1738
all 1739
all 1740
all 1741
all 1742
imp 1653 1743
imp 909 1744
imp 147 1745
imp 145 1746
imp 1640 1747
all 1748
all 1749
all 1750
* 1008 106
= 1752 0
+ 563 1009
+ 148 1754
+ 1755 0
+ 1013 569
+ 161 1757
+ 1758 130
= 1756 1759
+ 574 1655
+ 148 1761
+ 1762 0
+ 1659 578
+ 161 1764
+ 1765 130
= 1763 1766
imp 1767 589
imp 147 1768
imp 145 1769
all 1770
all 1771
all 1772
all 1773
imp 1774 44
imp 200 1775
imp 1776 44
imp 1777 44
imp 174 1778
imp 1779 44
* 446 155
+ 152 1781
+ 148 1782
+ 1783 0
* 446 151
+ 1785 163
+ 161 1786
+ 1787 130
= 1784 1788
v n33
* 1790 448
+ 1791 452
+ 445 1792
+ 1793 17
* 1790 451
+ 457 1795
+ 456 1796
+ 1797 62
= 1794 1798
imp 1799 477
imp 1800 44
imp 1801 44
imp 145 1802
imp 1803 44
imp 1804 44
imp 323 1805
imp 1806 44
imp 1807 44
imp 315 1808
imp 1809 44
imp 1810 44
all 1811
imp 1812 44
imp 1813 44
all 1814
imp 1815 44
imp 1816 44
all 1817
imp 1818 44
imp 1819 44
all 1820
imp 1821 44
imp 1822 44
all 1823
imp 1824 44
imp 1825 44
all 1826
imp 1827 44
imp 1828 44
all 1829
imp 1830 44
imp 1831 44
all 1832
imp 1833 44
imp 314 1834
imp 298 1835
imp 283 1836
all 1837
all 1838
all 1839
imp 1840 44
imp 279 1841
imp 1842 44
imp 1843 44
imp 253 1844
imp 1845 44
imp 1846 44
all 1847
imp 1848 44
imp 1849 44
all 1850
imp 1851 44
imp 1852 44
imp 227 1853
imp 1854 44
imp 1855 44
all 1856
imp 1857 44
imp 222 1858
imp 220 1859
imp 216 1860
imp 1789 1861
imp 147 1862
imp 145 1863
all 1864
all 1865
all 1866
all 1867
all 1868
imp 1780 1869
imp 1760 1870
imp 147 1871
imp 145 1872
imp 1753 1873
all 1874
all 1875
all 1876
all 1877
hyp
mp 559 1879 1879
spec 613 149 1880
spec 1878 175 1881
spec 1751 254 1882
spec 1638 102 1883
spec 1487 103 1884
spec 1334 106 1885
mp 1161 1886 1879
mp 1159 1887 1879
mp 562 1888 1879
mp 1158 1889 1879
mp 1142 1890 1879
spec 1115 221 1891
spec 1007 62 1892
spec 899 17 1893
spec 756 5 1894
spec 693 1 1895
mp 145 1896 1879
mp 147 1897 1879
mp 582 1898 1879
mp 216 1899 1879
mp 220 1900 1879
refl 221
law 1902
mp 616 1901 1903
intro 1904
intro 1905
intro 1906
intro 1907
intro 1908
intro 1909
intro 1910
intro 1911
intro 1912
intro 1913
gen 1914
gen 1915
gen 1916
gen 1917
gen 1918
gen 1919
gen 1920
gen 1921
gen 1922
gen 1923
intro 1924
intro 1925
all 444
= 7 6
imp 1928 44
all 1929
imp 1930 44
= 7 93
imp 1932 44
all 1933
imp 1934 44
imp 1935 442
+ 148 763
+ 1937 0
+ 161 769
+ 1939 130
= 1938 1940
imp 279 874
imp 1942 44
imp 1943 44
imp 253 1944
imp 1945 44
imp 1946 44
all 1947
imp 1948 44
imp 1949 44
all 1950
imp 1951 44
imp 1952 44
imp 227 1953
imp 1954 44
imp 1955 44
all 1956
imp 1957 44
imp 222 1958
imp 220 1959
imp 216 1960
imp 1941 1961
imp 147 1962
imp 145 1963
all 1964
all 1965
all 1966
all 1967
imp 200 1968
all 1969
s 1
spec 1970 1971 1879
spec 1936 1 1972
spec 47 1971 1879
mp 1931 1973 1974
gen 1975
intro 1976
all 1936
imp 444 1978
all 1979
= 7 0
imp 1981 44
all 1982
imp 1983 44
imp 1984 546
all 1985
ind 444
spec 91 1 1879
= 94 0
imp 1989 44
all 1990
imp 1991 44
= 94 5
imp 1993 44
all 1994
imp 1995 44
imp 52 1996
imp 1992 1997
= 212 17
imp 1999 44
all 2000
imp 2001 44
= 212 5
imp 2003 44
all 2004
imp 2005 44
imp 58 2006
imp 2002 2007
all 2008
spec 75 1971 1879
spec 2009 0 2010
spec 1998 1 2011
mp 1984 2012 1879
spec 52 1 1879
mp 52 2013 2014
mp 90 1988 2015
intro 2016
dne 2017
intro 2018
gen 2019
mp 1986 1987 2020
+ 130 103
s 2022
+ 2023 1
= 2024 102
imp 2025 44
all 2026
imp 2027 44
+ 153 149
+ 2029 1
= 2030 178
imp 2031 44
all 2032
imp 2033 44
imp 174 2034
imp 210 2035
imp 147 2036
imp 145 2037
all 2038
all 2039
all 2040
all 2041
imp 2042 44
imp 216 2043
imp 2044 44
imp 2045 44
imp 2028 2046
imp 2047 44
* 102 148
* 254 161
+ 2049 2050
+ 695 2051
+ 2052 0
* 254 148
* 102 161
+ 2054 2055
+ 699 2056
+ 2057 130
= 2053 2058
+ 759 694
* 254 113
* 175 125
+ 2061 2062
+ 2060 2063
+ 2064 0
* 103 102
+ 2066 104
* 175 113
* 254 125
+ 2068 2069
+ 2067 2070
+ 2071 130
= 2065 2072
+ 130 102
s 2074
+ 2075 1
= 2076 254
imp 2077 44
all 2078
imp 2079 44
+ 201 153
+ 2081 1
= 2082 178
imp 2083 44
all 2084
imp 2085 44
imp 174 2086
imp 1941 2087
imp 147 2088
imp 145 2089
all 2090
all 2091
all 2092
all 2093
imp 2094 44
imp 638 2095
imp 2096 44
imp 2097 44
imp 2080 2098
imp 2099 44
imp 222 998
imp 220 2101
imp 216 2102
imp 909 2103
imp 147 2104
imp 145 2105
all 2106
all 2107
all 2108
all 2109
imp 200 2110
all 2111
imp 2112 1968
imp 2100 2113
imp 2073 2114
imp 108 2115
imp 105 2116
imp 1165 2117
* 103 5
= 2119 0
+ 694 115
* 175 2121
* 5 103
+ 2123 2119
* 149 2124
+ 2122 2125
+ 1144 2126
+ 2127 0
* 149 2121
* 175 2124
+ 2129 2130
+ 1152 2131
+ 2132 130
= 2128 2133
= 94 102
imp 2135 44
all 2136
imp 2137 44
imp 2138 1137
imp 2139 44
imp 2140 44
imp 1122 2141
imp 2142 44
+ 820 333
* 1020 2144
+ 824 338
* 913 2146
+ 2145 2147
+ 1019 2148
+ 2149 17
* 913 2144
* 1020 2146
+ 2151 2152
+ 1027 2153
+ 2154 62
= 2150 2155
+ 804 354
+ 2157 1035
+ 2158 1
+ 812 362
+ 2160 1039
+ 2161 5
= 2159 2162
imp 2163 44
imp 147 2164
imp 2165 44
imp 2166 44
imp 2156 2167
imp 2168 44
imp 2169 44
imp 145 2170
imp 2171 44
imp 2172 44
imp 323 2173
imp 2174 44
imp 2175 44
imp 315 2176
imp 2177 44
imp 2178 44
all 2179
imp 2180 44
imp 2181 44
all 2182
imp 2183 44
imp 2184 44
all 2185
imp 2186 44
imp 2187 44
all 2188
imp 2189 44
imp 2190 44
all 2191
imp 2192 44
imp 2193 44
all 2194
imp 2195 44
imp 2196 44
all 2197
imp 2198 44
imp 2199 44
all 2200
imp 2201 44
imp 314 2202
imp 298 2203
imp 283 2204
all 2205
all 2206
all 2207
imp 2208 44
imp 279 2209
imp 2210 44
imp 2211 44
imp 253 2212
imp 2213 44
imp 2214 44
all 2215
imp 2216 44
imp 2217 44
all 2218
imp 2219 44
imp 2220 44
imp 227 2221
imp 2222 44
imp 2223 44
all 2224
imp 2225 44
imp 222 2226
imp 220 2227
imp 216 2228
imp 1017 2229
imp 147 2230
imp 145 2231
all 2232
all 2233
all 2234
all 2235
imp 200 2236
all 2237
+ 356 447
* 913 2239
+ 364 450
* 806 2241
+ 2240 2242
+ 912 2243
+ 2244 17
* 806 2239
* 913 2241
+ 2246 2247
+ 920 2248
+ 2249 62
= 2245 2250
+ 325 463
+ 2252 928
+ 2253 1
+ 344 468
+ 2255 932
+ 2256 5
= 2254 2257
imp 2258 44
imp 147 2259
imp 2260 44
imp 2261 44
imp 2251 2262
imp 2263 44
imp 2264 44
imp 145 2265
imp 2266 44
imp 2267 44
imp 323 2268
imp 2269 44
imp 2270 44
imp 315 2271
imp 2272 44
imp 2273 44
all 2274
imp 2275 44
imp 2276 44
all 2277
imp 2278 44
imp 2279 44
all 2280
imp 2281 44
imp 2282 44
all 2283
imp 2284 44
imp 2285 44
all 2286
imp 2287 44
imp 2288 44
all 2289
imp 2290 44
imp 2291 44
all 2292
imp 2293 44
imp 2294 44
all 2295
imp 2296 44
imp 314 2297
imp 298 2298
imp 283 2299
all 2300
all 2301
all 2302
imp 2303 44
imp 279 2304
imp 2305 44
imp 2306 44
imp 253 2307
imp 2308 44
imp 2309 44
all 2310
imp 2311 44
imp 2312 44
all 2313
imp 2314 44
imp 2315 44
imp 227 2316
imp 2317 44
imp 2318 44
all 2319
imp 2320 44
imp 222 2321
imp 220 2322
imp 216 2323
imp 909 2324
imp 147 2325
imp 145 2326
all 2327
all 2328
all 2329
all 2330
imp 2238 2331
imp 2143 2332
imp 2134 2333
imp 2120 2334
imp 1159 2335
imp 1161 2336
all 2337
* 149 116
* 153 119
+ 2339 2340
+ 1169 2341
+ 2342 0
* 153 116
* 149 119
+ 2344 2345
+ 1179 2346
+ 2347 130
= 2343 2348
imp 143 1211
imp 2350 44
imp 2351 44
imp 1192 2352
imp 2353 44
* 1229 334
* 1020 339
+ 2355 2356
+ 1228 2357
+ 2358 17
* 1020 334
* 1229 339
+ 2360 2361
+ 1238 2362
+ 2363 62
= 2359 2364
+ 355 1247
+ 2366 1
+ 363 1252
+ 2368 5
= 2367 2369
imp 2370 44
imp 147 2371
imp 2372 44
imp 2373 44
imp 2365 2374
imp 2375 44
imp 2376 44
imp 145 2377
imp 2378 44
imp 2379 44
imp 323 2380
imp 2381 44
imp 2382 44
imp 315 2383
imp 2384 44
imp 2385 44
all 2386
imp 2387 44
imp 2388 44
all 2389
imp 2390 44
imp 2391 44
all 2392
imp 2393 44
imp 2394 44
all 2395
imp 2396 44
imp 2397 44
all 2398
imp 2399 44
imp 2400 44
all 2401
imp 2402 44
imp 2403 44
all 2404
imp 2405 44
imp 2406 44
all 2407
imp 2408 44
imp 314 2409
imp 298 2410
imp 283 2411
all 2412
all 2413
all 2414
imp 2415 44
imp 279 2416
imp 2417 44
imp 2418 44
imp 253 2419
imp 2420 44
imp 2421 44
all 2422
imp 2423 44
imp 2424 44
all 2425
imp 2426 44
imp 2427 44
imp 227 2428
imp 2429 44
imp 2430 44
all 2431
imp 2432 44
imp 222 2433
imp 220 2434
imp 216 2435
imp 1226 2436
imp 147 2437
imp 145 2438
all 2439
all 2440
all 2441
all 2442
imp 200 2443
all 2444
* 1020 448
* 913 451
+ 2446 2447
+ 1019 2448
+ 2449 17
* 913 448
* 1020 451
+ 2451 2452
+ 1027 2453
+ 2454 62
= 2450 2455
+ 464 1035
+ 2457 1
+ 469 1039
+ 2459 5
= 2458 2460
imp 2461 44
imp 147 2462
imp 2463 44
imp 2464 44
imp 2456 2465
imp 2466 44
imp 2467 44
imp 145 2468
imp 2469 44
imp 2470 44
imp 323 2471
imp 2472 44
imp 2473 44
imp 315 2474
imp 2475 44
imp 2476 44
all 2477
imp 2478 44
imp 2479 44
all 2480
imp 2481 44
imp 2482 44
all 2483
imp 2484 44
imp 2485 44
all 2486
imp 2487 44
imp 2488 44
all 2489
imp 2490 44
imp 2491 44
all 2492
imp 2493 44
imp 2494 44
all 2495
imp 2496 44
imp 2497 44
all 2498
imp 2499 44
imp 314 2500
imp 298 2501
imp 283 2502
all 2503
all 2504
all 2505
imp 2506 44
imp 279 2507
imp 2508 44
imp 2509 44
imp 253 2510
imp 2511 44
imp 2512 44
all 2513
imp 2514 44
imp 2515 44
all 2516
imp 2517 44
imp 2518 44
imp 227 2519
imp 2520 44
imp 2521 44
all 2522
imp 2523 44
imp 222 2524
imp 220 2525
imp 216 2526
imp 1017 2527
imp 147 2528
imp 145 2529
all 2530
all 2531
all 2532
all 2533
imp 2445 2534
imp 2354 2535
imp 2349 2536
imp 110 2537
imp 1165 2538
imp 1163 2539
all 2540
all 2541
* 149 62
= 2543 0
+ 1337 112
* 201 119
+ 2344 2546
+ 2545 2547
+ 2548 0
* 62 149
+ 2550 2543
* 201 116
+ 2552 2340
+ 2551 2553
+ 2554 130
= 2549 2555
= 135 153
imp 2557 44
all 2558
imp 2559 44
+ 1008 175
+ 2561 1
= 2562 178
imp 2563 44
all 2564
imp 2565 44
imp 174 2566
imp 1226 2567
imp 147 2568
imp 145 2569
all 2570
all 2571
all 2572
all 2573
imp 2574 44
imp 143 2575
imp 2576 44
imp 2577 44
imp 2560 2578
imp 2579 44
+ 1383 327
* 1385 334
+ 2582 2361
+ 2581 2583
+ 2584 17
+ 1391 345
* 1385 339
+ 2355 2587
+ 2586 2588
+ 2589 62
= 2585 2590
+ 1399 357
+ 355 2592
+ 2593 1
+ 1403 365
+ 363 2595
+ 2596 5
= 2594 2597
imp 2598 44
imp 147 2599
imp 2600 44
imp 2601 44
imp 2591 2602
imp 2603 44
imp 2604 44
imp 145 2605
imp 2606 44
imp 2607 44
imp 323 2608
imp 2609 44
imp 2610 44
imp 315 2611
imp 2612 44
imp 2613 44
all 2614
imp 2615 44
imp 2616 44
all 2617
imp 2618 44
imp 2619 44
all 2620
imp 2621 44
imp 2622 44
all 2623
imp 2624 44
imp 2625 44
all 2626
imp 2627 44
imp 2628 44
all 2629
imp 2630 44
imp 2631 44
all 2632
imp 2633 44
imp 2634 44
all 2635
imp 2636 44
imp 314 2637
imp 298 2638
imp 283 2639
all 2640
all 2641
all 2642
imp 2643 44
imp 279 2644
imp 2645 44
imp 2646 44
imp 253 2647
imp 2648 44
imp 2649 44
all 2650
imp 2651 44
imp 2652 44
all 2653
imp 2654 44
imp 2655 44
imp 227 2656
imp 2657 44
imp 2658 44
all 2659
imp 2660 44
imp 222 2661
imp 220 2662
imp 216 2663
imp 1382 2664
imp 147 2665
imp 145 2666
all 2667
all 2668
all 2669
all 2670
imp 200 2671
all 2672
+ 1227 361
+ 1393 2452
+ 2674 2675
+ 2676 17
+ 1237 353
+ 2446 1387
+ 2678 2679
+ 2680 62
= 2677 2681
+ 1246 337
+ 464 2683
+ 2684 1
+ 1251 331
+ 469 2686
+ 2687 5
= 2685 2688
imp 2689 44
imp 147 2690
imp 2691 44
imp 2692 44
imp 2682 2693
imp 2694 44
imp 2695 44
imp 145 2696
imp 2697 44
imp 2698 44
imp 323 2699
imp 2700 44
imp 2701 44
imp 315 2702
imp 2703 44
imp 2704 44
all 2705
imp 2706 44
imp 2707 44
all 2708
imp 2709 44
imp 2710 44
all 2711
imp 2712 44
imp 2713 44
all 2714
imp 2715 44
imp 2716 44
all 2717
imp 2718 44
imp 2719 44
all 2720
imp 2721 44
imp 2722 44
all 2723
imp 2724 44
imp 2725 44
all 2726
imp 2727 44
imp 314 2728
imp 298 2729
imp 283 2730
all 2731
all 2732
all 2733
imp 2734 44
imp 279 2735
imp 2736 44
imp 2737 44
imp 253 2738
imp 2739 44
imp 2740 44
all 2741
imp 2742 44
imp 2743 44
all 2744
imp 2745 44
imp 2746 44
imp 227 2747
imp 2748 44
imp 2749 44
all 2750
imp 2751 44
imp 222 2752
imp 220 2753
imp 216 2754
imp 1226 2755
imp 147 2756
imp 145 2757
all 2758
all 2759
all 2760
all 2761
imp 2673 2762
imp 2580 2763
imp 2556 2764
imp 110 2765
imp 2544 2766
imp 1336 2767
all 2768
all 2769
all 2770
* 761 119
+ 2552 2772
+ 113 2773
+ 2774 0
* 761 116
+ 2776 2546
+ 125 2777
+ 2778 130
= 2775 2779
imp 1382 183
imp 147 2781
imp 145 2782
all 2783
all 2784
all 2785
all 2786
imp 2787 44
imp 143 2788
imp 2789 44
imp 2790 44
imp 139 2791
imp 2792 44
* 1537 334
+ 2794 2587
+ 328 2795
+ 2796 17
* 1537 339
+ 2582 2798
+ 346 2799
+ 2800 62
= 2797 2801
imp 2802 373
imp 2803 44
imp 2804 44
imp 145 2805
imp 2806 44
imp 2807 44
imp 323 2808
imp 2809 44
imp 2810 44
imp 315 2811
imp 2812 44
imp 2813 44
all 2814
imp 2815 44
imp 2816 44
all 2817
imp 2818 44
imp 2819 44
all 2820
imp 2821 44
imp 2822 44
all 2823
imp 2824 44
imp 2825 44
all 2826
imp 2827 44
imp 2828 44
all 2829
imp 2830 44
imp 2831 44
all 2832
imp 2833 44
imp 2834 44
all 2835
imp 2836 44
imp 314 2837
imp 298 2838
imp 283 2839
all 2840
all 2841
all 2842
imp 2843 44
imp 279 2844
imp 2845 44
imp 2846 44
imp 253 2847
imp 2848 44
imp 2849 44
all 2850
imp 2851 44
imp 2852 44
all 2853
imp 2854 44
imp 2855 44
imp 227 2856
imp 2857 44
imp 2858 44
all 2859
imp 2860 44
imp 222 2861
imp 220 2862
imp 216 2863
imp 1534 2864
imp 147 2865
imp 145 2866
all 2867
all 2868
all 2869
all 2870
imp 200 2871
all 2872
+ 445 1388
+ 2874 17
+ 456 1395
+ 2876 62
= 2875 2877
imp 2878 477
imp 2879 44
imp 2880 44
imp 145 2881
imp 2882 44
imp 2883 44
imp 323 2884
imp 2885 44
imp 2886 44
imp 315 2887
imp 2888 44
imp 2889 44
all 2890
imp 2891 44
imp 2892 44
all 2893
imp 2894 44
imp 2895 44
all 2896
imp 2897 44
imp 2898 44
all 2899
imp 2900 44
imp 2901 44
all 2902
imp 2903 44
imp 2904 44
all 2905
imp 2906 44
imp 2907 44
all 2908
imp 2909 44
imp 2910 44
all 2911
imp 2912 44
imp 314 2913
imp 298 2914
imp 283 2915
all 2916
all 2917
all 2918
imp 2919 44
imp 279 2920
imp 2921 44
imp 2922 44
imp 253 2923
imp 2924 44
imp 2925 44
all 2926
imp 2927 44
imp 2928 44
all 2929
imp 2930 44
imp 2931 44
imp 227 2932
imp 2933 44
imp 2934 44
all 2935
imp 2936 44
imp 222 2937
imp 220 2938
imp 216 2939
imp 1382 2940
imp 147 2941
imp 145 2942
all 2943
all 2944
all 2945
all 2946
imp 2873 2947
imp 2793 2948
imp 2780 2949
imp 110 2950
imp 108 2951
imp 1489 2952
all 2953
all 2954
all 2955
all 2956
* 900 103
= 2958 0
* 900 119
+ 117 2960
+ 113 2961
+ 2962 0
* 900 116
+ 2964 127
+ 125 2965
+ 2966 130
= 2963 2967
+ 152 1526
+ 148 2969
+ 2970 0
+ 1530 163
+ 161 2972
+ 2973 130
= 2971 2974
imp 2975 183
imp 147 2976
imp 145 2977
all 2978
all 2979
all 2980
all 2981
imp 2982 44
imp 143 2983
imp 2984 44
imp 2985 44
imp 139 2986
imp 2987 44
+ 162 1655
+ 148 2989
+ 2990 0
+ 1659 156
+ 161 2992
+ 2993 130
= 2991 2994
* 1664 334
+ 2996 340
+ 328 2997
+ 2998 17
* 1664 339
+ 347 3000
+ 346 3001
+ 3002 62
= 2999 3003
imp 3004 373
imp 3005 44
imp 3006 44
imp 145 3007
imp 3008 44
imp 3009 44
imp 323 3010
imp 3011 44
imp 3012 44
imp 315 3013
imp 3014 44
imp 3015 44
all 3016
imp 3017 44
imp 3018 44
all 3019
imp 3020 44
imp 3021 44
all 3022
imp 3023 44
imp 3024 44
all 3025
imp 3026 44
imp 3027 44
all 3028
imp 3029 44
imp 3030 44
all 3031
imp 3032 44
imp 3033 44
all 3034
imp 3035 44
imp 3036 44
all 3037
imp 3038 44
imp 314 3039
imp 298 3040
imp 283 3041
all 3042
all 3043
all 3044
imp 3045 44
imp 279 3046
imp 3047 44
imp 3048 44
imp 253 3049
imp 3050 44
imp 3051 44
all 3052
imp 3053 44
imp 3054 44
all 3055
imp 3056 44
imp 3057 44
imp 227 3058
imp 3059 44
imp 3060 44
all 3061
imp 3062 44
imp 222 3063
imp 220 3064
imp 216 3065
imp 2995 3066
imp 147 3067
imp 145 3068
all 3069
all 3070
all 3071
all 3072
imp 200 3073
all 3074
+ 1538 452
+ 445 3076
+ 3077 17
+ 457 1544
+ 456 3079
+ 3080 62
= 3078 3081
imp 3082 477
imp 3083 44
imp 3084 44
imp 145 3085
imp 3086 44
imp 3087 44
imp 323 3088
imp 3089 44
imp 3090 44
imp 315 3091
imp 3092 44
imp 3093 44
all 3094
imp 3095 44
imp 3096 44
all 3097
imp 3098 44
imp 3099 44
all 3100
imp 3101 44
imp 3102 44
all 3103
imp 3104 44
imp 3105 44
all 3106
imp 3107 44
imp 3108 44
all 3109
imp 3110 44
imp 3111 44
all 3112
imp 3113 44
imp 3114 44
all 3115
imp 3116 44
imp 314 3117
imp 298 3118
imp 283 3119
all 3120
all 3121
all 3122
imp 3123 44
imp 279 3124
imp 3125 44
imp 3126 44
imp 253 3127
imp 3128 44
imp 3129 44
all 3130
imp 3131 44
imp 3132 44
all 3133
imp 3134 44
imp 3135 44
imp 227 3136
imp 3137 44
imp 3138 44
all 3139
imp 3140 44
imp 222 3141
imp 220 3142
imp 216 3143
imp 2975 3144
imp 147 3145
imp 145 3146
all 3147
all 3148
all 3149
all 3150
imp 3075 3151
imp 2988 3152
imp 2968 3153
imp 110 3154
imp 108 3155
imp 2959 3156
all 3157
all 3158
all 3159
all 3160
all 3161
spec 558 254 1880
spec 3162 102 3163
spec 2957 103 3164
spec 2771 106 3165
spec 2542 62 3166
spec 2338 17 3167
spec 2118 1 3168
mp 1159 3169 1879
mp 562 3170 1879
mp 145 3171 1879
mp 2059 3172 1879
mp 2048 3173 1879
mp 1970 3174 1879
intro 3175
= 7 62
imp 3177 44
all 3178
imp 3179 44
= 7 106
imp 3181 44
all 3182
imp 3183 44
imp 3184 2110
spec 3185 1 1879
= 25 62
imp 3187 44
all 3188
imp 3189 44
imp 71 1996
imp 143 3191
spec 2009 5 2010
spec 3192 17 3193
mp 200 3194 1879
= 94 211
imp 3196 44
all 3197
imp 3198 44
= 212 6
imp 3200 44
all 3201
imp 3202 44
imp 3203 71
spec 100 5 1879
spec 3204 17 3205
mp 3199 3206 1879
mp 3190 3195 3207
mp 3180 3186 3208
intro 3209
gen 3210
mp 1970 3176 3211
intro 3212
gen 3213
intro 3214
gen 3215
mp 1980 2021 3216
mp 1927 1977 3217
intro 3218
intro 3219
intro 3220
intro 3221
intro 3222
gen 3223
gen 3224
gen 3225
gen 3226
gen 3227
gen 3228
intro 3229
mp 615 1926 3230
intro 3231
intro 1879
mp 560 3232 3233
intro 3234
+ 17 130
+ 3236 1
+ 5 130
= 3237 3238
imp 3239 44
all 3240
imp 3241 44
+ 106 5
+ 3243 1
= 3244 18
imp 3245 44
all 3246
imp 3247 44
+ 106 1
= 3249 17
imp 3250 44
all 3251
imp 3252 44
imp 3248 3253
all 3254
spec 85 5 1879
spec 3255 1 3256
spec 83 130 3257
= 94 3238
imp 3259 44
all 3260
imp 3261 44
= 3237 93
imp 3263 44
all 3264
imp 3265 44
+ 62 130
+ 3267 1
= 3268 211
imp 3269 44
all 3270
imp 3271 44
= 3268 5
imp 3273 44
all 3274
imp 3275 44
imp 2006 3276
imp 3272 3277
+ 1 130
+ 106 130
+ 3280 1
= 3281 17
imp 3282 44
all 3283
imp 3284 44
= 3281 5
imp 3286 44
all 3287
imp 3288 44
imp 58 3289
imp 3285 3290
all 3291
spec 75 3238 1879
spec 3292 6 3293
spec 3278 3279 3294
= 3238 6
= 3236 1
imp 3297 3276
spec 60 3238 1879
spec 3298 6 3299
+ 130 5
= 1 93
= 93 1
= 25 37
spec 15 5 1879
spec 3304 130 3305
= 1 3236
+ 5 0
s 3308
+ 17 0
s 3310
= 3311 1971
add0 5
law 3313
refl 3309
law 3315
subst 3312 3308 5 3314 3316
addS 5 0
law 3318
subst 3297 3309 6 3317 3319
refl 3238
law 3321
subst 3307 3238 6 3320 3322
subst 3303 3238 3301 3306 3323
refl 6
law 3325
subst 3302 6 3301 3324 3326
subst 3297 3301 6 3327 3306
mp 3296 3300 3328
mp 3266 3295 3329
= 7 3238
imp 3331 44
all 3332
imp 3333 44
= 212 93
imp 3335 44
all 3336
imp 3337 44
imp 1996 2006
imp 3338 3339
= 634 17
imp 3341 44
all 3342
imp 3343 44
= 634 5
imp 3345 44
all 3346
imp 3347 44
imp 58 3348
imp 3344 3349
all 3350
spec 75 6 1879
spec 3351 1971 3352
spec 3340 3279 3353
mp 98 3354 1879
= 1971 3279
= 6 1
imp 3357 1996
spec 60 1971 1879
spec 3358 3279 3359
+ 130 1
= 1 3238
spec 15 1 1879
spec 14 130 3363
refl 3279
law 3365
subst 3362 3279 3361 3364 3366
= 3238 1
+ 1 0
s 3369
= 3309 1971
add0 1
law 3372
refl 3370
law 3374
subst 3371 3369 1 3373 3375
addS 1 0
law 3377
subst 3368 3370 1971 3376 3378
subst 3362 3279 1971 3379 3366
subst 3357 3279 3361 3364 3380
subst 3357 3361 3279 3367 3381
mp 3356 3360 3382
mp 3334 3355 3383
mp 3262 3330 3384
mp 3242 3258 3385
intro 3386
gen 3387
gen 3388
mp 101 3235 3389
intro 3390
= 1971 0
nz 1
law 3393
+ 5 1971
= 3395 3308
+ 1 6
= 3397 3369
= 6 0
imp 3398 3399
+ 1 93
= 3401 13
= 93 5
imp 3402 3403
all 3404
spec 41 1971 1879
spec 3405 0 3406
spec 3400 5 3407
+ 17 6
= 3409 1
+ 93 5
= 3411 1
= 1 3310
refl 3308
law 3414
subst 3413 3308 5 3314 3415
subst 3412 5 3308 3416 1879
+ 130 13
= 1 3411
+ 3301 1
+ 130 17
+ 3421 5
= 3422 1
+ 130 8
+ 130 18
= 3425 3361
spec 3304 1 3305
refl 3424
law 3428
subst 3426 8 13 3427 3429
+ 3421 1
+ 130 25
= 3431 3432
= 3420 3424
all 3434
spec 23 130 1879
spec 3435 5 3436
spec 3433 1 3437
subst 3423 3424 3418 3430 3438
= 3411 13
refl 7
law 3441
subst 3440 6 3301 3324 3442
subst 3412 3420 3418 3439 3443
subst 3419 7 3418 3444 3442
+ 5 3361
+ 17 3301
= 3447 1
+ 17 3361
= 3449 3432
+ 62 8
+ 5 63
= 3451 3452
all 3453
spec 29 5 1879
spec 3454 130 3455
spec 3450 1 3456
subst 3448 3424 3418 3430 3457
= 3409 25
refl 3395
law 3460
subst 3459 1971 3361 3381 3461
subst 3410 3446 3418 3458 3462
subst 3410 3418 7 3445 3463
subst 3410 7 3308 3417 3464
mp 3396 3408 3465
mp 3392 3394 3466
mp 44 1879 3467
intro 3468
gen 3469
mp 89 1879 3470
intro 3471
dne 3472
intro 3473
gen 3474
mp 92 3391 3475
intro 3476
= 3249 62
imp 3478 44
all 3479
imp 3480 44
spec 3479 1 1879
+ 63 5
= 3483 18
= 3244 63
= 3243 62
imp 3485 3486
+ 103 17
+ 3488 1
= 3489 8
= 3488 5
imp 3490 3491
all 3492
spec 35 63 1879
spec 3493 17 3494
spec 3487 5 3495
+ 3243 17
= 3497 1
+ 5 62
+ 1 3499
+ 106 17
+ 3501 5
= 1 3502
= 3502 1
+ 3499 1
+ 17 106
+ 3506 5
= 3507 1
+ 1 62
+ 5 3509
spec 3454 1 3455
spec 27 62 3511
+ 17 3243
= 3513 25
+ 1 106
= 3249 3515
spec 15 62 1879
spec 3516 1 3517
refl 3452
law 3519
subst 3514 63 3509 3518 3520
+ 3506 1
+ 17 3249
= 3522 3523
= 78 3451
all 3525
spec 23 5 1879
spec 3526 62 3527
spec 3524 1 3528
subst 3508 3452 3510 3521 3529
subst 3508 3510 3500 3512 3530
= 3502 13
spec 3516 5 3517
refl 78
law 3534
subst 3532 77 3499 3533 3535
subst 3504 3505 3500 3531 3536
subst 3503 78 3500 3537 3535
+ 3509 5
+ 5 106
+ 3540 17
= 3541 1
+ 1 77
+ 5 3501
= 3544 8
refl 3543
law 3546
subst 3545 77 3499 3533 3547
+ 3540 1
+ 5 3249
= 3549 3550
spec 23 1 1879
spec 22 62 3552
spec 3551 5 3553
subst 3542 3543 3500 3548 3554
= 3497 37
refl 3483
law 3557
subst 3556 63 3509 3518 3558
subst 3498 3539 3500 3555 3559
subst 3498 3500 78 3538 3560
subst 3498 78 18 1879 3561
mp 3484 3496 3562
mp 64 3482 3563
intro 3564
mp 3481 1879 3565
intro 3566
gen 3567
mp 81 1879 3568
intro 3569
dne 3570
intro 3571
gen 3572
gen 3573
gen 3574
mp 86 3477 3575
intro 3576
+ 103 1
= 3578 62
imp 3579 44
all 3580
imp 3581 44
+ 106 8
= 3583 17
spec 3580 8 1879
+ 103 18
= 3586 1
= 1 62
= 1 3243
refl 63
law 3590
subst 3589 63 17 1879 3591
refl 17
law 3593
subst 3588 17 63 3592 3594
= 3586 13
= 1 106
= 1 3488
refl 3243
law 3599
subst 3598 3243 62 1879 3600
refl 62
law 3602
subst 3597 62 3243 3601 3603
+ 1 3540
+ 3488 5
= 1 3606
= 3606 1
+ 17 103
+ 3609 5
= 3610 1
+ 5 3515
spec 27 106 3511
+ 103 5
+ 17 3614
= 3615 25
+ 1 103
= 3578 3617
spec 15 106 1879
spec 3618 1 3619
refl 3550
law 3621
subst 3616 3249 3515 3620 3622
+ 3609 1
+ 17 3578
= 3624 3625
spec 3526 106 3527
spec 3626 1 3627
subst 3611 3550 3612 3623 3628
subst 3611 3612 3605 3613 3629
= 3606 13
spec 3618 5 3619
refl 3244
law 3633
subst 3631 3243 3540 3632 3634
subst 3608 3549 3605 3630 3635
subst 3607 3244 3605 3636 3634
+ 106 13
+ 5 17
+ 103 3639
= 3640 1
+ 1 3243
+ 5 3488
= 3643 8
refl 3642
law 3645
subst 3644 3243 3540 3632 3646
+ 103 8
+ 5 3578
= 3648 3649
+ 102 8
+ 102 1
+ 5 3652
= 3651 3653
all 3654
spec 29 106 1879
spec 3655 1 3656
spec 3650 5 3657
subst 3641 3642 3605 3647 3658
= 3586 3578
refl 3583
law 3661
subst 3660 8 13 3427 3662
subst 3587 3638 3605 3659 3663
subst 3587 3605 3244 3637 3664
subst 3596 3243 62 3604 3665
subst 3587 63 17 3595 3666
mp 3584 3585 3667
intro 3668
mp 3582 1879 3669
intro 3670
gen 3671
mp 66 1879 3672
intro 3673
dne 3674
mp 3253 1879 3675
intro 3676
gen 3677
mp 66 1879 3678
intro 3679
dne 3680
intro 3681
intro 3682
gen 3683
gen 3684
gen 3685
mp 76 3577 3686
intro 3687
= 3308 1
spec 56 0 1879
= 3310 1
subst 3691 5 1 1879 3314
mp 3689 3690 3692
intro 3693
intro 3694
gen 3695
gen 3696
mp 61 3688 3697
intro 3698
spec 50 1 1879
spec 3 1 1879
mp 3 3700 3701
intro 3702
gen 3703
mp 53 3699 3704
intro 3705
= 3369 1
spec 45 0 1879
mp 3707 3708 3373
intro 3709
gen 3710
mp 48 3706 3711
intro 3712
= 63 25
= 62 17
imp 3714 3715
= 3249 8
= 106 5
imp 3717 3718
all 3719
spec 35 17 1879
spec 3720 5 3721
spec 3716 1 3722
= 77 1
= 3499 1
spec 14 5 3363
subst 3725 13 8 3726 1879
= 63 3509
spec 15 17 1879
spec 3728 1 3729
subst 3724 37 8 3727 3730
mp 31 3723 3731
intro 3732
gen 3733
gen 3734
gen 3735
mp 42 3713 3736
intro 3737
+ 17 1971
= 3739 3395
imp 3740 32
imp 33 3741
all 3742
= 3308 3369
imp 3744 54
ind 33
= 17 1
subst 3691 3369 1 3373 1879
subst 3747 3308 1 3748 3416
intro 3749
mp 3745 3746 3750
s 25
= 3752 9
inj 25 8
law 3754
s 77
= 3756 1
+ 62 6
= 3758 1
addS 5 1
law 3760
subst 3759 3395 9 3761 1879
= 1 3758
addS 17 1
law 3764
refl 3739
law 3766
subst 3763 3739 3752 3765 3767
subst 3757 3739 9 3762 3768
mp 3753 3755 3769
mp 31 1879 3770
intro 3771
intro 3772
gen 3773
mp 3743 3751 3774
gen 3775
gen 3776
mp 36 3738 3777
intro 3778
+ 62 18
= 3780 1
+ 221 5
= 3782 1
+ 3639 1
+ 17 62
+ 3785 1
+ 17 63
= 3786 3787
spec 3526 17 3527
spec 3788 1 3789
= 3782 13
spec 3728 5 3729
refl 19
law 3793
subst 3791 18 3639 3792 3794
subst 3783 3784 26 3790 3795
= 1 3782
+ 221 1
+ 62 25
= 3798 3799
= 3244 3583
all 3801
spec 23 17 1879
spec 3802 5 3803
spec 3800 1 3804
subst 3797 19 20 3805 3794
subst 3781 19 26 3796 3806
gen 3807
gen 3808
gen 3809
mp 30 3779 3810
intro 3811
+ 18 1971
+ 17 3395
= 3813 3814
imp 21 3815
all 3816
+ 8 0
+ 5 3369
= 3818 3819
ind 21
+ 18 0
= 3822 1
= 18 25
= 1 3308
refl 3369
law 3826
subst 3825 3369 1 3373 3827
refl 8
law 3829
subst 3824 1 3369 3828 3830
add0 8
law 3832
subst 3823 8 3819 3831 3833
mp 3820 3821 3834
+ 221 6
= 3836 1
s 19
s 3782
= 3839 1
s 20
s 3780
= 3842 1
+ 17 9
s 18
+ 62 3845
= 3846 63
= 1 3409
subst 3848 3395 9 3761 3461
refl 3844
law 3850
subst 3847 9 3395 3849 3851
= 1 3846
addS 17 8
law 3854
subst 3853 3844 3841 3855 3851
subst 3843 3844 3814 3852 3856
= 3839 1971
refl 3838
law 3859
subst 3858 19 20 1879 3860
subst 3840 3841 3814 3857 3861
addS 18 1
law 3863
subst 3837 3838 3814 3862 3864
intro 3865
gen 3866
mp 3817 3835 3867
gen 3868
gen 3869
mp 24 3812 3870
intro 3871
+ 1971 5
= 3395 3873
imp 14 3874
all 3875
= 3369 2
ind 14
+ 0 5
= 1 3879
refl 2
law 3881
subst 3880 2 1 3701 3882
subst 3689 1 2 3883 3373
mp 3877 3878 3884
= 3845 1
s 13
+ 6 17
= 1 3888
spec 11 1 1879
spec 10 5 3890
refl 3873
law 3892
subst 3889 3873 3887 3891 3893
= 3845 1971
refl 9
law 3896
subst 3895 8 13 1879 3897
subst 3886 3887 3873 3894 3898
subst 3410 9 3873 3899 3761
intro 3900
gen 3901
mp 3876 3885 3902
gen 3903
mp 16 3872 3904
intro 3905
+ 6 1971
s 3395
= 3907 3908
imp 10 3909
all 3910
+ 1971 0
= 3912 3370
ind 10
+ 6 0
= 3915 1
= 6 1971
refl 1971
law 3918
subst 3917 1 3369 3828 3919
add0 1971
law 3921
subst 3916 1971 3370 3920 3922
mp 3913 3914 3923
+ 93 6
= 3925 1
s 7
s 3411
= 3928 1
s 9
s 3845
= 3931 1971
refl 3930
law 3933
subst 3932 9 3395 3849 3934
= 3928 1971
refl 3927
law 3937
subst 3936 7 9 1879 3938
subst 3929 3930 3908 3935 3939
addS 6 1
law 3941
subst 3926 3927 3908 3940 3942
intro 3943
gen 3944
mp 3911 3924 3945
gen 3946
mp 12 3906 3947
intro 3948
+ 0 1971
= 3950 1971
imp 3 3951
all 3952
= 231 0
ind 3
add0 0
law 3956
mp 3954 3955 3957
+ 0 6
= 3959 1
s 2
s 3879
= 3962 1971
refl 3961
law 3964
subst 3963 2 1 1879 3965
addS 0 1
law 3967
subst 3960 3961 1971 3966 3968
intro 3969
gen 3970
mp 3953 3958 3971
mp 4 3949 3972"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n8)) + n11) = n7) → False)) → False) → ((∀ n11 : Nat, ((((n2 + n3) + n11) = (n7 + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False) → (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n8 * n8) + (n9 * n9)) + ((n1 * ((n10 * n10) + (n11 * n11))) + (n0 * ((n11 * n10) + (n10 * n11))))) + 0) = ((((n9 * n8) + (n8 * n9)) + ((n0 * ((n10 * n10) + (n11 * n11))) + (n1 * ((n11 * n10) + (n10 * n11))))) + (Nat.succ 0))) → (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False) → (((n8 + n9) = n7) → ((∀ n12 : Nat, (((((∀ n13 : Nat, (((n12 + n13) = (n8 + n9)) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n15) = (Nat.succ ((Nat.succ n12) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n12) * n14))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n12) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + n17)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((n16 = ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) → ((((n17 = ((((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24)) * ((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24))) + (((n22 + n23) * (n22 + n23)) + n22))) → (((((n22 * n23) = 0) → ((((((((n18 * n2) + (n19 * n3)) + ((n0 * ((n20 * n4) + (n21 * n5))) + (n1 * ((n21 * n4) + (n20 * n5))))) + n23) = ((((n19 * n2) + (n18 * n3)) + ((n1 * ((n20 * n4) + (n21 * n5))) + (n0 * ((n21 * n4) + (n20 * n5))))) + n22)) → (((((n24 * n25) = 0) → ((((((n18 * n4) + (n19 * n5)) + ((n20 * n2) + (n21 * n3))) + n25) = ((((n19 * n4) + (n18 * n5)) + ((n21 * n2) + (n20 * n3))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False) → (((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False) → (((n7 + n8) = n6) → ((∀ n11 : Nat, (((((∀ n12 : Nat, (((n11 + n12) = (n7 + n8)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n14) = (Nat.succ ((Nat.succ n11) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n11) * n13))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n11) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, (((n9 + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((n10 + n11) = (n6 + n7)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n13) = (Nat.succ ((Nat.succ n10) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n7 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n7) = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n8)) + n11) = n7)) → (∃ n11 : Nat, (((n2 + n3) + n11) = (n7 + n8))))))))))))) → ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n6)) → (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n8 * n8) + (n9 * n9)) + ((n1 * ((n10 * n10) + (n11 * n11))) + (n0 * ((n11 * n10) + (n10 * n11))))) + 0) = ((((n9 * n8) + (n8 * n9)) + ((n0 * ((n10 * n10) + (n11 * n11))) + (n1 * ((n11 * n10) + (n10 * n11))))) + (Nat.succ 0))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → ((∃ n12 : Nat, ((n11 + n12) = n10)) → (((n8 + n9) = n7) → (∃ n12 : Nat, ((∃ n13 : Nat, ((n12 + n13) = (n8 + n9))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n15 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n15) = (Nat.succ ((Nat.succ n12) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n12) * n14))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n12)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + n17)))) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, ((n16 = ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) ∧ ((n17 = ((((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24)) * ((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24))) + (((n22 + n23) * (n22 + n23)) + n22))) ∧ (((n22 * n23) = 0) ∧ ((((((n18 * n2) + (n19 * n3)) + ((n0 * ((n20 * n4) + (n21 * n5))) + (n1 * ((n21 * n4) + (n20 * n5))))) + n23) = ((((n19 * n2) + (n18 * n3)) + ((n1 * ((n20 * n4) + (n21 * n5))) + (n0 * ((n21 * n4) + (n20 * n5))))) + n22)) ∧ (((n24 * n25) = 0) ∧ (((((n18 * n4) + (n19 * n5)) + ((n20 * n2) + (n21 * n3))) + n25) = ((((n19 * n4) + (n18 * n5)) + ((n21 * n2) + (n20 * n3))) + n24))))))))))))))))))))))))))))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)) → ((∃ n11 : Nat, ((n10 + n11) = n9)) → (((n7 + n8) = n6) → (∃ n11 : Nat, ((∃ n12 : Nat, ((n11 + n12) = (n7 + n8))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n14) = (Nat.succ ((Nat.succ n11) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n11) * n13))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n11)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → ((∃ n10 : Nat, ((n9 + n10) = n8)) → (∃ n10 : Nat, ((∃ n11 : Nat, ((n10 + n11) = (n6 + n7))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n13) = (Nat.succ ((Nat.succ n10) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))))))))))))))) :=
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
