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
s 54
+ 120 37
= 121 51
imp 122 40
all 123
imp 124 40
+ 6 9
* 90 126
+ 127 37
+ 51 54
+ 1 5
* 129 130
= 128 131
imp 132 40
all 133
imp 134 40
imp 125 135
imp 86 136
imp 119 137
imp 56 138
imp 53 139
imp 108 140
imp 34 141
imp 12 142
imp 8 143
imp 4 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153
all 154
* 50 9
* 10 6
+ 156 157
* 54 1
* 51 5
+ 159 160
+ 158 161
+ 162 37
* 50 6
+ 20 164
* 51 1
* 54 5
+ 166 167
+ 165 168
= 163 169
imp 170 40
all 171
imp 172 40
imp 125 173
imp 86 174
imp 119 175
imp 56 176
imp 53 177
imp 108 178
imp 34 179
imp 12 180
imp 8 181
imp 4 182
all 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
imp 193 40
imp 155 194
imp 195 40"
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
imp 191 363
all 495
all 496
imp 177 89
imp 498 195
all 499
all 500
s 264
+ 502 1
* 6 6
= 503 504
imp 505 89
all 506
imp 507 89
all 508
* 127 322
+ 51 510
= 321 511
* 127 265
+ 51 513
= 264 514
+ 329 1
* 5 127
= 516 517
imp 518 89
all 519
imp 520 89
imp 121 521
imp 515 522
imp 512 523
all 524
all 525
all 526
all 527
all 528
s 133
+ 530 1
= 531 135
imp 532 89
all 533
imp 534 89
imp 108 535
imp 391 536
all 537
all 538
all 539
all 540
= 392 218
imp 542 89
all 543
imp 544 89
= 128 17
imp 546 89
all 547
imp 548 89
imp 549 121
imp 515 550
imp 512 551
imp 545 552
all 553
all 554
all 555
all 556
all 557
* 453 451
= 559 0
* 234 236
= 561 0
* 234 234
* 236 236
+ 563 564
* 218 218
* 127 127
+ 566 567
* 451 568
* 127 218
+ 570 425
* 453 571
+ 569 572
+ 565 573
+ 574 0
* 236 234
+ 576 561
* 453 568
* 451 571
+ 578 579
+ 577 580
+ 581 51
= 575 582
+ 51 234
s 584
+ 585 1
= 586 451
imp 587 89
all 588
imp 589 89
v n12
* 591 266
v n13
* 593 268
+ 592 594
+ 323 595
+ 596 0
* 593 266
* 591 268
+ 598 599
+ 330 600
+ 601 51
= 597 602
v n11
+ 591 604
+ 605 1
= 606 220
imp 607 89
all 608
imp 609 89
imp 433 610
imp 603 611
imp 263 612
imp 320 613
all 614
all 615
all 616
all 617
imp 618 89
imp 439 619
imp 620 89
imp 621 89
imp 590 622
imp 623 89
imp 624 473
imp 583 625
imp 426 626
imp 562 627
imp 560 628
all 629
all 630
all 631
all 632
all 633
all 634
all 635
all 636
all 637
all 638
+ 237 1
= 640 18
imp 641 89
all 642
imp 643 89
imp 363 644
imp 433 645
imp 463 646
imp 263 647
imp 320 648
imp 624 649
imp 583 650
imp 426 651
imp 562 652
imp 560 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
* 220 237
+ 665 1
* 18 464
= 666 667
imp 668 89
all 669
imp 670 89
imp 363 671
imp 433 672
imp 463 673
imp 263 674
imp 320 675
imp 624 676
imp 583 677
imp 426 678
imp 562 679
imp 560 680
all 681
all 682
all 683
all 684
all 685
all 686
all 687
all 688
all 689
all 690
s 112
+ 692 1
= 693 127
imp 694 89
all 695
imp 696 89
imp 483 697
imp 336 698
imp 263 699
imp 320 700
imp 426 701
all 702
all 703
all 704
all 705
all 706
all 707
* 112 218
* 127 236
+ 709 710
* 5 451
* 17 234
+ 712 713
+ 711 714
+ 715 1
* 112 236
+ 570 717
* 17 451
* 5 234
+ 719 720
+ 718 721
= 716 722
imp 723 89
all 724
imp 725 89
imp 363 726
imp 433 727
imp 463 728
imp 263 729
imp 320 730
imp 624 731
imp 583 732
imp 426 733
imp 562 734
imp 560 735
all 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
all 744
all 745
hyp
mp 691 747 747
mp 746 748 747
intro 749
intro 750
s 453
+ 752 1
v n10
= 753 754
imp 755 89
all 756
imp 757 89
s 234
+ 759 1
= 760 451
imp 761 89
all 762
imp 763 89
= 451 0
= 236 0
= 127 0
= 17 0
= 666 722
imp 769 89
all 770
imp 771 89
= 716 665
imp 773 89
all 774
imp 775 89
* 218 234
+ 710 777
* 17 453
* 112 451
+ 779 780
+ 778 781
+ 782 1
+ 218 127
+ 234 236
* 784 785
= 783 786
imp 787 89
all 788
imp 789 89
+ 786 1
= 791 5
imp 792 89
all 793
imp 794 89
= 783 5
imp 796 89
all 797
imp 798 89
imp 795 799
imp 790 800
* 112 127
* 17 218
+ 802 803
* 1 236
+ 720 805
+ 804 806
* 236 451
+ 777 808
* 112 754
* 127 453
+ 810 811
+ 809 812
+ 813 1
= 814 17
imp 815 89
all 816
imp 817 89
= 814 5
imp 819 89
all 820
imp 821 89
imp 108 822
imp 818 823
all 824
* 337 784
* 17 127
+ 827 709
* 1 234
* 5 236
+ 829 830
+ 828 831
spec 125 832 747
spec 825 826 833
spec 801 807 834
= 832 826
= 715 1
imp 837 799
spec 110 832 747
spec 838 826 839
+ 712 70
+ 711 841
= 842 665
= 1 234
refl 236
law 845
subst 844 236 0 747 846
+ 284 710
* 17 0
+ 712 849
+ 848 850
+ 236 1
* 220 852
= 851 853
= 1 218
refl 127
law 856
subst 855 127 0 747 857
* 1 0
+ 859 710
+ 860 850
+ 236 0
* 128 862
= 861 863
= 1 112
refl 17
law 866
subst 865 17 0 747 867
* 0 0
+ 869 710
* 1 451
+ 871 849
+ 870 872
+ 127 0
* 874 862
= 873 875
= 1 5
refl 1
law 878
subst 877 1 0 747 879
* 0 451
+ 881 849
+ 870 882
= 883 1
+ 112 0
+ 218 0
* 885 886
= 1 875
= 875 1
* 112 886
* 127 862
= 891 282
add0 218
law 893
refl 890
law 895
subst 892 886 218 894 896
* 1 862
= 875 898
add0 112
law 900
refl 887
law 902
subst 899 885 112 901 903
subst 889 890 709 897 904
subst 888 887 709 905 903
+ 709 0
add0 709
law 908
* 0 234
* 5 0
+ 910 911
+ 709 912
+ 710 882
+ 710 1
= 914 915
= 882 1
+ 0 0
add0 0
law 919
+ 0 911
+ 0 849
= 922 2
mul0 5
law 924
refl 921
law 926
subst 923 911 0 925 927
+ 1 849
= 882 929
spec 49 234 747
refl 912
law 932
subst 930 910 0 931 933
subst 917 921 918 928 934
subst 917 918 0 920 935
refl 913
law 937
subst 916 912 0 936 938
+ 1 882
= 883 940
+ 869 709
= 870 1
+ 0 709
spec 3 709 747
+ 1 710
= 870 946
mul0 0
law 948
refl 942
law 950
subst 947 869 0 949 951
subst 943 944 709 945 952
+ 942 912
refl 954
law 955
subst 941 942 709 953 956
subst 884 913 907 939 957
subst 884 907 709 909 958
subst 884 709 887 906 959
subst 876 0 1 880 960
subst 864 0 17 868 961
subst 854 0 127 858 962
subst 843 0 236 847 963
mp 836 840 964
mp 776 835 965
+ 667 1
= 967 722
imp 968 89
all 969
imp 970 89
+ 453 451
* 337 972
= 791 973
imp 974 89
all 975
imp 976 89
+ 973 1
= 978 5
imp 979 89
all 980
imp 981 89
imp 982 795
imp 977 983
* 237 464
+ 985 1
= 986 17
imp 987 89
all 988
imp 989 89
= 986 5
imp 991 89
all 992
imp 993 89
imp 108 994
imp 990 995
all 996
* 8 785
spec 125 826 747
spec 997 998 999
spec 984 807 1000
* 754 453
= 1002 0
* 451 234
= 1004 0
* 236 218
= 1006 0
* 451 451
+ 1008 563
+ 564 566
* 453 1010
* 218 236
+ 1012 1006
* 754 1013
+ 1011 1014
+ 1009 1015
+ 1016 0
* 234 451
+ 1018 1004
* 754 1010
* 453 1013
+ 1020 1021
+ 1019 1022
+ 1023 51
= 1017 1024
+ 51 451
s 1026
+ 1027 1
= 1028 453
imp 1029 89
all 1030
imp 1031 89
s 236
+ 1033 1
= 1034 234
imp 1035 89
all 1036
imp 1037 89
v n14
* 1039 268
+ 598 1040
+ 323 1041
+ 1042 0
* 1039 266
+ 1044 594
+ 330 1045
+ 1046 51
= 1043 1047
+ 593 591
+ 1049 1
= 1050 220
imp 1051 89
all 1052
imp 1053 89
imp 433 1054
imp 1048 1055
imp 263 1056
imp 320 1057
all 1058
all 1059
all 1060
all 1061
imp 1062 89
imp 1038 1063
imp 1064 89
imp 1065 89
imp 1032 1066
imp 1067 89
* 127 112
= 1069 0
= 70 0
+ 567 321
+ 322 265
* 453 1073
* 1 17
+ 1075 70
* 754 1076
+ 1074 1077
+ 1072 1078
+ 1079 0
+ 802 1069
* 754 1073
* 453 1076
+ 1082 1083
+ 1081 1084
+ 1085 51
= 1080 1086
+ 51 127
s 1088
+ 1089 1
= 1090 218
imp 1091 89
all 1092
imp 1093 89
= 7 112
imp 1095 89
all 1096
imp 1097 89
* 135 972
= 791 1099
imp 1100 89
all 1101
imp 1102 89
imp 1098 1103
imp 1094 1104
imp 1087 1105
imp 1071 1106
imp 1070 1107
imp 1068 1108
imp 1025 1109
imp 1007 1110
imp 1005 1111
imp 1003 1112
* 604 754
= 1114 0
* 453 453
+ 1116 1008
* 754 565
* 604 577
+ 1118 1119
+ 1117 1120
+ 1121 0
* 451 453
+ 1123 559
* 604 565
* 754 577
+ 1125 1126
+ 1124 1127
+ 1128 51
= 1122 1129
+ 51 453
s 1131
+ 1132 1
= 1133 754
imp 1134 89
all 1135
imp 1136 89
v n15
* 1138 268
+ 1044 1139
+ 323 1140
+ 1141 0
* 1138 266
+ 1143 1040
+ 330 1144
+ 1145 51
= 1142 1146
+ 1039 593
+ 1148 1
= 1149 220
imp 1150 89
all 1151
imp 1152 89
imp 433 1153
imp 1147 1154
imp 263 1155
imp 320 1156
all 1157
all 1158
all 1159
all 1160
imp 1161 89
imp 764 1162
imp 1163 89
imp 1164 89
imp 1137 1165
imp 1166 89
* 754 266
* 604 268
+ 1168 1169
+ 568 1170
+ 1171 0
* 604 266
* 754 268
+ 1173 1174
+ 571 1175
+ 1176 51
= 1172 1177
+ 51 218
s 1179
+ 1180 1
= 1181 236
imp 1182 89
all 1183
imp 1184 89
+ 754 453
* 18 1186
= 986 1187
imp 1188 89
all 1189
imp 1190 89
imp 363 1191
imp 1185 1192
imp 1178 1193
imp 263 1194
imp 426 1195
imp 1167 1196
imp 1130 1197
imp 562 1198
imp 560 1199
imp 1115 1200
all 1201
* 591 604
= 1203 0
* 754 754
+ 1205 1116
* 604 1009
* 591 1019
+ 1207 1208
+ 1206 1209
+ 1210 0
* 453 754
+ 1212 1002
* 591 1009
* 604 1019
+ 1214 1215
+ 1213 1216
+ 1217 51
= 1211 1218
+ 51 754
s 1220
+ 1221 1
= 1222 604
imp 1223 89
all 1224
imp 1225 89
s 451
+ 1227 1
= 1228 453
imp 1229 89
all 1230
imp 1231 89
v n16
* 1233 268
+ 1143 1234
+ 323 1235
+ 1236 0
* 1233 266
+ 1238 1139
+ 330 1239
+ 1240 51
= 1237 1241
+ 1138 1039
+ 1243 1
= 1244 220
imp 1245 89
all 1246
imp 1247 89
imp 433 1248
imp 1242 1249
imp 263 1250
imp 320 1251
all 1252
all 1253
all 1254
all 1255
imp 1256 89
imp 1232 1257
imp 1258 89
imp 1259 89
imp 1226 1260
imp 1261 89
= 301 0
+ 564 322
+ 1173 599
+ 1264 1265
+ 1266 0
* 17 236
+ 1268 301
+ 592 1169
+ 1269 1270
+ 1271 51
= 1267 1272
= 429 234
imp 1274 89
all 1275
imp 1276 89
* 239 972
+ 1278 1
+ 604 754
* 18 1280
= 1279 1281
imp 1282 89
all 1283
imp 1284 89
imp 363 1285
imp 1277 1286
imp 1273 1287
imp 263 1288
imp 1263 1289
imp 1262 1290
imp 1219 1291
imp 1005 1292
imp 1003 1293
imp 1204 1294
all 1295
all 1296
* 593 591
= 1298 0
* 604 604
+ 1300 1205
* 591 1117
* 593 1124
+ 1302 1303
+ 1301 1304
+ 1305 0
* 754 604
+ 1307 1114
* 593 1117
* 591 1124
+ 1309 1310
+ 1308 1311
+ 1312 51
= 1306 1313
+ 51 604
s 1315
+ 1316 1
= 1317 591
imp 1318 89
all 1319
imp 1320 89
v n17
* 1322 268
+ 1238 1323
+ 323 1324
+ 1325 0
* 1322 266
+ 1327 1234
+ 330 1328
+ 1329 51
= 1326 1330
+ 1233 1138
+ 1332 1
= 1333 220
imp 1334 89
all 1335
imp 1336 89
imp 433 1337
imp 1331 1338
imp 263 1339
imp 320 1340
all 1341
all 1342
all 1343
all 1344
imp 1345 89
imp 758 1346
imp 1347 89
imp 1348 89
imp 1321 1349
imp 1350 89
* 220 1186
+ 1352 1
* 18 605
= 1353 1354
imp 1355 89
all 1356
imp 1357 89
imp 363 1358
imp 433 1359
imp 603 1360
imp 263 1361
imp 320 1362
imp 1351 1363
imp 1314 1364
imp 560 1365
imp 1115 1366
imp 1299 1367
all 1368
all 1369
all 1370
* 1039 593
= 1372 0
* 754 127
= 1374 0
* 591 591
+ 1376 1300
+ 1205 567
* 593 1378
* 127 754
+ 1380 1374
* 1039 1381
+ 1379 1382
+ 1377 1383
+ 1384 0
* 604 591
+ 1386 1203
* 1039 1378
* 593 1381
+ 1388 1389
+ 1387 1390
+ 1391 51
= 1385 1392
+ 51 591
s 1394
+ 1395 1
= 1396 593
imp 1397 89
all 1398
imp 1399 89
= 435 604
imp 1401 89
all 1402
imp 1403 89
v n18
* 1405 268
+ 1327 1406
+ 323 1407
+ 1408 0
* 1405 266
+ 1410 1323
+ 330 1411
+ 1412 51
= 1409 1413
+ 1322 1233
+ 1415 1
= 1416 220
imp 1417 89
all 1418
imp 1419 89
imp 433 1420
imp 1414 1421
imp 263 1422
imp 320 1423
all 1424
all 1425
all 1426
all 1427
imp 1428 89
imp 1404 1429
imp 1430 89
imp 1431 89
imp 1400 1432
imp 1433 89
+ 604 218
* 220 1435
+ 1436 1
* 18 1049
= 1437 1438
imp 1439 89
all 1440
imp 1441 89
imp 363 1442
imp 433 1443
imp 1048 1444
imp 263 1445
imp 320 1446
imp 1434 1447
imp 1393 1448
imp 1375 1449
imp 1204 1450
imp 1373 1451
all 1452
all 1453
all 1454
all 1455
* 1138 1039
= 1457 0
* 593 593
+ 1459 1376
* 1039 568
* 1138 571
+ 1461 1462
+ 1460 1463
+ 1464 0
* 591 593
+ 1466 1298
* 1138 568
* 1039 571
+ 1468 1469
+ 1467 1470
+ 1471 51
= 1465 1472
+ 51 593
s 1474
+ 1475 1
= 1476 1039
imp 1477 89
all 1478
imp 1479 89
v n19
* 1481 268
+ 1410 1482
+ 323 1483
+ 1484 0
* 1481 266
+ 1486 1406
+ 330 1487
+ 1488 51
= 1485 1489
+ 1405 1322
+ 1491 1
= 1492 220
imp 1493 89
all 1494
imp 1495 89
imp 433 1496
imp 1490 1497
imp 263 1498
imp 320 1499
all 1500
all 1501
all 1502
all 1503
imp 1504 89
imp 439 1505
imp 1506 89
imp 1507 89
imp 1480 1508
imp 1509 89
* 18 1148
= 666 1511
imp 1512 89
all 1513
imp 1514 89
imp 363 1515
imp 433 1516
imp 1147 1517
imp 263 1518
imp 320 1519
imp 1510 1520
imp 1473 1521
imp 426 1522
imp 1299 1523
imp 1458 1524
all 1525
all 1526
all 1527
all 1528
all 1529
* 1233 1138
= 1531 0
* 1039 236
= 1533 0
* 1039 1039
+ 1535 564
* 1233 571
+ 1468 1537
+ 1536 1538
+ 1539 0
* 236 1039
+ 1541 1533
* 1233 568
+ 1543 1462
+ 1542 1544
+ 1545 51
= 1540 1546
= 586 1138
imp 1548 89
all 1549
imp 1550 89
v n20
* 1552 268
+ 1486 1553
+ 323 1554
+ 1555 0
* 1552 266
+ 1557 1482
+ 330 1558
+ 1559 51
= 1556 1560
+ 1481 604
+ 1562 1
= 1563 220
imp 1564 89
all 1565
imp 1566 89
imp 433 1567
imp 1561 1568
imp 263 1569
imp 320 1570
all 1571
all 1572
all 1573
all 1574
imp 1575 89
imp 439 1576
imp 1577 89
imp 1578 89
imp 1551 1579
imp 1580 89
+ 1138 234
* 18 1582
= 666 1583
imp 1584 89
all 1585
imp 1586 89
imp 363 1587
imp 433 1588
imp 1242 1589
imp 263 1590
imp 320 1591
imp 1581 1592
imp 1547 1593
imp 426 1594
imp 1534 1595
imp 1532 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
* 1322 1233
= 1604 0
* 1322 571
+ 1543 1606
+ 565 1607
+ 1608 0
* 1322 568
+ 1610 1537
+ 577 1611
+ 1612 51
= 1609 1613
v n21
* 1615 268
+ 1557 1616
+ 323 1617
+ 1618 0
* 1615 266
+ 1620 1553
+ 330 1621
+ 1622 51
= 1619 1623
imp 1624 611
imp 263 1625
imp 320 1626
all 1627
all 1628
all 1629
all 1630
imp 1631 89
imp 439 1632
imp 1633 89
imp 1634 89
imp 590 1635
imp 1636 89
imp 1331 673
imp 263 1638
imp 320 1639
imp 1637 1640
imp 1614 1641
imp 426 1642
imp 562 1643
imp 1605 1644
all 1645
all 1646
all 1647
all 1648
all 1649
all 1650
all 1651
* 1405 451
= 1653 0
* 1405 571
+ 569 1655
+ 565 1656
+ 1657 0
* 1405 568
+ 1659 579
+ 577 1660
+ 1661 51
= 1658 1662
v n22
* 1664 268
+ 592 1665
+ 323 1666
+ 1667 0
* 1664 266
+ 1669 599
+ 330 1670
+ 1671 51
= 1668 1672
imp 1673 611
imp 263 1674
imp 320 1675
all 1676
all 1677
all 1678
all 1679
imp 1680 89
imp 439 1681
imp 1682 89
imp 1683 89
imp 590 1684
imp 1685 89
+ 452 1406
+ 323 1687
+ 1688 0
+ 1410 459
+ 330 1690
+ 1691 51
= 1689 1692
imp 1693 673
imp 263 1694
imp 320 1695
imp 1686 1696
imp 1663 1697
imp 426 1698
imp 562 1699
imp 1654 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
spec 690 453 747
spec 1709 451 1710
spec 1652 234 1711
spec 1603 236 1712
spec 1530 218 1713
spec 1456 127 1714
spec 1371 112 1715
spec 1297 17 1716
spec 1202 5 1717
spec 1113 1 1718
mp 560 1719 747
mp 562 1720 747
mp 426 1721 747
mp 583 1722 747
mp 624 1723 747
mp 320 1724 747
mp 263 1725 747
mp 463 1726 747
mp 433 1727 747
mp 363 1728 747
mp 671 1001 1729
= 998 807
= 667 1
imp 1732 982
spec 110 998 747
spec 1733 807 1734
+ 451 1
* 18 1736
+ 719 59
+ 718 1738
= 1737 1739
+ 451 0
* 18 1741
+ 282 717
+ 719 911
+ 1743 1744
= 1742 1745
* 127 0
+ 1747 805
+ 1748 1744
= 1742 1749
* 25 1741
* 0 236
+ 1747 1752
+ 719 859
+ 1753 1754
= 1751 1755
+ 17 0
* 1757 1741
= 1758 1
* 112 0
* 0 218
+ 1760 1761
+ 720 869
+ 1762 1763
+ 719 869
+ 1753 1765
= 1 1766
= 1766 1
+ 0 720
spec 3 720 747
+ 0 1763
+ 0 1765
= 1772 2
= 1765 1
+ 720 0
add0 720
law 1776
+ 719 1
= 1765 1778
refl 1763
law 1780
subst 1779 869 0 949 1781
subst 1774 1775 720 1777 1782
refl 1771
law 1784
subst 1773 1763 720 1783 1785
+ 1 1765
= 1766 1787
= 1753 1
+ 0 1761
+ 0 1752
= 1791 2
spec 49 218 747
refl 1790
law 1794
subst 1792 1761 0 1793 1795
+ 1 1752
= 1753 1797
mul0 112
law 1799
refl 1762
law 1801
subst 1798 1760 0 1800 1802
subst 1789 1790 918 1796 1803
subst 1789 918 0 920 1804
refl 1764
law 1806
subst 1788 1762 0 1805 1807
subst 1768 1771 1769 1786 1808
subst 1768 1769 720 1770 1809
subst 1767 1764 720 1810 1807
+ 234 0
* 5 1812
* 17 1741
= 1814 70
add0 234
law 1816
refl 1813
law 1818
subst 1815 1812 234 1817 1819
* 1 1741
= 1758 1821
+ 5 0
add0 5
law 1824
* 1823 1812
refl 1826
law 1827
subst 1822 1823 5 1825 1828
subst 1759 1813 720 1820 1829
subst 1759 720 1764 1811 1830
subst 1756 0 1 880 1831
subst 1750 0 17 868 1832
subst 1746 0 127 858 1833
subst 1740 0 236 847 1834
mp 1731 1735 1835
mp 971 1730 1836
mp 772 966 1837
intro 1838
imp 1098 182
imp 1071 1840
spec 374 5 747
spec 1841 1 1842
mp 263 1843 747
mp 363 1844 747
mp 182 1839 1845
intro 1846
= 282 0
= 7 218
imp 1849 89
all 1850
imp 1851 89
imp 1852 182
imp 1848 1853
spec 374 112 747
spec 1854 17 1855
mp 320 1856 747
mp 697 1857 747
mp 768 1847 1858
intro 1859
* 236 1
= 1861 0
= 7 234
imp 1863 89
all 1864
imp 1865 89
imp 1866 182
imp 1862 1867
spec 374 218 747
spec 1868 127 1869
mp 426 1870 747
mp 439 1871 747
mp 767 1860 1872
intro 1873
* 451 1
= 1875 0
= 7 453
imp 1877 89
all 1878
imp 1879 89
imp 1880 182
imp 1876 1881
spec 374 234 747
spec 1882 236 1883
mp 562 1884 747
mp 764 1885 747
mp 766 1874 1886
intro 1887
* 754 1
= 1889 0
= 7 604
imp 1891 89
all 1892
imp 1893 89
imp 1894 182
imp 1890 1895
spec 374 453 747
spec 1896 451 1897
mp 560 1898 747
mp 758 1899 747
mp 765 1888 1900
intro 1901
mp 621 747 747
intro 1903
intro 1904
mp 623 747 1905
intro 1906
dne 1907
mp 439 747 747
intro 1909
intro 1910
mp 620 1908 1911
intro 1912
dne 1913
mp 439 1902 1914
intro 1915
= 355 218
imp 1917 89
all 1918
imp 1919 89
imp 1920 1852
spec 365 112 747
spec 1921 17 1922
mp 433 1923 747
mp 697 1916 1924
intro 1925
+ 564 265
* 453 1927
+ 805 1861
* 754 1929
+ 1928 1930
+ 1009 1931
+ 1932 0
* 754 1927
* 453 1929
+ 1934 1935
+ 1019 1936
+ 1937 51
= 1933 1938
imp 1866 1063
imp 1940 89
imp 1941 89
imp 1032 1942
imp 1943 89
imp 1944 1232
imp 1939 1945
imp 1862 1946
imp 1005 1947
imp 1003 1948
+ 1117 1170
+ 1950 0
+ 1124 1175
+ 1952 51
= 1951 1953
imp 363 1162
imp 1955 89
imp 1956 89
imp 1137 1957
imp 1958 89
imp 1959 758
imp 1954 1960
imp 263 1961
imp 560 1962
imp 1115 1963
all 1964
* 754 17
= 1966 0
+ 1205 322
+ 1968 1265
+ 1969 0
* 17 754
+ 1971 1966
+ 1972 1270
+ 1973 51
= 1970 1974
= 429 604
imp 1976 89
all 1977
imp 1978 89
+ 1582 1
= 1980 220
imp 1981 89
all 1982
imp 1983 89
imp 433 1984
imp 1242 1985
imp 263 1986
imp 320 1987
all 1988
all 1989
all 1990
all 1991
imp 1992 89
imp 363 1993
imp 1994 89
imp 1995 89
imp 1979 1996
imp 1997 89
= 693 604
imp 1999 89
all 2000
imp 2001 89
imp 1998 2002
imp 1975 2003
imp 263 2004
imp 1967 2005
imp 1204 2006
all 2007
all 2008
imp 1331 470
imp 263 2010
imp 320 2011
all 2012
all 2013
all 2014
all 2015
imp 2016 89
imp 363 2017
imp 2018 89
imp 2019 89
imp 433 2020
imp 2021 89
imp 2022 697
imp 603 2023
imp 263 2024
imp 320 2025
imp 1299 2026
all 2027
all 2028
all 2029
* 1039 127
= 2031 0
+ 324 1040
+ 323 2033
+ 2034 0
+ 1044 332
+ 330 2036
+ 2037 51
= 2035 2038
imp 1693 470
imp 263 2040
imp 320 2041
all 2042
all 2043
all 2044
all 2045
imp 2046 89
imp 363 2047
imp 2048 89
imp 2049 89
imp 433 2050
imp 2051 89
imp 2052 697
imp 2039 2053
imp 263 2054
imp 320 2055
imp 2032 2056
all 2057
all 2058
all 2059
all 2060
spec 707 453 747
spec 2061 451 2062
spec 2030 234 2063
spec 2009 236 2064
spec 1965 218 2065
spec 1949 127 2066
mp 560 2067 747
mp 562 2068 747
mp 426 2069 747
mp 583 2070 747
mp 624 2071 747
mp 764 1926 2072
intro 2073
s 754
+ 2075 1
= 2076 604
imp 2077 89
all 2078
imp 2079 89
imp 1944 2080
imp 1939 2081
imp 1862 2082
imp 1005 2083
imp 1003 2084
s 604
+ 2086 1
= 2087 591
imp 2088 89
all 2089
imp 2090 89
imp 1959 2091
imp 1954 2092
imp 263 2093
imp 560 2094
imp 1115 2095
all 2096
s 591
+ 2098 1
= 2099 593
imp 2100 89
all 2101
imp 2102 89
imp 1998 2103
imp 1975 2104
imp 263 2105
imp 1967 2106
imp 1204 2107
all 2108
all 2109
s 593
+ 2111 1
= 2112 1039
imp 2113 89
all 2114
imp 2115 89
imp 2022 2116
imp 603 2117
imp 263 2118
imp 320 2119
imp 1299 2120
all 2121
all 2122
all 2123
= 435 1138
imp 2125 89
all 2126
imp 2127 89
imp 2052 2128
imp 2039 2129
imp 263 2130
imp 320 2131
imp 2032 2132
all 2133
all 2134
all 2135
all 2136
spec 493 453 747
spec 2137 451 2138
spec 2124 234 2139
spec 2110 236 2140
spec 2097 218 2141
spec 2085 127 2142
mp 560 2143 747
mp 562 2144 747
mp 426 2145 747
mp 583 2146 747
mp 624 2147 747
mp 758 2074 2148
intro 2149
intro 2150
intro 2151
intro 2152
intro 2153
intro 2154
intro 2155
intro 2156
intro 2157
intro 2158
gen 2159
gen 2160
gen 2161
gen 2162
gen 2163
gen 2164
gen 2165
gen 2166
gen 2167
gen 2168
mp 746 751 2169
intro 2170
intro 1924
mp 477 747 747
intro 2173
intro 2174
mp 479 747 2175
intro 2176
dne 2177
mp 477 2172 2178
intro 2179
mp 363 747 747
intro 2181
intro 2182
mp 479 747 2183
intro 2184
dne 2185
mp 363 2180 2186
intro 2187
mp 480 747 747
intro 2189
intro 2190
mp 482 747 2191
intro 2192
dne 2193
mp 480 2188 2194
intro 2195
mp 433 747 747
intro 2197
intro 2198
mp 482 747 2199
intro 2200
dne 2201
mp 433 2196 2202
intro 2203
mp 483 2204 747
intro 2205
intro 2206
intro 2207
intro 2208
intro 2209
gen 2210
gen 2211
gen 2212
gen 2213
gen 2214
gen 2215
mp 708 2171 2216
intro 2217
* 785 785
* 784 784
* 451 2220
+ 2219 2221
* 453 2220
+ 51 2223
= 2222 2224
* 451 269
+ 338 2226
* 453 269
+ 51 2228
= 2227 2229
= 2219 2224
= 338 2229
* 464 464
* 237 237
* 754 2234
+ 51 2235
= 2233 2236
* 220 220
* 754 265
+ 51 2239
= 2238 2240
+ 785 1
= 2242 5
imp 2243 89
all 2244
imp 2245 89
* 5 972
= 791 2247
imp 2248 89
all 2249
imp 2250 89
imp 2246 2251
imp 2241 2252
imp 2237 2253
* 972 972
* 604 2219
+ 51 2256
= 2255 2257
* 604 265
+ 51 2259
= 264 2260
= 465 5
imp 2262 89
all 2263
imp 2264 89
* 17 464
+ 2266 1
* 5 1186
= 2267 2268
imp 2269 89
all 2270
imp 2271 89
imp 2265 2272
imp 2261 2273
imp 2258 2274
all 2275
* 1186 1186
* 591 322
+ 51 2278
= 2277 2279
* 591 265
+ 51 2281
= 264 2282
* 5 1280
= 516 2284
imp 2285 89
all 2286
imp 2287 89
imp 121 2288
imp 2283 2289
imp 2280 2290
all 2291
all 2292
* 593 322
+ 51 2294
= 321 2295
* 593 265
+ 51 2297
= 264 2298
imp 2299 522
imp 2296 2300
all 2301
all 2302
all 2303
spec 528 453 747
spec 2304 785 2305
spec 2293 784 2306
spec 2276 337 2307
spec 2254 8 2308
mp 2231 2309 747
mp 2232 2310 747
= 2242 135
imp 2312 89
all 2313
imp 2314 89
imp 1098 2315
imp 1094 2316
imp 1087 2317
imp 1071 2318
imp 1070 2319
imp 1068 2320
imp 1025 2321
imp 1007 2322
imp 1005 2323
imp 1003 2324
= 465 18
imp 2326 89
all 2327
imp 2328 89
imp 363 2329
imp 1185 2330
imp 1178 2331
imp 263 2332
imp 426 2333
imp 1167 2334
imp 1130 2335
imp 562 2336
imp 560 2337
imp 1115 2338
all 2339
+ 972 1
= 2341 18
imp 2342 89
all 2343
imp 2344 89
imp 363 2345
imp 1277 2346
imp 1273 2347
imp 263 2348
imp 1263 2349
imp 1262 2350
imp 1219 2351
imp 1005 2352
imp 1003 2353
imp 1204 2354
all 2355
all 2356
+ 1186 1
= 2358 18
imp 2359 89
all 2360
imp 2361 89
imp 363 2362
imp 433 2363
imp 603 2364
imp 263 2365
imp 320 2366
imp 1351 2367
imp 1314 2368
imp 560 2369
imp 1115 2370
imp 1299 2371
all 2372
all 2373
all 2374
+ 1435 1
= 2376 18
imp 2377 89
all 2378
imp 2379 89
imp 363 2380
imp 433 2381
imp 1048 2382
imp 263 2383
imp 320 2384
imp 1434 2385
imp 1393 2386
imp 1375 2387
imp 1204 2388
imp 1373 2389
all 2390
all 2391
all 2392
all 2393
imp 1147 646
imp 263 2395
imp 320 2396
imp 1510 2397
imp 1473 2398
imp 426 2399
imp 1299 2400
imp 1458 2401
all 2402
all 2403
all 2404
all 2405
all 2406
imp 1242 646
imp 263 2408
imp 320 2409
imp 1581 2410
imp 1547 2411
imp 426 2412
imp 1534 2413
imp 1532 2414
all 2415
all 2416
all 2417
all 2418
all 2419
all 2420
imp 1331 646
imp 263 2422
imp 320 2423
imp 1637 2424
imp 1614 2425
imp 426 2426
imp 562 2427
imp 1605 2428
all 2429
all 2430
all 2431
all 2432
all 2433
all 2434
all 2435
imp 1693 646
imp 263 2437
imp 320 2438
imp 1686 2439
imp 1663 2440
imp 426 2441
imp 562 2442
imp 1654 2443
all 2444
all 2445
all 2446
all 2447
all 2448
all 2449
all 2450
all 2451
spec 663 453 747
spec 2452 451 2453
spec 2436 234 2454
spec 2421 236 2455
spec 2407 218 2456
spec 2394 127 2457
spec 2375 112 2458
spec 2357 17 2459
spec 2340 5 2460
spec 2325 1 2461
mp 560 2462 747
mp 562 2463 747
mp 426 2464 747
mp 583 2465 747
mp 624 2466 747
mp 320 2467 747
mp 263 2468 747
mp 463 2469 747
mp 433 2470 747
mp 363 2471 747
mp 644 2311 2472
intro 2473
= 2238 1
* 18 18
* 1 2476
+ 2238 2477
= 2238 2478
= 1 453
refl 451
law 2481
subst 2480 451 0 747 2482
+ 329 321
+ 329 2484
+ 322 2485
* 0 269
+ 338 2487
* 0 2476
+ 2238 2489
= 1 2490
= 2490 1
+ 2486 0
add0 2486
law 2494
+ 2486 2487
+ 802 567
+ 802 2497
+ 321 2498
+ 2499 2489
+ 2499 1
= 2500 2501
= 2489 1
+ 64 264
+ 64 2504
+ 265 2505
* 0 2506
spec 49 2506 747
= 2489 48
= 2476 1
* 13 13
* 255 255
= 2512 1
+ 265 64
+ 2514 2504
* 5 17
+ 264 2516
+ 2517 1
+ 2516 1
+ 264 2519
= 2518 2520
+ 322 5
+ 2522 1
+ 322 8
= 2523 2524
all 2525
spec 23 265 747
spec 2526 64 2527
spec 2521 2504 2528
* 1 13
* 5 13
+ 2530 2531
* 5 255
* 17 255
+ 2533 2534
= 2535 1
+ 2514 2531
+ 2517 2534
= 2538 2518
= 2534 1
+ 59 264
+ 69 322
+ 1 322
= 2542 2543
= 70 1075
spec 66 5 747
spec 2545 1 2546
refl 2541
law 2548
subst 2544 59 64 2547 2549
* 112 8
+ 148 284
= 2551 2552
all 2553
spec 74 5 747
spec 2554 1 2555
spec 72 5 2556
subst 2540 2541 2504 2550 2557
refl 2537
law 2559
subst 2539 2531 2504 2558 2560
+ 1 2534
= 2535 2562
* 5 8
+ 264 59
= 2564 2565
spec 74 1 747
spec 73 1 2567
spec 2566 5 2568
refl 2532
law 2570
subst 2563 2530 2514 2569 2571
subst 2536 2537 2515 2561 2572
* 255 1
+ 59 70
= 2574 2575
spec 80 1 747
spec 79 5 2577
spec 2576 13 2578
subst 2513 2532 2515 2573 2579
subst 2513 2515 2506 2529 2580
* 13 8
* 255 18
= 2583 2574
= 25 42
spec 15 5 747
spec 2585 1 2586
refl 2582
law 2588
subst 2584 8 13 2587 2589
* 1 18
= 2476 2591
refl 269
law 2593
subst 2592 8 13 2587 2594
subst 2510 2582 2511 2590 2595
subst 2510 2511 2506 2581 2596
refl 2487
law 2598
subst 2509 269 2506 2597 2599
subst 2503 2507 0 2508 2600
refl 2496
law 2602
subst 2502 2487 0 2601 2603
+ 1 2489
= 2490 2605
+ 17 112
* 2607 2607
+ 112 127
* 2609 2609
= 2610 1
+ 322 329
+ 2612 2484
+ 321 802
+ 2614 1
+ 802 1
+ 321 2616
= 2615 2617
+ 567 5
+ 2619 1
+ 567 8
= 2620 2621
all 2622
spec 23 322 747
spec 2623 329 2624
spec 2618 2484 2625
* 17 2607
* 112 2607
+ 2627 2628
* 112 2609
* 127 2609
+ 2630 2631
= 2632 1
+ 2612 2628
+ 2614 2631
= 2635 2615
= 2631 1
+ 319 321
+ 1069 567
+ 1 567
= 2639 2640
* 1 127
= 282 2642
spec 66 112 747
spec 2643 17 2644
refl 2638
law 2646
subst 2641 319 329 2645 2647
* 127 113
+ 1069 282
= 2649 2650
* 218 8
+ 281 288
= 2652 2653
all 2654
spec 74 112 747
spec 2655 17 2656
spec 2651 112 2657
subst 2637 2638 2484 2648 2658
refl 2634
law 2660
subst 2636 2628 2484 2659 2661
+ 1 2631
= 2632 2663
* 112 113
+ 321 284
= 2665 2666
* 127 8
+ 287 282
= 2668 2669
all 2670
spec 74 17 747
spec 2671 17 2672
spec 2667 112 2673
refl 2629
law 2675
subst 2664 2627 2612 2674 2676
subst 2633 2634 2613 2662 2677
* 2609 1
+ 284 282
= 2679 2680
* 224 1
+ 282 59
= 2682 2683
all 2684
spec 80 17 747
spec 2685 112 2686
spec 2681 2607 2687
subst 2611 2629 2613 2678 2688
subst 2611 2613 2486 2626 2689
* 2607 337
* 2609 220
= 2692 2679
+ 1 127
= 128 2694
spec 15 112 747
spec 2695 17 2696
refl 2691
law 2698
subst 2693 337 2607 2697 2699
* 1 220
= 2238 2701
refl 338
law 2703
subst 2702 337 2607 2697 2704
subst 2475 2691 2608 2700 2705
subst 2475 2608 2486 2690 2706
refl 2488
law 2708
subst 2606 338 2486 2707 2709
subst 2492 2496 2493 2604 2710
subst 2492 2493 2486 2495 2711
subst 2491 2488 2486 2712 2709
subst 2475 2486 2488 2713 2707
subst 2479 0 451 2483 2714
subst 2475 2227 2229 747 2715
mp 2232 2474 2716
intro 2717
= 2233 1
* 1 2234
+ 2233 2720
= 2233 2721
+ 576 563
+ 576 2723
+ 564 2724
* 0 2220
+ 2219 2726
* 0 2234
+ 2233 2728
= 1 2729
= 2729 1
+ 2725 0
add0 2725
law 2733
+ 2725 2726
+ 1018 1008
+ 1018 2736
+ 563 2737
+ 2738 2728
+ 2738 1
= 2739 2740
= 2728 1
+ 570 566
+ 570 2743
+ 567 2744
* 0 2745
spec 49 2745 747
= 2728 48
= 2234 1
+ 127 218
* 2750 2750
+ 218 236
* 2752 2752
= 2753 1
+ 567 570
+ 2755 2743
+ 566 1012
+ 2757 1
+ 1012 1
+ 566 2759
= 2758 2760
+ 564 5
+ 2762 1
+ 564 8
= 2763 2764
all 2765
spec 23 567 747
spec 2766 570 2767
spec 2761 2743 2768
* 127 2750
* 218 2750
+ 2770 2771
* 218 2752
* 236 2752
+ 2773 2774
= 2775 1
+ 2755 2771
+ 2757 2774
= 2778 2758
= 2774 1
+ 425 566
+ 1006 564
+ 1 564
= 2782 2783
= 1861 805
spec 66 218 747
spec 2785 127 2786
refl 2781
law 2788
subst 2784 425 570 2787 2789
* 236 223
+ 1006 1861
= 2791 2792
* 234 8
* 234 5
* 234 1
+ 2795 2796
= 2794 2797
all 2798
spec 74 218 747
spec 2799 127 2800
spec 2793 218 2801
subst 2780 2781 2743 2790 2802
refl 2777
law 2804
subst 2779 2771 2743 2803 2805
+ 1 2774
= 2775 2807
* 218 223
+ 566 288
= 2809 2810
* 236 8
* 236 5
+ 2813 1861
= 2812 2814
all 2815
spec 74 127 747
spec 2816 127 2817
spec 2811 218 2818
refl 2772
law 2820
subst 2808 2770 2755 2819 2821
subst 2776 2777 2756 2806 2822
* 2752 1
+ 288 1861
= 2824 2825
+ 236 5
* 2827 1
+ 1861 59
= 2828 2829
all 2830
spec 80 127 747
spec 2831 218 2832
spec 2826 2750 2833
subst 2754 2772 2756 2823 2834
subst 2754 2756 2745 2769 2835
* 2750 784
* 2752 237
= 2838 2824
+ 1 236
= 852 2840
spec 15 218 747
spec 2841 127 2842
refl 2837
law 2844
subst 2839 784 2750 2843 2845
* 1 237
= 2234 2847
refl 2220
law 2849
subst 2848 784 2750 2843 2850
subst 2749 2837 2751 2846 2851
subst 2749 2751 2745 2836 2852
refl 2726
law 2854
subst 2748 2220 2745 2853 2855
subst 2742 2746 0 2747 2856
refl 2735
law 2858
subst 2741 2726 0 2857 2859
+ 1 2728
= 2729 2861
+ 236 234
* 2863 2863
+ 234 451
* 2865 2865
= 2866 1
+ 564 576
+ 2868 2723
+ 563 1018
+ 2870 1
+ 1018 1
+ 563 2872
= 2871 2873
+ 1008 5
+ 2875 1
+ 1008 8
= 2876 2877
all 2878
spec 23 564 747
spec 2879 576 2880
spec 2874 2723 2881
* 236 2863
* 234 2863
+ 2883 2884
* 234 2865
* 451 2865
+ 2886 2887
= 2888 1
+ 2868 2884
+ 2870 2887
= 2891 2871
= 2887 1
+ 561 563
+ 1004 1008
+ 1 1008
= 2895 2896
= 1875 871
spec 66 234 747
spec 2898 236 2899
refl 2894
law 2901
subst 2897 561 576 2900 2902
+ 234 1
* 451 2904
+ 1004 1875
= 2905 2906
* 453 8
* 453 5
* 453 1
+ 2909 2910
= 2908 2911
all 2912
spec 74 234 747
spec 2913 236 2914
spec 2907 234 2915
subst 2893 2894 2723 2903 2916
refl 2890
law 2918
subst 2892 2884 2723 2917 2919
+ 1 2887
= 2888 2921
* 234 2904
+ 563 2796
= 2923 2924
* 451 8
* 451 5
+ 2927 1875
= 2926 2928
all 2929
spec 74 236 747
spec 2930 236 2931
spec 2925 234 2932
refl 2885
law 2934
subst 2922 2883 2868 2933 2935
subst 2889 2890 2869 2920 2936
* 2865 1
+ 2796 1875
= 2938 2939
+ 451 5
* 2941 1
+ 1875 59
= 2942 2943
all 2944
spec 80 236 747
spec 2945 234 2946
spec 2940 2863 2947
subst 2867 2885 2869 2937 2948
subst 2867 2869 2725 2882 2949
* 2863 785
* 2865 464
= 2952 2938
+ 1 451
= 1736 2954
spec 15 234 747
spec 2955 236 2956
refl 2951
law 2958
subst 2953 785 2863 2957 2959
* 1 464
= 2233 2961
refl 2219
law 2963
subst 2962 785 2863 2957 2964
subst 2719 2951 2864 2960 2965
subst 2719 2864 2725 2950 2966
refl 2727
law 2968
subst 2862 2219 2725 2967 2969
subst 2731 2735 2732 2860 2970
subst 2731 2732 2725 2734 2971
subst 2730 2727 2725 2972 2969
subst 2719 2725 2727 2973 2967
subst 2722 0 451 2483 2974
subst 2719 2222 2224 747 2975
mp 2231 2718 2976
intro 2977
mp 765 2978 1900
intro 2979
mp 758 2980 2148
intro 2981
* 25 25
* 453 2983
+ 2238 2984
* 754 2983
+ 51 2986
= 2985 2987
imp 1087 2988
imp 1071 2989
imp 1070 2990
* 754 269
+ 2220 2992
* 604 269
+ 51 2994
= 2993 2995
imp 1178 2996
imp 263 2997
imp 426 2998
all 2999
* 241 241
+ 3001 2994
* 591 269
+ 51 3003
= 3002 3004
imp 1273 3005
imp 263 3006
imp 1263 3007
all 3008
all 3009
+ 338 3003
* 593 269
+ 51 3012
= 3011 3013
imp 603 3014
imp 263 3015
imp 320 3016
all 3017
all 3018
all 3019
* 1039 269
+ 51 3021
= 340 3022
imp 2039 3023
imp 263 3024
imp 320 3025
all 3026
all 3027
all 3028
all 3029
spec 351 453 747
spec 3030 451 3031
spec 3020 112 3032
spec 3010 17 3033
spec 3000 5 3034
spec 2991 1 3035
mp 320 3036 747
mp 263 3037 747
mp 463 3038 747
mp 2230 2982 3039
intro 3040
* 852 852
* 453 3042
+ 2233 3043
* 754 3042
+ 51 3045
= 3044 3046
imp 1939 3047
imp 1862 3048
imp 1005 3049
+ 2255 2992
= 3051 2995
imp 1954 3052
imp 263 3053
imp 560 3054
all 3055
+ 754 17
* 3057 3057
+ 3058 2994
= 3059 3004
imp 1975 3060
imp 263 3061
imp 1967 3062
all 3063
all 3064
spec 3020 234 3032
spec 3065 236 3066
spec 3056 218 3067
spec 3050 127 3068
mp 562 3069 747
mp 426 3070 747
mp 583 3071 747
mp 2225 3041 3072
intro 3073
intro 3074
intro 3075
intro 3076
intro 3077
intro 3078
intro 3079
intro 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
gen 3086
gen 3087
gen 3088
gen 3089
gen 3090
gen 3091
gen 3092
mp 691 2218 3093
intro 3094
= 392 754
imp 3096 89
all 3097
imp 3098 89
= 392 604
imp 3100 89
all 3101
imp 3102 89
= 2341 784
imp 3104 89
all 3105
imp 3106 89
imp 3107 2246
imp 2241 3108
imp 2237 3109
imp 3103 3110
= 392 591
imp 3112 89
all 3113
imp 3114 89
= 2358 17
imp 3116 89
all 3117
imp 3118 89
imp 3119 2265
imp 2261 3120
imp 2258 3121
imp 3115 3122
all 3123
= 392 593
imp 3125 89
all 3126
imp 3127 89
+ 1280 1
= 3129 17
imp 3130 89
all 3131
imp 3132 89
imp 3133 121
imp 2283 3134
imp 2280 3135
imp 3128 3136
all 3137
all 3138
= 392 1039
imp 3140 89
all 3141
imp 3142 89
imp 2299 550
imp 2296 3144
imp 3143 3145
all 3146
all 3147
all 3148
spec 557 453 747
spec 3149 785 3150
spec 3139 784 3151
spec 3124 337 3152
spec 3111 8 3153
mp 3099 3154 747
mp 2231 3155 747
mp 2232 3156 747
imp 1094 3107
imp 1087 3158
imp 1071 3159
imp 1070 3160
imp 1068 3161
imp 1025 3162
imp 1007 3163
imp 1005 3164
imp 1003 3165
= 2358 237
imp 3167 89
all 3168
imp 3169 89
imp 1185 3170
imp 1178 3171
imp 263 3172
imp 426 3173
imp 1167 3174
imp 1130 3175
imp 562 3176
imp 560 3177
imp 1115 3178
all 3179
= 3129 239
imp 3181 89
all 3182
imp 3183 89
imp 1277 3184
imp 1273 3185
imp 263 3186
imp 1263 3187
imp 1262 3188
imp 1219 3189
imp 1005 3190
imp 1003 3191
imp 1204 3192
all 3193
all 3194
imp 1351 614
imp 1314 3196
imp 560 3197
imp 1115 3198
imp 1299 3199
all 3200
all 3201
all 3202
imp 1434 1058
imp 1393 3204
imp 1375 3205
imp 1204 3206
imp 1373 3207
all 3208
all 3209
all 3210
all 3211
imp 1510 1157
imp 1473 3213
imp 426 3214
imp 1299 3215
imp 1458 3216
all 3217
all 3218
all 3219
all 3220
all 3221
imp 1581 1988
imp 1547 3223
imp 426 3224
imp 1534 3225
imp 1532 3226
all 3227
all 3228
all 3229
all 3230
all 3231
all 3232
imp 1637 2012
imp 1614 3234
imp 426 3235
imp 562 3236
imp 1605 3237
all 3238
all 3239
all 3240
all 3241
all 3242
all 3243
all 3244
imp 1686 2042
imp 1663 3246
imp 426 3247
imp 562 3248
imp 1654 3249
all 3250
all 3251
all 3252
all 3253
all 3254
all 3255
all 3256
all 3257
spec 638 453 747
spec 3258 451 3259
spec 3245 234 3260
spec 3233 236 3261
spec 3222 218 3262
spec 3212 127 3263
spec 3203 112 3264
spec 3195 17 3265
spec 3180 5 3266
spec 3166 1 3267
mp 560 3268 747
mp 562 3269 747
mp 426 3270 747
mp 583 3271 747
mp 624 3272 747
mp 320 3273 747
mp 263 3274 747
mp 463 3275 747
mp 433 3276 747
mp 469 3157 3277
intro 3278
mp 2232 3279 2716
intro 3280
mp 2231 3281 2976
intro 3282
= 392 752
imp 3284 89
all 3285
imp 3286 89
= 392 2075
imp 3288 89
all 3289
imp 3290 89
= 2076 5
imp 3292 89
all 3293
imp 3294 89
= 392 5
imp 3296 89
all 3297
imp 3298 89
imp 3295 3299
imp 3291 3300
imp 108 3299
imp 396 3302
all 3303
spec 125 51 747
spec 3304 1227 3305
spec 3301 453 3306
= 2 453
imp 3308 89
all 3309
imp 3310 89
imp 97 413
spec 166 0 747
spec 3312 451 3313
spec 97 451 747
mp 3311 3314 3315
mp 3287 3307 3316
mp 758 3317 747
mp 3099 3283 3318
intro 3319
mp 765 3320 1900
intro 3321
imp 1032 2080
imp 3047 3323
imp 1862 3324
imp 1005 3325
imp 1003 3326
imp 1137 2091
imp 3052 3328
imp 263 3329
imp 560 3330
imp 1115 3331
all 3332
imp 1979 2103
imp 3060 3334
imp 263 3335
imp 1967 3336
imp 1204 3337
all 3338
all 3339
imp 433 2116
imp 3014 3341
imp 263 3342
imp 320 3343
imp 1299 3344
all 3345
all 3346
all 3347
imp 433 2128
imp 3023 3349
imp 263 3350
imp 320 3351
imp 2032 3352
all 3353
all 3354
all 3355
all 3356
spec 449 453 747
spec 3357 451 3358
spec 3348 234 3359
spec 3340 236 3360
spec 3333 218 3361
spec 3327 127 3362
mp 560 3363 747
mp 562 3364 747
mp 426 3365 747
mp 2225 3366 747
mp 590 3367 747
mp 758 3322 3368
intro 3369
mp 2230 3370 3039
intro 3371
mp 2225 3372 3072
intro 3373
mp 618 747 747
intro 3375
intro 3376
mp 620 747 3377
intro 3378
dne 3379
mp 618 3374 3380
intro 3381
mp 620 747 1911
intro 3383
dne 3384
mp 439 3382 3385
intro 3386
mp 621 3387 1908
intro 3388
mp 590 747 747
intro 3390
intro 3391
mp 623 747 3392
intro 3393
dne 3394
mp 590 3389 3395
intro 3396
mp 624 3397 747
intro 3398
intro 3399
intro 3400
intro 3401
intro 3402
intro 3403
intro 3404
intro 3405
intro 3406
intro 3407
gen 3408
gen 3409
gen 3410
gen 3411
gen 3412
gen 3413
gen 3414
gen 3415
gen 3416
gen 3417
mp 664 3095 3418
intro 3419
all 3174
all 3188
all 3422
spec 617 112 747
spec 3423 17 3424
spec 3421 5 3425
spec 3161 1 3426
mp 320 3427 747
mp 263 3428 747
mp 463 3429 747
mp 433 3430 747
intro 3431
mp 618 3432 3380
intro 3433
mp 439 3434 3385
intro 3435
mp 621 3436 1908
intro 3437
mp 590 3438 3395
intro 3439
mp 624 3440 747
intro 3441
intro 3442
intro 3443
intro 3444
intro 3445
intro 3446
intro 3447
intro 3448
intro 3449
gen 3450
gen 3451
gen 3452
gen 3453
gen 3454
gen 3455
gen 3456
gen 3457
gen 3458
gen 3459
mp 639 3420 3460
intro 3461
imp 1098 89
spec 500 1 747
spec 499 17 3464
s 322
+ 3466 1
= 3467 567
imp 3468 89
all 3469
imp 3470 89
= 3467 322
imp 3472 89
all 3473
imp 3474 89
spec 172 264 747
+ 567 1
= 3477 322
imp 3478 89
all 3479
imp 3480 89
s 321
+ 3482 1
= 3483 566
imp 3484 89
all 3485
imp 3486 89
+ 566 1
= 3488 5
imp 3489 89
all 3490
imp 3491 89
= 3483 5
imp 3493 89
all 3494
imp 3495 89
imp 3492 3496
imp 3487 3497
s 567
+ 3499 1
= 3500 17
imp 3501 89
all 3502
imp 3503 89
= 3500 5
imp 3505 89
all 3506
imp 3507 89
imp 108 3508
imp 3504 3509
all 3510
spec 125 502 747
spec 3511 321 3512
spec 3498 264 3513
mp 3471 3514 747
= 223 112
imp 3516 89
all 3517
imp 3518 89
= 223 5
imp 3520 89
all 3521
imp 3522 89
= 3488 148
imp 3524 89
all 3525
imp 3526 89
imp 3523 3527
imp 3519 3528
= 852 127
imp 3530 89
all 3531
imp 3532 89
+ 301 1
= 3534 287
imp 3535 89
all 3536
imp 3537 89
imp 108 3538
imp 3533 3539
all 3540
= 2904 112
imp 3542 89
all 3543
imp 3544 89
+ 305 1
= 3546 148
imp 3547 89
all 3548
imp 3549 89
imp 108 3550
imp 3545 3551
all 3552
all 3553
spec 157 112 747
spec 3554 5 3555
spec 3541 112 3556
spec 3529 5 3557
mp 549 3558 747
mp 549 3559 747
mp 3481 3515 3560
mp 3475 3476 3561
intro 3562
* 218 264
+ 51 3564
s 3565
+ 3566 1
= 3567 567
imp 3568 89
all 3569
imp 3570 89
= 3467 3566
imp 3572 89
all 3573
imp 3574 89
* 236 322
+ 51 3576
s 3577
= 3483 3578
imp 3579 89
all 3580
imp 3581 89
+ 3578 1
= 3583 5
imp 3584 89
all 3585
imp 3586 89
imp 3587 3496
imp 3582 3588
s 514
spec 3511 3590 3512
spec 3589 321 3591
= 502 3590
= 3466 1
imp 3594 3496
spec 110 502 747
spec 3595 3590 3596
= 184 3566
= 1 322
refl 264
law 3600
subst 3599 264 514 747 3601
refl 3590
law 3603
subst 3598 514 264 3602 3604
mp 3593 3597 3605
mp 3575 3592 3606
* 218 321
+ 51 3608
+ 3609 1
= 3610 567
imp 3611 89
all 3612
imp 3613 89
= 3567 3609
imp 3615 89
all 3616
imp 3617 89
* 236 567
+ 51 3619
= 3583 3620
imp 3621 89
all 3622
imp 3623 89
+ 3620 1
= 3625 5
imp 3626 89
all 3627
imp 3628 89
imp 3629 3587
imp 3624 3630
* 234 321
+ 51 3632
s 3633
+ 3634 1
= 3635 17
imp 3636 89
all 3637
imp 3638 89
= 3635 5
imp 3640 89
all 3641
imp 3642 89
imp 108 3643
imp 3639 3644
all 3645
spec 125 3590 747
spec 3646 511 3647
spec 3631 321 3648
+ 3564 51
s 3650
+ 3651 1
= 3652 3609
imp 3653 89
all 3654
imp 3655 89
= 3567 3651
imp 3657 89
all 3658
imp 3659 89
+ 3576 51
s 3661
= 3583 3662
imp 3663 89
all 3664
imp 3665 89
+ 3662 1
= 3667 5
imp 3668 89
all 3669
imp 3670 89
imp 3671 3587
imp 3666 3672
+ 513 51
s 3674
spec 3646 3675 3647
spec 3673 511 3676
= 3590 3675
= 3566 1
imp 3679 3587
spec 110 3590 747
spec 3680 3675 3681
* 1 2642
+ 51 3683
+ 51 3684
= 1 3651
= 3651 1
+ 3684 51
* 5 218
* 5 3689
+ 51 3690
+ 3691 51
= 3692 1
+ 3683 51
+ 51 3694
+ 3690 51
+ 51 3696
= 3697 392
+ 3690 1
+ 1 3690
= 3699 3700
spec 15 3683 747
spec 3701 51 3702
refl 3695
law 3704
subst 3698 3694 3684 3703 3705
+ 3691 1
+ 51 3699
= 3707 3708
+ 353 1
+ 51 8
= 3710 3711
all 3712
spec 23 51 747
spec 3713 3683 3714
spec 3709 51 3715
subst 3693 3695 3685 3706 3716
s 3684
= 1 3692
+ 3684 0
s 3720
+ 3691 0
s 3722
= 3723 184
add0 3684
law 3725
refl 3721
law 3727
subst 3724 3720 3684 3726 3728
addS 3684 0
law 3730
subst 3693 3721 3718 3729 3731
refl 3688
law 3733
subst 3719 3688 3718 3732 3734
= 3651 184
= 3650 1
+ 1 51
= 3650 3738
= 3564 1
* 1 282
* 5 281
= 3742 59
* 1 218
= 288 3744
spec 66 127 747
spec 3745 1 3746
refl 3741
law 3748
subst 3743 282 2642 3747 3749
* 2642 1
* 3689 1
* 5 288
= 3752 3753
spec 86 1 747
spec 85 127 3755
spec 3754 1 3756
* 282 1
* 281 5
= 3759 64
refl 3758
law 3761
subst 3760 282 2642 3747 3762
= 1 3759
* 281 1
* 218 59
= 3765 3766
* 2813 1
* 236 59
= 3768 3769
all 3770
spec 86 127 747
spec 3771 1 3772
spec 3767 1 3773
subst 3764 3758 513 3774 3762
subst 3740 3758 3751 3763 3775
subst 3740 3751 3741 3757 3776
subst 3740 3741 3683 3750 3777
refl 3674
law 3779
subst 3739 513 3683 3778 3780
subst 3737 3694 3684 3703 3781
refl 3675
law 3783
subst 3736 3674 3684 3782 3784
subst 3687 3718 3688 3735 3785
subst 3687 3688 3685 3717 3786
subst 3686 3675 3685 3787 3784
= 3566 184
= 3565 392
refl 514
law 3791
subst 3790 513 3683 3778 3792
subst 3789 514 3684 3793 3604
subst 3679 3718 3688 3735 3794
subst 3679 3688 3685 3717 3795
subst 3679 3685 3675 3788 3796
mp 3678 3682 3797
mp 3660 3677 3798
+ 3608 51
+ 3800 1
= 3801 3609
imp 3802 89
all 3803
imp 3804 89
= 3652 3800
imp 3806 89
all 3807
imp 3808 89
+ 3619 51
= 3667 3810
imp 3811 89
all 3812
imp 3813 89
+ 3810 1
= 3815 5
imp 3816 89
all 3817
imp 3818 89
imp 3819 3671
imp 3814 3820
+ 3632 51
s 3822
+ 3823 1
= 3824 17
imp 3825 89
all 3826
imp 3827 89
= 3824 5
imp 3829 89
all 3830
imp 3831 89
imp 108 3832
imp 3828 3833
all 3834
+ 510 51
spec 125 3675 747
spec 3835 3836 3837
spec 3821 511 3838
= 392 51
imp 3840 89
all 3841
imp 3842 89
s 3564
+ 3844 1
= 3845 3608
imp 3846 89
all 3847
imp 3848 89
s 3576
+ 3850 1
= 3851 3619
imp 3852 89
all 3853
imp 3854 89
+ 3619 5
= 3667 3856
imp 3857 89
all 3858
imp 3859 89
imp 3299 3860
imp 3855 3861
s 3632
+ 3863 1
* 234 566
= 3864 3865
imp 3866 89
all 3867
imp 3868 89
+ 3632 17
s 3870
+ 3871 1
+ 3865 5
= 3872 3873
imp 3874 89
all 3875
imp 3876 89
imp 108 3877
imp 3869 3878
all 3879
* 451 567
s 3881
+ 3882 1
= 3883 112
imp 3884 89
all 3885
imp 3886 89
+ 3881 17
s 3888
+ 3889 1
= 3890 135
imp 3891 89
all 3892
imp 3893 89
imp 108 3894
imp 3887 3895
all 3896
all 3897
spec 540 513 747
spec 3898 510 3899
spec 3880 51 3900
spec 3862 51 3901
* 264 218
s 3903
+ 3904 1
= 3905 3608
imp 3906 89
all 3907
imp 3908 89
= 3845 3904
imp 3910 89
all 3911
imp 3912 89
* 322 236
s 3914
= 3851 3915
imp 3916 89
all 3917
imp 3918 89
+ 3915 1
= 3920 5
imp 3921 89
all 3922
imp 3923 89
= 3851 5
imp 3925 89
all 3926
imp 3927 89
imp 3924 3928
imp 3919 3929
= 3864 17
imp 3931 89
all 3932
imp 3933 89
= 3864 5
imp 3935 89
all 3936
imp 3937 89
imp 108 3938
imp 3934 3939
all 3940
* 265 127
s 3942
s 513
spec 125 3944 747
spec 3941 3943 3945
spec 3930 510 3946
= 3944 3943
= 3844 1
imp 3949 3928
spec 110 3944 747
spec 3950 3943 3951
= 1 3904
= 3904 1
s 3683
= 1 3696
= 3696 1
+ 3683 0
s 3958
+ 3690 0
s 3960
= 3961 184
add0 3683
law 3963
refl 3959
law 3965
subst 3962 3958 3683 3964 3966
addS 3683 0
law 3968
subst 3957 3959 3955 3967 3969
refl 3694
law 3971
subst 3956 3694 3955 3970 3972
= 3904 184
* 264 1
* 5 59
= 3975 3976
spec 85 1 3755
spec 3977 127 3978
refl 3943
law 3980
subst 3974 3942 3683 3979 3981
subst 3954 3955 3694 3973 3982
subst 3954 3694 3684 3703 3983
subst 3953 3943 3684 3984 3981
= 3844 184
refl 3944
law 3987
subst 3986 513 3683 3778 3988
subst 3949 3955 3694 3973 3989
subst 3949 3694 3684 3703 3990
subst 3949 3684 3943 3985 3991
mp 3948 3952 3992
mp 3913 3947 3993
* 321 218
+ 3995 1
= 3996 3608
imp 3997 89
all 3998
imp 3999 89
= 3905 3995
imp 4001 89
all 4002
imp 4003 89
* 567 236
= 3920 4005
imp 4006 89
all 4007
imp 4008 89
+ 4005 1
= 4010 5
imp 4011 89
all 4012
imp 4013 89
imp 4014 3924
imp 4009 4015
* 321 234
s 4017
+ 4018 1
= 4019 17
imp 4020 89
all 4021
imp 4022 89
= 4019 5
imp 4024 89
all 4025
imp 4026 89
imp 108 4027
imp 4023 4028
all 4029
* 322 127
spec 125 3943 747
spec 4030 4031 4032
spec 4016 510 4033
= 223 218
imp 4035 89
all 4036
imp 4037 89
= 503 321
imp 4039 89
all 4040
imp 4041 89
= 392 236
imp 4043 89
all 4044
imp 4045 89
= 852 5
imp 4047 89
all 4048
imp 4049 89
* 567 5
= 3920 4051
imp 4052 89
all 4053
imp 4054 89
imp 4050 4055
imp 4046 4056
imp 3471 4057
* 321 17
s 4059
+ 4060 1
* 566 5
= 4061 4062
imp 4063 89
all 4064
imp 4065 89
imp 108 4066
imp 396 4067
imp 3487 4068
all 4069
= 3500 112
imp 4071 89
all 4072
imp 4073 89
* 567 17
s 4075
+ 4076 1
= 4077 148
imp 4078 89
all 4079
imp 4080 89
imp 108 4081
imp 396 4082
imp 4074 4083
all 4084
all 4085
spec 408 265 747
spec 4086 322 4087
spec 4070 127 4088
spec 4058 127 4089
+ 504 1
= 4091 321
imp 4092 89
all 4093
imp 4094 89
* 159 159
= 3467 4096
imp 4097 89
all 4098
imp 4099 89
+ 4096 1
= 4101 5
imp 4102 89
all 4103
imp 4104 89
= 3467 5
imp 4106 89
all 4107
imp 4108 89
imp 4105 4109
imp 4100 4110
= 3483 17
imp 4112 89
all 4113
imp 4114 89
imp 108 3496
imp 4115 4116
all 4117
* 184 184
s 265
spec 125 4120 747
spec 4118 4119 4121
spec 4111 322 4122
spec 508 1 747
mp 508 4123 4124
= 160 127
imp 4126 89
all 4127
imp 4128 89
= 4101 287
imp 4130 89
all 4131
imp 4132 89
imp 177 4133
imp 4129 4134
= 693 218
imp 4136 89
all 4137
imp 4138 89
* 692 17
+ 4140 1
= 4141 281
imp 4142 89
all 4143
imp 4144 89
imp 108 4145
imp 4139 4146
all 4147
* 386 17
+ 4149 1
= 4150 148
imp 4151 89
all 4152
imp 4153 89
imp 108 4154
imp 391 4155
all 4156
all 4157
spec 157 184 747
spec 4158 17 4159
spec 4148 184 4160
spec 4135 17 4161
mp 1098 4162 747
mp 1098 4163 747
mp 4095 4125 4164
mp 4042 4090 4165
mp 545 4166 747
spec 92 127 747
mp 4038 4167 4168
mp 4004 4034 4169
= 4031 510
= 3995 1
imp 4172 4014
spec 110 4031 747
spec 4173 510 4174
* 17 827
= 1 3608
= 3608 1
* 17 146
* 218 112
* 112 4180
= 4181 284
spec 3745 17 3746
refl 4179
law 4184
subst 4182 146 827 4183 4185
* 827 17
* 709 1
* 112 288
= 4188 4189
* 287 1
* 127 59
= 4191 4192
all 4193
spec 86 17 747
spec 4194 127 4195
spec 4190 17 4196
* 146 17
* 4180 112
* 1 112
= 4199 4200
refl 4198
law 4202
subst 4201 146 827 4183 4203
= 1 4199
* 4180 1
* 218 284
= 4206 4207
spec 3771 17 3772
spec 4208 17 4209
subst 4205 4198 510 4210 4203
subst 4178 4198 4187 4204 4211
subst 4178 4187 4179 4197 4212
subst 4178 4179 4176 4186 4213
refl 510
law 4215
subst 4177 510 4176 4214 4216
* 321 1
* 112 284
= 4218 4219
spec 4194 17 4195
spec 4220 127 4221
subst 4172 4176 510 4217 4222
mp 4171 4175 4223
mp 4000 4170 4224
mp 3909 3994 4225
mp 3849 3902 4226
spec 92 51 747
mp 3843 4227 4228
mp 3809 3839 4229
= 3836 511
= 3800 1
imp 4232 3819
spec 110 3836 747
spec 4233 511 4234
+ 51 4176
= 1 3609
= 3609 392
refl 511
law 4239
subst 4238 510 4176 4214 4240
subst 4237 511 4236 4241 4240
+ 4176 51
* 112 709
+ 4244 1
+ 1 4244
= 4245 4246
spec 15 4176 747
spec 4247 51 4248
= 3800 3738
refl 3836
law 4251
subst 4250 510 4176 4214 4252
subst 4232 4243 4236 4249 4253
subst 4232 4236 511 4242 4254
mp 4231 4235 4255
mp 3805 4230 4256
mp 3656 3799 4257
mp 3618 3649 4258
= 511 321
= 3609 1
imp 4261 3629
spec 110 511 747
spec 4262 321 4263
= 1 567
refl 321
law 4266
subst 4265 321 511 747 4267
mp 4260 4264 4268
mp 3614 4259 4269
mp 3571 3607 4270
mp 3471 3563 4271
intro 4272
mp 3463 3465 4273
intro 4274
intro 4275
intro 4276
intro 4277
gen 4278
gen 4279
gen 4280
gen 4281
gen 4282
mp 558 3462 4283
intro 4284
+ 386 17
+ 4286 1
= 4287 135
imp 4288 89
all 4289
imp 4290 89
= 531 4286
imp 4292 89
all 4293
imp 4294 89
+ 218 112
s 4296
+ 4297 1
+ 434 112
= 4298 4299
imp 4300 89
all 4301
imp 4302 89
+ 4299 1
= 4304 5
imp 4305 89
all 4306
imp 4307 89
= 4298 5
imp 4309 89
all 4310
imp 4311 89
imp 4308 4312
imp 4303 4313
+ 236 127
s 4315
+ 4316 1
= 4317 17
imp 4318 89
all 4319
imp 4320 89
= 4317 5
imp 4322 89
all 4323
imp 4324 89
imp 108 4325
imp 4321 4326
all 4327
+ 692 5
s 135
spec 125 4330 747
spec 4328 4329 4331
spec 4314 25 4332
= 4330 4329
= 530 1
imp 4335 4312
spec 110 4330 747
spec 4336 4329 4337
= 1 4286
s 128
= 387 4340
spec 11 112 747
spec 4341 5 4342
refl 4329
law 4344
subst 4339 4329 4330 4343 4345
mp 4334 4338 4346
mp 4295 4333 4347
= 435 127
imp 4349 89
all 4350
imp 4351 89
= 4304 224
imp 4353 89
all 4354
imp 4355 89
imp 121 4356
imp 4352 4357
= 1034 218
imp 4359 89
all 4360
imp 4361 89
+ 1033 17
+ 4363 1
= 4364 242
imp 4365 89
all 4366
imp 4367 89
imp 108 4368
imp 4362 4369
all 4370
= 760 112
imp 4372 89
all 4373
imp 4374 89
+ 759 17
+ 4376 1
= 4377 135
imp 4378 89
all 4379
imp 4380 89
imp 108 4381
imp 4375 4382
all 4383
all 4384
spec 144 692 747
spec 4385 17 4386
spec 4371 5 4387
spec 4358 1 4388
mp 391 4389 747
mp 108 4390 747
mp 4291 4348 4391
intro 4392
intro 4393
gen 4394
gen 4395
gen 4396
gen 4397
mp 541 4285 4398
intro 4399
s 517
+ 4401 1
= 4402 329
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
s 803
+ 4408 1
= 4409 5
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
= 8 803
imp 4415 89
all 4416
imp 4417 89
imp 4414 4418
spec 500 4200 747
spec 4419 2516 4420
* 517 517
s 4422
+ 4423 1
= 4424 4422
imp 4425 89
all 4426
imp 4427 89
* 4200 4200
spec 172 4429 747
* 329 329
+ 4431 1
= 4432 4422
imp 4433 89
all 4434
imp 4435 89
= 4424 4431
imp 4437 89
all 4438
imp 4439 89
* 803 803
s 4441
+ 4442 1
* 802 802
= 4443 4444
imp 4445 89
all 4446
imp 4447 89
+ 4444 1
= 4449 5
imp 4450 89
all 4451
imp 4452 89
= 4443 5
imp 4454 89
all 4455
imp 4456 89
imp 4453 4457
imp 4448 4458
* 717 717
s 4460
+ 4461 1
= 4462 17
imp 4463 89
all 4464
imp 4465 89
= 4462 5
imp 4467 89
all 4468
imp 4469 89
imp 108 4470
imp 4466 4471
all 4472
* 2516 2516
s 4429
spec 125 4475 747
spec 4473 4474 4476
spec 4459 4429 4477
* 4401 4401
+ 4479 1
= 4480 4431
imp 4481 89
all 4482
imp 4483 89
= 4424 4479
imp 4485 89
all 4486
imp 4487 89
* 4408 4408
= 4443 4489
imp 4490 89
all 4491
imp 4492 89
+ 4489 1
= 4494 5
imp 4495 89
all 4496
imp 4497 89
imp 4498 4457
imp 4493 4499
s 4200
* 4501 4501
spec 4473 4502 4476
spec 4500 4474 4503
spec 508 4200 747
mp 4488 4504 4505
= 4409 802
imp 4507 89
all 4508
imp 4509 89
* 802 5
= 4494 4511
imp 4512 89
all 4513
imp 4514 89
imp 4413 4515
imp 4510 4516
s 717
+ 4518 1
= 4519 570
imp 4520 89
all 4521
imp 4522 89
* 4518 17
+ 4524 1
* 570 5
= 4525 4526
imp 4527 89
all 4528
imp 4529 89
imp 108 4530
imp 4523 4531
all 4532
* 127 234
s 4534
+ 4535 1
= 4536 112
imp 4537 89
all 4538
imp 4539 89
* 4535 17
+ 4541 1
= 4542 148
imp 4543 89
all 4544
imp 4545 89
imp 108 4546
imp 4540 4547
all 4548
all 4549
spec 157 4501 747
spec 4550 2516 4551
spec 4533 4501 4552
spec 4517 2516 4553
mp 4406 4554 747
mp 4406 4555 747
mp 4484 4506 4556
mp 4440 4478 4557
* 264 321
* 218 4559
+ 321 4560
+ 4561 1
= 4562 4422
imp 4563 89
all 4564
imp 4565 89
= 4432 4561
imp 4567 89
all 4568
imp 4569 89
* 322 567
* 236 4571
+ 567 4572
= 4449 4573
imp 4574 89
all 4575
imp 4576 89
+ 4573 1
= 4578 5
imp 4579 89
all 4580
imp 4581 89
imp 4582 4453
imp 4577 4583
* 570 570
+ 4585 1
= 4586 17
imp 4587 89
all 4588
imp 4589 89
= 4586 5
imp 4591 89
all 4592
imp 4593 89
imp 108 4594
imp 4590 4595
all 4596
* 265 322
* 127 4598
+ 322 4599
spec 125 4474 747
spec 4597 4600 4601
spec 4584 4429 4602
= 4474 4600
= 4431 1
imp 4605 4453
spec 110 4474 747
spec 4606 4600 4607
* 264 322
* 322 321
= 4610 1
* 514 322
* 3565 321
= 4613 1
* 1 4176
* 1 4615
+ 4616 322
= 1 4561
= 4561 1
+ 322 4616
+ 321 1
+ 1 321
= 4621 4622
spec 15 322 747
spec 4623 4616 4624
= 4561 4621
= 4560 1
* 1 322
* 1 4628
* 127 4629
* 5 321
* 5 4631
* 218 4632
= 4633 1
* 127 4628
* 1 4635
* 218 4631
* 5 4637
= 4638 59
= 4637 1
* 1 510
* 5 3608
= 4642 59
refl 4641
law 4644
subst 4643 510 4176 4214 4645
* 2642 322
spec 3754 322 3756
* 282 322
* 281 321
* 1 321
= 4650 4651
refl 4649
law 4653
subst 4652 282 2642 3747 4654
= 1 4650
spec 3767 322 3773
subst 4656 4649 4635 4657 4654
subst 4640 4649 4647 4655 4658
subst 4640 4647 4641 4648 4659
subst 4640 4641 4615 4646 4660
refl 4636
law 4662
subst 4639 4635 4615 4661 4663
* 2642 4628
spec 3754 4628 3756
* 282 4628
* 281 4631
* 1 4631
= 4668 4669
refl 4667
law 4671
subst 4670 282 2642 3747 4672
= 1 4668
spec 3767 4628 3773
subst 4674 4667 4630 4675 4672
subst 4634 4667 4665 4673 4676
subst 4634 4665 4636 4666 4677
subst 4634 4636 4616 4664 4678
= 4560 288
spec 3977 322 3978
refl 4599
law 4682
subst 4680 4598 4629 4681 4683
subst 4627 4630 4616 4679 4684
refl 4600
law 4686
subst 4626 4599 4616 4685 4687
subst 4619 4620 4617 4625 4688
subst 4618 4600 4617 4689 4687
* 3684 322
* 3691 321
= 4692 1
* 51 322
* 3683 322
+ 4694 4695
* 51 321
* 3690 321
+ 4697 4698
= 4699 1
+ 322 4695
+ 321 4698
= 4702 4621
= 4698 1
* 1 4647
* 3689 321
* 5 4706
= 4707 59
= 4706 1
subst 4709 4641 4615 4646 4648
refl 4705
law 4711
subst 4708 4647 4615 4710 4712
* 3690 1
* 5 3752
= 4714 4715
spec 85 2642 3755
spec 4716 322 4717
subst 4704 4705 4616 4713 4718
refl 4701
law 4720
subst 4703 4695 4616 4719 4721
+ 1 4698
= 4699 4723
spec 56 322 747
refl 4696
law 4726
subst 4724 4694 322 4725 4727
subst 4700 4701 4620 4722 4728
* 3691 1
+ 55 4714
= 4730 4731
* 353 1
+ 55 59
= 4733 4734
all 4735
spec 80 51 747
spec 4736 3683 4737
spec 4732 322 4738
subst 4693 4696 4620 4729 4739
subst 4693 4620 4617 4625 4740
= 4613 4651
refl 4612
law 4743
subst 4742 514 3684 3793 4744
subst 4614 4691 4617 4741 4745
subst 4614 4617 4600 4690 4746
= 4610 4651
refl 4609
law 4749
subst 4748 264 514 747 4750
subst 4611 4612 4600 4747 4751
* 5 322
* 5 4753
= 1 4610
* 322 1
* 17 70
= 4756 4757
* 148 1
* 112 59
= 4759 4760
all 4761
spec 86 5 747
spec 4762 5 4763
spec 4758 322 4764
subst 4755 4609 4754 4765 4750
* 17 2516
* 5 4767
* 112 329
* 17 4769
= 4770 70
= 4769 1
* 2516 17
* 329 1
* 17 284
= 4774 4775
spec 4762 17 4763
spec 4776 17 4777
* 69 17
* 319 112
= 4780 4200
= 284 4200
spec 66 17 747
spec 4782 5 4783
refl 4779
law 4785
subst 4781 69 2516 4784 4786
= 1 4780
* 319 1
* 112 70
= 4789 4790
spec 4194 5 4195
spec 4791 17 4792
subst 4788 4779 4767 4793 4786
subst 4772 4779 4773 4787 4794
subst 4772 4773 4753 4778 4795
refl 4768
law 4797
subst 4771 4767 4753 4796 4798
spec 4776 2516 4777
subst 4605 4768 4754 4799 4800
subst 4605 4754 4609 4766 4801
subst 4605 4609 4600 4752 4802
mp 4604 4608 4803
mp 4570 4603 4804
+ 264 4560
+ 4806 1
= 4807 4422
imp 4808 89
all 4809
imp 4810 89
= 4562 4806
imp 4812 89
all 4813
imp 4814 89
+ 322 4572
= 4578 4816
imp 4817 89
all 4818
imp 4819 89
+ 4816 1
= 4821 5
imp 4822 89
all 4823
imp 4824 89
imp 4825 4582
imp 4820 4826
* 321 566
* 234 4828
+ 566 4829
+ 4830 1
= 4831 17
imp 4832 89
all 4833
imp 4834 89
= 4831 5
imp 4836 89
all 4837
imp 4838 89
imp 108 4839
imp 4835 4840
all 4841
+ 265 4599
spec 125 4600 747
spec 4842 4843 4844
spec 4827 4429 4845
+ 4560 1
= 4847 4560
imp 4848 89
all 4849
imp 4850 89
= 4621 264
imp 4852 89
all 4853
imp 4854 89
+ 4572 1
= 4856 5
imp 4857 89
all 4858
imp 4859 89
= 4578 2522
imp 4861 89
all 4862
imp 4863 89
imp 4860 4864
imp 3481 4865
= 3488 321
imp 4867 89
all 4868
imp 4869 89
+ 566 17
+ 4871 1
+ 321 5
= 4872 4873
imp 4874 89
all 4875
imp 4876 89
imp 108 4877
imp 4870 4878
all 4879
+ 564 1
= 4881 112
imp 4882 89
all 4883
imp 4884 89
+ 564 17
+ 4886 1
= 4887 135
imp 4888 89
all 4889
imp 4890 89
imp 108 4891
imp 4885 4892
all 4893
all 4894
spec 144 322 747
spec 4895 265 4896
spec 4880 4599 4897
spec 4866 4599 4898
= 128 5
imp 4900 89
all 4901
imp 4902 89
= 3477 69
imp 4904 89
all 4905
imp 4906 89
imp 4903 4907
imp 549 4908
* 218 17
+ 4910 1
= 4911 148
imp 4912 89
all 4913
imp 4914 89
imp 108 4915
imp 3519 4916
all 4917
= 852 112
imp 4919 89
all 4920
imp 4921 89
= 3534 148
imp 4923 89
all 4924
imp 4925 89
imp 108 4926
imp 4922 4927
all 4928
all 4929
spec 157 17 747
spec 4930 1 4931
spec 4918 17 4932
spec 4909 1 4933
mp 121 4934 747
mp 121 4935 747
mp 4855 4899 4936
spec 92 4599 747
mp 4851 4937 4938
mp 4815 4846 4939
= 4843 4429
= 4806 1
imp 4942 4825
spec 110 4843 747
spec 4943 4429 4944
= 1 4422
= 4422 1
* 265 321
* 264 567
= 4949 1
* 265 511
* 264 3609
= 4952 1
+ 265 4616
= 1 4806
+ 264 1
= 4806 4956
refl 4843
law 4958
subst 4957 4599 4616 4685 4959
subst 4955 4843 4954 4960 4959
* 265 4236
+ 51 4244
* 264 4963
= 4964 1
* 265 51
* 265 4176
+ 4966 4967
* 264 51
* 264 4244
+ 4969 4970
= 4971 1
+ 265 4967
+ 264 4970
= 4974 4956
spec 3977 4176 3978
refl 4973
law 4977
subst 4975 4967 4616 4976 4978
+ 1 4970
= 4971 4980
spec 53 265 747
refl 4968
law 4983
subst 4981 4966 265 4982 4984
subst 4972 4973 4954 4979 4985
* 264 392
+ 4969 3975
= 4987 4988
* 322 8
* 322 5
+ 4991 4756
= 4990 4992
all 4993
spec 74 265 747
spec 4994 51 4995
spec 4989 4176 4996
subst 4965 4968 4954 4986 4997
= 4952 3975
refl 4951
law 5000
subst 4999 511 4236 4241 5001
subst 4953 4962 4954 4998 5002
subst 4953 4954 4843 4961 5003
= 4949 3975
refl 4948
law 5006
subst 5005 321 511 747 5007
subst 4950 4951 4843 5004 5008
* 1 4651
= 1 4949
spec 3977 321 3978
subst 5011 4948 5010 5012 5007
* 112 4200
* 1 5014
* 127 517
* 5 5016
= 5017 59
= 5016 1
* 4200 112
* 517 1
* 5 282
= 5021 5022
spec 85 112 3755
spec 5023 112 5024
* 284 112
* 287 127
= 5027 2642
spec 2643 1 2644
refl 5026
law 5030
subst 5028 284 4200 5029 5031
= 1 5027
all 3767
spec 86 112 747
spec 5034 1 5035
spec 4193 112 5036
subst 5033 5026 5014 5037 5031
subst 5019 5026 5020 5032 5038
subst 5019 5020 4651 5025 5039
refl 5015
law 5041
subst 5018 5014 4651 5040 5042
spec 5023 4200 5024
subst 4947 5015 5010 5043 5044
subst 4947 5010 4948 5013 5045
subst 4947 4948 4843 5009 5046
refl 4429
law 5048
subst 4946 4429 4843 5047 5049
mp 4941 4945 5050
mp 4811 4940 5051
mp 4566 4805 5052
mp 4436 4558 5053
mp 4428 4430 5054
intro 5055
mp 4407 4421 5056
intro 5057
intro 5058
intro 5059
gen 5060
gen 5061
gen 5062
gen 5063
gen 5064
mp 529 4400 5065
intro 5066
+ 1 1
+ 4120 5068
= 5069 4119
spec 506 5068 747
+ 5 5
+ 502 5072
= 5073 1
+ 1 265
+ 1 5075
+ 51 5076
= 1 504
= 504 1
* 392 392
* 353 353
= 5081 1
+ 392 5075
spec 3713 1 3714
spec 3712 5075 5084
* 51 392
* 1 392
+ 5086 5087
* 51 353
* 5 353
+ 5089 5090
= 5091 1
+ 392 5087
+ 353 5090
= 5094 3710
= 5090 1
+ 52 265
* 5 51
+ 5098 264
+ 1 264
= 5099 5100
spec 53 1 747
refl 5097
law 5103
subst 5101 52 1 5102 5104
* 5 392
+ 5098 59
= 5106 5107
spec 73 51 2567
spec 5108 1 5109
subst 5096 5097 5075 5105 5110
refl 5093
law 5112
subst 5095 5087 5075 5111 5113
+ 1 5090
= 5091 5115
= 5089 1
* 51 51
+ 5118 55
* 51 5
+ 5118 5120
= 5121 1
+ 51 55
+ 51 5120
= 5124 392
spec 56 1 747
refl 5123
law 5127
subst 5125 55 1 5126 5128
+ 1 5120
= 5121 5130
spec 56 51 747
refl 5119
law 5133
subst 5131 5118 51 5132 5134
subst 5122 5123 392 5129 5135
= 5086 5119
* 51 8
+ 5120 55
= 5138 5139
all 5140
spec 74 51 747
spec 5141 51 5142
spec 5137 1 5143
subst 5117 5119 392 5136 5144
refl 5088
law 5146
subst 5116 5086 392 5145 5147
subst 5092 5093 5083 5114 5148
spec 4736 1 4737
spec 4735 392 5150
subst 5082 5088 5083 5149 5151
subst 5082 5083 5077 5085 5152
* 392 184
* 353 6
= 5155 4733
= 6 1
spec 15 1 747
spec 14 51 5158
+ 5 51
= 1 5160
= 5160 1
+ 1 0
s 5163
s 1823
= 5165 184
add0 1
law 5167
refl 5164
law 5169
subst 5166 5163 1 5168 5170
addS 1 0
law 5172
subst 5162 5164 184 5171 5173
refl 3738
law 5175
subst 5161 3738 184 5174 5176
subst 5157 3738 392 5159 5177
refl 5154
law 5179
subst 5156 184 392 5178 5180
* 1 6
= 504 5182
refl 4119
law 5184
subst 5183 184 392 5178 5185
subst 5079 5154 5080 5181 5186
subst 5079 5080 5077 5153 5187
subst 5078 4119 5077 5188 5185
+ 51 265
+ 5190 5068
+ 51 264
+ 5192 5072
= 5193 1
+ 265 5068
+ 51 5195
+ 264 5072
+ 51 5197
= 5198 392
= 5197 1
+ 265 1
+ 1 5201
+ 264 5
+ 5 5203
= 5204 8
= 4956 5100
spec 15 265 747
spec 5206 1 5207
refl 5202
law 5209
subst 5205 5201 5075 5208 5210
+ 264 8
+ 5 4956
= 5212 5213
+ 322 1
+ 5 5215
= 2524 5216
all 5217
spec 34 265 747
spec 5218 1 5219
spec 5214 1 5220
subst 5200 5202 5076 5211 5221
refl 5196
law 5223
subst 5199 5195 5076 5222 5224
+ 5192 1
+ 51 4956
= 5226 5227
spec 3713 265 3714
spec 5228 5068 5229
subst 5194 5196 5077 5225 5230
+ 1 5072
= 5073 5232
= 502 1
+ 265 51
spec 5206 51 5207
+ 264 51
= 1 5237
= 5237 1
+ 265 0
s 5240
+ 264 0
s 5242
= 5243 184
add0 265
law 5245
refl 5241
law 5247
subst 5244 5240 265 5246 5248
addS 265 0
law 5250
subst 5239 5241 4120 5249 5251
refl 5235
law 5253
subst 5238 5235 4120 5252 5254
subst 5234 5235 5190 5236 5255
refl 5069
law 5257
subst 5233 4120 5190 5256 5258
subst 5074 5191 5077 5231 5259
subst 5074 5077 4119 5189 5260
mp 5070 5071 5261
intro 5262
gen 5263
mp 509 5067 5264
intro 5265
imp 195 89
spec 496 1 747
spec 495 5 5268
mp 5267 5269 747
mp 177 747 5270
intro 5271
dne 5272
intro 5273
gen 5274
gen 5275
mp 501 5266 5276
intro 5277
imp 877 89
spec 201 1 747
spec 200 5 5280
imp 121 89
= 8 112
imp 5283 89
all 5284
imp 5285 89
imp 5282 5286
spec 197 5 747
spec 5287 1 5288
mp 191 5289 747
mp 195 5281 5290
= 17 1
imp 5292 121
spec 110 5 747
spec 5293 1 5294
subst 877 1 5 747 879
mp 104 5295 5296
mp 108 747 5297
intro 5298
mp 5279 5291 5299
intro 5300
gen 5301
gen 5302
mp 497 5278 5303
intro 5304
* 218 2983
+ 2238 5306
* 236 2983
+ 51 5308
= 5307 5309
imp 1094 1038
imp 5310 5311
imp 1071 5312
imp 1070 5313
imp 1007 5314
* 236 269
+ 2220 5316
* 234 269
+ 51 5318
= 5317 5319
imp 1185 764
imp 5320 5321
imp 263 5322
imp 426 5323
imp 562 5324
all 5325
+ 3001 5318
+ 51 2226
= 5327 5328
imp 1277 1232
imp 5329 5330
imp 263 5331
imp 1263 5332
imp 1005 5333
all 5334
all 5335
imp 433 758
imp 2230 5337
imp 263 5338
imp 320 5339
imp 560 5340
all 5341
all 5342
all 5343
+ 51 2992
= 340 5345
imp 433 1404
imp 5346 5347
imp 263 5348
imp 320 5349
imp 1375 5350
all 5351
all 5352
all 5353
all 5354
spec 449 218 747
spec 5355 127 5356
spec 5344 112 5357
spec 5336 17 5358
spec 5326 5 5359
spec 5315 1 5360
mp 426 5361 747
mp 320 5362 747
mp 263 5363 747
mp 343 5364 747
mp 433 5365 747
intro 5366
* 218 1073
* 236 1076
+ 5368 5369
+ 1072 5370
+ 5371 0
* 236 1073
* 218 1076
+ 5373 5374
+ 1081 5375
+ 5376 51
= 5372 5377
imp 5378 5310
imp 1071 5379
imp 1070 5380
* 236 266
* 234 268
+ 5382 5383
+ 568 5384
+ 5385 0
* 234 266
* 236 268
+ 5387 5388
+ 571 5389
+ 5390 51
= 5386 5391
imp 5392 5320
imp 263 5393
imp 426 5394
all 5395
+ 5387 459
+ 1264 5397
+ 5398 0
+ 452 5383
+ 1269 5400
+ 5401 51
= 5399 5402
imp 5403 5329
imp 263 5404
imp 1263 5405
all 5406
all 5407
imp 463 2230
imp 263 5409
imp 320 5410
all 5411
all 5412
all 5413
+ 324 1174
+ 323 5415
+ 5416 0
+ 1168 332
+ 330 5418
+ 5419 51
= 5417 5420
imp 5421 5346
imp 263 5422
imp 320 5423
all 5424
all 5425
all 5426
all 5427
spec 351 218 747
spec 5428 127 5429
spec 5414 112 5430
spec 5408 17 5431
spec 5396 5 5432
spec 5381 1 5433
mp 320 5434 747
mp 263 5435 747
mp 336 5436 747
mp 343 5367 5437
intro 5438
mp 477 5439 2178
intro 5440
mp 363 5441 2186
intro 5442
mp 480 5443 2194
intro 5444
mp 433 5445 2202
intro 5446
mp 483 5447 747
intro 5448
intro 5449
intro 5450
intro 5451
intro 5452
gen 5453
gen 5454
gen 5455
gen 5456
gen 5457
gen 5458
mp 494 5305 5459
intro 5460
= 377 220
imp 5462 89
all 5463
imp 5464 89
= 218 0
imp 5466 89
= 0 218
imp 5468 89
= 2 236
imp 5470 89
all 5471
imp 5472 89
= 0 1
imp 5474 89
imp 5475 3299
imp 97 5476
spec 201 0 747
spec 5477 218 5478
spec 97 218 747
mp 5473 5479 5480
refl 0
law 5482
subst 182 0 218 747 5483
mp 5466 747 5484
intro 5485
mp 5469 5481 5486
subst 1866 0 127 858 5487
intro 5488
= 570 0
= 288 0
imp 183 5466
imp 5491 5492
spec 370 127 747
spec 5493 218 5494
= 1012 1
= 1 1006
refl 425
law 5498
subst 5497 425 570 2787 5499
subst 5496 425 0 747 5500
mp 5490 5495 5501
mp 5467 5502 747
mp 767 5489 5503
intro 5504
= 340 51
= 377 51
imp 5507 89
all 5508
imp 5509 89
spec 172 51 747
+ 2238 1
= 5512 51
imp 5513 89
all 5514
imp 5515 89
= 377 2238
imp 5517 89
all 5518
imp 5519 89
= 377 2220
imp 5521 89
all 5522
imp 5523 89
+ 2220 1
= 5525 5
imp 5526 89
all 5527
imp 5528 89
imp 5529 418
imp 5524 5530
= 377 17
imp 5532 89
all 5533
imp 5534 89
imp 108 418
imp 5535 5536
all 5537
spec 125 376 747
spec 5538 338 5539
spec 5531 51 5540
spec 423 337 747
mp 5465 5542 747
mp 5520 5541 5543
= 5512 2238
imp 5545 89
all 5546
imp 5547 89
= 5525 2220
imp 5549 89
all 5550
imp 5551 89
imp 5529 5529
imp 5552 5553
+ 2234 1
= 5555 17
imp 5556 89
all 5557
imp 5558 89
= 5555 5
imp 5560 89
all 5561
imp 5562 89
imp 108 5563
imp 5559 5564
all 5565
spec 125 338 747
spec 5566 338 5567
spec 5554 51 5568
= 338 338
imp 2475 5529
spec 110 338 747
spec 5571 338 5572
mp 5570 5573 2704
mp 5548 5569 5574
* 218 2476
+ 2238 5576
+ 5577 1
= 5578 51
imp 5579 89
all 5580
imp 5581 89
= 5512 5577
imp 5583 89
all 5584
imp 5585 89
* 236 338
+ 2220 5587
= 5525 5588
imp 5589 89
all 5590
imp 5591 89
+ 5588 1
= 5593 5
imp 5594 89
all 5595
imp 5596 89
imp 5597 5529
imp 5592 5598
spec 5566 340 5567
spec 5599 51 5600
= 340 340
spec 5584 339 747
refl 340
law 5604
mp 5602 5603 5605
intro 5606
mp 5586 5601 5607
= 5577 1
imp 5609 5597
spec 110 340 747
spec 5610 51 5611
mp 5506 5612 747
mp 5582 5608 5613
mp 5516 5575 5614
mp 5516 5544 5615
mp 5510 5511 5616
intro 5617
dne 5618
intro 5619
+ 51 2477
= 5621 51
= 1 236
refl 218
law 5624
subst 5623 218 0 747 5625
+ 51 2489
= 5627 1
+ 51 0
add0 51
law 5630
= 5627 392
+ 51 2487
refl 5633
law 5634
subst 5632 2487 0 2601 5635
subst 5628 5629 51 5631 5636
subst 5622 0 218 5626 5637
subst 5609 342 51 5638 747
mp 5506 5620 5639
intro 5640
mp 5467 5505 5641
intro 5642
= 377 242
imp 5644 89
all 5645
imp 5646 89
imp 1920 5647
imp 1848 5648
spec 384 112 747
spec 5649 17 5650
mp 320 5651 747
mp 433 5652 747
mp 5465 5643 5653
intro 5654
intro 5655
intro 5656
intro 5657
intro 5658
gen 5659
gen 5660
gen 5661
gen 5662
gen 5663
gen 5664
mp 450 5461 5665
intro 5666
s 5118
+ 5668 1
= 5669 264
imp 5670 89
all 5671
imp 5672 89
= 377 5668
imp 5674 89
all 5675
imp 5676 89
= 5669 5
imp 5678 89
all 5679
imp 5680 89
imp 5681 418
imp 5677 5682
spec 5538 5668 5539
spec 5683 265 5684
= 376 5668
= 376 1
imp 5687 418
spec 110 376 747
spec 5688 5668 5689
+ 51 51
= 1 5668
= 5668 1
= 1 5691
= 5691 1
s 5629
= 5696 184
refl 5696
law 5698
subst 5697 5629 51 5631 5699
addS 51 0
law 5701
subst 5695 5696 376 5700 5702
refl 5691
law 5704
subst 5694 5691 376 5703 5705
= 5668 184
refl 5668
law 5708
subst 5707 5118 51 5132 5709
subst 5693 376 5691 5706 5710
subst 5692 5668 5691 5711 5709
subst 5687 5691 5668 5712 5706
mp 5686 5690 5713
mp 5677 5685 5714
= 4956 264
imp 5716 89
all 5717
imp 5718 89
= 5669 322
imp 5720 89
all 5721
imp 5722 89
= 5215 5
imp 5724 89
all 5725
imp 5726 89
imp 5727 5681
imp 5723 5728
= 5669 17
imp 5730 89
all 5731
imp 5732 89
imp 108 5681
imp 5733 5734
all 5735
spec 125 5668 747
spec 5736 265 5737
spec 5729 265 5738
= 5669 69
imp 5740 89
all 5741
imp 5742 89
imp 3299 5743
imp 3843 5744
imp 5535 5745
= 377 112
imp 5747 89
all 5748
imp 5749 89
* 51 17
s 5751
+ 5752 1
= 5753 148
imp 5754 89
all 5755
imp 5756 89
imp 108 5757
imp 396 5758
imp 5750 5759
all 5760
all 5761
spec 408 51 747
spec 5762 1 5763
spec 5761 51 5764
spec 5746 1 5765
mp 418 5766 747
spec 413 0 747
mp 3843 5767 5768
= 392 376
imp 5770 89
all 5771
imp 5772 89
imp 418 3299
imp 5773 5774
spec 3304 376 3305
spec 5775 1 5776
spec 102 51 747
mp 5773 5777 5778
mp 418 5779 747
mp 3299 5769 5780
mp 5673 5739 5781
= 265 265
= 264 1
imp 5784 5727
spec 110 265 747
spec 5785 265 5786
refl 265
law 5788
mp 5783 5787 5789
mp 5719 5782 5790
mp 5673 5715 5791
intro 5792
gen 5793
mp 424 5667 5794
intro 5795
spec 3312 1 3313
spec 97 1 747
mp 97 5797 5798
gen 5799
mp 414 5796 5800
intro 5801
= 398 4149
imp 5803 89
all 5804
imp 5805 89
s 4180
+ 5807 1
* 434 112
= 5808 5809
imp 5810 89
all 5811
imp 5812 89
+ 5809 1
= 5814 5
imp 5815 89
all 5816
imp 5817 89
= 5808 5
imp 5819 89
all 5820
imp 5821 89
imp 5818 5822
imp 5813 5823
* 236 127
s 5825
+ 5826 1
= 5827 17
imp 5828 89
all 5829
imp 5830 89
= 5827 5
imp 5832 89
all 5833
imp 5834 89
imp 108 5835
imp 5831 5836
all 5837
* 692 5
s 148
spec 125 5840 747
spec 5838 5839 5841
spec 5824 70 5842
+ 146 51
+ 5844 1
= 5845 4149
imp 5846 89
all 5847
imp 5848 89
= 398 5844
imp 5850 89
all 5851
imp 5852 89
+ 4180 51
= 5808 5854
imp 5855 89
all 5856
imp 5857 89
+ 5854 1
= 5859 5
imp 5860 89
all 5861
imp 5862 89
imp 5863 5822
imp 5858 5864
+ 148 51
spec 5838 5866 5841
spec 5865 5839 5867
= 5840 5866
= 397 1
imp 5870 5822
spec 110 5840 747
spec 5871 5866 5872
* 5 112
+ 51 5874
= 1 5844
= 5844 1
+ 5874 51
+ 827 1
+ 1 827
= 5879 5880
spec 15 5874 747
spec 5881 51 5882
= 5844 3738
spec 2643 5 2644
refl 5866
law 5886
subst 5884 148 5874 5885 5887
subst 5877 5878 5875 5883 5888
subst 5876 5866 5875 5889 5887
s 5874
+ 827 51
= 1 5892
= 5892 1
+ 5874 0
s 5895
+ 827 0
s 5897
= 5898 184
add0 5874
law 5900
refl 5896
law 5902
subst 5899 5895 5874 5901 5903
addS 5874 0
law 5905
subst 5894 5896 5891 5904 5906
refl 5878
law 5908
subst 5893 5878 5891 5907 5909
= 397 184
refl 5840
law 5912
subst 5911 148 5874 5885 5913
subst 5870 5891 5878 5910 5914
subst 5870 5878 5875 5883 5915
subst 5870 5875 5866 5890 5916
mp 5869 5873 5917
mp 5853 5868 5918
+ 146 17
+ 5920 1
= 5921 4149
imp 5922 89
all 5923
imp 5924 89
= 5845 5920
imp 5926 89
all 5927
imp 5928 89
+ 4180 112
= 5859 5930
imp 5931 89
all 5932
imp 5933 89
+ 5930 1
= 5935 5
imp 5936 89
all 5937
imp 5938 89
imp 5939 5863
imp 5934 5940
+ 5825 51
+ 5942 1
= 5943 17
imp 5944 89
all 5945
imp 5946 89
= 5943 5
imp 5948 89
all 5949
imp 5950 89
imp 108 5951
imp 5947 5952
all 5953
+ 148 5
spec 125 5866 747
spec 5954 5955 5956
spec 5941 5839 5957
= 147 146
imp 5959 89
all 5960
imp 5961 89
+ 4180 1
= 5963 4180
imp 5964 89
all 5965
imp 5966 89
+ 4180 5
= 5859 5968
imp 5969 89
all 5970
imp 5971 89
imp 3299 5972
imp 5967 5973
+ 5825 1
= 5975 5825
imp 5976 89
all 5977
imp 5978 89
+ 5825 17
+ 5980 1
+ 5825 5
= 5981 5982
imp 5983 89
all 5984
imp 5985 89
imp 108 5986
imp 5979 5987
all 5988
* 234 218
+ 5990 1
= 5991 112
imp 5992 89
all 5993
imp 5994 89
+ 5990 17
+ 5996 1
= 5997 135
imp 5998 89
all 5999
imp 6000 89
imp 108 6001
imp 5995 6002
all 6003
all 6004
spec 144 148 747
spec 6005 148 6006
spec 5989 51 6007
spec 5974 5 6008
spec 92 148 747
mp 5962 6009 6010
mp 396 6011 747
mp 5929 5958 6012
= 5955 5839
= 5920 1
imp 6015 5939
spec 110 5955 747
spec 6016 5839 6017
+ 5 5874
= 1 4149
= 4149 1
* 427 5
* 1088 17
= 6023 1
+ 5120 148
+ 5751 146
= 6026 1
+ 5 148
+ 17 146
= 6029 25
refl 6028
law 6031
subst 6030 148 5874 5885 6032
+ 1 146
= 6026 6034
spec 56 5 747
refl 6025
law 6037
subst 6035 5120 5 6036 6038
subst 6027 6028 6019 6033 6039
* 1088 1
+ 55 282
= 6041 6042
spec 4736 112 4737
spec 6043 5 6044
subst 6024 6025 6019 6040 6045
= 4149 1075
= 386 1
+ 112 51
spec 2695 51 2696
+ 127 51
= 1 6051
= 6051 1
s 885
s 874
= 6055 184
refl 6054
law 6057
subst 6056 885 112 901 6058
addS 112 0
law 6060
subst 6053 6054 692 6059 6061
refl 6049
law 6063
subst 6052 6049 692 6062 6064
subst 6048 6049 427 6050 6065
refl 5839
law 6067
subst 6047 692 427 6066 6068
subst 6021 6022 6019 6046 6069
subst 6020 5839 6019 6070 6068
+ 5874 5
spec 5881 5 5882
= 5920 42
refl 5955
law 6075
subst 6074 148 5874 5885 6076
subst 6015 6072 6019 6073 6077
subst 6015 6019 5839 6071 6078
mp 6014 6018 6079
mp 5925 6013 6080
mp 5849 5919 6081
mp 5806 5843 6082
= 5814 287
imp 6084 89
all 6085
imp 6086 89
imp 121 6087
imp 4352 6088
* 1033 17
+ 6090 1
= 6091 281
imp 6092 89
all 6093
imp 6094 89
imp 108 6095
imp 4362 6096
all 6097
* 759 17
+ 6099 1
= 6100 148
imp 6101 89
all 6102
imp 6103 89
imp 108 6104
imp 4375 6105
all 6106
all 6107
spec 157 692 747
spec 6108 17 6109
spec 6098 5 6110
spec 6089 1 6111
mp 391 6112 747
mp 108 6113 747
mp 4154 6083 6114
intro 6115
intro 6116
intro 6117
gen 6118
gen 6119
gen 6120
gen 6121
mp 409 5802 6122
intro 6123
= 355 18
imp 6125 89
all 6126
imp 6127 89
= 377 354
imp 6129 89
all 6130
imp 6131 89
+ 51 17
s 6133
= 377 6134
imp 6135 89
all 6136
imp 6137 89
+ 6134 1
= 6139 5
imp 6140 89
all 6141
imp 6142 89
imp 6143 418
imp 6138 6144
s 392
spec 5538 6146 5539
spec 6145 8 6147
= 376 6146
spec 5688 6146 5689
= 1 5696
= 5696 1
subst 6152 376 5691 5706 5700
subst 6151 5696 5691 6153 5699
subst 5687 5691 5696 6154 5706
subst 6149 0 1 880 6155
mp 6149 6150 6156
mp 6132 6148 6157
= 25 18
imp 6159 89
all 6160
imp 6161 89
= 6139 112
imp 6163 89
all 6164
imp 6165 89
imp 121 6143
imp 6166 6167
= 429 17
imp 6169 89
all 6170
imp 6171 89
= 429 5
imp 6173 89
all 6174
imp 6175 89
imp 108 6176
imp 6172 6177
all 6178
spec 125 6146 747
spec 6179 5 6180
spec 6168 8 6181
mp 359 6182 747
= 5 8
spec 5293 8 5294
= 17 25
= 1 1757
refl 1823
law 6188
subst 6187 1823 5 1825 6189
subst 6186 0 1 880 6190
mp 6184 6185 6191
mp 6162 6183 6192
mp 6128 6158 6193
intro 6194
mp 182 6195 1845
intro 6196
= 355 112
imp 6198 89
all 6199
imp 6200 89
imp 6201 1098
spec 365 5 747
spec 6202 1 6203
mp 359 6204 747
mp 363 6197 6205
intro 6206
intro 6207
gen 6208
gen 6209
mp 385 6124 6210
intro 6211
imp 367 89
= 64 0
spec 370 1 747
spec 369 5 6215
= 2516 1
= 1 69
refl 59
law 6219
subst 6218 59 64 2547 6220
subst 6217 59 0 747 6221
mp 6214 6216 6222
= 0 5
imp 3299 5475
spec 180 0 747
spec 6225 5 6226
= 392 159
imp 6228 89
all 6229
imp 6230 89
imp 177 3299
imp 6231 6232
spec 3304 184 3305
spec 6233 5 6234
mp 413 6235 5799
mp 363 6236 747
mp 396 6227 6237
= 1 17
refl 5
law 6240
subst 6239 5 0 747 6241
mp 6224 6238 6242
intro 6243
mp 6213 6223 6244
intro 6245
intro 6246
gen 6247
gen 6248
mp 375 6212 6249
intro 6250
spec 189 1 747
mp 183 6252 747
* 0 184
= 207 6254
* 112 184
= 6256 6254
= 112 0
imp 6257 6258
* 127 184
= 6260 208
= 127 5
imp 6261 6262
all 6263
spec 216 17 747
spec 6264 0 6265
spec 6259 1 6266
mp 6255 6267 747
intro 6268
* 112 6
= 6270 1
= 319 1
* 0 6
= 1 6273
spec 49 184 747
refl 6254
law 6276
subst 6274 6254 0 6275 6277
subst 6272 0 6254 6278 747
= 6270 284
subst 6239 5 184 747 6241
refl 207
law 6282
subst 6280 184 5 6281 6283
subst 6271 69 6254 6279 6284
mp 6255 6269 6285
mp 768 747 6286
intro 6287
gen 6288
mp 187 6253 6289
intro 6290
dne 6291
intro 6292
intro 6293
gen 6294
gen 6295
mp 371 6251 6296
intro 6297
= 7 354
imp 6299 89
all 6300
imp 6301 89
= 160 6134
imp 6303 89
all 6304
imp 6305 89
imp 6143 177
imp 6306 6307
= 693 17
imp 6309 89
all 6310
imp 6311 89
= 693 5
imp 6313 89
all 6314
imp 6315 89
imp 108 6316
imp 6312 6317
all 6318
spec 125 184 747
spec 6319 6146 6320
spec 6308 5 6321
= 8 353
imp 6323 89
all 6324
imp 6325 89
spec 166 1 747
spec 165 392 6327
= 3738 392
spec 6324 51 747
mp 6329 6330 5159
intro 6331
mp 6326 6328 6332
mp 6302 6322 6333
mp 359 6334 747
intro 6335
gen 6336
gen 6337
mp 366 6298 6338
intro 6339
* 218 0
+ 339 6341
+ 338 6342
+ 6343 0
* 236 0
+ 5576 6345
+ 2238 6346
+ 6347 0
= 6348 1
+ 341 1747
+ 0 6350
+ 6351 51
* 236 2476
+ 6353 6341
+ 0 6354
+ 6355 51
= 6356 1
* 1 3744
* 1 3689
+ 6359 3690
+ 6359 6360
+ 6358 6361
+ 51 6362
+ 51 6353
= 1 6364
= 6364 392
= 6353 1
* 218 2506
+ 2516 322
+ 2516 6369
+ 264 6370
* 236 6371
= 6372 1
* 218 265
* 218 2505
+ 6374 6375
* 236 264
* 236 6370
+ 6377 6378
= 6379 1
+ 6358 6375
* 5 830
+ 6382 6378
+ 6382 1
= 6383 6384
= 6378 1
* 218 64
* 218 2504
+ 6387 6388
* 236 2516
* 236 6369
+ 6390 6391
= 6392 1
+ 6359 6388
* 5 1268
+ 6395 6391
+ 6395 1
= 6396 6397
= 6391 1
+ 6387 3564
+ 6390 3576
= 6401 1
+ 6359 3564
+ 6395 3576
= 6404 6397
= 3576 1
* 17 301
= 6407 70
spec 2785 5 2786
refl 3742
law 6410
subst 6408 281 3689 6409 6411
* 3689 5
* 1268 1
* 17 1861
= 6414 6415
spec 4762 218 4763
spec 6416 5 6417
* 301 17
= 6419 1075
refl 3759
law 6421
subst 6420 281 3689 6409 6422
= 1 6419
* 301 1
* 236 70
= 6425 6426
* 2795 1
* 234 59
= 6428 6429
all 6430
spec 86 218 747
spec 6431 5 6432
spec 6427 5 6433
subst 6424 3759 3564 6434 6422
subst 6406 3759 6413 6423 6435
subst 6406 6413 3742 6418 6436
subst 6406 3742 3690 6412 6437
refl 6403
law 6439
subst 6405 3564 3690 6438 6440
+ 1 3576
= 6401 6442
= 6390 1
* 1 281
* 5 301
= 6446 59
refl 6445
law 6448
subst 6447 281 3689 6409 6449
* 3744 5
* 830 1
* 5 1861
= 6452 6453
spec 85 218 3755
spec 6454 5 6455
* 288 5
* 2813 17
= 6458 1075
spec 2785 1 2786
refl 6457
law 6461
subst 6459 288 3744 6460 6462
= 1 6458
spec 6431 1 6432
spec 3770 5 6465
subst 6464 6457 6387 6466 6462
subst 6444 6457 6451 6463 6467
subst 6444 6451 6445 6456 6468
subst 6444 6445 6359 6450 6469
refl 6400
law 6471
subst 6443 6387 6359 6470 6472
subst 6402 6403 6360 6441 6473
* 236 2519
+ 6390 1861
= 6475 6476
spec 2799 64 2800
spec 6477 264 6478
subst 6399 6400 6360 6474 6479
refl 6394
law 6481
subst 6398 6388 6360 6480 6482
+ 1 6391
= 6392 6484
refl 6389
law 6486
subst 6485 6387 6359 6470 6487
subst 6393 6394 6361 6483 6488
spec 6477 2504 6478
subst 6386 6389 6361 6489 6490
refl 6381
law 6492
subst 6385 6375 6361 6491 6493
+ 1 6378
= 6379 6495
= 6377 1
* 1 288
* 5 2813
= 6499 59
refl 6498
law 6501
subst 6500 288 3744 6460 6502
* 3744 1
spec 6454 1 6455
* 288 1
* 2813 5
= 6507 64
refl 6506
law 6509
subst 6508 288 3744 6460 6510
= 1 6507
spec 3770 1 6465
subst 6512 6506 6374 6513 6510
subst 6497 6506 6504 6511 6514
subst 6497 6504 6498 6505 6515
subst 6497 6498 6358 6503 6516
refl 6376
law 6518
subst 6496 6374 6358 6517 6519
subst 6380 6381 6362 6494 6520
* 236 4956
+ 6377 1861
= 6522 6523
spec 2799 265 2800
spec 6524 2505 6525
subst 6373 6376 6362 6521 6526
= 6353 1861
refl 341
law 6529
subst 6528 269 2506 2597 6530
subst 6367 6368 6362 6527 6531
refl 342
law 6533
subst 6366 341 6362 6532 6534
subst 6365 342 6363 6535 6534
+ 6362 51
* 17 1268
+ 6395 6538
+ 6395 6539
+ 6382 6540
+ 6541 51
= 6542 1
+ 51 6361
+ 6358 6544
+ 6382 392
+ 51 6384
= 6546 6547
* 17 713
+ 6549 8
+ 6549 1
+ 5 6551
= 6550 6552
all 6553
spec 34 6358 747
spec 6554 51 6555
spec 6548 6361 6556
+ 6361 51
+ 6358 6558
+ 6540 51
+ 6382 6560
= 6561 6384
= 6560 1
+ 51 6360
+ 6359 6564
+ 6395 392
+ 51 6397
= 6566 6567
* 112 234
* 17 6569
+ 6570 8
+ 6570 1
+ 5 6572
= 6571 6573
all 6574
spec 34 6359 747
spec 6575 51 6576
spec 6568 6360 6577
+ 6360 51
+ 6359 6579
+ 6539 51
+ 6395 6581
= 6582 6397
= 6581 1
+ 6359 3691
spec 6568 3690 6577
+ 6359 3696
+ 6538 51
+ 6395 6588
= 6589 6397
+ 6538 1
+ 1 6538
= 6591 6592
spec 15 3690 747
spec 6593 51 6594
refl 6587
law 6596
subst 6590 3696 3691 6595 6597
+ 6539 1
+ 6395 6591
= 6599 6600
+ 6570 5
+ 6602 1
= 6603 6571
all 6604
spec 23 6359 747
spec 6605 3690 6606
spec 6601 51 6607
subst 6584 6587 6585 6598 6608
subst 6584 6585 6564 6586 6609
refl 6580
law 6611
subst 6583 6579 6564 6610 6612
+ 6540 1
+ 6395 6599
= 6614 6615
spec 6605 6360 6606
spec 6616 51 6617
subst 6563 6580 6565 6613 6618
subst 6563 6565 6544 6578 6619
refl 6559
law 6621
subst 6562 6558 6544 6620 6622
+ 6541 1
+ 6382 6614
= 6624 6625
+ 6549 5
+ 6627 1
= 6628 6550
all 6629
spec 23 6358 747
spec 6630 6361 6631
spec 6626 51 6632
subst 6543 6559 6545 6623 6633
subst 6543 6545 6363 6557 6634
= 6356 3738
= 6355 1
+ 0 6362
spec 3 6362 747
= 6355 2
= 6354 1
+ 6362 0
add0 6362
law 6643
+ 6362 1747
+ 6541 6341
= 6646 6624
mul0 127
law 6648
refl 6645
law 6650
subst 6647 1747 0 6649 6651
+ 1 6341
= 6354 6653
refl 6350
law 6655
subst 6654 341 6362 6532 6656
subst 6641 6645 6642 6652 6657
subst 6641 6642 6362 6644 6658
refl 6351
law 6660
subst 6640 6350 6362 6659 6661
subst 6637 6638 6362 6639 6662
refl 6352
law 6664
subst 6636 6351 6362 6663 6665
subst 6357 6537 6363 6635 6666
subst 6357 6363 342 6536 6667
+ 6343 334
+ 6351 327
= 6669 6670
+ 322 264
* 236 6672
+ 2516 69
* 218 6674
+ 6673 6675
+ 1081 6676
+ 6347 6677
* 218 6672
* 236 6674
+ 6679 6680
+ 1072 6681
+ 6355 6682
= 6678 6683
+ 6682 1
+ 6677 51
= 6685 6686
+ 6347 1
= 6688 6356
imp 6687 6689
imp 6684 6690
* 234 0
+ 5587 6692
+ 2220 6693
* 234 323
* 236 330
+ 6695 6696
+ 571 6697
+ 6694 6698
* 234 338
+ 6700 6345
+ 0 6701
* 236 323
* 234 330
+ 6703 6704
+ 568 6705
+ 6702 6706
= 6699 6707
+ 6706 1
+ 6698 5
= 6709 6710
+ 6694 1
+ 6702 5
= 6712 6713
imp 6711 6714
imp 6708 6715
all 6716
* 234 2238
* 451 0
+ 6718 6719
+ 2234 6720
+ 6721 17
* 451 2238
+ 6723 6692
+ 0 6724
* 234 1072
* 451 1081
+ 6726 6727
+ 1010 6728
+ 6725 6729
= 6722 6730
+ 6729 1
= 6732 18
+ 6721 1
+ 6725 5
= 6734 6735
imp 6733 6736
imp 6731 6737
all 6738
all 6739
* 453 0
+ 2221 6741
+ 2219 6742
+ 6743 17
+ 2223 6719
+ 0 6745
+ 6746 112
= 6744 6747
+ 6743 1
+ 6746 5
= 6749 6750
imp 222 6751
imp 6748 6752
all 6753
all 6754
all 6755
* 453 2234
* 754 0
+ 6757 6758
+ 2233 6759
+ 6760 17
= 6761 220
+ 6760 1
= 6763 224
imp 222 6764
imp 6762 6765
all 6766
all 6767
all 6768
all 6769
spec 232 6343 747
spec 6770 6351 6771
spec 6756 327 6772
spec 6740 334 6773
spec 6717 51 6774
spec 6691 0 6775
+ 6342 333
+ 6350 326
= 6777 6778
+ 338 330
+ 0 323
= 6780 6781
+ 2238 1081
+ 0 1072
= 6783 6784
+ 6346 1
+ 6354 6681
= 6786 6787
+ 1081 1
+ 6347 6789
= 6790 6683
imp 6788 6791
imp 6785 6792
+ 2220 571
+ 0 568
= 6794 6795
+ 6693 1
+ 6701 5
= 6797 6798
+ 571 1
+ 6694 6800
+ 568 5
+ 6702 6802
= 6801 6803
imp 6799 6804
imp 6796 6805
all 6806
+ 2234 1013
+ 0 1010
= 6808 6809
+ 6720 1
= 6811 18
+ 1013 1
+ 6721 6813
+ 0 17
+ 1010 5
+ 6815 6816
= 6814 6817
imp 6812 6818
imp 6810 6819
all 6820
all 6821
+ 2219 577
+ 0 565
= 6823 6824
+ 2219 112
+ 577 1
+ 6826 6827
+ 565 5
+ 6815 6829
= 6828 6830
imp 222 6831
imp 6825 6832
all 6833
all 6834
all 6835
+ 2233 127
+ 0 1009
= 6837 6838
+ 2233 112
+ 6840 128
+ 1009 5
+ 6815 6842
= 6841 6843
imp 222 6844
imp 6839 6845
all 6846
all 6847
all 6848
all 6849
+ 2255 127
+ 0 218
= 6851 6852
+ 2255 112
+ 6854 128
+ 6815 242
= 6855 6856
imp 222 6857
imp 6853 6858
all 6859
all 6860
all 6861
all 6862
all 6863
+ 2277 127
= 6865 237
+ 2277 112
+ 6867 128
= 6868 243
imp 222 6869
imp 6866 6870
all 6871
all 6872
all 6873
all 6874
all 6875
all 6876
spec 253 338 747
spec 6877 0 6878
spec 6864 323 6879
spec 6850 330 6880
spec 6836 6342 6881
spec 6822 6350 6882
spec 6807 326 6883
spec 6793 333 6884
+ 323 0
+ 330 338
= 6886 6887
+ 1072 1
+ 1081 2238
= 6889 6890
+ 1 1072
= 6783 6892
imp 6891 6893
+ 568 1
+ 571 5
= 6895 6896
+ 5 571
+ 1 568
= 6898 6899
imp 6897 6900
all 6901
+ 1010 1
= 6903 18
+ 1 1010
= 255 6905
imp 6904 6906
all 6907
all 6908
spec 261 323 747
spec 6909 330 6910
spec 6902 338 6911
spec 6894 0 6912
+ 567 265
+ 6914 0
+ 2642 282
* 128 128
+ 6916 6917
= 6915 6918
imp 1848 6919
spec 273 112 747
spec 6920 17 6921
mp 320 6922 747
mp 6888 6913 6923
mp 6782 6885 6924
= 6778 6777
+ 6354 1
+ 6346 6676
= 6927 6928
= 6928 6927
imp 6929 6930
+ 6701 1
+ 6693 5
= 6932 6933
= 6933 6932
imp 6934 6935
all 6936
+ 6724 1
= 6938 18
= 18 6938
imp 6939 6940
all 6941
all 6942
spec 279 6350 747
spec 6943 6342 6944
spec 6937 333 6945
spec 6931 326 6946
+ 269 268
+ 0 266
= 6948 6949
= 784 2750
= 237 2752
+ 2476 1
+ 0 6672
= 6953 6954
+ 6679 1861
+ 6354 6956
+ 6673 288
+ 6346 6958
= 6957 6959
imp 6955 6960
imp 6952 6961
= 785 2863
+ 338 1
+ 0 5
= 6964 6965
+ 2813 2796
+ 6701 6967
+ 2795 1861
+ 6693 6969
= 6968 6970
imp 6966 6971
imp 6963 6972
all 6973
= 464 2865
= 5512 18
+ 6723 305
+ 2795 1875
+ 6977 6978
* 451 17
+ 6718 6980
+ 2927 2796
+ 6981 6982
= 6979 6983
imp 6976 6984
imp 6975 6985
all 6986
all 6987
+ 451 453
= 972 6989
* 453 112
+ 6991 6980
+ 2927 2910
+ 6992 6993
* 451 112
* 453 17
+ 6995 6996
+ 2909 1875
+ 6997 6998
= 6994 6999
imp 222 7000
imp 6990 7001
all 7002
all 7003
all 7004
+ 754 127
+ 453 754
= 7006 7007
* 754 112
+ 7009 6996
+ 287 1889
+ 7010 7011
+ 6991 1966
* 754 5
+ 7014 282
+ 7013 7015
= 7012 7016
imp 222 7017
imp 7008 7018
all 7019
all 7020
all 7021
all 7022
+ 604 127
+ 754 218
= 7024 7025
* 604 112
+ 7027 1966
+ 7028 289
* 604 17
+ 7009 7030
+ 7031 283
= 7029 7032
imp 222 7033
imp 7026 7034
all 7035
all 7036
all 7037
all 7038
all 7039
+ 591 127
= 7041 237
* 591 112
+ 7043 301
+ 7044 289
* 591 17
+ 304 7046
+ 7047 283
= 7045 7048
imp 222 7049
imp 7042 7050
all 7051
all 7052
all 7053
all 7054
all 7055
all 7056
spec 317 218 747
spec 7057 127 7058
spec 7040 218 7059
spec 7023 127 7060
spec 7005 269 7061
spec 6988 0 7062
spec 6974 266 7063
spec 6962 268 7064
mp 6951 7065 2843
+ 6672 1
+ 6674 2476
= 7067 7068
+ 2476 6674
+ 1 6672
= 7070 7071
imp 7069 7072
+ 323 1
+ 330 5
= 7074 7075
+ 5 330
+ 1 323
= 7077 7078
imp 7076 7079
all 7080
= 6889 18
= 255 6892
imp 7082 7083
all 7084
all 7085
spec 261 266 747
spec 7086 268 7087
spec 7081 269 7088
spec 7073 0 7089
+ 1073 0
+ 1076 2983
= 7091 7092
imp 1071 7093
spec 273 5 747
spec 7094 1 7095
mp 263 7096 747
mp 271 7090 7097
mp 6950 7066 7098
mp 6926 6947 7099
mp 6779 6925 7100
mp 6671 6776 7101
mp 336 7102 747
subst 6349 6352 342 6668 7103
* 1 517
* 5 517
+ 7106 2486
+ 7105 7107
+ 7105 7108
+ 3683 7109
= 1 6348
+ 7110 0
add0 7110
law 7113
= 6348 5163
= 6347 1
+ 7105 7106
+ 7105 7117
+ 3683 7118
+ 2486 7119
* 5 803
* 17 803
+ 7121 7122
+ 7121 7123
+ 3690 7124
+ 2499 7125
= 7126 1
+ 7106 2485
+ 7105 7128
+ 7105 7129
+ 3683 7130
+ 322 7131
+ 7122 2498
+ 7121 7133
+ 7121 7134
+ 3690 7135
+ 321 7136
= 7137 1
+ 322 7130
+ 3683 7139
+ 321 7135
+ 3690 7141
= 7142 3699
= 7141 1
+ 322 7129
+ 7105 7145
+ 321 7134
+ 7121 7147
+ 7121 1
= 7148 7149
= 7147 1
+ 322 7128
+ 7105 7152
+ 321 7133
+ 7121 7154
= 7155 7149
+ 7122 1
+ 321 7157
+ 7122 4621
= 7158 7159
+ 5 3477
= 2621 7161
all 7162
spec 34 322 747
spec 7163 7106 7164
spec 7160 2485 7165
refl 7153
law 7167
subst 7156 7152 7107 7166 7168
+ 321 7149
+ 7121 4621
= 7170 7171
spec 7163 7105 7164
spec 7172 7128 7173
subst 7151 7153 7108 7169 7174
refl 7146
law 7176
subst 7150 7145 7108 7175 7177
spec 7172 7129 7173
subst 7144 7146 7109 7178 7179
refl 7140
law 7181
subst 7143 7139 7109 7180 7182
+ 321 3699
+ 3690 4621
= 7184 7185
spec 7163 3683 7164
spec 7186 7130 7187
subst 7138 7140 7110 7183 7188
+ 2485 7119
+ 322 7190
+ 2498 7125
+ 321 7192
= 7193 4621
= 7192 1
+ 7106 2484
+ 7105 7196
+ 7105 7197
+ 3683 7198
+ 329 7199
+ 7122 2497
+ 7121 7201
+ 7121 7202
+ 3690 7203
+ 802 7204
= 7205 1
+ 329 7198
+ 3683 7207
+ 802 7203
+ 3690 7209
= 7210 3699
= 7209 1
+ 329 7197
+ 7105 7213
+ 802 7202
+ 7121 7215
= 7216 7149
= 7215 1
+ 329 7196
+ 7105 7219
+ 802 7201
+ 7121 7221
= 7222 7149
+ 802 7157
+ 7122 2616
= 7224 7225
+ 570 8
+ 570 1
+ 5 7228
= 7227 7229
all 7230
spec 34 329 747
spec 7231 7106 7232
spec 7226 2484 7233
refl 7220
law 7235
subst 7223 7219 7128 7234 7236
+ 802 7149
+ 7121 2616
= 7238 7239
spec 7231 7105 7232
spec 7240 7196 7241
subst 7218 7220 7129 7237 7242
refl 7214
law 7244
subst 7217 7213 7129 7243 7245
spec 7240 7197 7241
subst 7212 7214 7130 7246 7247
refl 7208
law 7249
subst 7211 7207 7130 7248 7250
+ 802 3699
+ 3690 2616
= 7252 7253
spec 7231 3683 7232
spec 7254 7198 7255
subst 7206 7208 7131 7251 7256
+ 2484 7119
+ 329 7258
+ 2497 7125
+ 802 7260
= 7261 2616
= 7260 1
+ 7106 321
+ 7105 7264
+ 7105 7265
+ 3683 7266
+ 329 7267
+ 7122 567
+ 7121 7269
+ 7121 7270
+ 3690 7271
+ 802 7272
= 7273 1
+ 329 7266
+ 3683 7275
+ 802 7271
+ 3690 7277
= 7278 3699
= 7277 1
+ 329 7265
+ 7105 7281
+ 802 7270
+ 7121 7283
= 7284 7149
= 7283 1
+ 329 7264
+ 7105 7287
+ 802 7269
+ 7121 7289
= 7290 7149
spec 7226 321 7233
refl 7288
law 7293
subst 7291 7287 7196 7292 7294
spec 7240 7264 7241
subst 7286 7288 7197 7295 7296
refl 7282
law 7298
subst 7285 7281 7197 7297 7299
spec 7240 7265 7241
subst 7280 7282 7198 7300 7301
refl 7276
law 7303
subst 7279 7275 7198 7302 7304
spec 7254 7266 7255
subst 7274 7276 7199 7305 7306
+ 321 7119
+ 329 7308
+ 567 7125
+ 802 7310
= 7311 2616
= 7310 1
+ 321 7118
+ 3683 7314
+ 567 7124
+ 3690 7316
= 7317 3699
= 7316 1
+ 321 7117
+ 7105 7320
+ 567 7123
+ 7121 7322
= 7323 7149
= 7322 1
+ 321 7106
+ 7105 7326
+ 567 7122
+ 7121 7328
= 7329 7149
= 3477 2640
spec 15 321 747
spec 7331 7106 7332
refl 7327
law 7334
subst 7330 7326 7264 7333 7335
+ 567 7149
+ 7121 3477
= 7337 7338
+ 566 8
+ 5 3488
= 7340 7341
all 7342
spec 34 321 747
spec 7343 7105 7344
spec 7339 7106 7345
subst 7325 7327 7265 7336 7346
refl 7321
law 7348
subst 7324 7320 7265 7347 7349
spec 7339 7117 7345
subst 7319 7321 7266 7350 7351
refl 7315
law 7353
subst 7318 7314 7266 7352 7354
+ 567 3699
+ 3690 3477
= 7356 7357
spec 7343 3683 7344
spec 7358 7118 7359
subst 7313 7315 7267 7355 7360
refl 7309
law 7362
subst 7312 7308 7267 7361 7363
+ 2497 1
+ 802 3477
= 7365 7366
+ 570 5
+ 7368 1
= 7369 7227
all 7370
spec 23 329 747
spec 7371 321 7372
spec 7367 7119 7373
subst 7263 7309 7268 7364 7374
subst 7263 7268 7199 7307 7375
refl 7259
law 7377
subst 7262 7258 7199 7376 7378
+ 2498 1
+ 802 7365
= 7380 7381
spec 7371 2484 7372
spec 7382 7119 7383
subst 7195 7259 7200 7379 7384
subst 7195 7200 7131 7257 7385
refl 7191
law 7387
subst 7194 7190 7131 7386 7388
+ 321 7380
= 2501 7390
spec 2623 2485 2624
spec 7391 7119 7392
subst 7127 7191 7132 7389 7393
subst 7127 7132 7110 7189 7394
+ 2486 6342
+ 2499 6346
= 7397 2501
= 6346 1
+ 7119 0
add0 7119
law 7401
+ 7119 6341
+ 7125 6345
+ 7125 1
= 7404 7405
mul0 218
law 7407
refl 7403
law 7409
subst 7406 6341 0 7408 7410
+ 1 6345
= 6346 7412
= 5576 1
* 127 2506
* 218 6371
= 7416 1
* 127 2505
+ 513 7418
* 218 6370
+ 3564 7420
= 7421 1
+ 3683 7418
+ 3690 7420
= 7424 3699
= 7420 1
* 127 64
* 127 2504
+ 7427 7428
* 218 2516
* 218 6369
+ 7430 7431
= 7432 1
+ 7105 7428
+ 7121 7431
= 7435 7149
= 7431 1
* 127 264
+ 7427 7438
* 218 322
+ 7430 7440
= 7441 1
+ 7105 7438
+ 7121 7440
= 7444 7149
= 7440 1
* 5 287
* 17 4910
= 7448 70
spec 3745 5 3746
refl 7447
law 7451
subst 7449 287 517 7450 7452
* 517 5
* 803 1
* 17 288
= 7455 7456
spec 4762 127 4763
spec 7457 5 7458
* 287 5
* 4910 17
= 7461 1075
refl 7460
law 7463
subst 7462 287 517 7450 7464
= 1 7461
* 4910 1
* 218 70
= 7467 7468
spec 3771 5 3772
spec 7469 5 7470
subst 7466 7460 7438 7471 7464
subst 7446 7460 7454 7465 7472
subst 7446 7454 7447 7459 7473
subst 7446 7447 7106 7453 7474
refl 7443
law 7476
subst 7445 7438 7106 7475 7477
+ 1 7440
= 7441 7479
= 7430 1
* 1 287
* 5 4910
= 7483 59
refl 7482
law 7485
subst 7484 287 517 7450 7486
* 2642 5
spec 3754 5 3756
* 282 5
* 281 17
= 7491 1075
refl 7490
law 7493
subst 7492 282 2642 3747 7494
= 1 7491
spec 3767 5 3773
subst 7496 7490 7427 7497 7494
subst 7481 7490 7488 7495 7498
subst 7481 7488 7482 7489 7499
subst 7481 7482 7105 7487 7500
refl 7439
law 7502
subst 7480 7427 7105 7501 7503
subst 7442 7443 7117 7478 7504
* 218 2519
+ 7430 288
= 7506 7507
spec 2816 64 2817
spec 7508 264 7509
subst 7437 7439 7117 7505 7510
refl 7434
law 7512
subst 7436 7428 7117 7511 7513
+ 1 7431
= 7432 7515
refl 7429
law 7517
subst 7516 7427 7105 7501 7518
subst 7433 7434 7118 7514 7519
spec 7508 2504 7509
subst 7426 7429 7118 7520 7521
refl 7423
law 7523
subst 7425 7418 7118 7522 7524
+ 1 7420
= 7421 7526
refl 7419
law 7528
subst 7527 513 3683 3778 7529
subst 7422 7423 7119 7525 7530
* 218 4956
+ 3564 288
= 7532 7533
spec 2816 265 2817
spec 7534 2505 7535
subst 7417 7419 7119 7531 7536
= 5576 288
refl 339
law 7539
subst 7538 269 2506 2597 7540
subst 7414 7415 7119 7537 7541
refl 6342
law 7543
subst 7413 339 7119 7542 7544
subst 7399 7403 7400 7411 7545
subst 7399 7400 7119 7402 7546
refl 7396
law 7548
subst 7398 6342 7119 7547 7549
+ 1 6346
= 6347 7551
refl 6343
law 7553
subst 7552 338 2486 2707 7554
subst 7116 7396 7120 7550 7555
subst 7116 7120 7110 7395 7556
refl 6344
law 7558
subst 7115 6343 7110 7557 7559
subst 6349 7112 7110 7114 7560
subst 7111 6344 7110 7561 7559
+ 2486 339
+ 2499 5576
= 7564 2501
refl 7563
law 7566
subst 7565 339 7119 7542 7567
+ 1 5576
= 5577 7569
subst 7570 338 2486 2707 5605
subst 5609 7563 7120 7568 7571
subst 5609 7120 7110 7395 7572
subst 5609 7110 6344 7562 7573
subst 5609 6344 342 7104 7574
intro 7575
intro 7576
intro 7577
gen 7578
gen 7579
gen 7580
gen 7581
gen 7582
gen 7583
mp 352 6340 7584
intro 7585
+ 4180 146
+ 7587 289
+ 1069 4910
+ 7589 283
= 7588 7590
+ 302 7589
+ 306 7587
= 7592 7593
* 451 127
+ 7595 300
+ 425 304
+ 7596 7597
* 234 127
+ 7599 6995
+ 5825 4180
+ 7600 7601
= 7598 7602
+ 7601 1
+ 301 281
+ 7597 7605
= 7604 7606
+ 7596 1
+ 7600 7605
= 7608 7609
imp 7607 7610
imp 7603 7611
* 453 218
+ 7613 7595
+ 1006 7599
+ 7614 7615
* 451 218
* 453 127
+ 7617 7618
+ 5990 5825
+ 7619 7620
= 7616 7621
+ 7620 1
+ 7615 5
= 7623 7624
+ 7614 1
+ 7619 5
= 7626 7627
imp 7625 7628
imp 7622 7629
all 7630
* 754 236
+ 7632 7613
+ 7633 17
* 453 236
* 754 218
+ 7635 7636
* 451 236
+ 7638 5990
+ 7637 7639
= 7634 7640
+ 7639 1
= 7642 18
+ 7633 1
+ 7637 5
= 7644 7645
imp 7643 7646
imp 7641 7647
all 7648
all 7649
* 604 234
+ 7651 7632
+ 7652 17
* 754 234
* 604 236
+ 7654 7655
+ 7656 112
= 7653 7657
+ 7652 1
+ 7656 5
= 7659 7660
imp 222 7661
imp 7658 7662
all 7663
all 7664
all 7665
* 591 451
+ 7667 7651
+ 7668 17
= 7669 220
+ 7668 1
= 7671 224
imp 222 7672
imp 7670 7673
all 7674
all 7675
all 7676
all 7677
spec 232 302 747
spec 7678 306 7679
spec 7666 7587 7680
spec 7650 7589 7681
spec 7631 283 7682
spec 7612 289 7683
+ 451 218
= 7685 785
+ 7595 2796
+ 425 1861
+ 7687 7688
+ 7599 1875
+ 5825 288
+ 7690 7691
= 7689 7692
imp 7686 7693
+ 453 236
= 7695 464
+ 6998 6967
+ 6993 6969
= 7697 7698
imp 7696 7699
all 7700
= 3057 972
+ 7014 2910
+ 69 1875
+ 7703 7704
+ 2909 1889
+ 2927 70
+ 7706 7707
= 7705 7708
imp 7702 7709
all 7710
all 7711
+ 604 17
+ 754 112
= 7713 7714
* 604 5
+ 7716 1889
+ 7717 285
* 604 1
+ 7014 7719
+ 7720 290
= 7718 7721
imp 7715 7722
all 7723
all 7724
all 7725
+ 591 17
= 7727 220
* 591 5
+ 7729 282
+ 7730 285
* 591 1
+ 287 7732
+ 7733 290
= 7731 7734
imp 7728 7735
all 7736
all 7737
all 7738
all 7739
spec 298 234 747
spec 7740 236 7741
spec 7726 218 7742
spec 7712 127 7743
spec 7701 112 7744
spec 7694 17 7745
mp 238 7746 747
mp 7594 7684 7747
+ 709 827
+ 7749 289
+ 803 802
+ 7751 283
= 7750 7752
+ 7587 7751
+ 7589 7749
= 7754 7755
+ 717 570
+ 7601 7757
+ 710 709
+ 7597 7759
= 7758 7760
+ 7759 1
+ 7757 7605
= 7762 7763
imp 7764 7607
imp 7761 7765
+ 4534 1012
+ 7620 7767
+ 777 710
+ 7615 7769
= 7768 7770
+ 7769 1
+ 7767 5
= 7772 7773
imp 7774 7625
imp 7771 7775
all 7776
+ 7639 17
+ 561 7617
+ 808 777
+ 7779 7780
= 7778 7781
+ 7780 1
= 7783 18
+ 7779 5
= 7642 7785
imp 7784 7786
imp 7782 7787
all 7788
all 7789
* 453 234
+ 7791 7638
+ 7792 17
+ 1004 7635
+ 7794 112
= 7793 7795
+ 7792 1
+ 7794 5
= 7797 7798
imp 222 7799
imp 7796 7800
all 7801
all 7802
all 7803
* 754 451
+ 7805 7791
+ 7806 17
= 7807 220
+ 7806 1
= 7809 224
imp 222 7810
imp 7808 7811
all 7812
all 7813
all 7814
all 7815
spec 232 7587 747
spec 7816 7589 7817
spec 7804 7749 7818
spec 7790 7751 7819
spec 7777 283 7820
spec 7766 289 7821
= 7758 1
+ 802 709
+ 803 7824
+ 827 7825
= 1 7760
= 7760 1
+ 7751 828
+ 7757 711
= 7830 1
+ 827 7824
+ 803 7832
+ 709 1
+ 717 7834
+ 717 1
+ 709 7836
= 7835 7837
+ 4534 8
+ 4534 1
+ 5 7840
= 7839 7841
all 7842
spec 34 803 747
spec 7843 827 7844
spec 7838 7824 7845
+ 802 828
+ 803 7847
+ 570 711
+ 717 7849
= 7850 7836
+ 570 7834
+ 709 7228
= 7852 7853
+ 1012 8
+ 5 2759
= 7855 7856
all 7857
spec 34 802 747
spec 7858 827 7859
spec 7854 709 7860
refl 7848
law 7862
subst 7851 7847 7832 7861 7863
+ 7757 1
+ 717 7228
= 7865 7866
+ 4534 5
+ 7868 1
= 7869 7839
all 7870
spec 23 803 747
spec 7871 802 7872
spec 7867 828 7873
subst 7831 7848 7833 7864 7874
subst 7831 7833 7826 7846 7875
+ 7751 7749
+ 7757 7759
= 7878 7865
= 915 946
spec 15 709 747
spec 7880 827 7881
refl 7877
law 7883
subst 7879 7749 828 7882 7884
+ 1 7759
= 7760 7886
= 7597 1
+ 1 570
= 7228 7889
spec 15 802 747
spec 7890 803 7891
+ 802 4910
+ 570 304
= 7894 7228
spec 2785 17 2786
refl 7893
law 7897
subst 7895 4910 803 7896 7898
+ 1 304
= 7597 7900
spec 3745 112 3746
refl 7589
law 7903
subst 7901 1069 802 7902 7904
subst 7888 7893 804 7899 7905
subst 7888 804 7751 7892 7906
refl 7755
law 7908
subst 7887 7589 7751 7907 7909
subst 7828 7877 7829 7885 7910
subst 7828 7829 7826 7876 7911
subst 7827 7755 7826 7912 7909
+ 828 7751
+ 711 7757
= 7915 1
+ 709 7751
+ 827 7917
+ 710 7757
+ 709 7919
= 7920 7834
= 7919 1
+ 709 802
+ 803 7923
+ 710 570
+ 717 7925
= 7926 7836
spec 7880 802 7881
refl 7924
law 7929
subst 7927 7923 7824 7928 7930
+ 710 7836
+ 717 915
= 7932 7933
+ 777 8
+ 777 1
+ 5 7936
= 7935 7937
all 7938
spec 34 709 747
spec 7939 803 7940
spec 7934 802 7941
subst 7922 7924 7825 7931 7942
refl 7918
law 7944
subst 7921 7917 7825 7943 7945
+ 711 1
+ 709 915
= 7947 7948
+ 710 5
+ 7950 1
+ 710 8
= 7951 7952
all 7953
spec 23 827 747
spec 7954 709 7955
spec 7949 7751 7956
subst 7916 7918 7826 7946 7957
+ 1 7757
= 7758 7959
= 7601 1
+ 709 146
+ 710 4180
= 7963 915
refl 7962
law 7965
subst 7964 146 827 4183 7966
+ 1 4180
= 7601 7968
spec 2785 112 2786
refl 7587
law 7971
subst 7969 4180 709 7970 7972
subst 7961 7962 7749 7967 7973
subst 7961 7749 828 7882 7974
refl 7754
law 7976
subst 7960 7587 828 7975 7977
subst 7823 7914 7826 7958 7978
subst 7823 7826 7755 7913 7979
mp 7756 7822 7980
+ 3689 2642
+ 7982 289
+ 3744 517
+ 7984 283
= 7983 7985
+ 7749 7984
+ 7751 7982
= 7987 7988
+ 830 803
+ 7759 7990
+ 1268 3689
+ 7757 7992
= 7991 7993
+ 7992 1
+ 7990 7605
= 7995 7996
imp 7997 7764
imp 7994 7998
+ 713 717
+ 7769 8000
+ 6569 1268
+ 7767 8002
= 8001 8003
+ 8002 1
+ 8000 5
= 8005 8006
imp 8007 7774
imp 8004 8008
all 8009
+ 7780 17
* 218 451
+ 8012 576
* 127 451
+ 8014 6569
+ 8013 8015
= 8011 8016
+ 8015 1
= 8018 18
+ 8013 5
= 7783 8020
imp 8019 8021
imp 8017 8022
all 8023
all 8024
* 234 453
+ 8026 808
+ 8027 17
* 236 453
+ 8029 1018
+ 8030 112
= 8028 8031
+ 8027 1
+ 8030 5
= 8033 8034
imp 222 8035
imp 8032 8036
all 8037
all 8038
all 8039
* 451 754
+ 8041 8026
+ 8042 17
= 8043 220
+ 8042 1
= 8045 224
imp 222 8046
imp 8044 8047
all 8048
all 8049
all 8050
all 8051
spec 232 7749 747
spec 8052 7751 8053
spec 8040 7982 8054
spec 8025 7984 8055
spec 8010 283 8056
spec 7999 289 8057
= 224 337
+ 710 284
+ 830 70
+ 8060 8061
+ 717 282
+ 1268 59
+ 8063 8064
= 8062 8065
imp 8059 8066
= 241 784
+ 2813 288
+ 69 282
+ 8069 8070
+ 281 1861
+ 287 70
+ 8072 8073
= 8071 8074
imp 8068 8075
all 8076
all 8077
+ 234 17
+ 236 112
= 8079 8080
+ 6969 285
+ 6967 290
= 8082 8083
imp 8081 8084
all 8085
all 8086
all 8087
+ 451 17
= 8089 220
+ 2927 282
+ 8091 285
+ 287 1875
+ 8093 290
= 8092 8094
imp 8090 8095
all 8096
all 8097
all 8098
all 8099
spec 298 112 747
spec 8100 17 8101
spec 8088 5 8102
spec 8078 1 8103
spec 294 218 8104
spec 8067 127 8105
mp 222 8106 747
mp 7989 8058 8107
+ 4910 2813
+ 7992 8109
= 8110 1
+ 517 3689
+ 3744 8112
+ 2642 8113
= 1 7996
= 7996 1
+ 2642 3689
+ 7984 8117
+ 3689 1268
+ 7990 8119
= 8120 1
+ 2642 8112
+ 3744 8122
+ 3689 1
+ 830 8124
+ 830 1
+ 3689 8126
= 8125 8127
+ 713 8
+ 713 1
+ 5 8130
= 8129 8131
all 8132
spec 34 3744 747
spec 8133 2642 8134
spec 8128 8112 8135
+ 517 8117
+ 3744 8137
+ 803 8119
+ 830 8139
= 8140 8126
+ 803 8124
+ 803 1
+ 3689 8143
= 8142 8144
+ 717 8
+ 5 7836
= 8146 8147
all 8148
spec 34 517 747
spec 8149 2642 8150
spec 8145 3689 8151
refl 8138
law 8153
subst 8141 8137 8122 8152 8154
+ 7990 1
+ 830 8143
= 8156 8157
+ 713 5
+ 8159 1
= 8160 8129
all 8161
spec 23 3744 747
spec 8162 517 8163
spec 8158 8117 8164
subst 8121 8138 8123 8155 8165
subst 8121 8123 8114 8136 8166
= 7996 8156
= 7605 1
+ 1268 1
+ 1 1268
= 8170 8171
spec 15 3689 747
spec 8172 2642 8173
+ 3689 282
+ 1268 281
= 8176 8170
refl 8175
law 8178
subst 8177 282 2642 3747 8179
+ 1 281
= 7605 8181
refl 283
law 8183
subst 8182 281 3689 6409 8184
subst 8169 8175 7982 8180 8185
subst 8169 7982 8117 8174 8186
refl 7985
law 8188
subst 8168 283 8117 8187 8189
subst 8116 8118 8114 8167 8190
subst 8115 7985 8114 8191 8189
+ 8117 7984
+ 8119 7990
= 8194 1
+ 3689 7984
+ 2642 8196
+ 1268 7990
+ 3689 8198
= 8199 8124
= 8198 1
+ 3689 517
+ 3744 8202
+ 1268 803
+ 830 8204
= 8205 8126
spec 8172 517 8173
refl 8203
law 8208
subst 8206 8202 8112 8207 8209
+ 1268 8126
+ 830 8170
= 8211 8212
+ 6569 8
+ 6569 1
+ 5 8215
= 8214 8216
all 8217
spec 34 3689 747
spec 8218 3744 8219
spec 8213 517 8220
subst 8201 8203 8113 8210 8221
refl 8197
law 8223
subst 8200 8196 8113 8222 8224
+ 8119 1
+ 3689 8170
= 8226 8227
+ 1268 5
+ 8229 1
+ 1268 8
= 8230 8231
all 8232
spec 23 2642 747
spec 8233 3689 8234
spec 8228 7984 8235
subst 8195 8197 8114 8225 8236
+ 8117 289
+ 8119 8109
= 8239 8226
= 8109 1
+ 517 3744
+ 1 803
= 8143 8243
spec 15 517 747
spec 8244 3744 8245
+ 517 288
+ 803 2813
= 8248 8143
refl 8247
law 8250
subst 8249 288 3744 6460 8251
+ 1 2813
= 8109 8253
refl 289
law 8255
subst 8254 287 517 7450 8256
subst 8241 8247 8242 8252 8257
subst 8241 8242 7984 8246 8258
refl 8238
law 8260
subst 8240 289 7984 8259 8261
+ 1 8109
= 8110 8263
refl 7983
law 8265
subst 8264 7982 8117 8174 8266
subst 8111 8238 8193 8262 8267
subst 8111 8193 8114 8237 8268
subst 8111 8114 7985 8192 8269
mp 7986 8108 8270
mp 7753 7981 8271
mp 7591 7748 8272
intro 8273
intro 8274
gen 8275
gen 8276
gen 8277
gen 8278
gen 8279
gen 8280
gen 8281
gen 8282
mp 318 7586 8283
intro 8284
+ 319 287
+ 7605 8286
= 8287 1
* 219 5
* 220 1
+ 8289 8290
* 8080 17
* 784 5
+ 8292 8293
= 8294 1
* 220 5
+ 8296 8290
* 784 17
+ 8298 8293
= 8299 1
* 219 1
+ 8296 8301
* 8080 5
+ 8298 8303
= 8304 1
+ 5874 517
+ 3744 8306
+ 1075 8307
+ 146 148
+ 8109 8309
= 1 8310
= 8310 1
+ 1075 5874
+ 7984 8313
+ 5874 827
+ 7990 8315
= 8316 1
+ 1075 8306
+ 3744 8318
+ 5874 1
+ 830 8320
+ 5874 8126
= 8321 8322
spec 8133 1075 8134
spec 8323 8306 8324
+ 517 8313
+ 3744 8326
+ 803 8315
+ 830 8328
= 8329 8126
= 8328 1
+ 517 5874
+ 1075 8332
+ 803 827
+ 5874 8334
= 8335 8320
spec 8244 5874 8245
refl 8333
law 8338
subst 8336 8332 8306 8337 8339
+ 803 8320
+ 5874 8143
= 8341 8342
spec 8149 1075 8150
spec 8343 5874 8344
subst 8331 8333 8318 8340 8345
refl 8327
law 8347
subst 8330 8326 8318 8346 8348
spec 8158 8313 8164
subst 8317 8327 8319 8349 8350
subst 8317 8319 8308 8325 8351
+ 7984 290
+ 7990 8309
= 8354 8156
= 8309 1
+ 5874 1075
spec 5881 1075 5882
+ 5874 70
+ 827 148
= 8360 5879
spec 4782 1 4783
refl 8359
law 8363
subst 8361 70 1075 8362 8364
+ 1 148
= 8309 8366
refl 290
law 8368
subst 8367 148 5874 5885 8369
subst 8356 8359 8357 8365 8370
subst 8356 8357 8313 8358 8371
refl 8353
law 8373
subst 8355 290 8313 8372 8374
+ 1 8309
= 8310 8376
refl 291
law 8378
subst 8377 289 7984 8259 8379
subst 8312 8353 8314 8375 8380
subst 8312 8314 8308 8352 8381
subst 8311 291 8308 8382 8379
+ 1075 3744
+ 8306 8384
+ 827 803
+ 5874 830
+ 8386 8387
= 8388 1
+ 1075 7984
+ 5874 8390
+ 5874 7990
+ 827 8392
= 8393 1
+ 5874 7984
+ 1075 8395
+ 827 7990
+ 5874 8397
= 8398 8320
+ 827 8126
+ 830 5879
= 8400 8401
+ 709 8
+ 5 7834
= 8403 8404
all 8405
spec 34 5874 747
spec 8406 3744 8407
spec 8402 517 8408
refl 8396
law 8410
subst 8399 8395 8307 8409 8411
+ 827 8320
+ 5874 5879
= 8413 8414
spec 8406 1075 8407
spec 8415 7984 8416
subst 8394 8396 8308 8412 8417
+ 517 8384
+ 5874 8419
+ 803 8387
+ 827 8421
= 8422 5879
= 8421 1
+ 1075 8242
+ 803 830
+ 5874 8426
= 8427 8320
refl 8425
law 8429
subst 8428 8242 7984 8246 8430
spec 8343 3744 8344
subst 8424 8425 8390 8431 8432
refl 8420
law 8434
subst 8423 8419 8390 8433 8435
+ 8386 1
+ 827 8143
= 8437 8438
+ 709 5
+ 8440 1
= 8441 8403
all 8442
spec 23 5874 747
spec 8443 517 8444
spec 8439 8384 8445
subst 8389 8420 8391 8436 8446
subst 8389 8391 8308 8418 8447
+ 8306 8301
+ 8386 8303
= 8450 8437
= 8303 1
+ 17 218
* 8453 1
+ 112 236
* 8455 5
= 8456 1
+ 70 288
+ 148 2813
= 8459 1
+ 1075 288
+ 5874 2813
= 8462 8320
refl 8461
law 8464
subst 8463 288 3744 6460 8465
= 8459 8253
refl 8458
law 8468
subst 8467 70 1075 8362 8469
subst 8460 8461 8384 8466 8470
* 8455 1
+ 284 1861
= 8472 8473
spec 2685 218 2686
spec 8474 1 8475
subst 8457 8458 8384 8471 8476
= 8303 64
spec 2841 17 2842
refl 8301
law 8480
subst 8478 219 8453 8479 8481
subst 8452 8454 8384 8477 8482
refl 8449
law 8484
subst 8451 8301 8384 8483 8485
+ 1 8303
= 8304 8487
= 8298 1
* 2609 5
* 2750 17
= 8491 1
+ 148 287
+ 146 4910
= 8494 1
+ 5874 287
+ 827 4910
= 8497 5879
refl 8496
law 8499
subst 8498 287 517 7450 8500
+ 1 4910
= 8494 8502
refl 8493
law 8504
subst 8503 148 5874 5885 8505
subst 8495 8496 8306 8501 8506
* 2750 1
+ 282 288
= 8508 8509
* 242 1
+ 288 59
= 8511 8512
all 8513
spec 80 112 747
spec 8514 127 8515
spec 8510 5 8516
subst 8492 8493 8306 8507 8517
= 8298 1075
+ 1 218
= 223 8520
spec 15 127 747
spec 8521 112 8522
refl 8296
law 8524
subst 8519 220 2609 8523 8525
subst 8489 8490 8306 8518 8526
refl 8302
law 8528
subst 8488 8296 8306 8527 8529
subst 8305 8449 8385 8486 8530
subst 8305 8385 8308 8448 8531
subst 8305 8308 291 8383 8532
+ 8298 64
= 8299 8534
= 1 8080
refl 219
law 8537
subst 8536 219 220 747 8538
refl 8297
law 8540
subst 8535 220 219 8539 8541
subst 8300 8302 291 8533 8542
+ 1075 8293
= 8294 8544
refl 8291
law 8546
subst 8545 219 220 747 8547
subst 8295 8297 291 8543 8548
+ 2516 3689
+ 2642 8550
+ 4200 8551
= 1 8294
+ 4200 2642
+ 8550 8554
+ 329 1268
+ 8556 8112
= 8557 1
+ 4200 8117
+ 2516 8559
+ 517 8119
+ 329 8561
= 8562 1
+ 2516 8117
+ 4200 8564
+ 329 8119
+ 517 8566
+ 517 1
= 8567 8568
+ 329 8124
+ 3689 516
= 8570 8571
+ 802 8
+ 5 2616
= 8573 8574
all 8575
spec 34 2516 747
spec 8576 2642 8577
spec 8572 3689 8578
refl 8565
law 8580
subst 8569 8564 8551 8579 8581
+ 329 8568
+ 517 516
= 8583 8584
spec 8576 4200 8577
spec 8585 8117 8586
subst 8563 8565 8552 8582 8587
+ 3689 8554
+ 2516 8589
+ 1268 8112
+ 329 8591
= 8592 516
= 8591 1
+ 4200 7982
+ 517 7992
= 8596 8568
refl 8595
law 8598
subst 8597 7982 8117 8174 8599
+ 1268 8568
+ 517 8170
= 8601 8602
spec 8218 4200 8219
spec 8603 2642 8604
subst 8594 8595 8559 8600 8605
refl 8590
law 8607
subst 8593 8589 8559 8606 8608
+ 8556 1
+ 329 8170
= 8610 8611
+ 802 5
+ 8613 1
= 8614 8573
all 8615
spec 23 2516 747
spec 8616 3689 8617
spec 8612 8554 8618
subst 8558 8590 8560 8609 8619
subst 8558 8560 8552 8588 8620
+ 8550 8290
+ 8556 8293
= 8623 8610
= 8293 1
* 2750 5
= 8626 1
+ 287 281
= 8628 1
+ 4200 282
+ 517 281
= 8631 8568
refl 8630
law 8633
subst 8632 282 2642 3747 8634
= 8628 8181
refl 2680
law 8637
subst 8636 284 4200 5029 8638
subst 8629 8630 8554 8635 8639
spec 8510 1 8516
subst 8627 2680 8554 8640 8641
= 8293 64
refl 8290
law 8644
subst 8643 220 2609 8523 8645
subst 8625 2679 8554 8642 8646
refl 8622
law 8648
subst 8624 8290 8554 8647 8649
+ 1 8293
= 8294 8651
= 8292 1
* 8453 5
* 8455 17
= 8655 1
+ 69 281
+ 319 301
= 8658 1
+ 2516 281
+ 329 301
= 8661 516
refl 8660
law 8663
subst 8662 281 3689 6409 8664
+ 1 301
= 8658 8666
refl 8657
law 8668
subst 8667 69 2516 4784 8669
subst 8659 8660 8550 8665 8670
spec 8474 5 8475
subst 8656 8657 8550 8671 8672
= 8292 1075
refl 8289
law 8675
subst 8674 219 8453 8479 8676
subst 8653 8654 8550 8673 8677
subst 8652 8289 8550 8678 8547
subst 8295 8622 8555 8650 8679
subst 8295 8555 8552 8621 8680
subst 8553 8291 8552 8681 8547
+ 4200 2516
+ 8117 8683
+ 517 329
+ 8119 8685
= 8686 1
+ 4200 8550
+ 2642 8688
+ 3689 8568
+ 517 8124
= 8690 8691
+ 5 8170
= 8231 8693
all 8694
spec 34 2642 747
spec 8695 4200 8696
spec 8692 8550 8697
+ 3689 8683
+ 2642 8699
+ 1268 8685
+ 3689 8701
= 8702 8124
= 8701 1
+ 3689 2516
+ 4200 8705
+ 1268 329
+ 517 8707
= 8708 8568
spec 8172 2516 8173
refl 8706
law 8711
subst 8709 8705 8550 8710 8712
spec 8603 2516 8604
subst 8704 8706 8688 8713 8714
refl 8700
law 8716
subst 8703 8699 8688 8715 8717
spec 8228 8683 8235
subst 8687 8700 8689 8718 8719
subst 8687 8689 8552 8698 8720
+ 8117 285
+ 8119 8286
= 8723 8226
= 8286 1
+ 2516 4200
+ 1 329
= 516 8727
spec 15 2516 747
spec 8728 4200 8729
+ 2516 284
+ 329 287
= 8732 516
refl 8731
law 8734
subst 8733 284 4200 5029 8735
+ 1 287
= 8286 8737
refl 285
law 8739
subst 8738 69 2516 4784 8740
subst 8725 8731 8726 8736 8741
subst 8725 8726 8683 8730 8742
refl 8722
law 8744
subst 8724 285 8683 8743 8745
+ 1 8286
= 8287 8747
refl 286
law 8749
subst 8748 283 8117 8187 8750
subst 8288 8722 8684 8746 8751
subst 8288 8684 8552 8721 8752
subst 8288 8552 8291 8682 8753
subst 8288 8291 291 8549 8754
intro 8755
gen 8756
gen 8757
gen 8758
gen 8759
gen 8760
gen 8761
mp 299 8285 8762
intro 8763
= 337 1
refl 113
law 8766
= 1 224
subst 8768 113 18 747 8767
subst 8765 113 113 8767 8769
refl 18
law 8771
subst 8765 18 113 8770 8772
intro 8773
gen 8774
gen 8775
gen 8776
gen 8777
mp 280 8764 8778
intro 8779
+ 6672 0
= 8781 1
= 6672 1
s 376
s 8784
* 8785 59
+ 266 8786
* 8785 69
+ 6672 8788
= 8789 1
+ 64 2505
+ 64 8791
+ 265 8792
= 1 7068
= 7068 1
+ 64 64
+ 8796 2506
+ 2516 2516
+ 8798 6371
= 8799 1
+ 265 8791
+ 64 8801
+ 2516 4956
= 8803 2520
+ 329 8
+ 5 516
= 8805 8806
all 8807
spec 34 64 747
spec 8808 265 8809
spec 8804 8791 8810
+ 64 2506
+ 64 8812
+ 2516 6371
+ 2516 8814
= 8815 2519
spec 8804 2505 8810
refl 8813
law 8818
subst 8816 8812 8801 8817 8819
+ 8798 1
+ 2516 2519
= 8821 8822
+ 329 5
+ 8824 1
= 8825 8805
all 8826
spec 23 64 747
spec 8827 64 8828
spec 8823 2506 8829
subst 8800 8813 8802 8820 8830
subst 8800 8802 8793 8811 8831
+ 8796 269
+ 8798 2476
= 8834 8821
refl 8833
law 8836
subst 8835 269 2506 2597 8837
+ 1 2476
= 7068 8839
= 6674 2519
refl 268
law 8842
subst 8841 59 64 2547 8843
refl 270
law 8845
subst 8840 268 8796 8844 8846
subst 8795 8833 8797 8838 8847
subst 8795 8797 8793 8832 8848
subst 8794 270 8793 8849 8846
+ 265 264
+ 64 8796
+ 64 8852
+ 8851 8853
+ 264 322
+ 2516 8798
+ 2516 8856
+ 8855 8857
= 8858 1
+ 264 8853
+ 265 8860
+ 322 8857
+ 264 8862
= 8863 4956
= 8862 1
+ 264 8852
+ 64 8866
+ 322 8856
+ 2516 8868
= 8869 2519
= 8868 1
+ 264 8796
+ 64 8872
+ 322 8798
+ 2516 8874
= 8875 2519
= 8874 1
+ 264 64
+ 64 8878
+ 322 2516
+ 2516 8880
= 8881 2519
= 5215 2543
spec 15 264 747
spec 8883 64 8884
refl 8879
law 8886
subst 8882 8878 2504 8885 8887
+ 322 2519
+ 2516 5215
= 8889 8890
+ 321 8
+ 5 4621
= 8892 8893
all 8894
spec 34 264 747
spec 8895 64 8896
spec 8891 64 8897
subst 8877 8879 2505 8888 8898
refl 8873
law 8900
subst 8876 8872 2505 8899 8901
spec 8891 8796 8897
subst 8871 8873 8791 8902 8903
refl 8867
law 8905
subst 8870 8866 8791 8904 8906
spec 8891 8852 8897
subst 8865 8867 8792 8907 8908
refl 8861
law 8910
subst 8864 8860 8792 8909 8911
+ 8855 1
+ 264 5215
= 8913 8914
spec 2526 264 2527
spec 8915 8853 8916
subst 8859 8861 8793 8912 8917
+ 8851 8786
+ 8855 8788
= 8920 8913
= 8788 1
+ 51 5691
+ 51 8923
* 8924 64
* 8924 2516
= 8926 1
* 51 64
* 8923 64
+ 8928 8929
* 51 2516
* 8923 2516
+ 8931 8932
= 8933 1
+ 64 8929
+ 2516 8932
= 8936 2519
= 8932 1
* 5691 64
+ 8928 8939
* 5691 2516
+ 8931 8941
= 8942 1
+ 64 8939
+ 2516 8941
= 8945 2519
= 8941 1
+ 8928 8928
+ 8931 8931
= 8949 1
+ 64 8928
+ 2516 8931
= 8952 2519
spec 56 64 747
refl 8951
law 8955
subst 8953 8928 64 8954 8956
+ 1 8931
= 8949 8958
refl 8948
law 8960
subst 8959 8928 64 8954 8961
subst 8950 8951 8796 8957 8962
* 5691 1
+ 55 55
= 8964 8965
spec 4736 51 4737
spec 8966 64 8967
subst 8947 8948 8796 8963 8968
refl 8944
law 8970
subst 8946 8939 8796 8969 8971
+ 1 8941
= 8942 8973
refl 8940
law 8975
subst 8974 8928 64 8954 8976
subst 8943 8944 8852 8972 8977
* 8923 1
+ 55 8964
= 8979 8980
spec 4736 5691 4737
spec 8981 64 8982
subst 8938 8940 8852 8978 8983
refl 8935
law 8985
subst 8937 8929 8852 8984 8986
+ 1 8932
= 8933 8988
refl 8930
law 8990
subst 8989 8928 64 8954 8991
subst 8934 8935 8853 8987 8992
* 8924 1
+ 55 8979
= 8994 8995
spec 4736 8923 4737
spec 8996 64 8997
subst 8927 8930 8853 8993 8998
* 8924 59
* 8924 69
= 9001 8994
refl 9000
law 9003
subst 9002 59 64 2547 9004
* 1 69
= 8788 9006
= 8785 1
+ 8923 51
= 9009 1
+ 5691 51
+ 51 9011
= 9012 392
+ 5691 1
+ 51 392
= 9014 9015
spec 3713 51 3714
spec 9016 51 9017
refl 9012
law 9019
subst 9013 9011 8923 9018 9020
+ 8923 1
+ 51 9014
= 9022 9023
spec 3713 5691 3714
spec 9024 51 9025
subst 9010 9012 8924 9021 9026
s 8923
= 1 9009
+ 8923 0
s 9030
= 9031 184
add0 8923
law 9033
refl 9031
law 9035
subst 9032 9030 8923 9034 9036
addS 8923 0
law 9038
subst 9010 9031 9028 9037 9039
refl 9009
law 9041
subst 9029 9009 9028 9040 9042
= 8785 184
= 8784 1
s 5691
= 1 9011
= 9011 1
+ 5691 0
s 9049
= 9050 184
add0 5691
law 9052
refl 9050
law 9054
subst 9051 9049 5691 9053 9055
addS 5691 0
law 9057
subst 9048 9050 9046 9056 9058
refl 9011
law 9060
subst 9047 9011 9046 9059 9061
= 8784 184
refl 8784
law 9064
subst 9063 376 5691 5706 9065
subst 9045 9046 9011 9062 9066
subst 9045 9011 8923 9018 9067
refl 8785
law 9069
subst 9044 8784 8923 9068 9070
subst 9008 9028 9009 9043 9071
subst 9008 9009 8924 9027 9072
refl 8786
law 9074
subst 9007 8785 8924 9073 9075
subst 8922 9000 8925 9005 9076
subst 8922 8925 8853 8999 9077
refl 8919
law 9079
subst 8921 8786 8853 9078 9080
+ 1 8788
= 8789 9082
spec 8883 265 8884
refl 8787
law 9085
subst 9083 266 8851 9084 9086
subst 8790 8919 8854 9081 9087
subst 8790 8854 8793 8918 9088
subst 8790 8793 270 8850 9089
* 8785 1
+ 6672 9091
= 6672 9092
subst 6218 59 0 747 6220
* 8785 0
+ 266 9095
+ 6672 9095
= 1 9097
= 9097 1
+ 8851 0
add0 8851
law 9101
+ 8851 9095
+ 8855 9095
= 9104 8913
= 9095 1
* 8924 0
mul0 8924
law 9108
= 9095 859
refl 9095
law 9111
subst 9110 8785 8924 9073 9112
subst 9106 9107 0 9109 9113
refl 9103
law 9115
subst 9105 9095 0 9114 9116
+ 1 9095
= 9097 9118
refl 9096
law 9120
subst 9119 266 8851 9084 9121
subst 9099 9103 9100 9117 9122
subst 9099 9100 8851 9102 9123
subst 9098 9096 8851 9124 9121
subst 8783 8851 9096 9125 9084
subst 9093 0 59 9094 9126
subst 8783 8787 270 9090 9127
= 1 6672
refl 266
law 9130
subst 9129 266 8851 9084 9131
= 8781 5163
refl 267
law 9134
subst 9133 266 8851 9084 9135
subst 8782 9100 8851 9102 9136
subst 8782 8851 266 9132 9137
subst 8782 266 270 9128 9138
intro 9139
gen 9140
gen 9141
mp 274 8780 9142
intro 9143
= 2607 1
spec 2695 1 2696
subst 8765 113 256 9146 8769
= 1 337
= 113 256
spec 15 17 747
spec 9149 5 9150
subst 9148 18 255 9151 8772
subst 9145 18 256 9147 9152
intro 9153
gen 9154
gen 9155
gen 9156
gen 9157
mp 262 9144 9158
intro 9159
+ 451 127
+ 9161 242
= 9162 1
+ 235 113
+ 7685 224
= 9165 1
+ 237 113
+ 785 224
= 9168 1
+ 237 18
+ 785 337
= 9171 1
+ 17 2752
+ 5 9173
+ 239 241
= 1 9175
= 9175 1
+ 17 236
+ 5 218
+ 9178 9179
+ 112 234
+ 9181 9178
= 9182 1
+ 5 2752
+ 17 9184
+ 112 25
+ 17 113
= 9186 9187
+ 127 8
+ 5 128
= 9189 9190
all 9191
spec 34 17 747
spec 9192 5 9193
spec 9188 2752 9194
+ 236 9179
+ 17 9196
+ 234 9178
+ 112 9198
= 9199 113
= 9198 1
+ 5 237
+ 17 785
= 9203 25
+ 1 234
= 2904 9205
spec 15 236 747
spec 9206 218 9207
refl 9202
law 9209
subst 9204 237 2752 9208 9210
+ 234 25
+ 17 2904
= 9212 9213
+ 451 8
+ 5 1736
= 9215 9216
all 9217
spec 34 236 747
spec 9218 5 9219
spec 9214 218 9220
subst 9201 9202 9184 9211 9221
refl 9197
law 9223
subst 9200 9196 9184 9222 9224
+ 9181 1
+ 112 2904
= 9226 9227
+ 224 1
= 9229 9189
all 9230
spec 23 17 747
spec 9231 236 9232
spec 9228 9179 9233
subst 9183 9197 9185 9225 9234
subst 9183 9185 9174 9195 9235
+ 9178 242
+ 9181 241
= 9238 9226
spec 2841 5 2842
refl 9237
law 9241
subst 9239 242 9179 9240 9242
+ 1 241
= 9175 9244
spec 9206 17 9207
refl 243
law 9247
subst 9245 241 9178 9246 9248
subst 9177 9237 9180 9243 9249
subst 9177 9180 9174 9236 9250
subst 9176 243 9174 9251 9248
+ 2752 255
+ 2863 2607
= 9254 1
+ 5 9178
+ 218 9256
+ 17 9181
+ 236 9258
= 9259 1
+ 218 9178
+ 5 9261
+ 236 9181
+ 17 9263
= 9264 25
+ 236 113
+ 112 852
= 9266 9267
+ 234 8
+ 5 2904
= 9269 9270
all 9271
spec 34 218 747
spec 9272 17 9273
spec 9268 236 9274
refl 9262
law 9276
subst 9265 9261 9173 9275 9277
+ 236 25
+ 17 852
= 9279 9280
spec 9272 5 9273
spec 9281 9178 9282
subst 9260 9262 9174 9278 9283
+ 236 255
+ 218 9285
+ 234 2607
+ 236 9287
= 9288 852
= 9287 1
+ 5 241
+ 17 239
= 9292 25
refl 9291
law 9294
subst 9293 241 9178 9246 9295
spec 9214 17 9220
subst 9290 9291 9256 9296 9297
refl 9286
law 9299
subst 9289 9285 9256 9298 9300
+ 2863 1
+ 236 2904
= 9302 9303
+ 234 5
+ 9305 1
= 9306 9269
all 9307
spec 23 218 747
spec 9308 236 9309
spec 9304 255 9310
subst 9255 9286 9257 9301 9311
subst 9255 9257 9174 9284 9312
+ 2752 18
+ 2863 337
= 9315 9302
refl 9314
law 9317
subst 9316 18 255 9151 9318
+ 1 337
= 9171 9320
refl 9170
law 9322
subst 9321 237 2752 9208 9323
subst 9172 9314 9253 9319 9324
subst 9172 9253 9174 9313 9325
subst 9172 9174 243 9252 9326
= 2242 9171
subst 9328 18 113 8769 9323
subst 9169 9170 243 9327 9329
+ 1 224
= 9331 9168
= 1 7685
refl 235
law 9334
subst 9333 235 237 747 9335
refl 9167
law 9337
subst 9332 237 235 9336 9338
subst 9166 9167 243 9330 9339
+ 127 234
+ 112 9341
+ 1 9342
= 1 9165
+ 9341 256
+ 218 451
+ 5 127
+ 9346 9347
= 9348 1
+ 1 9181
+ 127 9350
+ 127 451
+ 5 9352
+ 218 9353
= 9354 1
+ 127 9181
+ 1 9356
+ 218 9352
+ 5 9358
= 9359 8
+ 218 128
+ 127 223
= 9361 9362
+ 236 8
+ 5 852
= 9364 9365
all 9366
spec 34 127 747
spec 9367 112 9368
spec 9363 234 9369
refl 9357
law 9371
subst 9360 9356 9342 9370 9372
+ 218 8
+ 5 223
= 9374 9375
spec 9367 1 9368
spec 9376 9181 9377
subst 9355 9357 9343 9373 9378
+ 234 256
+ 127 9380
+ 451 9347
+ 218 9382
= 9383 223
= 9382 1
+ 1 239
+ 5 9161
= 9387 8
spec 2955 112 2956
refl 9386
law 9390
subst 9388 239 9181 9389 9391
+ 453 8
+ 453 1
+ 5 9394
= 9393 9395
all 9396
spec 34 234 747
spec 9397 1 9398
spec 9217 112 9399
subst 9385 9386 9350 9392 9400
refl 9381
law 9402
subst 9384 9380 9350 9401 9403
+ 9346 1
+ 218 1736
= 9405 9406
+ 2827 1
= 9408 9364
all 9409
spec 23 127 747
spec 9410 234 9411
spec 9407 256 9412
subst 9349 9381 9351 9404 9413
subst 9349 9351 9343 9379 9414
+ 9341 113
+ 9346 224
= 9417 9405
refl 9416
law 9419
subst 9418 113 256 9146 9420
= 9165 9331
spec 2955 127 2956
refl 9164
law 9424
subst 9422 235 9341 9423 9425
subst 9166 9416 9345 9421 9426
subst 9166 9345 9343 9415 9427
subst 9344 9164 9343 9428 9425
+ 9181 2694
+ 9352 9179
= 9431 1
+ 1 9341
+ 112 9433
all 9376
spec 34 112 747
spec 9435 1 9436
spec 9191 9341 9437
+ 234 2694
+ 112 9439
+ 451 9179
+ 127 9441
= 9442 128
= 9441 1
+ 1 235
+ 5 7685
= 9446 8
refl 9445
law 9448
subst 9447 235 9341 9423 9449
spec 9217 127 9399
subst 9444 9445 9433 9450 9451
refl 9440
law 9453
subst 9443 9439 9433 9452 9454
+ 9352 1
+ 127 1736
= 9456 9457
+ 242 1
= 9459 9374
all 9460
spec 23 112 747
spec 9461 234 9462
spec 9458 2694 9463
subst 9432 9440 9434 9455 9464
subst 9432 9434 9343 9438 9465
+ 9181 128
+ 9352 242
= 9468 9456
spec 8521 1 8522
refl 9467
law 9471
subst 9469 128 2694 9470 9472
+ 1 242
= 9162 9474
refl 240
law 9476
subst 9475 239 9181 9389 9477
subst 9163 9467 9430 9473 9478
subst 9163 9430 9343 9466 9479
subst 9163 9343 9164 9429 9480
subst 9163 9164 243 9340 9481
intro 9482
intro 9483
gen 9484
gen 9485
gen 9486
gen 9487
gen 9488
gen 9489
gen 9490
gen 9491
mp 254 9160 9492
intro 9493
+ 223 337
+ 224 337
= 9495 9496
+ 219 1
= 9408 9498
= 2827 219
imp 9499 9500
+ 8079 1
= 9502 8
= 8079 5
imp 9503 9504
all 9505
spec 40 223 747
spec 9506 224 9507
spec 9501 337 9508
mp 9497 9509 747
intro 9510
+ 2827 220
= 9512 1
+ 219 113
+ 8080 224
= 9515 1
+ 220 18
+ 784 337
= 9518 1
+ 17 2609
+ 5 9520
+ 219 220
= 1 9522
= 9522 1
+ 9347 2607
+ 8453 2609
= 9526 1
+ 127 2607
+ 5 9528
+ 218 2609
+ 17 9530
= 9531 25
= 9530 1
+ 17 220
+ 112 784
= 9535 113
refl 9534
law 9537
subst 9536 220 2609 8523 9538
+ 218 113
+ 112 223
= 9540 9541
spec 9367 17 9368
spec 9542 112 9543
subst 9533 9534 9520 9539 9544
refl 9529
law 9546
subst 9532 9528 9520 9545 9547
+ 8453 1
+ 17 223
= 9549 9550
+ 135 1
+ 112 8
= 9552 9553
all 9554
spec 23 5 747
spec 9555 127 9556
spec 9551 2607 9557
subst 9527 9529 9521 9548 9558
+ 9347 337
+ 8453 220
= 9561 9549
refl 9560
law 9563
subst 9562 337 2607 2697 9564
+ 1 220
= 9522 9566
spec 8521 5 8522
refl 9496
law 9569
subst 9567 224 9347 9568 9570
subst 9524 9560 9525 9565 9571
subst 9524 9525 9521 9559 9572
subst 9523 9496 9521 9573 9570
+ 2609 255
+ 2750 2607
= 9576 1
+ 17 127
+ 5 9578
+ 112 9579
+ 112 218
+ 17 9581
+ 127 9582
= 9583 1
+ 112 9578
+ 5 9585
+ 127 9581
+ 17 9587
= 9588 25
+ 127 113
+ 112 128
= 9590 9591
spec 9435 17 9436
spec 9592 127 9593
refl 9586
law 9595
subst 9589 9585 9520 9594 9596
+ 127 25
+ 17 128
= 9598 9599
spec 9435 5 9436
spec 9600 9578 9601
subst 9584 9586 9521 9597 9602
+ 127 255
+ 112 9604
+ 218 2607
+ 127 9606
= 9607 128
= 9606 1
+ 5 133
+ 17 4296
= 9611 25
spec 8521 17 8522
refl 9610
law 9614
subst 9612 133 9578 9613 9615
+ 218 25
= 9617 9550
spec 9367 5 9368
spec 9618 17 9619
subst 9609 9610 9579 9616 9620
refl 9605
law 9622
subst 9608 9604 9579 9621 9623
+ 2750 1
= 9625 9362
spec 9461 127 9462
spec 9626 255 9627
subst 9577 9605 9580 9624 9628
subst 9577 9580 9521 9603 9629
+ 2609 18
+ 2750 337
= 9632 9625
refl 9631
law 9634
subst 9633 18 255 9151 9635
= 9518 9320
refl 9517
law 9638
subst 9637 220 2609 8523 9639
subst 9519 9631 9575 9636 9640
subst 9519 9575 9521 9630 9641
subst 9519 9521 9496 9574 9642
= 9331 9518
+ 784 1
= 9645 9518
subst 9646 18 113 8769 9639
subst 9644 220 219 8539 9647
subst 9516 9517 9496 9643 9648
+ 1 9582
= 1 9515
+ 8453 256
+ 8455 9347
= 9653 1
+ 1 9581
+ 17 9655
+ 5 113
= 9553 9657
spec 9192 1 9193
spec 9658 9581 9659
+ 218 256
+ 17 9661
+ 236 9347
+ 112 9663
= 9664 113
= 9663 1
+ 1 4296
+ 5 4315
= 9668 8
spec 2841 112 2842
refl 9667
law 9671
subst 9669 4296 9581 9670 9672
spec 9272 1 9273
spec 9366 112 9674
subst 9666 9667 9655 9673 9675
refl 9662
law 9677
subst 9665 9661 9655 9676 9678
+ 8455 1
= 9680 9267
spec 9231 218 9232
spec 9681 256 9682
subst 9654 9662 9656 9679 9683
subst 9654 9656 9650 9660 9684
+ 8453 113
+ 8455 224
= 9687 9680
refl 9686
law 9689
subst 9688 113 256 9146 9690
= 9515 9331
refl 9514
law 9693
subst 9692 219 8453 8479 9694
subst 9516 9686 9652 9691 9695
subst 9516 9652 9650 9685 9696
subst 9651 9514 9650 9697 9694
+ 8520 2607
+ 5 236
+ 9700 2609
= 9701 1
+ 1 9606
+ 236 2609
+ 5 9704
= 9705 8
= 9704 1
+ 112 4315
= 9708 113
refl 9611
law 9710
subst 9709 4296 9581 9670 9711
spec 9268 112 9274
subst 9707 9611 9582 9712 9713
refl 9703
law 9715
subst 9706 9606 9582 9714 9716
+ 9700 1
= 9718 9365
spec 23 1 747
spec 22 218 9720
spec 9719 2607 9721
subst 9702 9703 9650 9717 9722
+ 8520 337
+ 9700 220
= 9725 9718
refl 9724
law 9727
subst 9726 337 2607 2697 9728
= 9512 9566
spec 2841 1 2842
refl 9495
law 9732
subst 9730 223 8520 9731 9733
subst 9513 9724 9699 9729 9734
subst 9513 9699 9650 9723 9735
subst 9513 9650 9514 9698 9736
subst 9513 9514 9496 9649 9737
mp 9497 9511 9738
intro 9739
intro 9740
gen 9741
gen 9742
gen 9743
gen 9744
gen 9745
gen 9746
mp 233 9494 9747
intro 9748
imp 117 89
= 208 207
= 25 112
imp 9752 89
all 9753
imp 9754 89
= 113 127
imp 9756 89
all 9757
imp 9758 89
= 207 6256
= 17 112
imp 9760 9761
imp 9759 9762
= 6256 208
= 112 5
imp 9764 9765
imp 549 9766
all 9767
spec 213 5 747
spec 9768 17 9769
spec 9763 1 9770
imp 4903 89
= 8 127
imp 9773 89
all 9774
imp 9775 89
imp 9772 9776
spec 197 17 747
spec 9777 5 9778
mp 9750 9779 747
mp 9755 9771 9780
= 1 6270
subst 9782 207 208 747 6283
mp 9751 9781 9783
subst 6239 5 17 9784 6241
mp 37 747 9785
intro 9786
= 6256 207
= 112 17
imp 9788 9789
imp 132 9790
= 223 17
imp 9792 89
all 9793
imp 9794 89
imp 9795 6263
all 9796
spec 213 17 747
spec 9797 5 9798
spec 9791 1 9799
mp 117 9800 747
mp 209 9801 747
mp 37 747 9802
intro 9803
mp 9750 9787 9804
intro 9805
dne 9806
intro 9807
gen 9808
gen 9809
gen 9810
mp 217 9749 9811
intro 9812
= 5182 0
= 127 1
= 127 128
= 1 874
refl 885
law 9818
subst 9817 885 112 901 9819
subst 9816 0 1 880 9820
subst 9815 113 17 747 9821
intro 9822
+ 64 1
= 9824 0
= 2519 0
imp 9826 182
spec 205 64 747
spec 9827 1 9828
+ 2516 5
= 9830 1
* 5 159
= 1 9832
mulS 1 5
law 9834
refl 5182
law 9836
subst 9833 5182 9824 9835 9837
subst 9831 5182 0 747 9838
mp 9825 9829 9839
mp 182 9823 9840
intro 9841
+ 6270 5182
+ 6270 0
= 9843 9844
+ 1 9832
= 9846 5163
= 9832 0
imp 9847 9848
* 17 692
+ 1 9850
= 9851 13
= 9850 5
imp 9852 9853
all 9854
spec 46 5182 747
spec 9855 0 9856
spec 9849 6270 9857
* 127 159
+ 9859 9832
= 9860 1
* 113 6
* 224 159
= 9863 1
* 17 6
* 112 159
= 9866 1
+ 9859 0
= 1 9868
add0 6270
law 9870
refl 9844
law 9872
subst 9869 9844 6270 9871 9873
= 1 9859
refl 6270
law 9876
subst 9875 6270 9865 747 9877
subst 9867 6270 9844 9874 9878
* 1 159
= 9863 9880
refl 9862
law 9882
subst 9881 113 17 747 9883
subst 9864 9865 9844 9879 9884
+ 5874 112
+ 64 9886
+ 1 9887
= 1 9863
* 256 353
* 9347 6133
= 9891 1
+ 1 64
+ 9893 9886
+ 5 2516
+ 9895 1
+ 5 2519
= 9896 9897
spec 22 64 9720
spec 9898 9886 9899
* 1 353
* 112 353
+ 9901 9902
* 5 6133
* 127 6133
+ 9904 9905
= 9906 1
+ 9893 9902
+ 9895 9905
= 9909 9896
= 9905 1
+ 112 5874
spec 2695 5874 2696
* 112 51
+ 9914 148
* 127 51
+ 9916 146
= 9917 1
+ 112 148
+ 127 146
= 9920 128
refl 9919
law 9922
subst 9921 148 5874 5885 9923
= 9917 6034
spec 53 112 747
refl 9915
law 9927
subst 9925 9914 112 9926 9928
subst 9918 9919 9912 9924 9929
* 127 392
+ 9916 282
= 9931 9932
spec 2655 51 2656
spec 9933 5 9934
subst 9911 9915 9912 9930 9935
subst 9911 9912 9886 9913 9936
refl 9908
law 9938
subst 9910 9902 9886 9937 9939
+ 1 9905
= 9906 9941
= 9904 1
+ 52 64
+ 5098 2516
+ 1 2516
= 9945 9946
refl 9944
law 9948
subst 9947 52 1 5102 9949
spec 5108 5 5109
subst 9943 9944 9893 9950 9951
refl 9903
law 9953
subst 9942 9901 9893 9952 9954
subst 9907 9908 9894 9940 9955
* 9347 1
+ 59 282
= 9957 9958
spec 79 112 2577
spec 9959 353 9960
subst 9892 9903 9894 9956 9961
subst 9892 9894 9888 9900 9962
* 256 6
* 9347 159
= 9965 9957
= 159 1
spec 2585 51 2586
+ 17 51
= 1 9969
= 9969 1
s 1757
= 9972 184
refl 5165
law 9974
subst 9973 1823 5 1825 9975
addS 5 0
law 9977
subst 9971 5165 6 9976 9978
refl 5160
law 9980
subst 9970 5160 6 9979 9981
subst 9967 5160 353 9968 9982
refl 9964
law 9984
subst 9966 6 353 9983 9985
subst 9881 113 256 9146 9883
subst 9864 9964 9890 9986 9987
subst 9864 9890 9888 9963 9988
subst 9889 9862 9888 9989 9883
+ 9886 9893
+ 827 127
+ 9992 9895
= 9993 1
+ 64 112
+ 1 9995
+ 5874 9996
+ 2516 127
+ 5 9998
+ 827 9999
= 10000 1
+ 5874 9995
+ 1 10002
+ 827 9998
+ 5 10004
= 10005 8
+ 827 2519
+ 2516 5879
= 10007 10008
spec 8406 64 8407
spec 10009 112 10010
refl 10003
law 10012
subst 10006 10002 9887 10011 10013
+ 827 8
+ 5 5879
= 10015 10016
spec 8406 1 8407
spec 10017 9995 10018
subst 10001 10003 9888 10014 10019
+ 112 9893
+ 5874 10021
+ 127 9895
+ 827 10023
= 10024 5879
= 10023 1
+ 112 64
+ 1 10027
+ 127 2516
+ 5 10029
= 10030 8
spec 2695 64 2696
refl 10028
law 10033
subst 10031 10027 9995 10032 10034
spec 9191 64 9437
subst 10026 10028 9996 10035 10036
refl 10022
law 10038
subst 10025 10021 9996 10037 10039
+ 9992 1
+ 827 128
= 10041 10042
spec 8443 112 8444
spec 10043 9893 10044
subst 9994 10022 9997 10040 10045
subst 9994 9997 9888 10020 10046
+ 9886 5182
+ 9992 9832
= 10049 10041
= 9832 1
= 9832 59
subst 10052 6 353 9983 9837
subst 10051 9901 9893 9952 10053
refl 10048
law 10055
subst 10050 5182 9893 10054 10056
= 9860 9846
= 9859 1
= 9859 282
subst 10060 6 353 9983 9877
subst 10059 9902 9886 9937 10061
refl 9843
law 10063
subst 10058 6270 9886 10062 10064
subst 9861 10048 9991 10057 10065
subst 9861 9991 9888 10047 10066
subst 9861 9888 9862 9990 10067
subst 9861 9862 9844 9885 10068
mp 9845 9858 10069
mp 9814 9842 10070
mp 9789 747 10071
intro 10072
gen 10073
mp 116 747 10074
intro 10075
dne 10076
intro 10077
intro 10078
gen 10079
gen 10080
gen 10081
mp 214 9813 10082
intro 10083
+ 5 184
= 10085 0
= 184 0
imp 10086 10087
imp 204 10088
all 10089
= 5163 0
= 0 0
imp 10091 10092
ind 204
intro 5483
mp 10093 10094 10095
= 9 0
nz 8
law 10098
s 18
= 10100 1
+ 17 6
= 1 10102
addS 5 1
law 10104
refl 10085
law 10106
subst 10103 10085 9 10105 10107
subst 10101 10085 0 747 10108
mp 10097 10099 10109
intro 10110
dne 10111
intro 10112
intro 10113
gen 10114
mp 10090 10096 10115
gen 10116
mp 206 10084 10117
intro 10118
spec 389 1 747
+ 386 5
= 10121 1
= 1 133
refl 135
law 10124
subst 10123 135 17 747 10125
subst 865 17 135 10126 867
= 10121 128
+ 51 256
+ 112 184
+ 127 6
= 1 10131
= 10131 1
+ 112 392
+ 127 353
= 10135 1
+ 51 113
+ 51 224
= 10138 392
refl 10137
law 10140
subst 10139 113 256 9146 10141
+ 127 392
+ 51 128
= 10143 10144
spec 9435 51 9436
spec 10145 1 10146
subst 10136 10137 10129 10142 10147
= 10131 128
refl 10130
law 10150
subst 10149 184 392 5178 10151
subst 10133 10134 10129 10148 10152
subst 10132 10130 10129 10153 10151
+ 427 1
+ 1088 5
= 10156 1
+ 1088 1
= 10158 10144
spec 3713 112 3714
spec 10159 1 10160
subst 10157 10137 10129 10142 10161
= 10121 13
refl 693
law 10164
subst 10163 692 427 6066 10165
subst 10122 10155 10129 10162 10166
subst 10122 10129 10130 10154 10167
subst 10128 184 5 6281 10168
subst 10122 135 17 10127 10169
mp 6309 10120 10170
intro 10171
mp 391 747 10172
intro 10173
gen 10174
mp 187 6253 10175
intro 10176
dne 10177
mp 6312 747 10178
intro 10179
= 112 1
= 112 113
= 1 885
add0 17
law 10184
refl 1757
law 10186
subst 10183 1757 17 10185 10187
subst 10182 0 1 880 10188
subst 10181 25 5 747 10189
mp 37 747 10190
intro 10191
dne 10192
mp 6312 747 10193
intro 10194
mp 183 10180 10195
intro 10196
dne 10197
mp 6312 747 10198
intro 10199
gen 10200
mp 107 747 10201
intro 10202
dne 10203
intro 10204
intro 10205
gen 10206
gen 10207
mp 202 10119 10208
intro 10209
= 8 159
imp 10211 89
all 10212
imp 10213 89
imp 498 10214
all 10215
imp 197 10216
all 10217
imp 97 89
imp 203 89
all 10220
imp 10221 89
imp 10219 10222
all 10223
ind 197
mp 97 747 5798
intro 10226
dne 10227
intro 10228
gen 10229
mp 10224 10225 10230
= 25 692
imp 10232 89
all 10233
imp 10234 89
= 8 386
imp 10236 89
all 10237
imp 10238 89
spec 165 17 6327
spec 9777 1 747
= 387 5
imp 10242 89
all 10243
imp 10244 89
= 387 6
imp 10246 89
all 10247
imp 10248 89
imp 4903 10249
spec 166 17 747
spec 10250 1 10251
mp 121 10252 747
subst 10245 184 5 6281 10253
mp 6312 747 10254
intro 10255
mp 5282 10241 10256
mp 5286 10240 10257
subst 10239 184 5 6281 10258
mp 10235 747 10259
intro 10260
gen 10261
mp 187 6253 10262
intro 10263
dne 10264
mp 10214 747 10265
intro 10266
= 8 692
imp 10268 89
all 10269
imp 10270 89
spec 97 6 747
subst 10271 0 1 880 10272
mp 10214 747 10273
intro 10274
mp 183 10267 10275
intro 10276
dne 10277
intro 10278
gen 10279
intro 10280
gen 10281
mp 10218 10231 10282
mp 198 10210 10283
intro 10284
imp 10087 89
= 6 184
imp 10287 89
all 10288
imp 10289 89
imp 10286 10290
imp 189 10291
all 10292
imp 10092 89
= 0 184
imp 10295 89
all 10296
imp 10297 89
imp 10294 10298
ind 189
mp 10092 747 5483
intro 10301
dne 10302
intro 10303
mp 10299 10300 10304
= 184 184
spec 10288 1 747
refl 184
law 10308
mp 10306 10307 10309
intro 10310
intro 10311
intro 10312
gen 10313
mp 10293 10305 10314
mp 190 10285 10315
intro 10316
= 160 17
imp 10318 89
all 10319
imp 10320 89
spec 172 5 747
= 387 17
imp 10323 89
all 10324
imp 10325 89
imp 108 10245
imp 10326 10327
all 10328
spec 125 6 747
spec 10329 1 10330
spec 6318 5 10331
mp 177 10332 747
spec 110 1 747
spec 109 5 10334
subst 6239 5 1 747 6241
mp 877 10335 10336
mp 195 10333 10337
mp 10321 10322 10338
intro 10339
intro 10340
gen 10341
gen 10342
mp 181 10317 10343
intro 10344
nz 1
law 10346
= 10085 1823
+ 1 6
= 10349 5163
= 6 0
imp 10350 10351
+ 1 159
= 10353 13
= 159 5
imp 10354 10355
all 10356
spec 46 184 747
spec 10357 0 10358
spec 10352 5 10359
= 10102 1
+ 159 5
= 10362 1
subst 10363 5 1823 6190 747
+ 51 13
= 1 10362
+ 6133 5
= 10367 1
+ 51 18
= 10369 392
refl 3711
law 10371
subst 10370 8 13 2587 10372
+ 6133 1
+ 51 25
= 10374 10375
spec 3713 5 3714
spec 10376 1 10377
subst 10368 3711 10365 10373 10378
= 10362 13
refl 7
law 10381
subst 10380 6 353 9983 10382
subst 10363 3710 10365 10379 10383
subst 10366 7 10365 10384 10382
+ 5 392
+ 17 353
= 10387 1
+ 17 392
= 10389 10375
all 9658
spec 34 5 747
spec 10391 51 10392
spec 10390 1 10393
subst 10388 3711 10365 10373 10394
= 10102 25
subst 10396 184 392 5178 10107
subst 10361 10386 10365 10395 10397
subst 10361 10365 7 10385 10398
subst 10361 7 1823 10364 10399
mp 10348 10360 10400
mp 10087 10347 10401
mp 89 747 10402
intro 10403
gen 10404
mp 170 747 10405
intro 10406
dne 10407
intro 10408
gen 10409
mp 173 10345 10410
intro 10411
= 693 159
imp 10413 89
all 10414
imp 10415 89
spec 10414 1 747
= 4329 184
= 1 135
refl 25
law 10420
subst 10419 25 5 747 10421
subst 6239 5 25 10422 6241
= 4329 1
+ 51 42
s 25
= 1 4330
= 4330 1
+ 42 51
+ 5 112
+ 10430 51
= 10431 1
+ 1 6133
= 10386 3711
spec 34 1 747
spec 33 51 10435
spec 10434 17 10436
+ 1 9969
+ 5 6049
= 10439 8
spec 9149 51 9150
refl 10438
law 10442
subst 10440 9969 6133 10441 10443
+ 10430 1
= 10445 9657
spec 22 17 9720
spec 10446 51 10447
subst 10432 10438 10433 10444 10448
subst 10432 10433 10425 10437 10449
s 42
= 1 10431
+ 42 0
s 10453
+ 10430 0
s 10455
= 10456 184
add0 42
law 10458
refl 10454
law 10460
subst 10457 10453 42 10459 10461
addS 42 0
law 10463
subst 10432 10454 10451 10462 10464
refl 10429
law 10466
subst 10452 10429 10451 10465 10467
= 4330 184
spec 9149 1 9150
refl 10426
law 10471
subst 10469 25 42 10470 10472
subst 10428 10451 10429 10468 10473
subst 10428 10429 10425 10450 10474
subst 10427 10426 10425 10475 10472
+ 427 5
= 10477 1
+ 51 135
= 10479 392
refl 10375
law 10481
subst 10480 25 42 10470 10482
= 10155 10137
spec 3713 17 3714
spec 10484 1 10485
subst 10478 10375 10425 10483 10486
= 4329 13
= 692 1
= 1 6049
= 6049 1
= 6054 184
refl 9972
law 10493
subst 10492 1757 17 10185 10494
addS 17 0
law 10496
subst 10491 9972 159 10495 10497
refl 9969
law 10499
subst 10490 9969 159 10498 10500
subst 10489 9969 6133 10441 10501
refl 160
law 10503
subst 10488 159 6133 10502 10504
subst 10424 10374 10425 10487 10505
subst 10424 10425 10426 10476 10506
subst 10418 25 5 10423 10507
mp 161 10417 10508
intro 10509
mp 10416 747 10510
intro 10511
gen 10512
mp 107 747 10513
intro 10514
dne 10515
intro 10516
gen 10517
gen 10518
mp 167 10412 10519
intro 10520
= 5963 146
imp 10522 89
all 10523
imp 10524 89
= 5975 4180
imp 10526 89
all 10527
imp 10528 89
+ 5874 282
+ 4180 10530
= 10531 146
spec 10527 10530 747
+ 827 64
+ 5825 10534
= 10535 4200
= 1 241
refl 242
law 10538
subst 10537 242 127 747 10539
subst 855 127 242 10540 857
* 241 5
+ 827 10542
+ 5825 10543
* 241 1
= 10544 10545
subst 8768 113 17 747 8767
subst 865 17 113 10547 867
= 10544 1
+ 5874 709
+ 3744 10550
+ 64 10551
* 242 113
* 241 224
= 1 10554
= 10554 1
* 9179 256
* 9178 9347
= 10558 1
+ 64 5874
+ 3744 709
+ 10560 10561
+ 2516 827
+ 830 710
+ 10563 10564
= 10565 1
+ 5874 10561
+ 64 10567
+ 827 10564
+ 2516 10569
= 10570 2519
spec 8402 709 8408
refl 10568
law 10573
subst 10571 10567 10551 10572 10574
+ 10563 1
= 10576 10008
spec 8827 5874 8828
spec 10577 10561 10578
subst 10566 10568 10552 10575 10579
* 5 256
* 218 256
+ 10581 10582
* 17 9347
* 236 9347
+ 10584 10585
= 10586 1
+ 10560 10582
+ 10563 10585
= 10589 10576
= 10585 1
+ 288 4180
+ 2813 5825
= 10593 1
+ 3744 4180
+ 830 5825
= 10596 8126
refl 10595
law 10598
subst 10597 4180 709 7970 10599
+ 1 5825
= 10593 10601
refl 10592
law 10603
subst 10602 288 3744 6460 10604
subst 10594 10595 10561 10600 10605
spec 2799 1 2800
spec 2815 112 10607
subst 10591 10592 10561 10606 10608
refl 10588
law 10610
subst 10590 10582 10561 10609 10611
+ 1 10585
= 10586 10613
= 10584 1
+ 59 5874
+ 69 827
= 10617 5880
refl 10616
law 10619
subst 10618 59 64 2547 10620
spec 72 112 2556
subst 10615 10616 10560 10621 10622
refl 10583
law 10624
subst 10614 10581 10560 10623 10625
subst 10587 10588 10562 10612 10626
* 9178 1
+ 70 1861
= 10628 10629
* 135 1
+ 284 59
= 10631 10632
all 10633
spec 80 5 747
spec 10634 218 10635
spec 10630 256 10636
subst 10559 10583 10562 10627 10637
subst 10559 10562 10552 10580 10638
* 9179 113
* 9178 224
= 10641 10628
refl 10640
law 10643
subst 10642 113 256 9146 10644
* 1 224
= 10554 10646
refl 10553
law 10648
subst 10647 242 9179 9240 10649
subst 10556 10640 10557 10645 10650
subst 10556 10557 10552 10639 10651
subst 10555 10553 10552 10652 10649
+ 3744 5874
+ 64 10654
+ 709 10655
+ 830 827
+ 2516 10657
+ 710 10658
= 10659 1
+ 709 10654
+ 64 10661
+ 710 10657
+ 2516 10663
= 10664 2519
= 10663 1
+ 709 5874
+ 3744 10667
+ 710 827
+ 830 10669
= 10670 8126
spec 7880 5874 7881
refl 10668
law 10673
subst 10671 10667 10550 10672 10674
+ 710 8126
+ 830 915
= 10676 10677
spec 7939 3744 7940
spec 10678 5874 10679
subst 10666 10668 10551 10675 10680
refl 10662
law 10682
subst 10665 10661 10551 10681 10683
+ 710 2519
+ 2516 915
= 10685 10686
spec 7939 64 7940
spec 10687 10654 10688
subst 10660 10662 10552 10684 10689
+ 5874 8511
+ 709 10691
+ 710 10543
= 10693 915
= 10543 1
+ 64 3744
+ 5874 10696
+ 2516 830
+ 827 10698
= 10699 1
+ 5874 3744
+ 64 10701
+ 827 830
+ 2516 10703
= 10704 2519
spec 5881 3744 5882
refl 10702
law 10707
subst 10705 10701 10654 10706 10708
spec 10009 3744 10010
subst 10700 10702 10655 10709 10710
= 10543 5879
= 10542 1
* 9179 1
* 9178 5
= 10715 1
+ 59 288
+ 69 2813
= 10718 1
+ 64 288
+ 2516 2813
= 10721 2519
refl 10720
law 10723
subst 10722 288 3744 6460 10724
= 10718 8253
refl 10717
law 10727
subst 10726 59 64 2547 10728
subst 10719 10720 10696 10725 10729
spec 10630 1 10636
subst 10716 10717 10696 10730 10731
= 10542 64
refl 8511
law 10734
subst 10733 242 9179 9240 10735
subst 10713 10714 10696 10732 10736
refl 10691
law 10738
subst 10712 8511 10696 10737 10739
subst 10695 10697 10655 10711 10740
refl 10692
law 10742
subst 10694 10691 10655 10741 10743
+ 1 10543
= 10544 10745
+ 4180 10691
refl 10747
law 10748
subst 10746 4180 709 7970 10749
subst 10549 10692 10656 10744 10750
subst 10549 10656 10552 10690 10751
subst 10549 10552 10553 10653 10752
subst 10546 113 17 10548 10753
subst 10536 242 127 10541 10754
mp 10532 10533 10755
intro 10756
mp 10529 747 10757
intro 10758
gen 10759
mp 116 747 10760
intro 10761
dne 10762
mp 10525 747 10763
intro 10764
gen 10765
mp 131 747 10766
intro 10767
dne 10768
intro 10769
intro 10770
gen 10771
gen 10772
gen 10773
gen 10774
mp 158 10521 10775
intro 10776
+ 4296 1
= 10778 133
imp 10779 89
all 10780
imp 10781 89
+ 4315 1
= 10783 4296
imp 10784 89
all 10785
imp 10786 89
+ 4296 8
= 10788 133
spec 10785 8 747
+ 4315 18
= 10791 256
+ 241 1
= 10791 10793
= 10791 1
+ 5 9581
+ 1 10796
+ 242 113
+ 241 224
= 1 10799
= 10799 1
+ 9179 256
+ 9178 9347
= 10803 1
+ 5 9655
spec 10391 1 10392
spec 32 9581 10806
+ 5 9661
+ 17 9663
= 10809 25
refl 10808
law 10811
subst 10810 9661 9655 9676 10812
+ 9178 1
= 10814 9280
spec 9555 218 9556
spec 10815 256 10816
subst 10804 10808 10805 10813 10817
subst 10804 10805 10797 10807 10818
+ 9179 113
+ 9178 224
= 10821 10814
refl 10820
law 10823
subst 10822 113 256 9146 10824
= 10799 9331
refl 10798
law 10827
subst 10826 242 9179 9240 10828
subst 10801 10820 10802 10825 10829
subst 10801 10802 10797 10819 10830
subst 10800 10798 10797 10831 10828
+ 9581 13
+ 127 236
+ 10834 255
= 10835 1
+ 1 9179
+ 112 10837
+ 127 9256
= 10839 1
+ 112 9179
+ 1 10841
+ 127 9178
+ 5 10843
= 10844 8
spec 9600 218 9601
refl 10842
law 10847
subst 10845 10841 10796 10846 10848
spec 9191 9179 9437
subst 10840 10842 10797 10849 10850
+ 218 13
+ 112 10852
+ 127 9285
= 10854 128
= 9285 1
= 9291 8
refl 9474
law 10858
subst 10857 242 9179 9240 10859
spec 9366 5 9674
subst 10856 9474 10837 10860 10861
refl 10853
law 10863
subst 10855 10852 10837 10862 10864
+ 10834 1
+ 127 852
= 10866 10867
spec 9461 218 9462
spec 10868 13 10869
subst 10836 10853 10838 10865 10870
subst 10836 10838 10797 10851 10871
+ 9581 8
+ 10834 18
= 10874 10866
refl 10873
law 10876
subst 10875 8 13 2587 10877
+ 1 18
= 10791 10879
refl 10788
law 10881
subst 10880 4296 9581 9670 10882
subst 10795 10873 10833 10878 10883
subst 10795 10833 10797 10872 10884
subst 10795 10797 10798 10832 10885
subst 10794 113 17 10548 10886
subst 10792 242 127 10541 10887
mp 10789 10790 10888
intro 10889
mp 10787 747 10890
intro 10891
gen 10892
mp 116 747 10893
intro 10894
dne 10895
mp 10782 747 10896
intro 10897
gen 10898
mp 131 747 10899
intro 10900
dne 10901
intro 10902
intro 10903
gen 10904
gen 10905
gen 10906
gen 10907
mp 145 10777 10908
intro 10909
= 9189 17
spec 3517 8 747
+ 218 18
= 10913 1
= 10913 13
= 1 127
= 1 219
refl 224
law 10918
subst 10917 224 112 747 10919
refl 112
law 10921
subst 10916 112 224 10920 10922
+ 1 9347
+ 219 5
= 1 10925
= 10925 1
+ 9347 1
+ 8453 5
= 10929 1
+ 5 2694
spec 32 127 10806
+ 17 242
= 10933 25
refl 9190
law 10935
subst 10934 128 2694 9470 10936
spec 9551 1 9557
subst 10930 9190 10931 10937 10938
subst 10930 10931 10924 10932 10939
= 10925 13
refl 9229
law 10942
subst 10941 224 9347 9568 10943
subst 10927 10928 10924 10940 10944
subst 10926 9229 10924 10945 10943
+ 127 13
+ 218 255
= 10948 1
+ 5 219
= 10950 8
refl 9331
law 10952
subst 10951 224 9347 9568 10953
spec 9376 5 9377
subst 10949 9331 10924 10954 10955
= 10913 223
refl 9189
law 10958
subst 10957 8 13 2587 10959
subst 10914 10947 10924 10956 10960
subst 10914 10924 9229 10946 10961
subst 10915 224 112 10923 10962
subst 10914 113 17 10548 10963
mp 10911 10912 10964
intro 10965
mp 3519 747 10966
intro 10967
gen 10968
mp 116 747 10969
intro 10970
dne 10971
mp 549 747 10972
intro 10973
gen 10974
mp 116 747 10975
intro 10976
dne 10977
intro 10978
intro 10979
gen 10980
gen 10981
gen 10982
mp 126 10910 10983
intro 10984
= 1823 1
spec 106 0 747
= 1757 1
subst 10988 5 1 747 1825
mp 10986 10987 10989
intro 10990
intro 10991
gen 10992
gen 10993
mp 111 10985 10994
intro 10995
= 3738 184
spec 100 51 747
= 1 6
subst 10999 184 392 5178 10309
subst 5162 392 184 11000 5159
mp 10997 10998 11001
intro 11002
gen 11003
mp 103 10996 11004
intro 11005
spec 95 1 747
spec 3 1 747
mp 3 11007 11008
intro 11009
gen 11010
mp 98 11006 11011
intro 11012
= 5163 1
spec 90 0 747
mp 11014 11015 5168
intro 11016
gen 11017
mp 93 11013 11018
intro 11019
* 69 184
* 17 208
= 11021 11022
imp 84 11023
all 11024
* 59 0
* 5 859
= 11026 11027
ind 84
* 69 0
= 11030 1
= 849 70
= 1 911
mul0 1
law 11034
refl 859
law 11036
subst 11033 859 0 11035 11037
refl 911
law 11039
subst 11032 0 859 11038 11040
= 1 849
subst 11042 911 0 925 11040
subst 5474 911 11027 11041 11043
mul0 59
law 11045
subst 11031 0 11027 11044 11046
mp 11028 11029 11047
* 319 6
= 11049 1
+ 82 69
* 319 5
+ 11052 319
= 11053 1
+ 83 69
* 112 69
+ 11056 319
= 11057 1
+ 59 5
* 17 11059
+ 69 17
* 112 11061
= 11062 284
= 1 9865
mulS 5 1
law 11065
refl 208
law 11067
subst 11064 208 11059 11066 11068
refl 11060
law 11070
subst 11063 11059 208 11069 11071
= 1 11062
+ 69 1
* 112 11074
+ 11056 284
= 11075 11076
spec 2671 59 2672
spec 11077 5 11078
subst 11073 11060 11055 11079 11071
subst 11058 11060 11022 11072 11080
+ 1 319
= 11053 11082
refl 11051
law 11084
subst 11083 82 83 747 11085
subst 11054 11055 11022 11081 11086
mulS 69 1
law 11088
subst 11050 11051 11022 11087 11089
intro 11090
gen 11091
mp 11025 11048 11092
gen 11093
gen 11094
mp 87 11020 11095
intro 11096
* 337 5
= 11098 1
* 5 337
= 11100 1
+ 1075 64
+ 5874 2516
= 11103 1
+ 70 64
+ 148 2516
+ 148 1
= 11106 11107
spec 66 1 747
spec 65 5 11109
refl 11105
law 11111
subst 11108 64 59 11110 11112
= 11103 9946
spec 65 17 11109
refl 11102
law 11116
subst 11114 1075 70 11115 11117
subst 11104 11105 77 11113 11118
* 5 113
+ 5874 59
= 11120 11121
spec 73 17 2567
spec 11122 5 11123
subst 11101 11102 77 11119 11124
* 337 1
* 1 337
= 11126 11127
spec 66 18 747
spec 11128 1 11129
subst 11099 2591 77 11125 11130
gen 11131
gen 11132
gen 11133
mp 81 11097 11134
intro 11135
* 17 10085
+ 69 207
= 11137 11138
imp 72 11139
all 11140
* 5 5163
+ 59 911
= 11142 11143
ind 72
* 17 1823
= 11146 1
= 69 1
+ 59 0
+ 69 0
= 11150 11074
refl 11149
law 11152
subst 11151 0 911 11043 11153
= 1 11150
add0 59
law 11156
subst 11155 11149 59 11157 11153
subst 11148 11149 11143 11154 11158
= 11146 70
refl 11142
law 11161
subst 11160 5163 1 5168 11162
subst 11147 59 11143 11159 11163
mp 11144 11145 11164
* 112 10102
= 11166 1
* 17 9
* 112 10100
= 11169 1
+ 68 17
* 112 18
+ 11172 112
= 11173 1
+ 71 17
+ 319 148
+ 11176 112
= 11177 1
+ 70 17
+ 69 11179
+ 148 112
+ 319 11181
+ 319 1
= 11182 11183
mulS 17 1
law 11185
subst 9782 207 11179 11186 6283
refl 11180
law 11188
subst 11184 11179 207 11187 11189
+ 11176 1
+ 319 11107
= 11191 11192
+ 1069 5
+ 11194 1
+ 1069 8
= 11195 11196
all 11197
spec 23 69 747
spec 11198 70 11199
spec 11193 17 11200
subst 11178 11180 11138 11190 11201
= 11173 256
refl 11171
law 11204
subst 11203 68 71 747 11205
subst 11174 11175 11138 11202 11206
mulS 17 8
law 11208
subst 11170 11171 11138 11207 11209
= 11166 284
refl 11137
law 11212
subst 11211 10085 9 10105 11213
subst 11167 11168 11138 11210 11214
intro 11215
gen 11216
mp 11141 11165 11217
gen 11218
gen 11219
mp 75 11136 11220
intro 11221
* 184 5
= 208 11223
imp 65 11224
all 11225
= 859 48
ind 65
= 911 1
* 0 5
= 1 11230
spec 49 1 747
refl 48
law 11233
subst 11231 48 0 11232 11234
subst 11229 0 48 11235 11035
mp 11227 11228 11236
= 9865 1
= 11061 1
+ 64 5
* 6 17
= 1 11241
spec 62 1 747
spec 61 5 11243
refl 11223
law 11245
subst 11242 11223 11240 11244 11246
= 11061 42
refl 11059
law 11249
subst 11248 59 64 747 11250
subst 11239 11240 11223 11247 11251
subst 11238 11059 11223 11252 11066
intro 11253
gen 11254
mp 11226 11237 11255
gen 11256
mp 67 11222 11257
intro 11258
* 6 184
+ 208 184
= 11260 11261
imp 61 11262
all 11263
* 184 0
+ 859 0
= 11265 11266
ind 61
* 6 0
= 11269 1
+ 911 0
= 1 11271
add0 859
law 11273
refl 11266
law 11275
subst 11272 11266 859 11274 11276
subst 5474 859 11266 11277 11038
mul0 184
law 11279
subst 11270 0 11266 11278 11280
mp 11267 11268 11281
* 159 6
= 11283 1
+ 58 6
* 159 5
+ 11286 159
= 11287 1
+ 60 6
+ 69 5
+ 11290 159
= 11291 1
+ 60 5
s 11293
+ 11290 17
s 11295
= 11296 1
+ 11059 1
s 11298
+ 11061 5
s 11300
= 11301 1
+ 11059 184
+ 11061 6
= 11304 10349
refl 11303
law 11306
subst 11305 11059 208 11069 11307
= 1 11304
addS 11059 1
law 11310
subst 11309 11303 11299 11311 11307
subst 11302 11303 11261 11308 11312
= 11296 184
+ 11290 1
+ 11074 5
= 11315 11316
+ 319 5
+ 11318 1
+ 11183 5
= 11319 11320
all 11321
spec 29 59 747
spec 11322 1 11323
spec 11317 5 11324
refl 11294
law 11326
subst 11314 11293 11298 11325 11327
subst 11297 11299 11261 11313 11328
addS 60 5
law 11330
subst 11292 11294 11261 11329 11331
= 11287 10353
refl 11285
law 11334
subst 11333 58 60 747 11335
subst 11288 11289 11261 11332 11336
mulS 6 1
law 11338
subst 11284 11285 11261 11337 11339
intro 11340
gen 11341
mp 11264 11282 11342
gen 11343
mp 63 11259 11344
intro 11345
* 51 184
= 11347 184
imp 56 11348
all 11349
* 51 0
= 11351 0
ind 56
mul0 51
law 11354
mp 11352 11353 11355
* 51 6
= 11357 1
+ 55 51
+ 5120 51
= 11360 1
+ 55 0
s 11362
+ 5120 0
s 11364
= 11365 1
s 55
s 5120
= 11368 184
refl 11367
law 11370
subst 11369 55 1 747 11371
= 11365 184
add0 55
law 11374
refl 11363
law 11376
subst 11373 11362 55 11375 11377
subst 11366 11367 184 11372 11378
addS 55 0
law 11380
subst 11361 11363 184 11379 11381
mulS 51 1
law 11383
subst 11358 11359 184 11382 11384
intro 11385
gen 11386
mp 11350 11356 11387
mp 57 11346 11388
intro 11389
= 5098 1
+ 859 1
+ 911 5
= 11393 1
= 11393 13
refl 11392
law 11396
subst 11395 859 0 11035 11397
subst 11394 2 1 11008 11398
mulS 1 0
law 11400
subst 11391 11392 1 11399 11401
gen 11402
mp 54 11390 11403
intro 11404
= 6254 0
imp 49 11406
all 11407
= 869 0
ind 49
mp 11409 11410 949
= 6273 1
+ 48 0
+ 11230 0
= 11414 1
add0 48
law 11416
subst 11415 48 0 747 11417
mulS 0 1
law 11419
subst 11412 11413 0 11418 11420
intro 11421
gen 11422
mp 11408 11411 11423
mp 50 11405 11424
intro 11425
= 113 25
imp 11427 9789
= 128 8
imp 11429 6262
all 11430
spec 40 17 747
spec 11431 5 11432
spec 11428 1 11433
= 135 1
= 10430 1
spec 14 5 5158
subst 11436 13 8 11437 747
subst 11435 42 8 11438 10470
mp 36 11434 11439
intro 11440
gen 11441
gen 11442
gen 11443
mp 47 11426 11444
intro 11445
+ 17 184
= 11447 10085
imp 11448 37
imp 38 11449
all 11450
= 1823 5163
imp 11452 104
ind 38
subst 10988 5163 1 5168 747
subst 5292 1823 1 11455 6190
intro 11456
mp 11453 11454 11457
= 10426 9
inj 25 8
law 11460
+ 112 6
= 11462 1
subst 11463 10085 9 10105 747
= 1 11462
addS 17 1
law 11466
refl 11447
law 11468
subst 11465 11447 10426 11467 11469
subst 10428 11447 9 11464 11470
mp 11459 11461 11471
mp 36 747 11472
intro 11473
intro 11474
gen 11475
mp 11451 11458 11476
gen 11477
gen 11478
mp 41 11446 11479
intro 11480
+ 112 18
= 11482 1
+ 337 5
= 11484 1
+ 255 1
+ 2607 1
= 11487 9187
spec 9555 17 9556
spec 11488 1 11489
= 11484 13
refl 19
law 11492
subst 11491 18 255 9151 11493
subst 11485 11486 31 11490 11494
= 1 11484
+ 337 1
= 11497 9186
spec 9231 5 9232
spec 11498 1 11499
subst 11496 19 20 11500 11493
subst 11483 19 31 11495 11501
gen 11502
gen 11503
gen 11504
mp 35 11481 11505
intro 11506
+ 17 13
+ 135 17
= 1 11509
spec 9231 1 9232
spec 9554 5 11511
refl 26
law 11513
subst 11510 26 11508 11512 11514
= 11482 113
refl 20
law 11517
subst 11516 8 13 2587 11518
subst 11483 11508 26 11515 11519
subst 11485 20 26 11520 11500
gen 11521
gen 11522
gen 11523
mp 30 11507 11524
intro 11525
+ 18 184
+ 17 10085
= 11527 11528
imp 21 11529
all 11530
+ 8 0
+ 5 5163
= 11532 11533
ind 21
+ 18 0
= 11536 1
= 18 25
= 1 1823
refl 5163
law 11540
subst 11539 5163 1 5168 11541
refl 8
law 11543
subst 11538 1 5163 11542 11544
add0 8
law 11546
subst 11537 8 11533 11545 11547
mp 11534 11535 11548
+ 337 6
= 11550 1
s 19
s 11484
= 11553 1
s 20
s 11482
= 11556 1
+ 17 9
+ 112 10100
= 11559 113
refl 11558
law 11561
subst 11560 9 10085 10108 11562
= 1 11559
addS 17 8
law 11565
subst 11564 11558 11555 11566 11562
subst 11557 11558 11528 11563 11567
= 11553 184
refl 11552
law 11570
subst 11569 19 20 747 11571
subst 11554 11555 11528 11568 11572
addS 18 1
law 11574
subst 11551 11552 11528 11573 11575
intro 11576
gen 11577
mp 11531 11549 11578
gen 11579
gen 11580
mp 24 11526 11581
intro 11582
+ 184 5
= 10085 11584
imp 14 11585
all 11586
= 5163 2
ind 14
= 1 6965
refl 2
law 11591
subst 11590 2 1 11008 11592
subst 10986 1 2 11593 5168
mp 11588 11589 11594
s 13
+ 6 17
= 1 11597
spec 11 1 747
spec 10 5 11599
refl 11584
law 11601
subst 11598 11584 11596 11600 11602
= 10100 184
refl 9
law 11605
subst 11604 8 13 747 11606
subst 10101 11596 11584 11603 11607
subst 10361 9 11584 11608 10105
intro 11609
gen 11610
mp 11587 11595 11611
gen 11612
mp 16 11583 11613
intro 11614
+ 6 184
s 10085
= 11616 11617
imp 10 11618
all 11619
+ 184 0
= 11621 5164
ind 10
+ 6 0
= 11624 1
subst 10287 1 5163 11542 10309
add0 184
law 11627
subst 11625 184 5164 11626 11628
mp 11622 11623 11629
+ 159 6
= 11631 1
s 7
s 10362
= 11634 1
s 9
s 10100
= 11637 184
refl 11636
law 11639
subst 11638 9 10085 10108 11640
= 11634 184
refl 11633
law 11643
subst 11642 7 9 747 11644
subst 11635 11636 11617 11641 11645
addS 6 1
law 11647
subst 11632 11633 11617 11646 11648
intro 11649
gen 11650
mp 11620 11630 11651
gen 11652
mp 12 11615 11653
intro 11654
+ 0 184
= 11656 184
imp 3 11657
all 11658
= 918 0
ind 3
mp 11660 11661 920
+ 0 6
= 11663 1
s 2
s 6965
= 11666 184
refl 11665
law 11668
subst 11667 2 1 747 11669
addS 0 1
law 11671
subst 11664 11665 184 11670 11672
intro 11673
gen 11674
mp 11659 11662 11675
mp 4 11655 11676"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((((n6 + n7) * (n4 + n5)) + n10) = ((n8 + n9) * (n2 + n3))) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n10) = (((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3)))) → False)) → False))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, ((((n6 + n7) * (n4 + n5)) + n10) = ((n8 + n9) * (n2 + n3)))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n10) = (((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3)))))))))))))))))))))))))) :=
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
