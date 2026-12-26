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
  peanis_table% "v n17
v n16
* 0 1
z
= 2 3
v n15
v n14
* 5 6
= 7 3
v n13
v n12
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
v n20
* 54 54
* 37 37
+ 61 62
* 60 63
v n21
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
v n4
= 82 83
imp 84 40
all 85
imp 86 40
v n19
+ 60 88
+ 89 37
+ 83 50
= 90 91
imp 92 40
all 93
imp 94 40
imp 87 95
imp 79 96
imp 56 97
imp 53 98
all 99
all 100
all 101
all 102
imp 103 40
imp 49 104
imp 105 40
imp 106 40
imp 43 107
imp 108 40
v n11
v n10
* 110 111
= 112 3
v n9
v n8
* 114 115
= 116 3
= 111 3
+ 32 3
* 119 119
+ 120 32
+ 3 3
* 122 122
+ 123 3
+ 121 124
* 125 125
+ 126 121
s 127
+ 128 37
* 32 54
s 130
= 129 131
imp 132 40
all 133
imp 134 40
* 37 131
+ 136 127
= 51 137
imp 138 40
all 139
imp 140 40
imp 141 40
imp 135 142
imp 143 40
+ 111 114
* 145 145
+ 146 111
v n7
+ 115 148
* 149 149
+ 150 115
+ 147 151
* 152 152
+ 153 147
s 154
+ 155 37
s 6
* 157 54
s 158
= 156 159
imp 160 40
all 161
imp 162 40
* 37 159
+ 164 154
= 51 165
imp 166 40
all 167
imp 168 40
imp 169 40
imp 163 170
imp 171 40
s 50
+ 173 37
= 174 0
imp 175 40
all 176
imp 177 40
s 51
+ 179 37
* 173 83
s 181
= 180 182
imp 183 40
all 184
imp 185 40
v n5
* 37 182
+ 188 51
= 187 189
imp 190 40
all 191
imp 192 40
imp 193 40
imp 186 194
imp 195 40
s 54
+ 197 37
s 173
* 199 83
s 200
= 198 201
imp 202 40
all 203
imp 204 40
* 37 201
+ 206 54
= 187 207
imp 208 40
all 209
imp 210 40
imp 211 40
imp 205 212
imp 213 40
v n6
+ 148 215
* 216 216
+ 217 148
+ 187 83
* 219 219
+ 220 187
+ 218 221
* 222 222
+ 223 218
= 114 224
+ 50 51
* 226 226
+ 227 50
+ 54 37
* 229 229
+ 230 54
+ 228 231
* 232 232
+ 233 228
= 115 234
v n28
* 148 236
v n27
* 215 238
+ 237 239
v n30
v n26
* 187 242
v n25
* 83 244
+ 243 245
* 241 246
v n29
* 83 242
* 187 244
+ 249 250
* 248 251
+ 247 252
+ 240 253
+ 254 51
* 215 236
* 148 238
+ 256 257
* 248 246
* 241 251
+ 259 260
+ 258 261
+ 262 50
= 255 263
* 148 242
* 215 244
+ 265 266
* 187 236
* 83 238
+ 268 269
+ 267 270
+ 271 37
* 215 242
* 148 244
+ 273 274
* 83 236
* 187 238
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
imp 225 294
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
imp 214 320
imp 196 321
imp 178 322
all 323
all 324
all 325
imp 326 40
imp 172 327
imp 328 40
imp 329 40
imp 144 330
imp 331 40
imp 332 40
all 333
imp 334 40
imp 335 40
all 336
imp 337 40
imp 118 338
= 110 3
+ 32 37
= 341 110
imp 342 40
all 343
imp 344 40
+ 215 187
* 346 346
+ 347 215
* 91 91
+ 349 83
+ 348 350
* 351 351
+ 352 348
s 353
+ 354 37
s 0
* 356 54
s 357
= 355 358
imp 359 40
all 360
imp 361 40
* 37 358
+ 363 353
= 51 364
imp 365 40
all 366
imp 367 40
imp 368 40
imp 362 369
imp 370 40
= 174 60
imp 372 40
all 373
imp 374 40
v n32
* 148 376
v n31
* 215 378
+ 377 379
v n34
* 187 241
* 83 248
+ 382 383
* 381 384
v n33
* 83 241
* 187 248
+ 387 388
* 386 389
+ 385 390
+ 380 391
+ 392 51
* 215 376
* 148 378
+ 394 395
* 386 384
* 381 389
+ 397 398
+ 396 399
+ 400 50
= 393 401
* 148 241
* 215 248
+ 403 404
* 187 376
* 83 378
+ 406 407
+ 405 408
+ 409 37
* 215 241
* 148 248
+ 411 412
* 83 376
* 187 378
+ 414 415
+ 413 416
+ 417 54
= 410 418
imp 419 40
imp 56 420
imp 421 40
imp 422 40
imp 402 423
imp 424 40
imp 425 40
imp 53 426
imp 427 40
imp 428 40
imp 235 429
imp 430 40
imp 431 40
imp 225 432
imp 433 40
imp 434 40
all 435
imp 436 40
imp 437 40
all 438
imp 439 40
imp 440 40
all 441
imp 442 40
imp 443 40
all 444
imp 445 40
imp 446 40
all 447
imp 448 40
imp 449 40
all 450
imp 451 40
imp 452 40
all 453
imp 454 40
imp 455 40
all 456
imp 457 40
imp 214 458
imp 196 459
imp 375 460
all 461
all 462
all 463
imp 464 40
imp 371 465
imp 466 40
imp 467 40
imp 144 468
imp 469 40
imp 470 40
all 471
imp 472 40
imp 473 40
all 474
imp 475 40
= 110 50
= 111 51
= 114 37
= 115 54
imp 480 40
imp 479 481
imp 482 40
imp 483 40
imp 478 484
imp 485 40
imp 486 40
imp 477 487
imp 488 40
imp 476 489
all 490
all 491
all 492
all 493
imp 345 494
imp 340 495
imp 496 40
imp 339 497
imp 498 40
= 115 3
s 10
* 501 54
s 502
= 355 503
imp 504 40
all 505
imp 506 40
* 37 503
+ 508 353
= 51 509
imp 510 40
all 511
imp 512 40
imp 513 40
imp 507 514
imp 515 40
= 174 5
imp 517 40
all 518
imp 519 40
imp 520 322
all 521
all 522
all 523
imp 524 40
imp 516 525
imp 526 40
imp 527 40
imp 144 528
imp 529 40
imp 530 40
all 531
imp 532 40
imp 533 40
all 534
imp 535 40
imp 500 536
= 114 3
= 341 114
imp 539 40
all 540
imp 541 40
s 5
* 543 54
s 544
= 355 545
imp 546 40
all 547
imp 548 40
* 37 545
+ 550 353
= 51 551
imp 552 40
all 553
imp 554 40
imp 555 40
imp 549 556
imp 557 40
v n18
= 174 559
imp 560 40
all 561
imp 562 40
imp 563 460
all 564
all 565
all 566
imp 567 40
imp 558 568
imp 569 40
imp 570 40
imp 144 571
imp 572 40
imp 573 40
all 574
imp 575 40
imp 576 40
all 577
imp 578 40
= 148 50
= 215 51
= 187 37
= 83 54
imp 583 40
imp 582 584
imp 585 40
imp 586 40
imp 581 587
imp 588 40
imp 589 40
imp 580 590
imp 591 40
imp 579 592
all 593
all 594
all 595
all 596
imp 542 597
imp 538 598
imp 599 40
imp 537 600
imp 601 40
+ 10 114
s 603
+ 604 37
+ 110 111
= 605 606
imp 607 40
all 608
imp 609 40
+ 215 54
s 611
+ 612 37
+ 187 51
= 613 614
imp 615 40
all 616
imp 617 40
imp 610 618
imp 602 619
imp 499 620
imp 117 621
imp 113 622
imp 109 623
imp 34 624
imp 12 625
imp 8 626
imp 4 627
all 628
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
all 639
all 640
all 641
all 642
all 643
all 644
all 645
imp 618 610
imp 602 647
imp 499 648
imp 117 649
imp 113 650
imp 109 651
imp 34 652
imp 12 653
imp 8 654
imp 4 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
all 672
all 673
imp 619 40
imp 647 675
imp 676 40
imp 602 677
imp 499 678
imp 117 679
imp 113 680
imp 109 681
imp 34 682
imp 12 683
imp 8 684
imp 4 685
all 686
all 687
all 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
imp 674 704
imp 646 705"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n12
v n9
+ 0 1
s 2
v n0
+ 3 4
v n11
v n10
+ 6 7
= 5 8
bot
imp 9 10
all 11
imp 12 10
v n6
v n1
+ 14 15
s 16
+ 17 4
v n5
v n2
+ 19 20
= 18 21
imp 22 10
all 23
imp 24 10
imp 13 25
imp 25 13
hyp
v n8
z
= 29 30
s 30
+ 32 30
* 33 33
+ 34 32
+ 30 30
* 36 36
+ 37 30
+ 35 38
* 39 39
+ 40 35
s 41
+ 42 4
* 32 15
s 44
= 43 45
imp 46 10
all 47
imp 48 10
* 4 45
+ 50 41
= 20 51
imp 52 10
all 53
imp 54 10
imp 55 10
imp 49 56
imp 57 10
+ 14 19
* 59 59
+ 60 14
v n4
v n3
+ 62 63
* 64 64
+ 65 62
+ 61 66
* 67 67
+ 68 61
s 69
+ 70 4
s 0
* 72 15
s 73
= 71 74
imp 75 10
all 76
imp 77 10
* 4 74
+ 79 69
= 20 80
imp 81 10
all 82
imp 83 10
imp 84 10
imp 78 85
imp 86 10
s 63
+ 88 4
v n15
= 89 90
imp 91 10
all 92
imp 93 10
s 20
+ 95 4
* 88 62
s 97
= 96 98
imp 99 10
all 100
imp 101 10
* 4 98
+ 103 20
= 19 104
imp 105 10
all 106
imp 107 10
imp 108 10
imp 102 109
imp 110 10
s 15
+ 112 4
s 88
* 114 62
s 115
= 113 116
imp 117 10
all 118
imp 119 10
* 4 116
+ 121 15
= 19 122
imp 123 10
all 124
imp 125 10
imp 126 10
imp 120 127
imp 128 10
v n7
+ 130 14
* 131 131
+ 132 130
+ 19 62
* 134 134
+ 135 19
+ 133 136
* 137 137
+ 138 133
= 1 139
+ 63 20
* 141 141
+ 142 63
+ 15 4
* 144 144
+ 145 15
+ 143 146
* 147 147
+ 148 143
= 29 149
* 63 20
= 151 30
v n28
* 130 153
v n27
* 14 155
+ 154 156
v n30
v n26
* 19 159
v n25
* 62 161
+ 160 162
* 158 163
v n29
* 62 159
* 19 161
+ 166 167
* 165 168
+ 164 169
+ 157 170
+ 171 20
* 14 153
* 130 155
+ 173 174
* 165 163
* 158 168
+ 176 177
+ 175 178
+ 179 63
= 172 180
* 15 4
= 182 30
* 130 159
* 14 161
+ 184 185
* 19 153
* 62 155
+ 187 188
+ 186 189
+ 190 4
* 14 159
* 130 161
+ 192 193
* 62 153
* 19 155
+ 195 196
+ 194 197
+ 198 15
= 191 199
imp 200 10
imp 183 201
imp 202 10
imp 203 10
imp 181 204
imp 205 10
imp 206 10
imp 152 207
imp 208 10
imp 209 10
imp 150 210
imp 211 10
imp 212 10
imp 140 213
imp 214 10
imp 215 10
all 216
imp 217 10
imp 218 10
all 219
imp 220 10
imp 221 10
all 222
imp 223 10
imp 224 10
all 225
imp 226 10
imp 227 10
all 228
imp 229 10
imp 230 10
all 231
imp 232 10
imp 233 10
all 234
imp 235 10
imp 236 10
all 237
imp 238 10
imp 129 239
imp 111 240
imp 94 241
all 242
all 243
all 244
imp 245 10
imp 87 246
imp 247 10
imp 248 10
imp 58 249
imp 250 10
imp 251 10
all 252
imp 253 10
imp 254 10
all 255
imp 256 10
imp 31 257
= 1 30
+ 32 4
= 260 1
imp 261 10
all 262
imp 263 10
s 90
* 265 15
s 266
= 71 267
imp 268 10
all 269
imp 270 10
* 4 267
+ 272 69
= 20 273
imp 274 10
all 275
imp 276 10
imp 277 10
imp 271 278
imp 279 10
v n18
= 89 281
imp 282 10
all 283
imp 284 10
v n32
* 130 286
v n31
* 14 288
+ 287 289
v n34
* 19 158
* 62 165
+ 292 293
* 291 294
v n33
* 62 158
* 19 165
+ 297 298
* 296 299
+ 295 300
+ 290 301
+ 302 20
* 14 286
* 130 288
+ 304 305
* 296 294
* 291 299
+ 307 308
+ 306 309
+ 310 63
= 303 311
* 130 158
* 14 165
+ 313 314
* 19 286
* 62 288
+ 316 317
+ 315 318
+ 319 4
* 14 158
* 130 165
+ 321 322
* 62 286
* 19 288
+ 324 325
+ 323 326
+ 327 15
= 320 328
imp 329 10
imp 183 330
imp 331 10
imp 332 10
imp 312 333
imp 334 10
imp 335 10
imp 152 336
imp 337 10
imp 338 10
imp 150 339
imp 340 10
imp 341 10
imp 140 342
imp 343 10
imp 344 10
all 345
imp 346 10
imp 347 10
all 348
imp 349 10
imp 350 10
all 351
imp 352 10
imp 353 10
all 354
imp 355 10
imp 356 10
all 357
imp 358 10
imp 359 10
all 360
imp 361 10
imp 362 10
all 363
imp 364 10
imp 365 10
all 366
imp 367 10
imp 129 368
imp 111 369
imp 285 370
all 371
all 372
all 373
imp 374 10
imp 280 375
imp 376 10
imp 377 10
imp 58 378
imp 379 10
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
= 130 63
= 14 20
= 19 4
= 62 15
imp 390 10
imp 389 391
imp 392 10
imp 393 10
imp 388 394
imp 395 10
imp 396 10
imp 387 397
imp 398 10
imp 386 399
all 400
all 401
all 402
all 403
imp 264 404
imp 259 405
imp 406 10
imp 258 407
imp 408 10
= 7 30
+ 7 1
* 411 411
+ 412 7
+ 29 130
* 414 414
+ 415 29
+ 413 416
* 417 417
+ 418 413
s 419
+ 420 4
v n14
s 422
* 423 15
s 424
= 421 425
imp 426 10
all 427
imp 428 10
* 4 425
+ 430 419
= 20 431
imp 432 10
all 433
imp 434 10
imp 435 10
imp 429 436
imp 437 10
v n17
= 89 439
imp 440 10
all 441
imp 442 10
imp 443 241
all 444
all 445
all 446
imp 447 10
imp 438 448
imp 449 10
imp 450 10
imp 58 451
imp 452 10
imp 453 10
all 454
imp 455 10
imp 456 10
all 457
imp 458 10
imp 410 459
= 6 30
= 260 6
imp 462 10
all 463
imp 464 10
s 439
* 466 15
s 467
= 71 468
imp 469 10
all 470
imp 471 10
* 4 468
+ 473 69
= 20 474
imp 475 10
all 476
imp 477 10
imp 478 10
imp 472 479
imp 480 10
v n20
= 89 482
imp 483 10
all 484
imp 485 10
imp 486 370
all 487
all 488
all 489
imp 490 10
imp 481 491
imp 492 10
imp 493 10
imp 58 494
imp 495 10
imp 496 10
all 497
imp 498 10
imp 499 10
all 500
imp 501 10
= 6 63
= 7 20
= 1 4
= 29 15
imp 506 10
imp 505 507
imp 508 10
imp 509 10
imp 504 510
imp 511 10
imp 512 10
imp 503 513
imp 514 10
imp 502 515
all 516
all 517
all 518
all 519
imp 465 520
imp 461 521
imp 522 10
imp 460 523
imp 524 10
* 1 29
= 526 30
* 6 7
= 528 30
+ 32 90
s 530
+ 531 4
v n16
= 532 533
imp 534 10
all 535
imp 536 10
v n13
s 538
+ 539 4
= 540 422
imp 541 10
all 542
imp 543 10
* 63 63
* 20 20
+ 545 546
* 15 15
* 4 4
+ 548 549
* 482 550
v n21
* 4 15
+ 553 182
* 552 554
+ 551 555
+ 547 556
+ 557 30
* 20 63
+ 559 151
* 552 550
* 482 554
+ 561 562
+ 560 563
+ 564 32
= 558 565
+ 32 63
s 567
+ 568 4
= 569 62
imp 570 10
all 571
imp 572 10
v n19
+ 482 574
+ 575 4
= 576 64
imp 577 10
all 578
imp 579 10
imp 573 580
imp 566 581
imp 183 582
imp 152 583
all 584
all 585
all 586
all 587
imp 588 10
imp 544 589
imp 590 10
imp 591 10
imp 537 592
imp 593 10
* 90 90
* 422 422
+ 595 596
* 538 538
* 0 0
+ 598 599
* 533 600
* 0 538
* 538 0
+ 602 603
* 439 604
+ 601 605
+ 597 606
+ 607 30
* 422 90
* 90 422
+ 609 610
* 439 600
* 533 604
+ 612 613
+ 611 614
+ 615 32
= 608 616
= 603 30
= 610 30
* 439 533
= 620 30
* 281 439
= 622 30
* 533 90
= 624 30
* 422 538
= 626 30
* 533 533
+ 628 595
+ 596 598
* 439 630
* 538 422
+ 632 626
* 281 633
+ 631 634
+ 629 635
+ 636 30
* 90 533
+ 638 624
* 281 630
* 439 633
+ 640 641
+ 639 642
+ 643 32
= 637 644
+ 32 533
s 646
+ 647 4
= 648 439
imp 649 10
all 650
imp 651 10
+ 423 4
= 653 90
imp 654 10
all 655
imp 656 10
v n22
* 658 554
+ 561 659
+ 547 660
+ 661 30
* 658 550
+ 663 555
+ 560 664
+ 665 32
= 662 666
+ 552 482
+ 668 4
= 669 64
imp 670 10
all 671
imp 672 10
imp 573 673
imp 667 674
imp 183 675
imp 152 676
all 677
all 678
all 679
all 680
imp 681 10
imp 657 682
imp 683 10
imp 684 10
imp 652 685
imp 686 10
* 0 6
= 688 30
* 7 1
= 690 30
* 8 8
+ 692 6
+ 1 29
* 694 694
+ 695 1
+ 693 696
* 697 697
+ 698 693
s 699
+ 700 4
= 701 267
imp 702 10
all 703
imp 704 10
+ 272 699
= 20 706
imp 707 10
all 708
imp 709 10
imp 710 10
imp 705 711
imp 712 10
+ 322 173
+ 196 166
* 288 715
+ 188 160
* 158 717
+ 716 718
+ 714 719
+ 720 20
+ 314 154
* 158 715
* 288 717
+ 723 724
+ 722 725
+ 726 63
= 721 727
+ 174 192
+ 298 195
+ 729 730
+ 731 4
+ 156 184
+ 293 187
+ 733 734
+ 735 15
= 732 736
imp 737 10
imp 183 738
imp 739 10
imp 740 10
imp 728 741
imp 742 10
imp 743 10
imp 152 744
imp 745 10
imp 746 10
imp 150 747
imp 748 10
imp 749 10
imp 140 750
imp 751 10
imp 752 10
all 753
imp 754 10
imp 755 10
all 756
imp 757 10
imp 758 10
all 759
imp 760 10
imp 761 10
all 762
imp 763 10
imp 764 10
all 765
imp 766 10
imp 767 10
all 768
imp 769 10
imp 770 10
all 771
imp 772 10
imp 773 10
all 774
imp 775 10
imp 129 776
imp 111 777
imp 285 778
all 779
all 780
all 781
imp 782 10
imp 713 783
imp 784 10
imp 785 10
imp 58 786
imp 787 10
imp 788 10
all 789
imp 790 10
imp 791 10
all 792
imp 793 10
imp 461 794
= 0 30
= 260 0
imp 797 10
all 798
imp 799 10
s 281
* 801 15
s 802
= 71 803
imp 804 10
all 805
imp 806 10
* 4 803
+ 808 69
= 20 809
imp 810 10
all 811
imp 812 10
imp 813 10
imp 807 814
imp 815 10
= 89 552
imp 817 10
all 818
imp 819 10
* 130 296
+ 821 304
v n35
+ 325 297
* 823 824
+ 317 292
* 291 826
+ 825 827
+ 822 828
+ 829 20
* 14 296
+ 831 287
* 291 824
* 823 826
+ 833 834
+ 832 835
+ 836 63
= 830 837
+ 305 321
* 19 296
+ 840 324
+ 839 841
+ 842 4
+ 289 313
* 62 296
+ 845 316
+ 844 846
+ 847 15
= 843 848
imp 849 10
imp 183 850
imp 851 10
imp 852 10
imp 838 853
imp 854 10
imp 855 10
imp 152 856
imp 857 10
imp 858 10
imp 150 859
imp 860 10
imp 861 10
imp 140 862
imp 863 10
imp 864 10
all 865
imp 866 10
imp 867 10
all 868
imp 869 10
imp 870 10
all 871
imp 872 10
imp 873 10
all 874
imp 875 10
imp 876 10
all 877
imp 878 10
imp 879 10
all 880
imp 881 10
imp 882 10
all 883
imp 884 10
imp 885 10
all 886
imp 887 10
imp 129 888
imp 111 889
imp 820 890
all 891
all 892
all 893
imp 894 10
imp 816 895
imp 896 10
imp 897 10
imp 58 898
imp 899 10
imp 900 10
all 901
imp 902 10
imp 903 10
all 904
imp 905 10
= 0 63
= 6 20
= 7 4
= 1 15
imp 910 10
imp 909 911
imp 912 10
imp 913 10
imp 908 914
imp 915 10
imp 916 10
imp 907 917
imp 918 10
imp 906 919
all 920
all 921
all 922
all 923
imp 800 924
imp 796 925
imp 926 10
imp 795 927
imp 928 10
+ 19 63
* 930 930
+ 931 19
+ 133 932
* 933 933
+ 934 133
s 935
+ 936 4
* 539 15
s 938
= 937 939
imp 940 10
all 941
imp 942 10
* 4 939
+ 944 935
= 20 945
imp 946 10
all 947
imp 948 10
imp 949 10
imp 943 950
imp 951 10
= 89 533
imp 953 10
all 954
imp 955 10
imp 956 778
all 957
all 958
all 959
imp 960 10
imp 952 961
imp 962 10
imp 963 10
imp 58 964
imp 965 10
imp 966 10
all 967
imp 968 10
imp 969 10
all 970
imp 971 10
imp 259 972
= 260 7
imp 974 10
all 975
imp 976 10
s 533
* 978 15
s 979
= 71 980
imp 981 10
all 982
imp 983 10
* 4 980
+ 985 69
= 20 986
imp 987 10
all 988
imp 989 10
imp 990 10
imp 984 991
imp 992 10
= 89 574
imp 994 10
all 995
imp 996 10
imp 997 890
all 998
all 999
all 1000
imp 1001 10
imp 993 1002
imp 1003 10
imp 1004 10
imp 58 1005
imp 1006 10
imp 1007 10
all 1008
imp 1009 10
imp 1010 10
all 1011
imp 1012 10
= 29 63
= 130 20
= 14 4
imp 1016 391
imp 1017 10
imp 1018 10
imp 1015 1019
imp 1020 10
imp 1021 10
imp 1014 1022
imp 1023 10
imp 1013 1024
all 1025
all 1026
all 1027
all 1028
imp 977 1029
imp 410 1030
imp 1031 10
imp 973 1032
imp 1033 10
+ 130 15
s 1035
+ 1036 4
+ 14 63
= 1037 1038
imp 1039 10
all 1040
imp 1041 10
+ 538 7
s 1043
+ 1044 4
+ 0 6
= 1045 1046
imp 1047 10
all 1048
imp 1049 10
imp 1042 1050
imp 1034 1051
imp 929 1052
imp 691 1053
imp 689 1054
imp 687 1055
imp 645 1056
imp 627 1057
imp 625 1058
imp 623 1059
* 574 281
= 1061 30
* 439 439
+ 1063 628
* 281 597
* 574 611
+ 1065 1066
+ 1064 1067
+ 1068 30
* 533 439
+ 1070 620
* 574 597
* 281 611
+ 1072 1073
+ 1071 1074
+ 1075 32
= 1069 1076
+ 32 439
s 1078
+ 1079 4
= 1080 281
imp 1081 10
all 1082
imp 1083 10
+ 265 4
= 1085 533
imp 1086 10
all 1087
imp 1088 10
v n23
* 1090 554
+ 663 1091
+ 547 1092
+ 1093 30
* 1090 550
+ 1095 659
+ 560 1096
+ 1097 32
= 1094 1098
+ 658 552
+ 1100 4
= 1101 64
imp 1102 10
all 1103
imp 1104 10
imp 573 1105
imp 1099 1106
imp 183 1107
imp 152 1108
all 1109
all 1110
all 1111
all 1112
imp 1113 10
imp 1089 1114
imp 1115 10
imp 1116 10
imp 1084 1117
imp 1118 10
* 1046 1046
+ 1120 0
+ 1121 413
* 1122 1122
+ 1123 1121
s 1124
+ 1125 4
= 1126 980
imp 1127 10
all 1128
imp 1129 10
+ 985 1124
= 20 1131
imp 1132 10
all 1133
imp 1134 10
imp 1135 10
imp 1130 1136
imp 1137 10
* 286 189
* 288 197
+ 1139 1140
+ 315 1141
+ 1142 20
* 288 189
* 286 197
+ 1144 1145
+ 323 1146
+ 1147 63
= 1143 1148
+ 157 294
+ 1150 4
+ 175 299
+ 1152 15
= 1151 1153
imp 1154 10
imp 183 1155
imp 1156 10
imp 1157 10
imp 1149 1158
imp 1159 10
imp 1160 10
imp 152 1161
imp 1162 10
imp 1163 10
imp 150 1164
imp 1165 10
imp 1166 10
imp 140 1167
imp 1168 10
imp 1169 10
all 1170
imp 1171 10
imp 1172 10
all 1173
imp 1174 10
imp 1175 10
all 1176
imp 1177 10
imp 1178 10
all 1179
imp 1180 10
imp 1181 10
all 1182
imp 1183 10
imp 1184 10
all 1185
imp 1186 10
imp 1187 10
all 1188
imp 1189 10
imp 1190 10
all 1191
imp 1192 10
imp 129 1193
imp 111 1194
imp 997 1195
all 1196
all 1197
all 1198
imp 1199 10
imp 1138 1200
imp 1201 10
imp 1202 10
imp 58 1203
imp 1204 10
imp 1205 10
all 1206
imp 1207 10
imp 1208 10
all 1209
imp 1210 10
imp 796 1211
= 538 30
= 260 538
imp 1214 10
all 1215
imp 1216 10
s 574
* 1218 15
s 1219
= 71 1220
imp 1221 10
all 1222
imp 1223 10
* 4 1220
+ 1225 69
= 20 1226
imp 1227 10
all 1228
imp 1229 10
imp 1230 10
imp 1224 1231
imp 1232 10
= 89 658
imp 1234 10
all 1235
imp 1236 10
* 130 291
+ 1238 831
v n36
* 1240 318
* 823 326
+ 1241 1242
+ 1239 1243
+ 1244 20
* 14 291
+ 1246 821
* 823 318
* 1240 326
+ 1248 1249
+ 1247 1250
+ 1251 63
= 1245 1252
* 19 291
+ 1254 845
+ 290 1255
+ 1256 4
* 62 291
+ 1258 840
+ 306 1259
+ 1260 15
= 1257 1261
imp 1262 10
imp 183 1263
imp 1264 10
imp 1265 10
imp 1253 1266
imp 1267 10
imp 1268 10
imp 152 1269
imp 1270 10
imp 1271 10
imp 150 1272
imp 1273 10
imp 1274 10
imp 140 1275
imp 1276 10
imp 1277 10
all 1278
imp 1279 10
imp 1280 10
all 1281
imp 1282 10
imp 1283 10
all 1284
imp 1285 10
imp 1286 10
all 1287
imp 1288 10
imp 1289 10
all 1290
imp 1291 10
imp 1292 10
all 1293
imp 1294 10
imp 1295 10
all 1296
imp 1297 10
imp 1298 10
all 1299
imp 1300 10
imp 129 1301
imp 111 1302
imp 1237 1303
all 1304
all 1305
all 1306
imp 1307 10
imp 1233 1308
imp 1309 10
imp 1310 10
imp 58 1311
imp 1312 10
imp 1313 10
all 1314
imp 1315 10
imp 1316 10
all 1317
imp 1318 10
= 538 63
= 0 20
= 6 4
= 7 15
imp 1323 10
imp 1322 1324
imp 1325 10
imp 1326 10
imp 1321 1327
imp 1328 10
imp 1329 10
imp 1320 1330
imp 1331 10
imp 1319 1332
all 1333
all 1334
all 1335
all 1336
imp 1217 1337
imp 1213 1338
imp 1339 10
imp 1212 1340
imp 1341 10
+ 416 66
* 1343 1343
+ 1344 416
s 1345
+ 1346 4
= 1347 425
imp 1348 10
all 1349
imp 1350 10
+ 430 1345
= 20 1352
imp 1353 10
all 1354
imp 1355 10
imp 1356 10
imp 1351 1357
imp 1358 10
imp 443 1195
all 1360
all 1361
all 1362
imp 1363 10
imp 1359 1364
imp 1365 10
imp 1366 10
imp 58 1367
imp 1368 10
imp 1369 10
all 1370
imp 1371 10
imp 1372 10
all 1373
imp 1374 10
imp 410 1375
imp 486 1303
all 1377
all 1378
all 1379
imp 1380 10
imp 481 1381
imp 1382 10
imp 1383 10
imp 58 1384
imp 1385 10
imp 1386 10
all 1387
imp 1388 10
imp 1389 10
all 1390
imp 1391 10
= 1 63
= 29 20
imp 1394 394
imp 1395 10
imp 1396 10
imp 1393 1397
imp 1398 10
imp 1392 1399
all 1400
all 1401
all 1402
all 1403
imp 465 1404
imp 461 1405
imp 1406 10
imp 1376 1407
imp 1408 10
+ 29 15
s 1410
+ 1411 4
+ 130 20
= 1412 1413
imp 1414 10
all 1415
imp 1416 10
+ 422 6
s 1418
+ 1419 4
+ 538 0
= 1420 1421
imp 1422 10
all 1423
imp 1424 10
imp 1417 1425
imp 1409 1426
imp 1342 1427
imp 529 1428
imp 618 1429
imp 1119 1430
imp 1077 1431
imp 619 1432
imp 621 1433
imp 1062 1434
all 1435
* 482 574
= 1437 30
* 281 281
+ 1439 1063
* 574 629
* 482 639
+ 1441 1442
+ 1440 1443
+ 1444 30
* 439 281
+ 1446 622
* 482 629
* 574 639
+ 1448 1449
+ 1447 1450
+ 1451 32
= 1445 1452
+ 32 281
s 1454
+ 1455 4
= 1456 574
imp 1457 10
all 1458
imp 1459 10
+ 978 4
= 1461 439
imp 1462 10
all 1463
imp 1464 10
v n24
* 1466 554
+ 1095 1467
+ 547 1468
+ 1469 30
* 1466 550
+ 1471 1091
+ 560 1472
+ 1473 32
= 1470 1474
+ 1090 658
+ 1476 4
= 1477 64
imp 1478 10
all 1479
imp 1480 10
imp 573 1481
imp 1475 1482
imp 183 1483
imp 152 1484
all 1485
all 1486
all 1487
all 1488
imp 1489 10
imp 1465 1490
imp 1491 10
imp 1492 10
imp 1460 1493
imp 1494 10
* 1421 1421
+ 1496 538
+ 1497 693
* 1498 1498
+ 1499 1497
s 1500
+ 1501 4
= 1502 468
imp 1503 10
all 1504
imp 1505 10
+ 473 1500
= 20 1507
imp 1508 10
all 1509
imp 1510 10
imp 1511 10
imp 1506 1512
imp 1513 10
* 296 730
* 286 734
+ 1515 1516
+ 839 1517
+ 1518 20
* 286 730
* 296 734
+ 1520 1521
+ 844 1522
+ 1523 63
= 1519 1524
+ 714 824
+ 1526 4
+ 722 826
+ 1528 15
= 1527 1529
imp 1530 10
imp 183 1531
imp 1532 10
imp 1533 10
imp 1525 1534
imp 1535 10
imp 1536 10
imp 152 1537
imp 1538 10
imp 1539 10
imp 150 1540
imp 1541 10
imp 1542 10
imp 140 1543
imp 1544 10
imp 1545 10
all 1546
imp 1547 10
imp 1548 10
all 1549
imp 1550 10
imp 1551 10
all 1552
imp 1553 10
imp 1554 10
all 1555
imp 1556 10
imp 1557 10
all 1558
imp 1559 10
imp 1560 10
all 1561
imp 1562 10
imp 1563 10
all 1564
imp 1565 10
imp 1566 10
all 1567
imp 1568 10
imp 129 1569
imp 111 1570
imp 486 1571
all 1572
all 1573
all 1574
imp 1575 10
imp 1514 1576
imp 1577 10
imp 1578 10
imp 58 1579
imp 1580 10
imp 1581 10
all 1582
imp 1583 10
imp 1584 10
all 1585
imp 1586 10
imp 1213 1587
= 422 30
= 260 422
imp 1590 10
all 1591
imp 1592 10
s 482
* 1594 15
s 1595
= 71 1596
imp 1597 10
all 1598
imp 1599 10
* 4 1596
+ 1601 69
= 20 1602
imp 1603 10
all 1604
imp 1605 10
imp 1606 10
imp 1600 1607
imp 1608 10
= 89 1090
imp 1610 10
all 1611
imp 1612 10
* 130 823
+ 1614 1246
v n37
* 1616 841
* 1240 846
+ 1617 1618
+ 1615 1619
+ 1620 20
* 14 823
+ 1622 1238
* 1240 841
* 1616 846
+ 1624 1625
+ 1623 1626
+ 1627 63
= 1621 1628
* 19 823
+ 1630 1258
+ 822 1631
+ 1632 4
* 62 823
+ 1634 1254
+ 832 1635
+ 1636 15
= 1633 1637
imp 1638 10
imp 183 1639
imp 1640 10
imp 1641 10
imp 1629 1642
imp 1643 10
imp 1644 10
imp 152 1645
imp 1646 10
imp 1647 10
imp 150 1648
imp 1649 10
imp 1650 10
imp 140 1651
imp 1652 10
imp 1653 10
all 1654
imp 1655 10
imp 1656 10
all 1657
imp 1658 10
imp 1659 10
all 1660
imp 1661 10
imp 1662 10
all 1663
imp 1664 10
imp 1665 10
all 1666
imp 1667 10
imp 1668 10
all 1669
imp 1670 10
imp 1671 10
all 1672
imp 1673 10
imp 1674 10
all 1675
imp 1676 10
imp 129 1677
imp 111 1678
imp 1613 1679
all 1680
all 1681
all 1682
imp 1683 10
imp 1609 1684
imp 1685 10
imp 1686 10
imp 58 1687
imp 1688 10
imp 1689 10
all 1690
imp 1691 10
imp 1692 10
all 1693
imp 1694 10
= 422 63
= 538 20
= 0 4
= 6 15
imp 1699 10
imp 1698 1700
imp 1701 10
imp 1702 10
imp 1697 1703
imp 1704 10
imp 1705 10
imp 1696 1706
imp 1707 10
imp 1695 1708
all 1709
all 1710
all 1711
all 1712
imp 1593 1713
imp 1589 1714
imp 1715 10
imp 1588 1716
imp 1717 10
+ 1 19
* 1719 1719
+ 1720 1
+ 1721 66
* 1722 1722
+ 1723 1721
s 1724
+ 1725 4
= 1726 267
imp 1727 10
all 1728
imp 1729 10
+ 272 1724
= 20 1731
imp 1732 10
all 1733
imp 1734 10
imp 1735 10
imp 1730 1736
imp 1737 10
imp 285 1571
all 1739
all 1740
all 1741
imp 1742 10
imp 1738 1743
imp 1744 10
imp 1745 10
imp 58 1746
imp 1747 10
imp 1748 10
all 1749
imp 1750 10
imp 1751 10
all 1752
imp 1753 10
imp 461 1754
imp 820 1679
all 1756
all 1757
all 1758
imp 1759 10
imp 816 1760
imp 1761 10
imp 1762 10
imp 58 1763
imp 1764 10
imp 1765 10
all 1766
imp 1767 10
imp 1768 10
all 1769
imp 1770 10
= 7 63
imp 1772 397
imp 1773 10
imp 1771 1774
all 1775
all 1776
all 1777
all 1778
imp 800 1779
imp 796 1780
imp 1781 10
imp 1755 1782
imp 1783 10
+ 1 15
s 1785
+ 1786 4
+ 29 20
= 1787 1788
imp 1789 10
all 1790
imp 1791 10
+ 90 0
s 1793
+ 1794 4
+ 422 538
= 1795 1796
imp 1797 10
all 1798
imp 1799 10
imp 1792 1800
imp 1784 1801
imp 1718 1802
imp 689 1803
imp 627 1804
imp 1495 1805
imp 1453 1806
imp 625 1807
imp 623 1808
imp 1438 1809
all 1810
all 1811
* 552 482
= 1813 30
* 574 574
+ 1815 1439
* 482 1064
* 552 1071
+ 1817 1818
+ 1816 1819
+ 1820 30
* 281 574
+ 1822 1061
* 552 1064
* 482 1071
+ 1824 1825
+ 1823 1826
+ 1827 32
= 1821 1828
+ 32 574
s 1830
+ 1831 4
= 1832 482
imp 1833 10
all 1834
imp 1835 10
+ 466 4
= 1837 281
imp 1838 10
all 1839
imp 1840 10
* 161 554
+ 1471 1842
+ 547 1843
+ 1844 30
* 161 550
+ 1846 1467
+ 560 1847
+ 1848 32
= 1845 1849
+ 1466 1090
+ 1851 4
= 1852 64
imp 1853 10
all 1854
imp 1855 10
imp 573 1856
imp 1850 1857
imp 183 1858
imp 152 1859
all 1860
all 1861
all 1862
all 1863
imp 1864 10
imp 1841 1865
imp 1866 10
imp 1867 10
imp 1836 1868
imp 1869 10
* 1796 1796
+ 1871 422
+ 1872 1121
* 1873 1873
+ 1874 1872
s 1875
+ 1876 4
= 1877 803
imp 1878 10
all 1879
imp 1880 10
+ 808 1875
= 20 1882
imp 1883 10
all 1884
imp 1885 10
imp 1886 10
imp 1881 1887
imp 1888 10
imp 820 370
all 1890
all 1891
all 1892
imp 1893 10
imp 1889 1894
imp 1895 10
imp 1896 10
imp 58 1897
imp 1898 10
imp 1899 10
all 1900
imp 1901 10
imp 1902 10
all 1903
imp 1904 10
imp 1589 1905
= 90 30
= 260 90
imp 1908 10
all 1909
imp 1910 10
s 552
* 1912 15
s 1913
= 71 1914
imp 1915 10
all 1916
imp 1917 10
* 4 1914
+ 1919 69
= 20 1920
imp 1921 10
all 1922
imp 1923 10
imp 1924 10
imp 1918 1925
imp 1926 10
= 89 1466
imp 1928 10
all 1929
imp 1930 10
* 130 1240
+ 1932 1622
v n38
* 1934 1255
* 1616 1259
+ 1935 1936
+ 1933 1937
+ 1938 20
* 14 1240
+ 1940 1614
* 1616 1255
* 1934 1259
+ 1942 1943
+ 1941 1944
+ 1945 63
= 1939 1946
* 19 1240
+ 1948 1634
+ 1239 1949
+ 1950 4
* 62 1240
+ 1952 1630
+ 1247 1953
+ 1954 15
= 1951 1955
imp 1956 10
imp 183 1957
imp 1958 10
imp 1959 10
imp 1947 1960
imp 1961 10
imp 1962 10
imp 152 1963
imp 1964 10
imp 1965 10
imp 150 1966
imp 1967 10
imp 1968 10
imp 140 1969
imp 1970 10
imp 1971 10
all 1972
imp 1973 10
imp 1974 10
all 1975
imp 1976 10
imp 1977 10
all 1978
imp 1979 10
imp 1980 10
all 1981
imp 1982 10
imp 1983 10
all 1984
imp 1985 10
imp 1986 10
all 1987
imp 1988 10
imp 1989 10
all 1990
imp 1991 10
imp 1992 10
all 1993
imp 1994 10
imp 129 1995
imp 111 1996
imp 1931 1997
all 1998
all 1999
all 2000
imp 2001 10
imp 1927 2002
imp 2003 10
imp 2004 10
imp 58 2005
imp 2006 10
imp 2007 10
all 2008
imp 2009 10
imp 2010 10
all 2011
imp 2012 10
= 90 63
= 422 20
= 538 4
= 0 15
imp 2017 10
imp 2016 2018
imp 2019 10
imp 2020 10
imp 2015 2021
imp 2022 10
imp 2023 10
imp 2014 2024
imp 2025 10
imp 2013 2026
all 2027
all 2028
all 2029
all 2030
imp 1911 2031
imp 1907 2032
imp 2033 10
imp 1906 2034
imp 2035 10
imp 997 370
all 2037
all 2038
all 2039
imp 2040 10
imp 993 2041
imp 2042 10
imp 2043 10
imp 58 2044
imp 2045 10
imp 2046 10
all 2047
imp 2048 10
imp 2049 10
all 2050
imp 2051 10
imp 796 2052
imp 1237 1997
all 2054
all 2055
all 2056
imp 2057 10
imp 1233 2058
imp 2059 10
imp 2060 10
imp 58 2061
imp 2062 10
imp 2063 10
all 2064
imp 2065 10
imp 2066 10
all 2067
imp 2068 10
imp 2069 399
all 2070
all 2071
all 2072
all 2073
imp 1217 2074
imp 1213 2075
imp 2076 10
imp 2053 2077
imp 2078 10
+ 7 15
s 2080
+ 2081 4
+ 1 20
= 2082 2083
imp 2084 10
all 2085
imp 2086 10
+ 533 538
s 2088
+ 2089 4
+ 90 422
= 2090 2091
imp 2092 10
all 2093
imp 2094 10
imp 2087 2095
imp 2079 2096
imp 2036 2097
imp 618 2098
imp 619 2099
imp 1870 2100
imp 1829 2101
imp 621 2102
imp 1062 2103
imp 1814 2104
all 2105
all 2106
all 2107
* 658 552
= 2109 30
* 482 482
+ 2111 1815
* 552 1440
* 658 1447
+ 2113 2114
+ 2112 2115
+ 2116 30
* 574 482
+ 2118 1437
* 658 1440
* 552 1447
+ 2120 2121
+ 2119 2122
+ 2123 32
= 2117 2124
+ 32 482
s 2126
+ 2127 4
= 2128 552
imp 2129 10
all 2130
imp 2131 10
+ 801 4
= 2133 574
imp 2134 10
all 2135
imp 2136 10
* 159 554
+ 1846 2138
+ 547 2139
+ 2140 30
* 159 550
+ 2142 1842
+ 560 2143
+ 2144 32
= 2141 2145
+ 161 1466
+ 2147 4
= 2148 64
imp 2149 10
all 2150
imp 2151 10
imp 573 2152
imp 2146 2153
imp 183 2154
imp 152 2155
all 2156
all 2157
all 2158
all 2159
imp 2160 10
imp 2137 2161
imp 2162 10
imp 2163 10
imp 2132 2164
imp 2165 10
* 2091 2091
+ 2167 90
+ 538 130
* 2169 2169
+ 2170 538
+ 2168 2171
* 2172 2172
+ 2173 2168
s 2174
+ 2175 4
= 2176 1220
imp 2177 10
all 2178
imp 2179 10
+ 1225 2174
= 20 2181
imp 2182 10
all 2183
imp 2184 10
imp 2185 10
imp 2180 2186
imp 2187 10
imp 1237 890
all 2189
all 2190
all 2191
imp 2192 10
imp 2188 2193
imp 2194 10
imp 2195 10
imp 58 2196
imp 2197 10
imp 2198 10
all 2199
imp 2200 10
imp 2201 10
all 2202
imp 2203 10
imp 1907 2204
= 533 30
= 260 533
imp 2207 10
all 2208
imp 2209 10
s 658
* 2211 15
s 2212
= 71 2213
imp 2214 10
all 2215
imp 2216 10
* 4 2213
+ 2218 69
= 20 2219
imp 2220 10
all 2221
imp 2222 10
imp 2223 10
imp 2217 2224
imp 2225 10
= 89 161
imp 2227 10
all 2228
imp 2229 10
* 130 1616
+ 2231 1940
v n39
* 2233 1631
* 1934 1635
+ 2234 2235
+ 2232 2236
+ 2237 20
* 14 1616
+ 2239 1932
* 1934 1631
* 2233 1635
+ 2241 2242
+ 2240 2243
+ 2244 63
= 2238 2245
* 19 1616
+ 2247 1952
+ 1615 2248
+ 2249 4
* 62 1616
+ 2251 1948
+ 1623 2252
+ 2253 15
= 2250 2254
imp 2255 10
imp 183 2256
imp 2257 10
imp 2258 10
imp 2246 2259
imp 2260 10
imp 2261 10
imp 152 2262
imp 2263 10
imp 2264 10
imp 150 2265
imp 2266 10
imp 2267 10
imp 140 2268
imp 2269 10
imp 2270 10
all 2271
imp 2272 10
imp 2273 10
all 2274
imp 2275 10
imp 2276 10
all 2277
imp 2278 10
imp 2279 10
all 2280
imp 2281 10
imp 2282 10
all 2283
imp 2284 10
imp 2285 10
all 2286
imp 2287 10
imp 2288 10
all 2289
imp 2290 10
imp 2291 10
all 2292
imp 2293 10
imp 129 2294
imp 111 2295
imp 2230 2296
all 2297
all 2298
all 2299
imp 2300 10
imp 2226 2301
imp 2302 10
imp 2303 10
imp 58 2304
imp 2305 10
imp 2306 10
all 2307
imp 2308 10
imp 2309 10
all 2310
imp 2311 10
= 533 63
= 90 20
= 422 4
imp 2315 507
imp 2316 10
imp 2317 10
imp 2314 2318
imp 2319 10
imp 2320 10
imp 2313 2321
imp 2322 10
imp 2312 2323
all 2324
all 2325
all 2326
all 2327
imp 2210 2328
imp 2206 2329
imp 2330 10
imp 2205 2331
imp 2332 10
imp 486 890
all 2334
all 2335
all 2336
imp 2337 10
imp 481 2338
imp 2339 10
imp 2340 10
imp 58 2341
imp 2342 10
imp 2343 10
all 2344
imp 2345 10
imp 2346 10
all 2347
imp 2348 10
imp 1213 2349
imp 1613 2296
all 2351
all 2352
all 2353
imp 2354 10
imp 1609 2355
imp 2356 10
imp 2357 10
imp 58 2358
imp 2359 10
imp 2360 10
all 2361
imp 2362 10
imp 2363 10
all 2364
imp 2365 10
imp 2366 399
all 2367
all 2368
all 2369
all 2370
imp 1593 2371
imp 1589 2372
imp 2373 10
imp 2350 2374
imp 2375 10
+ 6 15
s 2377
+ 2378 4
= 2379 21
imp 2380 10
all 2381
imp 2382 10
+ 439 422
s 2384
+ 2385 4
+ 533 90
= 2386 2387
imp 2388 10
all 2389
imp 2390 10
imp 2383 2391
imp 2376 2392
imp 2333 2393
imp 627 2394
imp 625 2395
imp 2166 2396
imp 2125 2397
imp 623 2398
imp 1438 2399
imp 2110 2400
all 2401
all 2402
all 2403
all 2404
* 1090 658
= 2406 30
* 552 552
+ 2408 2111
* 658 1816
* 1090 1823
+ 2410 2411
+ 2409 2412
+ 2413 30
* 482 552
+ 2415 1813
* 1090 1816
* 658 1823
+ 2417 2418
+ 2416 2419
+ 2420 32
= 2414 2421
+ 32 552
s 2423
+ 2424 4
= 2425 658
imp 2426 10
all 2427
imp 2428 10
+ 1218 4
= 2430 482
imp 2431 10
all 2432
imp 2433 10
* 155 554
+ 2142 2435
+ 547 2436
+ 2437 30
* 155 550
+ 2439 2138
+ 560 2440
+ 2441 32
= 2438 2442
+ 159 161
+ 2444 4
= 2445 64
imp 2446 10
all 2447
imp 2448 10
imp 573 2449
imp 2443 2450
imp 183 2451
imp 152 2452
all 2453
all 2454
all 2455
all 2456
imp 2457 10
imp 2434 2458
imp 2459 10
imp 2460 10
imp 2429 2461
imp 2462 10
* 2387 2387
+ 2464 533
+ 2465 416
* 2466 2466
+ 2467 2465
s 2468
+ 2469 4
= 2470 1596
imp 2471 10
all 2472
imp 2473 10
+ 1601 2468
= 20 2475
imp 2476 10
all 2477
imp 2478 10
imp 2479 10
imp 2474 2480
imp 2481 10
imp 1613 1303
all 2483
all 2484
all 2485
imp 2486 10
imp 2482 2487
imp 2488 10
imp 2489 10
imp 58 2490
imp 2491 10
imp 2492 10
all 2493
imp 2494 10
imp 2495 10
all 2496
imp 2497 10
imp 2206 2498
= 439 30
= 260 439
imp 2501 10
all 2502
imp 2503 10
s 1090
* 2505 15
s 2506
= 71 2507
imp 2508 10
all 2509
imp 2510 10
* 4 2507
+ 2512 69
= 20 2513
imp 2514 10
all 2515
imp 2516 10
imp 2517 10
imp 2511 2518
imp 2519 10
= 89 159
imp 2521 10
all 2522
imp 2523 10
* 130 1934
+ 2525 2239
v n40
* 2527 1949
* 2233 1953
+ 2528 2529
+ 2526 2530
+ 2531 20
* 14 1934
+ 2533 2231
* 2233 1949
* 2527 1953
+ 2535 2536
+ 2534 2537
+ 2538 63
= 2532 2539
* 19 1934
+ 2541 2251
+ 1933 2542
+ 2543 4
* 62 1934
+ 2545 2247
+ 1941 2546
+ 2547 15
= 2544 2548
imp 2549 10
imp 183 2550
imp 2551 10
imp 2552 10
imp 2540 2553
imp 2554 10
imp 2555 10
imp 152 2556
imp 2557 10
imp 2558 10
imp 150 2559
imp 2560 10
imp 2561 10
imp 140 2562
imp 2563 10
imp 2564 10
all 2565
imp 2566 10
imp 2567 10
all 2568
imp 2569 10
imp 2570 10
all 2571
imp 2572 10
imp 2573 10
all 2574
imp 2575 10
imp 2576 10
all 2577
imp 2578 10
imp 2579 10
all 2580
imp 2581 10
imp 2582 10
all 2583
imp 2584 10
imp 2585 10
all 2586
imp 2587 10
imp 129 2588
imp 111 2589
imp 2524 2590
all 2591
all 2592
all 2593
imp 2594 10
imp 2520 2595
imp 2596 10
imp 2597 10
imp 58 2598
imp 2599 10
imp 2600 10
all 2601
imp 2602 10
imp 2603 10
all 2604
imp 2605 10
= 439 63
= 533 20
imp 2608 510
imp 2609 10
imp 2610 10
imp 2607 2611
imp 2612 10
imp 2606 2613
all 2614
all 2615
all 2616
all 2617
imp 2504 2618
imp 2500 2619
imp 2620 10
imp 2499 2621
imp 2622 10
imp 820 1303
all 2624
all 2625
all 2626
imp 2627 10
imp 816 2628
imp 2629 10
imp 2630 10
imp 58 2631
imp 2632 10
imp 2633 10
all 2634
imp 2635 10
imp 2636 10
all 2637
imp 2638 10
imp 1589 2639
imp 1931 2590
all 2641
all 2642
all 2643
imp 2644 10
imp 1927 2645
imp 2646 10
imp 2647 10
imp 58 2648
imp 2649 10
imp 2650 10
all 2651
imp 2652 10
imp 2653 10
all 2654
imp 2655 10
imp 2656 399
all 2657
all 2658
all 2659
all 2660
imp 1911 2661
imp 1907 2662
imp 2663 10
imp 2640 2664
imp 2665 10
+ 281 90
s 2667
+ 2668 4
+ 439 533
= 2669 2670
imp 2671 10
all 2672
imp 2673 10
imp 25 2674
imp 2666 2675
imp 2623 2676
imp 619 2677
imp 621 2678
imp 2463 2679
imp 2422 2680
imp 1062 2681
imp 1814 2682
imp 2407 2683
all 2684
all 2685
all 2686
all 2687
all 2688
* 1466 1090
= 2690 30
* 658 658
+ 2692 2408
* 1090 2112
* 1466 2119
+ 2694 2695
+ 2693 2696
+ 2697 30
* 552 658
+ 2699 2109
* 1466 2112
* 1090 2119
+ 2701 2702
+ 2700 2703
+ 2704 32
= 2698 2705
+ 32 658
s 2707
+ 2708 4
= 2709 1090
imp 2710 10
all 2711
imp 2712 10
+ 1594 4
= 2714 552
imp 2715 10
all 2716
imp 2717 10
* 153 554
+ 2439 2719
+ 547 2720
+ 2721 30
* 153 550
+ 2723 2435
+ 560 2724
+ 2725 32
= 2722 2726
+ 155 159
+ 2728 4
= 2729 64
imp 2730 10
all 2731
imp 2732 10
imp 573 2733
imp 2727 2734
imp 183 2735
imp 152 2736
all 2737
all 2738
all 2739
all 2740
imp 2741 10
imp 2718 2742
imp 2743 10
imp 2744 10
imp 2713 2745
imp 2746 10
+ 439 1
* 2748 2748
+ 2749 439
+ 2750 416
* 2751 2751
+ 2752 2750
s 2753
+ 2754 4
= 2755 1914
imp 2756 10
all 2757
imp 2758 10
+ 1919 2753
= 20 2760
imp 2761 10
all 2762
imp 2763 10
imp 2764 10
imp 2759 2765
imp 2766 10
imp 1931 1679
all 2768
all 2769
all 2770
imp 2771 10
imp 2767 2772
imp 2773 10
imp 2774 10
imp 58 2775
imp 2776 10
imp 2777 10
all 2778
imp 2779 10
imp 2780 10
all 2781
imp 2782 10
imp 2500 2783
= 281 30
= 260 281
imp 2786 10
all 2787
imp 2788 10
s 1466
* 2790 15
s 2791
= 71 2792
imp 2793 10
all 2794
imp 2795 10
* 4 2792
+ 2797 69
= 20 2798
imp 2799 10
all 2800
imp 2801 10
imp 2802 10
imp 2796 2803
imp 2804 10
= 89 155
imp 2806 10
all 2807
imp 2808 10
* 130 2233
+ 2810 2533
v n41
* 2812 2248
* 2527 2252
+ 2813 2814
+ 2811 2815
+ 2816 20
* 14 2233
+ 2818 2525
* 2527 2248
* 2812 2252
+ 2820 2821
+ 2819 2822
+ 2823 63
= 2817 2824
* 19 2233
+ 2826 2545
+ 2232 2827
+ 2828 4
* 62 2233
+ 2830 2541
+ 2240 2831
+ 2832 15
= 2829 2833
imp 2834 10
imp 183 2835
imp 2836 10
imp 2837 10
imp 2825 2838
imp 2839 10
imp 2840 10
imp 152 2841
imp 2842 10
imp 2843 10
imp 150 2844
imp 2845 10
imp 2846 10
imp 140 2847
imp 2848 10
imp 2849 10
all 2850
imp 2851 10
imp 2852 10
all 2853
imp 2854 10
imp 2855 10
all 2856
imp 2857 10
imp 2858 10
all 2859
imp 2860 10
imp 2861 10
all 2862
imp 2863 10
imp 2864 10
all 2865
imp 2866 10
imp 2867 10
all 2868
imp 2869 10
imp 2870 10
all 2871
imp 2872 10
imp 129 2873
imp 111 2874
imp 2809 2875
all 2876
all 2877
all 2878
imp 2879 10
imp 2805 2880
imp 2881 10
imp 2882 10
imp 58 2883
imp 2884 10
imp 2885 10
all 2886
imp 2887 10
imp 2888 10
all 2889
imp 2890 10
= 281 63
imp 2892 513
imp 2893 10
imp 2891 2894
all 2895
all 2896
all 2897
all 2898
imp 2789 2899
imp 2785 2900
imp 2901 10
imp 2784 2902
imp 2903 10
imp 1237 1679
all 2905
all 2906
all 2907
imp 2908 10
imp 1233 2909
imp 2910 10
imp 2911 10
imp 58 2912
imp 2913 10
imp 2914 10
all 2915
imp 2916 10
imp 2917 10
all 2918
imp 2919 10
imp 1907 2920
imp 2230 2875
all 2922
all 2923
all 2924
imp 2925 10
imp 2226 2926
imp 2927 10
imp 2928 10
imp 58 2929
imp 2930 10
imp 2931 10
all 2932
imp 2933 10
imp 2934 10
all 2935
imp 2936 10
imp 2937 399
all 2938
all 2939
all 2940
all 2941
imp 2210 2942
imp 2206 2943
imp 2944 10
imp 2921 2945
imp 2946 10
+ 574 533
s 2948
+ 2949 4
+ 281 439
= 2950 2951
imp 2952 10
all 2953
imp 2954 10
imp 25 2955
imp 2947 2956
imp 2904 2957
imp 625 2958
imp 623 2959
imp 2747 2960
imp 2706 2961
imp 1438 2962
imp 2110 2963
imp 2691 2964
all 2965
all 2966
all 2967
all 2968
all 2969
all 2970
* 161 1466
= 2972 30
* 1090 1090
+ 2974 2692
* 1466 2409
* 161 2416
+ 2976 2977
+ 2975 2978
+ 2979 30
* 658 1090
+ 2981 2406
* 161 2409
* 1466 2416
+ 2983 2984
+ 2982 2985
+ 2986 32
= 2980 2987
+ 32 1090
s 2989
+ 2990 4
= 2991 1466
imp 2992 10
all 2993
imp 2994 10
+ 1912 4
= 2996 658
imp 2997 10
all 2998
imp 2999 10
* 165 554
+ 2723 3001
+ 547 3002
+ 3003 30
* 165 550
+ 3005 2719
+ 560 3006
+ 3007 32
= 3004 3008
+ 153 155
+ 3010 4
= 3011 64
imp 3012 10
all 3013
imp 3014 10
imp 573 3015
imp 3009 3016
imp 183 3017
imp 152 3018
all 3019
all 3020
all 3021
all 3022
imp 3023 10
imp 3000 3024
imp 3025 10
imp 3026 10
imp 2995 3027
imp 3028 10
= 421 2213
imp 3030 10
all 3031
imp 3032 10
+ 2218 419
= 20 3034
imp 3035 10
all 3036
imp 3037 10
imp 3038 10
imp 3033 3039
imp 3040 10
imp 2230 1997
all 3042
all 3043
all 3044
imp 3045 10
imp 3041 3046
imp 3047 10
imp 3048 10
imp 58 3049
imp 3050 10
imp 3051 10
all 3052
imp 3053 10
imp 3054 10
all 3055
imp 3056 10
imp 2785 3057
= 574 30
= 260 574
imp 3060 10
all 3061
imp 3062 10
s 161
* 3064 15
s 3065
= 71 3066
imp 3067 10
all 3068
imp 3069 10
* 4 3066
+ 3071 69
= 20 3072
imp 3073 10
all 3074
imp 3075 10
imp 3076 10
imp 3070 3077
imp 3078 10
= 89 153
imp 3080 10
all 3081
imp 3082 10
* 130 2527
+ 3084 2818
v n42
* 3086 2542
* 2812 2546
+ 3087 3088
+ 3085 3089
+ 3090 20
* 14 2527
+ 3092 2810
* 2812 2542
* 3086 2546
+ 3094 3095
+ 3093 3096
+ 3097 63
= 3091 3098
* 19 2527
+ 3100 2830
+ 2526 3101
+ 3102 4
* 62 2527
+ 3104 2826
+ 2534 3105
+ 3106 15
= 3103 3107
imp 3108 10
imp 183 3109
imp 3110 10
imp 3111 10
imp 3099 3112
imp 3113 10
imp 3114 10
imp 152 3115
imp 3116 10
imp 3117 10
imp 150 3118
imp 3119 10
imp 3120 10
imp 140 3121
imp 3122 10
imp 3123 10
all 3124
imp 3125 10
imp 3126 10
all 3127
imp 3128 10
imp 3129 10
all 3130
imp 3131 10
imp 3132 10
all 3133
imp 3134 10
imp 3135 10
all 3136
imp 3137 10
imp 3138 10
all 3139
imp 3140 10
imp 3141 10
all 3142
imp 3143 10
imp 3144 10
all 3145
imp 3146 10
imp 129 3147
imp 111 3148
imp 3083 3149
all 3150
all 3151
all 3152
imp 3153 10
imp 3079 3154
imp 3155 10
imp 3156 10
imp 58 3157
imp 3158 10
imp 3159 10
all 3160
imp 3161 10
imp 3162 10
all 3163
imp 3164 10
imp 3165 515
all 3166
all 3167
all 3168
all 3169
imp 3063 3170
imp 3059 3171
imp 3172 10
imp 3058 3173
imp 3174 10
imp 1613 1997
all 3176
all 3177
all 3178
imp 3179 10
imp 1609 3180
imp 3181 10
imp 3182 10
imp 58 3183
imp 3184 10
imp 3185 10
all 3186
imp 3187 10
imp 3188 10
all 3189
imp 3190 10
imp 2206 3191
imp 2524 3149
all 3193
all 3194
all 3195
imp 3196 10
imp 2520 3197
imp 3198 10
imp 3199 10
imp 58 3200
imp 3201 10
imp 3202 10
all 3203
imp 3204 10
imp 3205 10
all 3206
imp 3207 10
imp 3208 399
all 3209
all 3210
all 3211
all 3212
imp 2504 3213
imp 2500 3214
imp 3215 10
imp 3192 3216
imp 3217 10
+ 482 439
s 3219
+ 3220 4
+ 574 281
= 3221 3222
imp 3223 10
all 3224
imp 3225 10
imp 25 3226
imp 3218 3227
imp 3175 3228
imp 621 3229
imp 1062 3230
imp 3029 3231
imp 2988 3232
imp 1814 3233
imp 2407 3234
imp 2973 3235
all 3236
all 3237
all 3238
all 3239
all 3240
all 3241
all 3242
* 159 161
= 3244 30
* 1466 1466
+ 3246 2974
* 161 2693
* 159 2700
+ 3248 3249
+ 3247 3250
+ 3251 30
* 1090 1466
+ 3253 2690
* 159 2693
* 161 2700
+ 3255 3256
+ 3254 3257
+ 3258 32
= 3252 3259
+ 32 1466
s 3261
+ 3262 4
= 3263 161
imp 3264 10
all 3265
imp 3266 10
+ 2211 4
= 3268 1090
imp 3269 10
all 3270
imp 3271 10
* 158 554
+ 3005 3273
+ 547 3274
+ 3275 30
* 158 550
+ 3277 3001
+ 560 3278
+ 3279 32
= 3276 3280
+ 165 153
+ 3282 4
= 3283 64
imp 3284 10
all 3285
imp 3286 10
imp 573 3287
imp 3281 3288
imp 183 3289
imp 152 3290
all 3291
all 3292
all 3293
all 3294
imp 3295 10
imp 3272 3296
imp 3297 10
imp 3298 10
imp 3267 3299
imp 3300 10
* 281 29
= 3302 30
= 421 2507
imp 3304 10
all 3305
imp 3306 10
+ 2512 419
= 20 3308
imp 3309 10
all 3310
imp 3311 10
imp 3312 10
imp 3307 3313
imp 3314 10
imp 2524 2296
all 3316
all 3317
all 3318
imp 3319 10
imp 3315 3320
imp 3321 10
imp 3322 10
imp 58 3323
imp 3324 10
imp 3325 10
all 3326
imp 3327 10
imp 3328 10
all 3329
imp 3330 10
imp 3059 3331
= 482 30
= 260 482
imp 3334 10
all 3335
imp 3336 10
s 159
* 3338 15
s 3339
= 71 3340
imp 3341 10
all 3342
imp 3343 10
* 4 3340
+ 3345 69
= 20 3346
imp 3347 10
all 3348
imp 3349 10
imp 3350 10
imp 3344 3351
imp 3352 10
= 89 165
imp 3354 10
all 3355
imp 3356 10
* 130 2812
+ 3358 3092
v n43
* 3360 2827
* 3086 2831
+ 3361 3362
+ 3359 3363
+ 3364 20
* 14 2812
+ 3366 3084
* 3086 2827
* 3360 2831
+ 3368 3369
+ 3367 3370
+ 3371 63
= 3365 3372
* 19 2812
+ 3374 3104
+ 2811 3375
+ 3376 4
* 62 2812
+ 3378 3100
+ 2819 3379
+ 3380 15
= 3377 3381
imp 3382 10
imp 183 3383
imp 3384 10
imp 3385 10
imp 3373 3386
imp 3387 10
imp 3388 10
imp 152 3389
imp 3390 10
imp 3391 10
imp 150 3392
imp 3393 10
imp 3394 10
imp 140 3395
imp 3396 10
imp 3397 10
all 3398
imp 3399 10
imp 3400 10
all 3401
imp 3402 10
imp 3403 10
all 3404
imp 3405 10
imp 3406 10
all 3407
imp 3408 10
imp 3409 10
all 3410
imp 3411 10
imp 3412 10
all 3413
imp 3414 10
imp 3415 10
all 3416
imp 3417 10
imp 3418 10
all 3419
imp 3420 10
imp 129 3421
imp 111 3422
imp 3357 3423
all 3424
all 3425
all 3426
imp 3427 10
imp 3353 3428
imp 3429 10
imp 3430 10
imp 58 3431
imp 3432 10
imp 3433 10
all 3434
imp 3435 10
imp 3436 10
all 3437
imp 3438 10
imp 3439 515
all 3440
all 3441
all 3442
all 3443
imp 3337 3444
imp 3333 3445
imp 3446 10
imp 3332 3447
imp 3448 10
imp 1931 2296
all 3450
all 3451
all 3452
imp 3453 10
imp 1927 3454
imp 3455 10
imp 3456 10
imp 58 3457
imp 3458 10
imp 3459 10
all 3460
imp 3461 10
imp 3462 10
all 3463
imp 3464 10
imp 31 3465
imp 285 3423
all 3467
all 3468
all 3469
imp 3470 10
imp 280 3471
imp 3472 10
imp 3473 10
imp 58 3474
imp 3475 10
imp 3476 10
all 3477
imp 3478 10
imp 3479 10
all 3480
imp 3481 10
imp 3482 399
all 3483
all 3484
all 3485
all 3486
imp 264 3487
imp 2785 3488
imp 3489 10
imp 3466 3490
imp 3491 10
+ 552 1
s 3493
+ 3494 4
= 3495 575
imp 3496 10
all 3497
imp 3498 10
imp 25 3499
imp 3492 3500
imp 3449 3501
imp 3303 3502
imp 1438 3503
imp 3301 3504
imp 3260 3505
imp 2110 3506
imp 2691 3507
imp 3245 3508
all 3509
all 3510
all 3511
all 3512
all 3513
all 3514
all 3515
all 3516
* 155 159
= 3518 30
* 161 161
+ 3520 3246
* 159 2975
* 155 2982
+ 3522 3523
+ 3521 3524
+ 3525 30
* 1466 161
+ 3527 2972
* 155 2975
* 159 2982
+ 3529 3530
+ 3528 3531
+ 3532 32
= 3526 3533
+ 32 161
s 3535
+ 3536 4
= 3537 159
imp 3538 10
all 3539
imp 3540 10
+ 2505 4
= 3542 1466
imp 3543 10
all 3544
imp 3545 10
* 288 554
+ 3277 3547
+ 547 3548
+ 3549 30
* 288 550
+ 3551 3273
+ 560 3552
+ 3553 32
= 3550 3554
+ 158 165
+ 3556 4
= 3557 64
imp 3558 10
all 3559
imp 3560 10
imp 573 3561
imp 3555 3562
imp 183 3563
imp 152 3564
all 3565
all 3566
all 3567
all 3568
imp 3569 10
imp 3546 3570
imp 3571 10
imp 3572 10
imp 3541 3573
imp 3574 10
= 421 2792
imp 3576 10
all 3577
imp 3578 10
+ 2797 419
= 20 3580
imp 3581 10
all 3582
imp 3583 10
imp 3584 10
imp 3579 3585
imp 3586 10
imp 2809 2590
all 3588
all 3589
all 3590
imp 3591 10
imp 3587 3592
imp 3593 10
imp 3594 10
imp 58 3595
imp 3596 10
imp 3597 10
all 3598
imp 3599 10
imp 3600 10
all 3601
imp 3602 10
imp 3333 3603
= 552 30
= 260 552
imp 3606 10
all 3607
imp 3608 10
s 155
* 3610 15
s 3611
= 71 3612
imp 3613 10
all 3614
imp 3615 10
* 4 3612
+ 3617 69
= 20 3618
imp 3619 10
all 3620
imp 3621 10
imp 3622 10
imp 3616 3623
imp 3624 10
= 89 158
imp 3626 10
all 3627
imp 3628 10
* 130 3086
+ 3630 3366
v n44
* 3632 3101
* 3360 3105
+ 3633 3634
+ 3631 3635
+ 3636 20
* 14 3086
+ 3638 3358
* 3360 3101
* 3632 3105
+ 3640 3641
+ 3639 3642
+ 3643 63
= 3637 3644
* 19 3086
+ 3646 3378
+ 3085 3647
+ 3648 4
* 62 3086
+ 3650 3374
+ 3093 3651
+ 3652 15
= 3649 3653
imp 3654 10
imp 183 3655
imp 3656 10
imp 3657 10
imp 3645 3658
imp 3659 10
imp 3660 10
imp 152 3661
imp 3662 10
imp 3663 10
imp 150 3664
imp 3665 10
imp 3666 10
imp 140 3667
imp 3668 10
imp 3669 10
all 3670
imp 3671 10
imp 3672 10
all 3673
imp 3674 10
imp 3675 10
all 3676
imp 3677 10
imp 3678 10
all 3679
imp 3680 10
imp 3681 10
all 3682
imp 3683 10
imp 3684 10
all 3685
imp 3686 10
imp 3687 10
all 3688
imp 3689 10
imp 3690 10
all 3691
imp 3692 10
imp 129 3693
imp 111 3694
imp 3629 3695
all 3696
all 3697
all 3698
imp 3699 10
imp 3625 3700
imp 3701 10
imp 3702 10
imp 58 3703
imp 3704 10
imp 3705 10
all 3706
imp 3707 10
imp 3708 10
all 3709
imp 3710 10
imp 3711 515
all 3712
all 3713
all 3714
all 3715
imp 3609 3716
imp 3605 3717
imp 3718 10
imp 3604 3719
imp 3720 10
imp 94 2590
all 3722
all 3723
all 3724
imp 3725 10
imp 87 3726
imp 3727 10
imp 3728 10
imp 58 3729
imp 3730 10
imp 3731 10
all 3732
imp 3733 10
imp 3734 10
all 3735
imp 3736 10
imp 31 3737
imp 285 3695
all 3739
all 3740
all 3741
imp 3742 10
imp 280 3743
imp 3744 10
imp 3745 10
imp 58 3746
imp 3747 10
imp 3748 10
all 3749
imp 3750 10
imp 3751 10
all 3752
imp 3753 10
imp 3754 399
all 3755
all 3756
all 3757
all 3758
imp 264 3759
imp 259 3760
imp 3761 10
imp 3738 3762
imp 3763 10
+ 658 1
s 3765
+ 3766 4
+ 552 7
= 3767 3768
imp 3769 10
all 3770
imp 3771 10
imp 25 3772
imp 3764 3773
imp 3721 3774
imp 527 3775
imp 1814 3776
imp 3575 3777
imp 3534 3778
imp 2407 3779
imp 2973 3780
imp 3519 3781
all 3782
all 3783
all 3784
all 3785
all 3786
all 3787
all 3788
all 3789
all 3790
* 153 155
= 3792 30
* 159 159
+ 3794 3520
* 155 3247
* 153 3254
+ 3796 3797
+ 3795 3798
+ 3799 30
* 161 159
+ 3801 3244
* 153 3247
* 155 3254
+ 3803 3804
+ 3802 3805
+ 3806 32
= 3800 3807
+ 32 159
s 3809
+ 3810 4
= 3811 155
imp 3812 10
all 3813
imp 3814 10
+ 2790 4
= 3816 161
imp 3817 10
all 3818
imp 3819 10
* 286 554
+ 3551 3821
+ 547 3822
+ 3823 30
* 286 550
+ 3825 3547
+ 560 3826
+ 3827 32
= 3824 3828
+ 288 158
+ 3830 4
= 3831 64
imp 3832 10
all 3833
imp 3834 10
imp 573 3835
imp 3829 3836
imp 183 3837
imp 152 3838
all 3839
all 3840
all 3841
all 3842
imp 3843 10
imp 3820 3844
imp 3845 10
imp 3846 10
imp 3815 3847
imp 3848 10
* 658 7
= 3850 30
= 421 3066
imp 3852 10
all 3853
imp 3854 10
+ 3071 419
= 20 3856
imp 3857 10
all 3858
imp 3859 10
imp 3860 10
imp 3855 3861
imp 3862 10
imp 3083 2875
all 3864
all 3865
all 3866
imp 3867 10
imp 3863 3868
imp 3869 10
imp 3870 10
imp 58 3871
imp 3872 10
imp 3873 10
all 3874
imp 3875 10
imp 3876 10
all 3877
imp 3878 10
imp 410 3879
= 658 30
* 130 3360
+ 3882 3638
v n45
* 3884 3375
* 3632 3379
+ 3885 3886
+ 3883 3887
+ 3888 20
* 14 3360
+ 3890 3630
* 3632 3375
* 3884 3379
+ 3892 3893
+ 3891 3894
+ 3895 63
= 3889 3896
* 19 3360
+ 3898 3650
+ 3359 3899
+ 3900 4
* 62 3360
+ 3902 3646
+ 3367 3903
+ 3904 15
= 3901 3905
imp 3906 10
imp 183 3907
imp 3908 10
imp 3909 10
imp 3897 3910
imp 3911 10
imp 3912 10
imp 152 3913
imp 3914 10
imp 3915 10
imp 150 3916
imp 3917 10
imp 3918 10
imp 140 3919
imp 3920 10
imp 3921 10
all 3922
imp 3923 10
imp 3924 10
all 3925
imp 3926 10
imp 3927 10
all 3928
imp 3929 10
imp 3930 10
all 3931
imp 3932 10
imp 3933 10
all 3934
imp 3935 10
imp 3936 10
all 3937
imp 3938 10
imp 3939 10
all 3940
imp 3941 10
imp 3942 10
all 3943
imp 3944 10
imp 129 3945
imp 111 3946
imp 486 3947
all 3948
all 3949
all 3950
imp 3951 10
imp 481 3952
imp 3953 10
imp 3954 10
imp 58 3955
imp 3956 10
imp 3957 10
all 3958
imp 3959 10
imp 3960 10
all 3961
imp 3962 10
imp 3963 515
all 3964
all 3965
all 3966
all 3967
imp 465 3968
imp 3881 3969
imp 3970 10
imp 3880 3971
imp 3972 10
imp 94 2875
all 3974
all 3975
all 3976
imp 3977 10
imp 87 3978
imp 3979 10
imp 3980 10
imp 58 3981
imp 3982 10
imp 3983 10
all 3984
imp 3985 10
imp 3986 10
all 3987
imp 3988 10
imp 31 3989
imp 285 3947
all 3991
all 3992
all 3993
imp 3994 10
imp 280 3995
imp 3996 10
imp 3997 10
imp 58 3998
imp 3999 10
imp 4000 10
all 4001
imp 4002 10
imp 4003 10
all 4004
imp 4005 10
imp 4006 399
all 4007
all 4008
all 4009
all 4010
imp 264 4011
imp 259 4012
imp 4013 10
imp 3990 4014
imp 4015 10
+ 1090 1
s 4017
+ 4018 4
= 4019 8
imp 4020 10
all 4021
imp 4022 10
imp 25 4023
imp 4016 4024
imp 3973 4025
imp 527 4026
imp 3851 4027
imp 3849 4028
imp 3808 4029
imp 2691 4030
imp 3245 4031
imp 3793 4032
all 4033
all 4034
all 4035
all 4036
all 4037
all 4038
all 4039
all 4040
all 4041
all 4042
* 165 153
= 4044 30
* 155 155
+ 4046 3794
* 153 3521
* 165 3528
+ 4048 4049
+ 4047 4050
+ 4051 30
* 159 155
+ 4053 3518
* 165 3521
* 153 3528
+ 4055 4056
+ 4054 4057
+ 4058 32
= 4052 4059
+ 32 155
s 4061
+ 4062 4
= 4063 153
imp 4064 10
all 4065
imp 4066 10
+ 3064 4
= 4068 159
imp 4069 10
all 4070
imp 4071 10
* 296 554
+ 3825 4073
+ 547 4074
+ 4075 30
* 296 550
+ 4077 3821
+ 560 4078
+ 4079 32
= 4076 4080
+ 286 288
+ 4082 4
= 4083 64
imp 4084 10
all 4085
imp 4086 10
imp 573 4087
imp 4081 4088
imp 183 4089
imp 152 4090
all 4091
all 4092
all 4093
all 4094
imp 4095 10
imp 4072 4096
imp 4097 10
imp 4098 10
imp 4067 4099
imp 4100 10
imp 443 3149
all 4102
all 4103
all 4104
imp 4105 10
imp 438 4106
imp 4107 10
imp 4108 10
imp 58 4109
imp 4110 10
imp 4111 10
all 4112
imp 4113 10
imp 4114 10
all 4115
imp 4116 10
imp 410 4117
* 130 3632
+ 4119 3890
v n46
* 4121 3647
* 3884 3651
+ 4122 4123
+ 4120 4124
+ 4125 20
* 14 3632
+ 4127 3882
* 3884 3647
* 4121 3651
+ 4129 4130
+ 4128 4131
+ 4132 63
= 4126 4133
* 19 3632
+ 4135 3902
+ 3631 4136
+ 4137 4
* 62 3632
+ 4139 3898
+ 3639 4140
+ 4141 15
= 4138 4142
imp 4143 10
imp 183 4144
imp 4145 10
imp 4146 10
imp 4134 4147
imp 4148 10
imp 4149 10
imp 152 4150
imp 4151 10
imp 4152 10
imp 150 4153
imp 4154 10
imp 4155 10
imp 140 4156
imp 4157 10
imp 4158 10
all 4159
imp 4160 10
imp 4161 10
all 4162
imp 4163 10
imp 4164 10
all 4165
imp 4166 10
imp 4167 10
all 4168
imp 4169 10
imp 4170 10
all 4171
imp 4172 10
imp 4173 10
all 4174
imp 4175 10
imp 4176 10
all 4177
imp 4178 10
imp 4179 10
all 4180
imp 4181 10
imp 129 4182
imp 111 4183
imp 486 4184
all 4185
all 4186
all 4187
imp 4188 10
imp 481 4189
imp 4190 10
imp 4191 10
imp 58 4192
imp 4193 10
imp 4194 10
all 4195
imp 4196 10
imp 4197 10
all 4198
imp 4199 10
imp 4200 515
all 4201
all 4202
all 4203
all 4204
imp 465 4205
imp 461 4206
imp 4207 10
imp 4118 4208
imp 4209 10
imp 94 3149
all 4211
all 4212
all 4213
imp 4214 10
imp 87 4215
imp 4216 10
imp 4217 10
imp 58 4218
imp 4219 10
imp 4220 10
all 4221
imp 4222 10
imp 4223 10
all 4224
imp 4225 10
imp 31 4226
imp 285 4184
all 4228
all 4229
all 4230
imp 4231 10
imp 280 4232
imp 4233 10
imp 4234 10
imp 58 4235
imp 4236 10
imp 4237 10
all 4238
imp 4239 10
imp 4240 10
all 4241
imp 4242 10
imp 4243 399
all 4244
all 4245
all 4246
all 4247
imp 264 4248
imp 259 4249
imp 4250 10
imp 4227 4251
imp 4252 10
imp 4253 27
imp 4210 4254
imp 527 4255
imp 529 4256
imp 4101 4257
imp 4060 4258
imp 2973 4259
imp 3519 4260
imp 4045 4261
all 4262
all 4263
all 4264
all 4265
all 4266
all 4267
all 4268
all 4269
all 4270
all 4271
all 4272
* 158 165
= 4274 30
* 159 0
= 4276 30
* 153 153
+ 4278 4046
+ 3794 599
* 165 4280
* 0 159
+ 4282 4276
* 158 4283
+ 4281 4284
+ 4279 4285
+ 4286 30
* 155 153
+ 4288 3792
* 158 4280
* 165 4283
+ 4290 4291
+ 4289 4292
+ 4293 32
= 4287 4294
+ 32 153
s 4296
+ 4297 4
= 4298 165
imp 4299 10
all 4300
imp 4301 10
= 540 155
imp 4303 10
all 4304
imp 4305 10
* 291 554
+ 4077 4307
+ 547 4308
+ 4309 30
* 291 550
+ 4311 4073
+ 560 4312
+ 4313 32
= 4310 4314
+ 296 286
+ 4316 4
= 4317 64
imp 4318 10
all 4319
imp 4320 10
imp 573 4321
imp 4315 4322
imp 183 4323
imp 152 4324
all 4325
all 4326
all 4327
all 4328
imp 4329 10
imp 4306 4330
imp 4331 10
imp 4332 10
imp 4302 4333
imp 4334 10
+ 2826 162
* 3360 4336
+ 2830 167
* 3086 4338
+ 4337 4339
+ 3359 4340
+ 4341 20
* 3086 4336
* 3360 4338
+ 4343 4344
+ 3367 4345
+ 4346 63
= 4342 4347
+ 2810 185
+ 4349 3375
+ 4350 4
+ 2818 193
+ 4352 3379
+ 4353 15
= 4351 4354
imp 4355 10
imp 183 4356
imp 4357 10
imp 4358 10
imp 4348 4359
imp 4360 10
imp 4361 10
imp 152 4362
imp 4363 10
imp 4364 10
imp 150 4365
imp 4366 10
imp 4367 10
imp 140 4368
imp 4369 10
imp 4370 10
all 4371
imp 4372 10
imp 4373 10
all 4374
imp 4375 10
imp 4376 10
all 4377
imp 4378 10
imp 4379 10
all 4380
imp 4381 10
imp 4382 10
all 4383
imp 4384 10
imp 4385 10
all 4386
imp 4387 10
imp 4388 10
all 4389
imp 4390 10
imp 4391 10
all 4392
imp 4393 10
imp 129 4394
imp 111 4395
imp 443 4396
all 4397
all 4398
all 4399
imp 4400 10
imp 438 4401
imp 4402 10
imp 4403 10
imp 58 4404
imp 4405 10
imp 4406 10
all 4407
imp 4408 10
imp 4409 10
all 4410
imp 4411 10
imp 410 4412
* 130 3884
+ 4414 4127
v n47
+ 3898 293
* 4416 4417
+ 3902 298
* 4121 4419
+ 4418 4420
+ 4415 4421
+ 4422 20
* 14 3884
+ 4424 4119
* 4121 4417
* 4416 4419
+ 4426 4427
+ 4425 4428
+ 4429 63
= 4423 4430
+ 3882 314
* 19 3884
+ 4433 4139
+ 4432 4434
+ 4435 4
+ 3890 322
* 62 3884
+ 4438 4135
+ 4437 4439
+ 4440 15
= 4436 4441
imp 4442 10
imp 183 4443
imp 4444 10
imp 4445 10
imp 4431 4446
imp 4447 10
imp 4448 10
imp 152 4449
imp 4450 10
imp 4451 10
imp 150 4452
imp 4453 10
imp 4454 10
imp 140 4455
imp 4456 10
imp 4457 10
all 4458
imp 4459 10
imp 4460 10
all 4461
imp 4462 10
imp 4463 10
all 4464
imp 4465 10
imp 4466 10
all 4467
imp 4468 10
imp 4469 10
all 4470
imp 4471 10
imp 4472 10
all 4473
imp 4474 10
imp 4475 10
all 4476
imp 4477 10
imp 4478 10
all 4479
imp 4480 10
imp 129 4481
imp 111 4482
imp 486 4483
all 4484
all 4485
all 4486
imp 4487 10
imp 481 4488
imp 4489 10
imp 4490 10
imp 58 4491
imp 4492 10
imp 4493 10
all 4494
imp 4495 10
imp 4496 10
all 4497
imp 4498 10
imp 4499 515
all 4500
all 4501
all 4502
all 4503
imp 465 4504
imp 461 4505
imp 4506 10
imp 4413 4507
imp 4508 10
imp 94 4396
all 4510
all 4511
all 4512
imp 4513 10
imp 87 4514
imp 4515 10
imp 4516 10
imp 58 4517
imp 4518 10
imp 4519 10
all 4520
imp 4521 10
imp 4522 10
all 4523
imp 4524 10
imp 31 4525
imp 285 4483
all 4527
all 4528
all 4529
imp 4530 10
imp 280 4531
imp 4532 10
imp 4533 10
imp 58 4534
imp 4535 10
imp 4536 10
all 4537
imp 4538 10
imp 4539 10
all 4540
imp 4541 10
imp 4542 399
all 4543
all 4544
all 4545
all 4546
imp 264 4547
imp 259 4548
imp 4549 10
imp 4526 4550
imp 4551 10
imp 4552 27
imp 4509 4553
imp 527 4554
imp 529 4555
imp 4335 4556
imp 4295 4557
imp 4277 4558
imp 3793 4559
imp 4275 4560
all 4561
all 4562
all 4563
all 4564
all 4565
all 4566
all 4567
all 4568
all 4569
all 4570
all 4571
all 4572
* 288 158
= 4574 30
* 165 165
+ 4576 4278
* 158 600
* 288 604
+ 4578 4579
+ 4577 4580
+ 4581 30
* 153 165
+ 4583 4044
* 288 600
* 158 604
+ 4585 4586
+ 4584 4587
+ 4588 32
= 4582 4589
+ 32 165
s 4591
+ 4592 4
= 4593 158
imp 4594 10
all 4595
imp 4596 10
* 823 554
+ 4311 4598
+ 547 4599
+ 4600 30
* 823 550
+ 4602 4307
+ 560 4603
+ 4604 32
= 4601 4605
+ 291 296
+ 4607 4
= 4608 64
imp 4609 10
all 4610
imp 4611 10
imp 573 4612
imp 4606 4613
imp 183 4614
imp 152 4615
all 4616
all 4617
all 4618
all 4619
imp 4620 10
imp 544 4621
imp 4622 10
imp 4623 10
imp 4597 4624
imp 4625 10
* 3632 163
* 3360 168
+ 4627 4628
+ 3631 4629
+ 4630 20
* 3360 163
* 3632 168
+ 4632 4633
+ 3639 4634
+ 4635 63
= 4631 4636
+ 186 3647
+ 4638 4
+ 194 3651
+ 4640 15
= 4639 4641
imp 4642 10
imp 183 4643
imp 4644 10
imp 4645 10
imp 4637 4646
imp 4647 10
imp 4648 10
imp 152 4649
imp 4650 10
imp 4651 10
imp 150 4652
imp 4653 10
imp 4654 10
imp 140 4655
imp 4656 10
imp 4657 10
all 4658
imp 4659 10
imp 4660 10
all 4661
imp 4662 10
imp 4663 10
all 4664
imp 4665 10
imp 4666 10
all 4667
imp 4668 10
imp 4669 10
all 4670
imp 4671 10
imp 4672 10
all 4673
imp 4674 10
imp 4675 10
all 4676
imp 4677 10
imp 4678 10
all 4679
imp 4680 10
imp 129 4681
imp 111 4682
imp 443 4683
all 4684
all 4685
all 4686
imp 4687 10
imp 438 4688
imp 4689 10
imp 4690 10
imp 58 4691
imp 4692 10
imp 4693 10
all 4694
imp 4695 10
imp 4696 10
all 4697
imp 4698 10
imp 410 4699
* 130 4121
+ 4701 4424
v n48
* 4703 294
* 4416 299
+ 4704 4705
+ 4702 4706
+ 4707 20
* 14 4121
+ 4709 4414
* 4416 294
* 4703 299
+ 4711 4712
+ 4710 4713
+ 4714 63
= 4708 4715
* 19 4121
+ 4717 4438
+ 315 4718
+ 4719 4
* 62 4121
+ 4721 4433
+ 323 4722
+ 4723 15
= 4720 4724
imp 4725 10
imp 183 4726
imp 4727 10
imp 4728 10
imp 4716 4729
imp 4730 10
imp 4731 10
imp 152 4732
imp 4733 10
imp 4734 10
imp 150 4735
imp 4736 10
imp 4737 10
imp 140 4738
imp 4739 10
imp 4740 10
all 4741
imp 4742 10
imp 4743 10
all 4744
imp 4745 10
imp 4746 10
all 4747
imp 4748 10
imp 4749 10
all 4750
imp 4751 10
imp 4752 10
all 4753
imp 4754 10
imp 4755 10
all 4756
imp 4757 10
imp 4758 10
all 4759
imp 4760 10
imp 4761 10
all 4762
imp 4763 10
imp 129 4764
imp 111 4765
imp 486 4766
all 4767
all 4768
all 4769
imp 4770 10
imp 481 4771
imp 4772 10
imp 4773 10
imp 58 4774
imp 4775 10
imp 4776 10
all 4777
imp 4778 10
imp 4779 10
all 4780
imp 4781 10
imp 4782 515
all 4783
all 4784
all 4785
all 4786
imp 465 4787
imp 461 4788
imp 4789 10
imp 4700 4790
imp 4791 10
imp 94 4683
all 4793
all 4794
all 4795
imp 4796 10
imp 87 4797
imp 4798 10
imp 4799 10
imp 58 4800
imp 4801 10
imp 4802 10
all 4803
imp 4804 10
imp 4805 10
all 4806
imp 4807 10
imp 31 4808
imp 285 4766
all 4810
all 4811
all 4812
imp 4813 10
imp 280 4814
imp 4815 10
imp 4816 10
imp 58 4817
imp 4818 10
imp 4819 10
all 4820
imp 4821 10
imp 4822 10
all 4823
imp 4824 10
imp 4825 399
all 4826
all 4827
all 4828
all 4829
imp 264 4830
imp 259 4831
imp 4832 10
imp 4809 4833
imp 4834 10
imp 4835 27
imp 4792 4836
imp 527 4837
imp 529 4838
imp 4626 4839
imp 4590 4840
imp 618 4841
imp 4045 4842
imp 4575 4843
all 4844
all 4845
all 4846
all 4847
all 4848
all 4849
all 4850
all 4851
all 4852
all 4853
all 4854
all 4855
all 4856
* 286 288
= 4858 30
* 158 422
= 4860 30
* 158 158
+ 4862 596
* 286 604
+ 4585 4864
+ 4863 4865
+ 4866 30
* 422 158
+ 4868 4860
* 286 600
+ 4870 4579
+ 4869 4871
+ 4872 32
= 4867 4873
= 532 288
imp 4875 10
all 4876
imp 4877 10
* 1240 554
+ 4602 4879
+ 547 4880
+ 4881 30
* 1240 550
+ 4883 4598
+ 560 4884
+ 4885 32
= 4882 4886
+ 823 574
+ 4888 4
= 4889 64
imp 4890 10
all 4891
imp 4892 10
imp 573 4893
imp 4887 4894
imp 183 4895
imp 152 4896
all 4897
all 4898
all 4899
all 4900
imp 4901 10
imp 544 4902
imp 4903 10
imp 4904 10
imp 4878 4905
imp 4906 10
+ 3882 156
* 3884 163
+ 4909 4633
+ 4908 4910
+ 4911 20
+ 3890 174
* 3884 168
+ 4627 4914
+ 4913 4915
+ 4916 63
= 4912 4917
+ 3898 188
+ 186 4919
+ 4920 4
+ 3902 196
+ 194 4922
+ 4923 15
= 4921 4924
imp 4925 10
imp 183 4926
imp 4927 10
imp 4928 10
imp 4918 4929
imp 4930 10
imp 4931 10
imp 152 4932
imp 4933 10
imp 4934 10
imp 150 4935
imp 4936 10
imp 4937 10
imp 140 4938
imp 4939 10
imp 4940 10
all 4941
imp 4942 10
imp 4943 10
all 4944
imp 4945 10
imp 4946 10
all 4947
imp 4948 10
imp 4949 10
all 4950
imp 4951 10
imp 4952 10
all 4953
imp 4954 10
imp 4955 10
all 4956
imp 4957 10
imp 4958 10
all 4959
imp 4960 10
imp 4961 10
all 4962
imp 4963 10
imp 129 4964
imp 111 4965
imp 443 4966
all 4967
all 4968
all 4969
imp 4970 10
imp 438 4971
imp 4972 10
imp 4973 10
imp 58 4974
imp 4975 10
imp 4976 10
all 4977
imp 4978 10
imp 4979 10
all 4980
imp 4981 10
imp 410 4982
* 130 4416
+ 4984 289
v n49
* 4986 294
+ 4987 4712
+ 4985 4988
+ 4989 20
* 14 4416
+ 4991 305
* 4986 299
+ 4704 4993
+ 4992 4994
+ 4995 63
= 4990 4996
* 19 4416
+ 4998 317
+ 315 4999
+ 5000 4
* 62 4416
+ 5002 325
+ 323 5003
+ 5004 15
= 5001 5005
imp 5006 10
imp 183 5007
imp 5008 10
imp 5009 10
imp 4997 5010
imp 5011 10
imp 5012 10
imp 152 5013
imp 5014 10
imp 5015 10
imp 150 5016
imp 5017 10
imp 5018 10
imp 140 5019
imp 5020 10
imp 5021 10
all 5022
imp 5023 10
imp 5024 10
all 5025
imp 5026 10
imp 5027 10
all 5028
imp 5029 10
imp 5030 10
all 5031
imp 5032 10
imp 5033 10
all 5034
imp 5035 10
imp 5036 10
all 5037
imp 5038 10
imp 5039 10
all 5040
imp 5041 10
imp 5042 10
all 5043
imp 5044 10
imp 129 5045
imp 111 5046
imp 486 5047
all 5048
all 5049
all 5050
imp 5051 10
imp 481 5052
imp 5053 10
imp 5054 10
imp 58 5055
imp 5056 10
imp 5057 10
all 5058
imp 5059 10
imp 5060 10
all 5061
imp 5062 10
imp 5063 515
all 5064
all 5065
all 5066
all 5067
imp 465 5068
imp 461 5069
imp 5070 10
imp 4983 5071
imp 5072 10
imp 94 4966
all 5074
all 5075
all 5076
imp 5077 10
imp 87 5078
imp 5079 10
imp 5080 10
imp 58 5081
imp 5082 10
imp 5083 10
all 5084
imp 5085 10
imp 5086 10
all 5087
imp 5088 10
imp 31 5089
imp 285 5047
all 5091
all 5092
all 5093
imp 5094 10
imp 280 5095
imp 5096 10
imp 5097 10
imp 58 5098
imp 5099 10
imp 5100 10
all 5101
imp 5102 10
imp 5103 10
all 5104
imp 5105 10
imp 5106 399
all 5107
all 5108
all 5109
all 5110
imp 264 5111
imp 259 5112
imp 5113 10
imp 5090 5114
imp 5115 10
imp 5116 27
imp 5073 5117
imp 527 5118
imp 529 5119
imp 4907 5120
imp 4874 5121
imp 618 5122
imp 4861 5123
imp 4859 5124
all 5125
all 5126
all 5127
all 5128
all 5129
all 5130
all 5131
all 5132
all 5133
all 5134
all 5135
all 5136
all 5137
all 5138
* 296 286
= 5140 30
* 296 604
+ 4870 5142
+ 597 5143
+ 5144 30
* 296 600
+ 5146 4864
+ 611 5147
+ 5148 32
= 5145 5149
* 1616 554
+ 4883 5151
+ 547 5152
+ 5153 30
* 1616 550
+ 5155 4879
+ 560 5156
+ 5157 32
= 5154 5158
imp 5159 581
imp 183 5160
imp 152 5161
all 5162
all 5163
all 5164
all 5165
imp 5166 10
imp 544 5167
imp 5168 10
imp 5169 10
imp 537 5170
imp 5171 10
* 4121 163
+ 5173 4914
+ 157 5174
+ 5175 20
* 4121 168
+ 4909 5177
+ 175 5178
+ 5179 63
= 5176 5180
imp 5181 204
imp 5182 10
imp 5183 10
imp 152 5184
imp 5185 10
imp 5186 10
imp 150 5187
imp 5188 10
imp 5189 10
imp 140 5190
imp 5191 10
imp 5192 10
all 5193
imp 5194 10
imp 5195 10
all 5196
imp 5197 10
imp 5198 10
all 5199
imp 5200 10
imp 5201 10
all 5202
imp 5203 10
imp 5204 10
all 5205
imp 5206 10
imp 5207 10
all 5208
imp 5209 10
imp 5210 10
all 5211
imp 5212 10
imp 5213 10
all 5214
imp 5215 10
imp 129 5216
imp 111 5217
imp 443 5218
all 5219
all 5220
all 5221
imp 5222 10
imp 438 5223
imp 5224 10
imp 5225 10
imp 58 5226
imp 5227 10
imp 5228 10
all 5229
imp 5230 10
imp 5231 10
all 5232
imp 5233 10
imp 410 5234
v n50
* 5236 294
+ 5237 4993
+ 290 5238
+ 5239 20
* 5236 299
+ 4987 5241
+ 306 5242
+ 5243 63
= 5240 5244
imp 5245 333
imp 5246 10
imp 5247 10
imp 152 5248
imp 5249 10
imp 5250 10
imp 150 5251
imp 5252 10
imp 5253 10
imp 140 5254
imp 5255 10
imp 5256 10
all 5257
imp 5258 10
imp 5259 10
all 5260
imp 5261 10
imp 5262 10
all 5263
imp 5264 10
imp 5265 10
all 5266
imp 5267 10
imp 5268 10
all 5269
imp 5270 10
imp 5271 10
all 5272
imp 5273 10
imp 5274 10
all 5275
imp 5276 10
imp 5277 10
all 5278
imp 5279 10
imp 129 5280
imp 111 5281
imp 486 5282
all 5283
all 5284
all 5285
imp 5286 10
imp 481 5287
imp 5288 10
imp 5289 10
imp 58 5290
imp 5291 10
imp 5292 10
all 5293
imp 5294 10
imp 5295 10
all 5296
imp 5297 10
imp 5298 515
all 5299
all 5300
all 5301
all 5302
imp 465 5303
imp 461 5304
imp 5305 10
imp 5235 5306
imp 5307 10
imp 94 5218
all 5309
all 5310
all 5311
imp 5312 10
imp 87 5313
imp 5314 10
imp 5315 10
imp 58 5316
imp 5317 10
imp 5318 10
all 5319
imp 5320 10
imp 5321 10
all 5322
imp 5323 10
imp 31 5324
imp 285 5282
all 5326
all 5327
all 5328
imp 5329 10
imp 280 5330
imp 5331 10
imp 5332 10
imp 58 5333
imp 5334 10
imp 5335 10
all 5336
imp 5337 10
imp 5338 10
all 5339
imp 5340 10
imp 5341 399
all 5342
all 5343
all 5344
all 5345
imp 264 5346
imp 259 5347
imp 5348 10
imp 5325 5349
imp 5350 10
imp 5351 27
imp 5308 5352
imp 527 5353
imp 529 5354
imp 5172 5355
imp 5150 5356
imp 618 5357
imp 619 5358
imp 5141 5359
all 5360
all 5361
all 5362
all 5363
all 5364
all 5365
all 5366
all 5367
all 5368
all 5369
all 5370
all 5371
all 5372
all 5373
all 5374
* 291 533
= 5376 30
* 291 604
+ 601 5378
+ 597 5379
+ 5380 30
* 291 600
+ 5382 613
+ 611 5383
+ 5384 32
= 5381 5385
* 1934 554
+ 551 5387
+ 547 5388
+ 5389 30
* 1934 550
+ 5391 562
+ 560 5392
+ 5393 32
= 5390 5394
imp 5395 581
imp 183 5396
imp 152 5397
all 5398
all 5399
all 5400
all 5401
imp 5402 10
imp 544 5403
imp 5404 10
imp 5405 10
imp 537 5406
imp 5407 10
* 4416 163
+ 5409 169
+ 157 5410
+ 5411 20
* 4416 168
+ 176 5413
+ 175 5414
+ 5415 63
= 5412 5416
imp 5417 204
imp 5418 10
imp 5419 10
imp 152 5420
imp 5421 10
imp 5422 10
imp 150 5423
imp 5424 10
imp 5425 10
imp 140 5426
imp 5427 10
imp 5428 10
all 5429
imp 5430 10
imp 5431 10
all 5432
imp 5433 10
imp 5434 10
all 5435
imp 5436 10
imp 5437 10
all 5438
imp 5439 10
imp 5440 10
all 5441
imp 5442 10
imp 5443 10
all 5444
imp 5445 10
imp 5446 10
all 5447
imp 5448 10
imp 5449 10
all 5450
imp 5451 10
imp 129 5452
imp 111 5453
imp 443 5454
all 5455
all 5456
all 5457
imp 5458 10
imp 438 5459
imp 5460 10
imp 5461 10
imp 58 5462
imp 5463 10
imp 5464 10
all 5465
imp 5466 10
imp 5467 10
all 5468
imp 5469 10
imp 410 5470
v n51
* 5472 294
+ 5473 300
+ 290 5474
+ 5475 20
* 5472 299
+ 307 5477
+ 306 5478
+ 5479 63
= 5476 5480
imp 5481 333
imp 5482 10
imp 5483 10
imp 152 5484
imp 5485 10
imp 5486 10
imp 150 5487
imp 5488 10
imp 5489 10
imp 140 5490
imp 5491 10
imp 5492 10
all 5493
imp 5494 10
imp 5495 10
all 5496
imp 5497 10
imp 5498 10
all 5499
imp 5500 10
imp 5501 10
all 5502
imp 5503 10
imp 5504 10
all 5505
imp 5506 10
imp 5507 10
all 5508
imp 5509 10
imp 5510 10
all 5511
imp 5512 10
imp 5513 10
all 5514
imp 5515 10
imp 129 5516
imp 111 5517
imp 486 5518
all 5519
all 5520
all 5521
imp 5522 10
imp 481 5523
imp 5524 10
imp 5525 10
imp 58 5526
imp 5527 10
imp 5528 10
all 5529
imp 5530 10
imp 5531 10
all 5532
imp 5533 10
imp 5534 515
all 5535
all 5536
all 5537
all 5538
imp 465 5539
imp 461 5540
imp 5541 10
imp 5471 5542
imp 5543 10
imp 94 5454
all 5545
all 5546
all 5547
imp 5548 10
imp 87 5549
imp 5550 10
imp 5551 10
imp 58 5552
imp 5553 10
imp 5554 10
all 5555
imp 5556 10
imp 5557 10
all 5558
imp 5559 10
imp 31 5560
imp 285 5518
all 5562
all 5563
all 5564
imp 5565 10
imp 280 5566
imp 5567 10
imp 5568 10
imp 58 5569
imp 5570 10
imp 5571 10
all 5572
imp 5573 10
imp 5574 10
all 5575
imp 5576 10
imp 5577 399
all 5578
all 5579
all 5580
all 5581
imp 264 5582
imp 259 5583
imp 5584 10
imp 5561 5585
imp 5586 10
imp 5587 27
imp 5544 5588
imp 527 5589
imp 529 5590
imp 5408 5591
imp 5386 5592
imp 618 5593
imp 619 5594
imp 5377 5595
all 5596
all 5597
all 5598
all 5599
all 5600
all 5601
all 5602
all 5603
all 5604
all 5605
all 5606
all 5607
all 5608
all 5609
all 5610
all 5611
imp 409 27
imp 525 5613
imp 527 5614
imp 529 5615
imp 594 5616
imp 617 5617
imp 618 5618
imp 619 5619
imp 621 5620
all 5621
all 5622
all 5623
all 5624
all 5625
all 5626
all 5627
all 5628
all 5629
all 5630
all 5631
all 5632
all 5633
all 5634
all 5635
all 5636
all 5637
spec 5638 439 28
spec 5612 533 5639
spec 5375 90 5640
spec 5139 422 5641
spec 4857 538 5642
spec 4573 0 5643
spec 4273 6 5644
spec 4043 7 5645
spec 3791 1 5646
spec 3517 29 5647
spec 3243 130 5648
spec 2971 14 5649
spec 2689 19 5650
spec 2405 62 5651
spec 2108 63 5652
spec 1812 20 5653
spec 1436 15 5654
spec 1060 4 5655
mp 621 5656 28
mp 619 5657 28
mp 618 5658 28
mp 617 5659 28
mp 594 5660 28
mp 529 5661 28
mp 527 5662 28
mp 525 5663 28
mp 409 5664 28
mp 25 5665 28
intro 5666
mp 27 28 5667
imp 1050 1042
imp 1034 5669
imp 929 5670
imp 691 5671
imp 689 5672
imp 687 5673
imp 645 5674
imp 627 5675
imp 625 5676
imp 623 5677
imp 1425 1417
imp 1409 5679
imp 1342 5680
imp 529 5681
imp 618 5682
imp 1119 5683
imp 1077 5684
imp 619 5685
imp 621 5686
imp 1062 5687
all 5688
imp 1800 1792
imp 1784 5690
imp 1718 5691
imp 689 5692
imp 627 5693
imp 1495 5694
imp 1453 5695
imp 625 5696
imp 623 5697
imp 1438 5698
all 5699
all 5700
imp 2095 2087
imp 2079 5702
imp 2036 5703
imp 618 5704
imp 619 5705
imp 1870 5706
imp 1829 5707
imp 621 5708
imp 1062 5709
imp 1814 5710
all 5711
all 5712
all 5713
imp 2391 2383
imp 2376 5715
imp 2333 5716
imp 627 5717
imp 625 5718
imp 2166 5719
imp 2125 5720
imp 623 5721
imp 1438 5722
imp 2110 5723
all 5724
all 5725
all 5726
all 5727
imp 2674 25
imp 2666 5729
imp 2623 5730
imp 619 5731
imp 621 5732
imp 2463 5733
imp 2422 5734
imp 1062 5735
imp 1814 5736
imp 2407 5737
all 5738
all 5739
all 5740
all 5741
all 5742
imp 2955 25
imp 2947 5744
imp 2904 5745
imp 625 5746
imp 623 5747
imp 2747 5748
imp 2706 5749
imp 1438 5750
imp 2110 5751
imp 2691 5752
all 5753
all 5754
all 5755
all 5756
all 5757
all 5758
imp 3226 25
imp 3218 5760
imp 3175 5761
imp 621 5762
imp 1062 5763
imp 3029 5764
imp 2988 5765
imp 1814 5766
imp 2407 5767
imp 2973 5768
all 5769
all 5770
all 5771
all 5772
all 5773
all 5774
all 5775
imp 3499 25
imp 3492 5777
imp 3449 5778
imp 3303 5779
imp 1438 5780
imp 3301 5781
imp 3260 5782
imp 2110 5783
imp 2691 5784
imp 3245 5785
all 5786
all 5787
all 5788
all 5789
all 5790
all 5791
all 5792
all 5793
imp 3772 25
imp 3764 5795
imp 3721 5796
imp 527 5797
imp 1814 5798
imp 3575 5799
imp 3534 5800
imp 2407 5801
imp 2973 5802
imp 3519 5803
all 5804
all 5805
all 5806
all 5807
all 5808
all 5809
all 5810
all 5811
all 5812
imp 4023 25
imp 4016 5814
imp 3973 5815
imp 527 5816
imp 3851 5817
imp 3849 5818
imp 3808 5819
imp 2691 5820
imp 3245 5821
imp 3793 5822
all 5823
all 5824
all 5825
all 5826
all 5827
all 5828
all 5829
all 5830
all 5831
all 5832
imp 4253 26
imp 4210 5834
imp 527 5835
imp 529 5836
imp 4101 5837
imp 4060 5838
imp 2973 5839
imp 3519 5840
imp 4045 5841
all 5842
all 5843
all 5844
all 5845
all 5846
all 5847
all 5848
all 5849
all 5850
all 5851
all 5852
imp 4552 26
imp 4509 5854
imp 527 5855
imp 529 5856
imp 4335 5857
imp 4295 5858
imp 4277 5859
imp 3793 5860
imp 4275 5861
all 5862
all 5863
all 5864
all 5865
all 5866
all 5867
all 5868
all 5869
all 5870
all 5871
all 5872
all 5873
imp 4835 26
imp 4792 5875
imp 527 5876
imp 529 5877
imp 4626 5878
imp 4590 5879
imp 618 5880
imp 4045 5881
imp 4575 5882
all 5883
all 5884
all 5885
all 5886
all 5887
all 5888
all 5889
all 5890
all 5891
all 5892
all 5893
all 5894
all 5895
imp 5116 26
imp 5073 5897
imp 527 5898
imp 529 5899
imp 4907 5900
imp 4874 5901
imp 618 5902
imp 4861 5903
imp 4859 5904
all 5905
all 5906
all 5907
all 5908
all 5909
all 5910
all 5911
all 5912
all 5913
all 5914
all 5915
all 5916
all 5917
all 5918
imp 5351 26
imp 5308 5920
imp 527 5921
imp 529 5922
imp 5172 5923
imp 5150 5924
imp 618 5925
imp 619 5926
imp 5141 5927
all 5928
all 5929
all 5930
all 5931
all 5932
all 5933
all 5934
all 5935
all 5936
all 5937
all 5938
all 5939
all 5940
all 5941
all 5942
imp 5587 26
imp 5544 5944
imp 527 5945
imp 529 5946
imp 5408 5947
imp 5386 5948
imp 618 5949
imp 619 5950
imp 5377 5951
all 5952
all 5953
all 5954
all 5955
all 5956
all 5957
all 5958
all 5959
all 5960
all 5961
all 5962
all 5963
all 5964
all 5965
all 5966
all 5967
imp 409 26
imp 525 5969
imp 527 5970
imp 529 5971
imp 594 5972
imp 617 5973
imp 618 5974
imp 619 5975
imp 621 5976
all 5977
all 5978
all 5979
all 5980
all 5981
all 5982
all 5983
all 5984
all 5985
all 5986
all 5987
all 5988
all 5989
all 5990
all 5991
all 5992
all 5993
spec 5994 439 28
spec 5968 533 5995
spec 5943 90 5996
spec 5919 422 5997
spec 5896 538 5998
spec 5874 0 5999
spec 5853 6 6000
spec 5833 7 6001
spec 5813 1 6002
spec 5794 29 6003
spec 5776 130 6004
spec 5759 14 6005
spec 5743 19 6006
spec 5728 62 6007
spec 5714 63 6008
spec 5701 20 6009
spec 5689 15 6010
spec 5678 4 6011
mp 621 6012 28
mp 619 6013 28
mp 618 6014 28
mp 617 6015 28
mp 594 6016 28
mp 529 6017 28
mp 527 6018 28
mp 525 6019 28
mp 409 6020 28
mp 13 6021 28
intro 6022
mp 26 5668 6023
intro 6024
intro 6025
intro 6026
intro 6027
intro 6028
intro 6029
intro 6030
intro 6031
intro 6032
intro 6033
gen 6034
gen 6035
gen 6036
gen 6037
gen 6038
gen 6039
gen 6040
gen 6041
gen 6042
gen 6043
gen 6044
gen 6045
gen 6046
gen 6047
gen 6048
gen 6049
gen 6050
gen 6051
intro 6052
intro 6053"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False) → ((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False) → ((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False) → ((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False)) → ((((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False) → ((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False)) → False)) → False)))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8))) → (∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))) → (∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → (((∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))) → (∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8)))) ∧ ((∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8))) → (∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16)))))))))))))))))))))))))))))))))) :=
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
