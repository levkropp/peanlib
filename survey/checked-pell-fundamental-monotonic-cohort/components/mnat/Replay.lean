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
  peanis_table% "v n5
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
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
+ 32 3
* 35 35
+ 36 32
+ 3 3
* 38 38
+ 39 3
+ 37 40
* 41 41
+ 42 37
s 43
+ 44 10
* 32 9
s 46
= 45 47
bot
imp 48 49
all 50
imp 51 49
* 10 47
+ 53 43
= 6 54
imp 55 49
all 56
imp 57 49
imp 58 49
imp 52 59
imp 60 49
v n6
+ 62 0
* 63 63
+ 64 62
+ 1 5
* 66 66
+ 67 1
+ 65 68
* 69 69
+ 70 65
s 71
+ 72 10
v n7
s 74
* 75 9
s 76
= 73 77
imp 78 49
all 79
imp 80 49
* 10 77
+ 82 71
= 6 83
imp 84 49
all 85
imp 86 49
imp 87 49
imp 81 88
imp 89 49
s 5
+ 91 10
v n10
= 92 93
imp 94 49
all 95
imp 96 49
s 6
+ 98 10
* 91 1
s 100
= 99 101
imp 102 49
all 103
imp 104 49
* 10 101
+ 106 6
= 0 107
imp 108 49
all 109
imp 110 49
imp 111 49
imp 105 112
imp 113 49
s 9
+ 115 10
s 91
* 117 1
s 118
= 116 119
imp 120 49
all 121
imp 122 49
* 10 119
+ 124 9
= 0 125
imp 126 49
all 127
imp 128 49
imp 129 49
imp 123 130
imp 131 49
v n9
+ 74 62
* 134 134
+ 135 74
+ 0 1
* 137 137
+ 138 0
+ 136 139
* 140 140
+ 141 136
= 133 142
v n8
+ 5 6
* 145 145
+ 146 5
+ 9 10
* 148 148
+ 149 9
+ 147 150
* 151 151
+ 152 147
= 144 153
v n21
* 74 155
v n20
* 62 157
+ 156 158
v n23
v n19
* 0 161
v n18
* 1 163
+ 162 164
* 160 165
v n22
* 1 161
* 0 163
+ 168 169
* 167 170
+ 166 171
+ 159 172
+ 173 6
* 62 155
* 74 157
+ 175 176
* 167 165
* 160 170
+ 178 179
+ 177 180
+ 181 5
= 174 182
* 74 161
* 62 163
+ 184 185
* 0 155
* 1 157
+ 187 188
+ 186 189
+ 190 10
* 62 161
* 74 163
+ 192 193
* 1 155
* 0 157
+ 195 196
+ 194 197
+ 198 9
= 191 199
imp 200 49
imp 12 201
imp 202 49
imp 203 49
imp 183 204
imp 205 49
imp 206 49
imp 8 207
imp 208 49
imp 209 49
imp 154 210
imp 211 49
imp 212 49
imp 143 213
imp 214 49
imp 215 49
all 216
imp 217 49
imp 218 49
all 219
imp 220 49
imp 221 49
all 222
imp 223 49
imp 224 49
all 225
imp 226 49
imp 227 49
all 228
imp 229 49
imp 230 49
all 231
imp 232 49
imp 233 49
all 234
imp 235 49
imp 236 49
all 237
imp 238 49
imp 132 239
imp 114 240
imp 97 241
all 242
all 243
all 244
imp 245 49
imp 90 246
imp 247 49
imp 248 49
imp 61 249
imp 250 49
imp 251 49
all 252
imp 253 49
imp 254 49
all 255
imp 256 49
* 133 18
* 93 21
+ 258 259
+ 15 260
+ 261 3
* 93 18
* 133 21
+ 263 264
+ 27 265
+ 266 32
= 262 267
imp 268 49
imp 12 269
imp 270 49
imp 271 49
imp 8 272
imp 273 49
imp 257 274
all 275
all 276
all 277
all 278
all 279
imp 34 280
imp 12 281
imp 8 282
imp 4 283
all 284
all 285
all 286
all 287
all 288
all 289
* 93 133
= 291 3
* 144 74
= 293 3
* 62 0
= 295 3
* 144 144
* 74 74
+ 297 298
* 62 62
* 0 0
+ 300 301
* 133 302
* 0 62
+ 304 295
* 93 305
+ 303 306
+ 299 307
+ 308 3
* 74 144
+ 310 293
* 93 302
* 133 305
+ 312 313
+ 311 314
+ 315 32
= 309 316
+ 32 144
s 318
+ 319 10
= 320 133
imp 321 49
all 322
imp 323 49
s 62
+ 325 10
= 326 74
imp 327 49
all 328
imp 329 49
= 148 6
imp 331 49
all 332
imp 333 49
imp 257 334
imp 330 335
imp 324 336
imp 317 337
imp 296 338
imp 294 339
imp 292 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
all 350
all 351
+ 32 5
s 353
+ 354 10
= 355 1
imp 356 49
all 357
imp 358 49
= 116 6
imp 360 49
all 361
imp 362 49
s 133
+ 364 10
= 365 93
imp 366 49
all 367
imp 368 49
+ 93 133
* 370 370
+ 371 93
+ 144 74
* 373 373
+ 374 144
+ 372 375
* 376 376
+ 377 372
s 378
+ 379 10
v n11
s 381
* 382 9
s 383
= 380 384
imp 385 49
all 386
imp 387 49
* 10 384
+ 389 378
= 6 390
imp 391 49
all 392
imp 393 49
imp 394 49
imp 388 395
imp 396 49
v n14
= 92 398
imp 399 49
all 400
imp 401 49
v n26
* 74 403
v n25
* 62 405
+ 404 406
v n28
v n24
* 0 409
* 1 160
+ 410 411
* 408 412
v n27
* 1 409
* 0 160
+ 415 416
* 414 417
+ 413 418
+ 407 419
+ 420 6
* 62 403
* 74 405
+ 422 423
* 414 412
* 408 417
+ 425 426
+ 424 427
+ 428 5
= 421 429
* 74 409
* 62 160
+ 431 432
* 0 403
* 1 405
+ 434 435
+ 433 436
+ 437 10
* 62 409
* 74 160
+ 439 440
* 1 403
* 0 405
+ 442 443
+ 441 444
+ 445 9
= 438 446
imp 447 49
imp 12 448
imp 449 49
imp 450 49
imp 430 451
imp 452 49
imp 453 49
imp 8 454
imp 455 49
imp 456 49
imp 154 457
imp 458 49
imp 459 49
imp 143 460
imp 461 49
imp 462 49
all 463
imp 464 49
imp 465 49
all 466
imp 467 49
imp 468 49
all 469
imp 470 49
imp 471 49
all 472
imp 473 49
imp 474 49
all 475
imp 476 49
imp 477 49
all 478
imp 479 49
imp 480 49
all 481
imp 482 49
imp 483 49
all 484
imp 485 49
imp 132 486
imp 114 487
imp 402 488
all 489
all 490
all 491
imp 492 49
imp 397 493
imp 494 49
imp 495 49
imp 61 496
imp 497 49
imp 498 49
all 499
imp 500 49
imp 501 49
all 502
imp 503 49
v n12
s 505
* 506 9
s 507
= 73 508
imp 509 49
all 510
imp 511 49
* 10 508
+ 513 71
= 6 514
imp 515 49
all 516
imp 517 49
imp 518 49
imp 512 519
imp 520 49
v n15
= 92 522
imp 523 49
all 524
imp 525 49
imp 526 488
all 527
all 528
all 529
imp 530 49
imp 521 531
imp 532 49
imp 533 49
imp 61 534
imp 535 49
imp 536 49
all 537
imp 538 49
imp 539 49
all 540
imp 541 49
s 63
+ 543 10
+ 6 9
= 544 545
imp 546 49
all 547
imp 548 49
imp 542 549
imp 504 550
imp 369 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
all 561
imp 363 562
imp 359 563
imp 34 564
imp 12 565
imp 8 566
imp 4 567
all 568
all 569
all 570
all 571
all 572
all 573
* 522 398
= 575 3
v n13
* 577 505
= 578 3
* 381 93
= 580 3
* 577 577
* 505 505
+ 582 583
* 381 381
* 93 93
+ 585 586
* 398 587
* 93 381
+ 589 580
* 522 590
+ 588 591
+ 584 592
+ 593 3
* 505 577
+ 595 578
* 522 587
* 398 590
+ 597 598
+ 596 599
+ 600 32
= 594 601
+ 32 577
s 603
+ 604 10
= 605 398
imp 606 49
all 607
imp 608 49
+ 382 10
= 610 505
imp 611 49
all 612
imp 613 49
s 93
+ 615 10
= 616 133
imp 617 49
all 618
imp 619 49
= 380 508
imp 621 49
all 622
imp 623 49
+ 513 378
= 6 625
imp 626 49
all 627
imp 628 49
imp 629 49
imp 624 630
imp 631 49
imp 632 531
imp 633 49
imp 634 49
imp 61 635
imp 636 49
imp 637 49
all 638
imp 639 49
imp 640 49
all 641
imp 642 49
= 73 384
imp 644 49
all 645
imp 646 49
+ 389 71
= 6 648
imp 649 49
all 650
imp 651 49
imp 652 49
imp 647 653
imp 654 49
imp 655 493
imp 656 49
imp 657 49
imp 61 658
imp 659 49
imp 660 49
all 661
imp 662 49
imp 663 49
all 664
imp 665 49
+ 62 9
s 667
+ 668 10
+ 0 6
= 669 670
imp 671 49
all 672
imp 673 49
imp 666 674
imp 643 675
imp 620 676
imp 614 677
imp 609 678
imp 602 679
imp 581 680
imp 579 681
imp 576 682
all 683
all 684
all 685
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
imp 574 699
imp 352 700
imp 290 701"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
s 17
+ 108 1
= 109 6
imp 110 80
all 111
imp 112 80
imp 89 113
all 114
all 115
= 7 5
imp 117 80
all 118
imp 119 80
imp 120 80
all 121
= 1 0
imp 123 80
s 1
= 5 125
imp 126 80
all 127
imp 128 80
imp 124 129
all 130
imp 89 80
= 8 17
imp 133 80
all 134
imp 135 80
imp 132 136
all 137
all 138
imp 85 80
= 109 5
imp 141 80
all 142
imp 143 80
imp 140 144
imp 89 145
all 146
all 147
imp 136 85
imp 89 149
all 150
all 151
= 8 0
imp 153 123
all 154
all 155
* 17 125
* 5 125
= 157 158
imp 159 37
imp 98 160
all 161
all 162
all 163
all 160
all 165
all 166
+ 51 5
s 168
+ 169 1
= 170 17
imp 171 80
all 172
imp 173 80
= 7 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
v n5
v n4
* 182 183
= 184 0
* 93 17
= 186 0
= 56 0
* 93 93
* 17 17
+ 189 190
* 5 5
* 1 1
+ 192 193
* 183 194
+ 61 56
* 182 196
+ 195 197
+ 191 198
+ 199 0
* 17 93
+ 201 186
* 182 194
* 183 196
+ 203 204
+ 202 205
+ 206 51
= 200 207
+ 51 0
* 209 209
+ 210 51
+ 0 0
* 212 212
+ 213 0
+ 211 214
* 215 215
+ 216 211
s 217
+ 218 1
* 51 5
s 220
= 219 221
imp 222 80
all 223
imp 224 80
* 1 221
+ 226 217
= 17 227
imp 228 80
all 229
imp 230 80
imp 231 80
imp 225 232
imp 233 80
v n6
+ 235 182
* 236 236
+ 237 235
+ 183 93
* 239 239
+ 240 183
+ 238 241
* 242 242
+ 243 238
s 244
+ 245 1
v n7
s 247
* 248 5
s 249
= 246 250
imp 251 80
all 252
imp 253 80
* 1 250
+ 255 244
= 17 256
imp 257 80
all 258
imp 259 80
imp 260 80
imp 254 261
imp 262 80
s 93
+ 264 1
v n10
= 265 266
imp 267 80
all 268
imp 269 80
* 264 183
s 271
= 109 272
imp 273 80
all 274
imp 275 80
* 1 272
+ 277 17
= 182 278
imp 279 80
all 280
imp 281 80
imp 282 80
imp 276 283
imp 284 80
s 264
* 286 183
s 287
= 7 288
imp 289 80
all 290
imp 291 80
* 1 288
+ 293 5
= 182 294
imp 295 80
all 296
imp 297 80
imp 298 80
imp 292 299
imp 300 80
v n9
+ 247 235
* 303 303
+ 304 247
+ 182 183
* 306 306
+ 307 182
+ 305 308
* 309 309
+ 310 305
= 302 311
v n8
+ 93 17
* 314 314
+ 315 93
* 8 8
+ 317 5
+ 316 318
* 319 319
+ 320 316
= 313 321
v n21
* 247 323
v n20
* 235 325
+ 324 326
v n23
v n19
* 182 329
v n18
* 183 331
+ 330 332
* 328 333
v n22
* 183 329
* 182 331
+ 336 337
* 335 338
+ 334 339
+ 327 340
+ 341 17
* 235 323
* 247 325
+ 343 344
* 335 333
* 328 338
+ 346 347
+ 345 348
+ 349 93
= 342 350
* 247 329
* 235 331
+ 352 353
* 182 323
* 183 325
+ 355 356
+ 354 357
+ 358 1
* 235 329
* 247 331
+ 360 361
* 183 323
* 182 325
+ 363 364
+ 362 365
+ 366 5
= 359 367
imp 368 80
imp 188 369
imp 370 80
imp 371 80
imp 351 372
imp 373 80
imp 374 80
imp 187 375
imp 376 80
imp 377 80
imp 322 378
imp 379 80
imp 380 80
imp 312 381
imp 382 80
imp 383 80
all 384
imp 385 80
imp 386 80
all 387
imp 388 80
imp 389 80
all 390
imp 391 80
imp 392 80
all 393
imp 394 80
imp 395 80
all 396
imp 397 80
imp 398 80
all 399
imp 400 80
imp 401 80
all 402
imp 403 80
imp 404 80
all 405
imp 406 80
imp 301 407
imp 285 408
imp 270 409
all 410
all 411
all 412
imp 413 80
imp 263 414
imp 415 80
imp 416 80
imp 234 417
imp 418 80
imp 419 80
all 420
imp 421 80
imp 422 80
all 423
imp 424 80
* 302 194
* 266 196
+ 426 427
+ 191 428
+ 429 0
* 266 194
* 302 196
+ 431 432
+ 202 433
+ 434 51
= 430 435
imp 436 80
imp 188 437
imp 438 80
imp 439 80
imp 187 440
imp 441 80
imp 425 442
all 443
all 444
all 445
all 446
all 447
imp 208 448
imp 188 449
imp 187 450
imp 185 451
all 452
all 453
all 454
all 455
all 456
all 457
imp 458 458
* 266 302
= 460 0
* 313 247
= 462 0
* 235 182
= 464 0
* 313 313
* 247 247
+ 466 467
* 235 235
* 182 182
+ 469 470
* 302 471
* 182 235
+ 473 464
* 266 474
+ 472 475
+ 468 476
+ 477 0
* 247 313
+ 479 462
* 266 471
* 302 474
+ 481 482
+ 480 483
+ 484 51
= 478 485
+ 51 313
s 487
+ 488 1
= 489 302
imp 490 80
all 491
imp 492 80
s 235
+ 494 1
= 495 247
imp 496 80
all 497
imp 498 80
imp 425 136
imp 499 500
imp 493 501
imp 486 502
imp 465 503
imp 463 504
imp 461 505
all 506
all 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
imp 517 517
= 5 0
imp 124 519
imp 188 520
all 521
all 522
imp 136 123
imp 188 524
all 525
all 526
+ 51 93
s 528
+ 529 1
= 530 183
imp 531 80
all 532
imp 533 80
s 302
+ 535 1
= 536 266
imp 537 80
all 538
imp 539 80
+ 266 302
* 541 541
+ 542 266
+ 313 247
* 544 544
+ 545 313
+ 543 546
* 547 547
+ 548 543
s 549
+ 550 1
v n11
s 552
* 553 5
s 554
= 551 555
imp 556 80
all 557
imp 558 80
* 1 555
+ 560 549
= 17 561
imp 562 80
all 563
imp 564 80
imp 565 80
imp 559 566
imp 567 80
v n14
= 265 569
imp 570 80
all 571
imp 572 80
v n26
* 247 574
v n25
* 235 576
+ 575 577
v n28
v n24
* 182 580
* 183 328
+ 581 582
* 579 583
v n27
* 183 580
* 182 328
+ 586 587
* 585 588
+ 584 589
+ 578 590
+ 591 17
* 235 574
* 247 576
+ 593 594
* 585 583
* 579 588
+ 596 597
+ 595 598
+ 599 93
= 592 600
* 247 580
* 235 328
+ 602 603
* 182 574
* 183 576
+ 605 606
+ 604 607
+ 608 1
* 235 580
* 247 328
+ 610 611
* 183 574
* 182 576
+ 613 614
+ 612 615
+ 616 5
= 609 617
imp 618 80
imp 188 619
imp 620 80
imp 621 80
imp 601 622
imp 623 80
imp 624 80
imp 187 625
imp 626 80
imp 627 80
imp 322 628
imp 629 80
imp 630 80
imp 312 631
imp 632 80
imp 633 80
all 634
imp 635 80
imp 636 80
all 637
imp 638 80
imp 639 80
all 640
imp 641 80
imp 642 80
all 643
imp 644 80
imp 645 80
all 646
imp 647 80
imp 648 80
all 649
imp 650 80
imp 651 80
all 652
imp 653 80
imp 654 80
all 655
imp 656 80
imp 301 657
imp 285 658
imp 573 659
all 660
all 661
all 662
imp 663 80
imp 568 664
imp 665 80
imp 666 80
imp 234 667
imp 668 80
imp 669 80
all 670
imp 671 80
imp 672 80
all 673
imp 674 80
v n12
s 676
* 677 5
s 678
= 246 679
imp 680 80
all 681
imp 682 80
* 1 679
+ 684 244
= 17 685
imp 686 80
all 687
imp 688 80
imp 689 80
imp 683 690
imp 691 80
v n15
= 265 693
imp 694 80
all 695
imp 696 80
imp 697 659
all 698
all 699
all 700
imp 701 80
imp 692 702
imp 703 80
imp 704 80
imp 234 705
imp 706 80
imp 707 80
all 708
imp 709 80
imp 710 80
all 711
imp 712 80
s 236
+ 714 1
= 715 18
imp 716 80
all 717
imp 718 80
imp 713 719
imp 675 720
imp 540 721
all 722
all 723
all 724
all 725
all 726
all 727
all 728
all 729
all 730
all 731
imp 178 732
imp 534 733
imp 208 734
imp 188 735
imp 187 736
imp 185 737
all 738
all 739
all 740
all 741
all 742
all 743
imp 744 744
v n13
s 746
+ 747 1
= 748 569
imp 749 80
all 750
imp 751 80
* 247 235
= 753 0
+ 467 469
* 183 183
+ 470 756
* 569 757
* 183 182
+ 759 184
* 693 760
+ 758 761
+ 755 762
+ 763 0
* 235 247
+ 765 753
* 693 757
* 569 760
+ 767 768
+ 766 769
+ 770 51
= 764 771
imp 772 80
imp 185 773
imp 774 80
imp 775 80
imp 754 776
imp 777 80
* 569 194
* 693 196
+ 779 780
+ 191 781
+ 782 0
* 693 194
* 569 196
+ 784 785
+ 202 786
+ 787 51
= 783 788
imp 789 80
imp 188 790
imp 791 80
imp 792 80
imp 187 793
imp 794 80
+ 182 1
= 796 235
imp 797 80
all 798
imp 799 80
= 183 0
+ 182 17
= 715 802
imp 803 80
all 804
imp 805 80
+ 235 5
s 807
+ 808 1
= 809 714
imp 810 80
all 811
imp 812 80
+ 247 17
s 814
+ 815 1
s 303
= 816 817
imp 818 80
all 819
imp 820 80
+ 817 1
= 822 5
imp 823 80
all 824
imp 825 80
= 816 5
imp 827 80
all 828
imp 829 80
imp 826 830
imp 821 831
+ 183 5
+ 313 93
s 834
+ 835 1
= 836 17
imp 837 80
all 838
imp 839 80
= 836 5
imp 841 80
all 842
imp 843 80
imp 89 844
imp 840 845
all 846
s 306
s 796
hyp
spec 106 849 850
spec 847 848 851
spec 832 833 852
= 849 848
= 808 1
imp 855 830
spec 91 849 850
spec 856 848 857
+ 235 1
s 859
= 808 860
= 1 182
refl 183
law 863
subst 862 183 0 850 864
+ 235 0
s 866
= 860 867
= 1 5
refl 1
law 870
subst 869 1 0 850 871
+ 182 0
s 873
refl 874
law 875
subst 868 0 1 872 876
subst 861 0 183 865 877
mp 854 858 878
mp 813 853 879
= 19 802
imp 881 80
all 882
imp 883 80
= 822 314
imp 885 80
all 886
imp 887 80
+ 314 1
= 889 5
imp 890 80
all 891
imp 892 80
imp 893 826
imp 888 894
s 544
+ 896 1
= 897 17
imp 898 80
all 899
imp 900 80
= 897 5
imp 902 80
all 903
imp 904 80
imp 89 905
imp 901 906
all 907
spec 106 848 850
spec 908 8 909
spec 895 833 910
= 246 555
imp 912 80
all 913
imp 914 80
+ 560 244
= 17 916
imp 917 80
all 918
imp 919 80
imp 920 80
imp 915 921
imp 922 80
imp 923 664
imp 924 80
imp 925 80
imp 234 926
imp 927 80
imp 928 80
all 929
imp 930 80
imp 931 80
all 932
imp 933 80
= 551 679
imp 935 80
all 936
imp 937 80
+ 684 549
= 17 939
imp 940 80
all 941
imp 942 80
imp 943 80
imp 938 944
imp 945 80
imp 946 702
imp 947 80
imp 948 80
imp 234 949
imp 950 80
imp 951 80
all 952
imp 953 80
imp 954 80
all 955
imp 956 80
s 266
+ 958 1
= 959 302
imp 960 80
all 961
imp 962 80
+ 553 1
= 964 266
imp 965 80
all 966
imp 967 80
+ 552 266
* 969 969
+ 970 552
+ 302 313
* 972 972
+ 973 302
+ 971 974
* 975 975
+ 976 971
s 977
+ 978 1
* 747 5
s 980
= 979 981
imp 982 80
all 983
imp 984 80
* 1 981
+ 986 977
= 17 987
imp 988 80
all 989
imp 990 80
imp 991 80
imp 985 992
imp 993 80
v n16
= 265 995
imp 996 80
all 997
imp 998 80
* 247 585
+ 1000 593
v n29
+ 614 586
* 1002 1003
+ 606 581
* 579 1005
+ 1004 1006
+ 1001 1007
+ 1008 17
* 235 585
+ 1010 575
* 579 1003
* 1002 1005
+ 1012 1013
+ 1011 1014
+ 1015 93
= 1009 1016
+ 594 610
* 182 585
+ 1019 613
+ 1018 1020
+ 1021 1
+ 577 602
* 183 585
+ 1024 605
+ 1023 1025
+ 1026 5
= 1022 1027
imp 1028 80
imp 188 1029
imp 1030 80
imp 1031 80
imp 1017 1032
imp 1033 80
imp 1034 80
imp 187 1035
imp 1036 80
imp 1037 80
imp 322 1038
imp 1039 80
imp 1040 80
imp 312 1041
imp 1042 80
imp 1043 80
all 1044
imp 1045 80
imp 1046 80
all 1047
imp 1048 80
imp 1049 80
all 1050
imp 1051 80
imp 1052 80
all 1053
imp 1054 80
imp 1055 80
all 1056
imp 1057 80
imp 1058 80
all 1059
imp 1060 80
imp 1061 80
all 1062
imp 1063 80
imp 1064 80
all 1065
imp 1066 80
imp 301 1067
imp 285 1068
imp 999 1069
all 1070
all 1071
all 1072
imp 1073 80
imp 994 1074
imp 1075 80
imp 1076 80
imp 234 1077
imp 1078 80
imp 1079 80
all 1080
imp 1081 80
imp 1082 80
all 1083
imp 1084 80
+ 182 93
* 1086 1086
+ 1087 182
+ 305 1088
* 1089 1089
+ 1090 305
s 1091
+ 1092 1
= 1093 679
imp 1094 80
all 1095
imp 1096 80
+ 684 1091
= 17 1098
imp 1099 80
all 1100
imp 1101 80
imp 1102 80
imp 1097 1103
imp 1104 80
imp 697 1069
all 1106
all 1107
all 1108
imp 1109 80
imp 1105 1110
imp 1111 80
imp 1112 80
imp 234 1113
imp 1114 80
imp 1115 80
all 1116
imp 1117 80
imp 1118 80
all 1119
imp 1120 80
+ 93 5
= 822 1122
imp 1123 80
all 1124
imp 1125 80
imp 1121 1126
imp 1085 1127
imp 968 1128
+ 677 1
= 1130 552
imp 1131 80
all 1132
imp 1133 80
+ 676 552
* 1135 1135
+ 1136 676
+ 1137 543
* 1138 1138
+ 1139 1137
s 1140
+ 1141 1
s 569
* 1143 5
s 1144
= 1142 1145
imp 1146 80
all 1147
imp 1148 80
* 1 1145
+ 1150 1140
= 17 1151
imp 1152 80
all 1153
imp 1154 80
imp 1155 80
imp 1149 1156
imp 1157 80
v n17
= 265 1159
imp 1160 80
all 1161
imp 1162 80
* 247 579
+ 1164 1010
v n30
* 1166 607
* 1002 615
+ 1167 1168
+ 1165 1169
+ 1170 17
* 235 579
+ 1172 1000
* 1002 607
* 1166 615
+ 1174 1175
+ 1173 1176
+ 1177 93
= 1171 1178
* 182 579
+ 1180 1024
+ 578 1181
+ 1182 1
* 183 579
+ 1184 1019
+ 595 1185
+ 1186 5
= 1183 1187
imp 1188 80
imp 188 1189
imp 1190 80
imp 1191 80
imp 1179 1192
imp 1193 80
imp 1194 80
imp 187 1195
imp 1196 80
imp 1197 80
imp 322 1198
imp 1199 80
imp 1200 80
imp 312 1201
imp 1202 80
imp 1203 80
all 1204
imp 1205 80
imp 1206 80
all 1207
imp 1208 80
imp 1209 80
all 1210
imp 1211 80
imp 1212 80
all 1213
imp 1214 80
imp 1215 80
all 1216
imp 1217 80
imp 1218 80
all 1219
imp 1220 80
imp 1221 80
all 1222
imp 1223 80
imp 1224 80
all 1225
imp 1226 80
imp 301 1227
imp 285 1228
imp 1163 1229
all 1230
all 1231
all 1232
imp 1233 80
imp 1158 1234
imp 1235 80
imp 1236 80
imp 234 1237
imp 1238 80
imp 1239 80
all 1240
imp 1241 80
imp 1242 80
all 1243
imp 1244 80
+ 546 241
* 1246 1246
+ 1247 546
s 1248
+ 1249 1
= 1250 981
imp 1251 80
all 1252
imp 1253 80
+ 986 1248
= 17 1255
imp 1256 80
all 1257
imp 1258 80
imp 1259 80
imp 1254 1260
imp 1261 80
imp 999 1229
all 1263
all 1264
all 1265
imp 1266 80
imp 1262 1267
imp 1268 80
imp 1269 80
imp 234 1270
imp 1271 80
imp 1272 80
all 1273
imp 1274 80
imp 1275 80
all 1276
imp 1277 80
= 897 18
imp 1279 80
all 1280
imp 1281 80
imp 1278 1282
imp 1245 1283
imp 1134 1284
all 1285
= 748 676
imp 1287 80
all 1288
imp 1289 80
+ 746 676
* 1291 1291
+ 1292 746
+ 1293 971
* 1294 1294
+ 1295 1293
s 1296
+ 1297 1
s 693
* 1299 5
s 1300
= 1298 1301
imp 1302 80
all 1303
imp 1304 80
* 1 1301
+ 1306 1296
= 17 1307
imp 1308 80
all 1309
imp 1310 80
imp 1311 80
imp 1305 1312
imp 1313 80
= 265 331
imp 1315 80
all 1316
imp 1317 80
* 247 1002
+ 1319 1172
v n31
* 1321 1020
* 1166 1025
+ 1322 1323
+ 1320 1324
+ 1325 17
* 235 1002
+ 1327 1164
* 1166 1020
* 1321 1025
+ 1329 1330
+ 1328 1331
+ 1332 93
= 1326 1333
* 182 1002
+ 1335 1184
+ 1001 1336
+ 1337 1
* 183 1002
+ 1339 1180
+ 1011 1340
+ 1341 5
= 1338 1342
imp 1343 80
imp 188 1344
imp 1345 80
imp 1346 80
imp 1334 1347
imp 1348 80
imp 1349 80
imp 187 1350
imp 1351 80
imp 1352 80
imp 322 1353
imp 1354 80
imp 1355 80
imp 312 1356
imp 1357 80
imp 1358 80
all 1359
imp 1360 80
imp 1361 80
all 1362
imp 1363 80
imp 1364 80
all 1365
imp 1366 80
imp 1367 80
all 1368
imp 1369 80
imp 1370 80
all 1371
imp 1372 80
imp 1373 80
all 1374
imp 1375 80
imp 1376 80
all 1377
imp 1378 80
imp 1379 80
all 1380
imp 1381 80
imp 301 1382
imp 285 1383
imp 1318 1384
all 1385
all 1386
all 1387
imp 1388 80
imp 1314 1389
imp 1390 80
imp 1391 80
imp 234 1392
imp 1393 80
imp 1394 80
all 1395
imp 1396 80
imp 1397 80
all 1398
imp 1399 80
+ 302 182
* 1401 1401
+ 1402 302
+ 1403 241
* 1404 1404
+ 1405 1403
s 1406
+ 1407 1
= 1408 1145
imp 1409 80
all 1410
imp 1411 80
+ 1150 1406
= 17 1413
imp 1414 80
all 1415
imp 1416 80
imp 1417 80
imp 1412 1418
imp 1419 80
imp 1163 1384
all 1421
all 1422
all 1423
imp 1424 80
imp 1420 1425
imp 1426 80
imp 1427 80
imp 234 1428
imp 1429 80
imp 1430 80
all 1431
imp 1432 80
imp 1433 80
all 1434
imp 1435 80
s 972
+ 1437 1
= 1438 18
imp 1439 80
all 1440
imp 1441 80
imp 1436 1442
imp 1400 1443
imp 1290 1444
all 1445
all 1446
+ 1143 1
= 1448 746
imp 1449 80
all 1450
imp 1451 80
+ 569 746
* 1453 1453
+ 1454 569
+ 1455 1137
* 1456 1456
+ 1457 1455
s 1458
+ 1459 1
s 995
* 1461 5
s 1462
= 1460 1463
imp 1464 80
all 1465
imp 1466 80
* 1 1463
+ 1468 1458
= 17 1469
imp 1470 80
all 1471
imp 1472 80
imp 1473 80
imp 1467 1474
imp 1475 80
= 265 329
imp 1477 80
all 1478
imp 1479 80
* 247 1166
+ 1481 1327
v n32
* 1483 1181
* 1321 1185
+ 1484 1485
+ 1482 1486
+ 1487 17
* 235 1166
+ 1489 1319
* 1321 1181
* 1483 1185
+ 1491 1492
+ 1490 1493
+ 1494 93
= 1488 1495
* 182 1166
+ 1497 1339
+ 1165 1498
+ 1499 1
* 183 1166
+ 1501 1335
+ 1173 1502
+ 1503 5
= 1500 1504
imp 1505 80
imp 188 1506
imp 1507 80
imp 1508 80
imp 1496 1509
imp 1510 80
imp 1511 80
imp 187 1512
imp 1513 80
imp 1514 80
imp 322 1515
imp 1516 80
imp 1517 80
imp 312 1518
imp 1519 80
imp 1520 80
all 1521
imp 1522 80
imp 1523 80
all 1524
imp 1525 80
imp 1526 80
all 1527
imp 1528 80
imp 1529 80
all 1530
imp 1531 80
imp 1532 80
all 1533
imp 1534 80
imp 1535 80
all 1536
imp 1537 80
imp 1538 80
all 1539
imp 1540 80
imp 1541 80
all 1542
imp 1543 80
imp 301 1544
imp 285 1545
imp 1480 1546
all 1547
all 1548
all 1549
imp 1550 80
imp 1476 1551
imp 1552 80
imp 1553 80
imp 234 1554
imp 1555 80
imp 1556 80
all 1557
imp 1558 80
imp 1559 80
all 1560
imp 1561 80
= 246 1301
imp 1563 80
all 1564
imp 1565 80
+ 1306 244
= 17 1567
imp 1568 80
all 1569
imp 1570 80
imp 1571 80
imp 1566 1572
imp 1573 80
imp 1318 1546
all 1575
all 1576
all 1577
imp 1578 80
imp 1574 1579
imp 1580 80
imp 1581 80
imp 234 1582
imp 1583 80
imp 1584 80
all 1585
imp 1586 80
imp 1587 80
all 1588
imp 1589 80
s 541
+ 1591 1
= 1592 18
imp 1593 80
all 1594
imp 1595 80
imp 1590 1596
imp 1562 1597
imp 1452 1598
all 1599
all 1600
all 1601
+ 1299 1
= 1603 569
imp 1604 80
all 1605
imp 1606 80
+ 693 569
* 1608 1608
+ 1609 693
+ 746 247
* 1611 1611
+ 1612 746
+ 1610 1613
* 1614 1614
+ 1615 1610
s 1616
+ 1617 1
s 1159
* 1619 5
s 1620
= 1618 1621
imp 1622 80
all 1623
imp 1624 80
* 1 1621
+ 1626 1616
= 17 1627
imp 1628 80
all 1629
imp 1630 80
imp 1631 80
imp 1625 1632
imp 1633 80
= 265 325
imp 1635 80
all 1636
imp 1637 80
* 247 1321
+ 1639 1489
v n33
* 1641 1336
* 1483 1340
+ 1642 1643
+ 1640 1644
+ 1645 17
* 235 1321
+ 1647 1481
* 1483 1336
* 1641 1340
+ 1649 1650
+ 1648 1651
+ 1652 93
= 1646 1653
* 182 1321
+ 1655 1501
+ 1320 1656
+ 1657 1
* 183 1321
+ 1659 1497
+ 1328 1660
+ 1661 5
= 1658 1662
imp 1663 80
imp 188 1664
imp 1665 80
imp 1666 80
imp 1654 1667
imp 1668 80
imp 1669 80
imp 187 1670
imp 1671 80
imp 1672 80
imp 322 1673
imp 1674 80
imp 1675 80
imp 312 1676
imp 1677 80
imp 1678 80
all 1679
imp 1680 80
imp 1681 80
all 1682
imp 1683 80
imp 1684 80
all 1685
imp 1686 80
imp 1687 80
all 1688
imp 1689 80
imp 1690 80
all 1691
imp 1692 80
imp 1693 80
all 1694
imp 1695 80
imp 1696 80
all 1697
imp 1698 80
imp 1699 80
all 1700
imp 1701 80
imp 301 1702
imp 285 1703
imp 1638 1704
all 1705
all 1706
all 1707
imp 1708 80
imp 1634 1709
imp 1710 80
imp 1711 80
imp 234 1712
imp 1713 80
imp 1714 80
all 1715
imp 1716 80
imp 1717 80
all 1718
imp 1719 80
= 246 1463
imp 1721 80
all 1722
imp 1723 80
+ 1468 244
= 17 1725
imp 1726 80
all 1727
imp 1728 80
imp 1729 80
imp 1724 1730
imp 1731 80
imp 1480 1704
all 1733
all 1734
all 1735
imp 1736 80
imp 1732 1737
imp 1738 80
imp 1739 80
imp 234 1740
imp 1741 80
imp 1742 80
all 1743
imp 1744 80
imp 1745 80
all 1746
imp 1747 80
+ 552 182
s 1749
+ 1750 1
= 1751 18
imp 1752 80
all 1753
imp 1754 80
imp 1748 1755
imp 1720 1756
imp 1607 1757
all 1758
all 1759
all 1760
all 1761
+ 1461 1
= 1763 693
imp 1764 80
all 1765
imp 1766 80
+ 995 693
* 1768 1768
+ 1769 995
+ 1770 546
* 1771 1771
+ 1772 1770
s 1773
+ 1774 1
s 331
* 1776 5
s 1777
= 1775 1778
imp 1779 80
all 1780
imp 1781 80
* 1 1778
+ 1783 1773
= 17 1784
imp 1785 80
all 1786
imp 1787 80
imp 1788 80
imp 1782 1789
imp 1790 80
= 265 323
imp 1792 80
all 1793
imp 1794 80
* 247 1483
+ 1796 1647
v n34
* 1798 1498
* 1641 1502
+ 1799 1800
+ 1797 1801
+ 1802 17
* 235 1483
+ 1804 1639
* 1641 1498
* 1798 1502
+ 1806 1807
+ 1805 1808
+ 1809 93
= 1803 1810
* 182 1483
+ 1812 1659
+ 1482 1813
+ 1814 1
* 183 1483
+ 1816 1655
+ 1490 1817
+ 1818 5
= 1815 1819
imp 1820 80
imp 188 1821
imp 1822 80
imp 1823 80
imp 1811 1824
imp 1825 80
imp 1826 80
imp 187 1827
imp 1828 80
imp 1829 80
imp 322 1830
imp 1831 80
imp 1832 80
imp 312 1833
imp 1834 80
imp 1835 80
all 1836
imp 1837 80
imp 1838 80
all 1839
imp 1840 80
imp 1841 80
all 1842
imp 1843 80
imp 1844 80
all 1845
imp 1846 80
imp 1847 80
all 1848
imp 1849 80
imp 1850 80
all 1851
imp 1852 80
imp 1853 80
all 1854
imp 1855 80
imp 1856 80
all 1857
imp 1858 80
imp 301 1859
imp 285 1860
imp 1795 1861
all 1862
all 1863
all 1864
imp 1865 80
imp 1791 1866
imp 1867 80
imp 1868 80
imp 234 1869
imp 1870 80
imp 1871 80
all 1872
imp 1873 80
imp 1874 80
all 1875
imp 1876 80
= 246 1621
imp 1878 80
all 1879
imp 1880 80
+ 1626 244
= 17 1882
imp 1883 80
all 1884
imp 1885 80
imp 1886 80
imp 1881 1887
imp 1888 80
imp 1638 1861
all 1890
all 1891
all 1892
imp 1893 80
imp 1889 1894
imp 1895 80
imp 1896 80
imp 234 1897
imp 1898 80
imp 1899 80
all 1900
imp 1901 80
imp 1902 80
all 1903
imp 1904 80
imp 1905 719
imp 1877 1906
imp 1767 1907
all 1908
all 1909
all 1910
all 1911
all 1912
+ 1619 1
= 1914 995
imp 1915 80
all 1916
imp 1917 80
+ 1159 302
* 1919 1919
+ 1920 1159
+ 1921 546
* 1922 1922
+ 1923 1921
s 1924
+ 1925 1
s 329
* 1927 5
s 1928
= 1926 1929
imp 1930 80
all 1931
imp 1932 80
* 1 1929
+ 1934 1924
= 17 1935
imp 1936 80
all 1937
imp 1938 80
imp 1939 80
imp 1933 1940
imp 1941 80
= 265 335
imp 1943 80
all 1944
imp 1945 80
* 247 1641
+ 1947 1804
v n35
* 1949 1656
* 1798 1660
+ 1950 1951
+ 1948 1952
+ 1953 17
* 235 1641
+ 1955 1796
* 1798 1656
* 1949 1660
+ 1957 1958
+ 1956 1959
+ 1960 93
= 1954 1961
* 182 1641
+ 1963 1816
+ 1640 1964
+ 1965 1
* 183 1641
+ 1967 1812
+ 1648 1968
+ 1969 5
= 1966 1970
imp 1971 80
imp 188 1972
imp 1973 80
imp 1974 80
imp 1962 1975
imp 1976 80
imp 1977 80
imp 187 1978
imp 1979 80
imp 1980 80
imp 322 1981
imp 1982 80
imp 1983 80
imp 312 1984
imp 1985 80
imp 1986 80
all 1987
imp 1988 80
imp 1989 80
all 1990
imp 1991 80
imp 1992 80
all 1993
imp 1994 80
imp 1995 80
all 1996
imp 1997 80
imp 1998 80
all 1999
imp 2000 80
imp 2001 80
all 2002
imp 2003 80
imp 2004 80
all 2005
imp 2006 80
imp 2007 80
all 2008
imp 2009 80
imp 301 2010
imp 285 2011
imp 1946 2012
all 2013
all 2014
all 2015
imp 2016 80
imp 1942 2017
imp 2018 80
imp 2019 80
imp 234 2020
imp 2021 80
imp 2022 80
all 2023
imp 2024 80
imp 2025 80
all 2026
imp 2027 80
= 246 1778
imp 2029 80
all 2030
imp 2031 80
+ 1783 244
= 17 2033
imp 2034 80
all 2035
imp 2036 80
imp 2037 80
imp 2032 2038
imp 2039 80
imp 1795 2012
all 2041
all 2042
all 2043
imp 2044 80
imp 2040 2045
imp 2046 80
imp 2047 80
imp 234 2048
imp 2049 80
imp 2050 80
all 2051
imp 2052 80
imp 2053 80
all 2054
imp 2055 80
imp 2056 719
imp 2028 2057
imp 1918 2058
all 2059
all 2060
all 2061
all 2062
all 2063
all 2064
+ 1776 1
= 2066 1159
imp 2067 80
all 2068
imp 2069 80
s 325
* 2071 5
s 2072
= 551 2073
imp 2074 80
all 2075
imp 2076 80
* 1 2073
+ 2078 549
= 17 2079
imp 2080 80
all 2081
imp 2082 80
imp 2083 80
imp 2077 2084
imp 2085 80
= 265 328
imp 2087 80
all 2088
imp 2089 80
* 247 1798
+ 2091 1955
v n36
* 2093 1813
* 1949 1817
+ 2094 2095
+ 2092 2096
+ 2097 17
* 235 1798
+ 2099 1947
* 1949 1813
* 2093 1817
+ 2101 2102
+ 2100 2103
+ 2104 93
= 2098 2105
* 182 1798
+ 2107 1967
+ 1797 2108
+ 2109 1
* 183 1798
+ 2111 1963
+ 1805 2112
+ 2113 5
= 2110 2114
imp 2115 80
imp 188 2116
imp 2117 80
imp 2118 80
imp 2106 2119
imp 2120 80
imp 2121 80
imp 187 2122
imp 2123 80
imp 2124 80
imp 322 2125
imp 2126 80
imp 2127 80
imp 312 2128
imp 2129 80
imp 2130 80
all 2131
imp 2132 80
imp 2133 80
all 2134
imp 2135 80
imp 2136 80
all 2137
imp 2138 80
imp 2139 80
all 2140
imp 2141 80
imp 2142 80
all 2143
imp 2144 80
imp 2145 80
all 2146
imp 2147 80
imp 2148 80
all 2149
imp 2150 80
imp 2151 80
all 2152
imp 2153 80
imp 301 2154
imp 285 2155
imp 2090 2156
all 2157
all 2158
all 2159
imp 2160 80
imp 2086 2161
imp 2162 80
imp 2163 80
imp 234 2164
imp 2165 80
imp 2166 80
all 2167
imp 2168 80
imp 2169 80
all 2170
imp 2171 80
= 246 1929
imp 2173 80
all 2174
imp 2175 80
+ 1934 244
= 17 2177
imp 2178 80
all 2179
imp 2180 80
imp 2181 80
imp 2176 2182
imp 2183 80
imp 1946 2156
all 2185
all 2186
all 2187
imp 2188 80
imp 2184 2189
imp 2190 80
imp 2191 80
imp 234 2192
imp 2193 80
imp 2194 80
all 2195
imp 2196 80
imp 2197 80
all 2198
imp 2199 80
imp 2200 719
imp 2172 2201
imp 2070 2202
all 2203
all 2204
all 2205
all 2206
all 2207
all 2208
all 2209
= 536 331
imp 2211 80
all 2212
imp 2213 80
* 247 1949
+ 2215 2099
v n37
* 2217 1964
* 2093 1968
+ 2218 2219
+ 2216 2220
+ 2221 17
* 235 1949
+ 2223 2091
* 2093 1964
* 2217 1968
+ 2225 2226
+ 2224 2227
+ 2228 93
= 2222 2229
* 182 1949
+ 2231 2111
+ 1948 2232
+ 2233 1
* 183 1949
+ 2235 2107
+ 1956 2236
+ 2237 5
= 2234 2238
imp 2239 80
imp 188 2240
imp 2241 80
imp 2242 80
imp 2230 2243
imp 2244 80
imp 2245 80
imp 187 2246
imp 2247 80
imp 2248 80
imp 322 2249
imp 2250 80
imp 2251 80
imp 312 2252
imp 2253 80
imp 2254 80
all 2255
imp 2256 80
imp 2257 80
all 2258
imp 2259 80
imp 2260 80
all 2261
imp 2262 80
imp 2263 80
all 2264
imp 2265 80
imp 2266 80
all 2267
imp 2268 80
imp 2269 80
all 2270
imp 2271 80
imp 2272 80
all 2273
imp 2274 80
imp 2275 80
all 2276
imp 2277 80
imp 301 2278
imp 285 2279
imp 573 2280
all 2281
all 2282
all 2283
imp 2284 80
imp 568 2285
imp 2286 80
imp 2287 80
imp 234 2288
imp 2289 80
imp 2290 80
all 2291
imp 2292 80
imp 2293 80
all 2294
imp 2295 80
= 246 2073
imp 2297 80
all 2298
imp 2299 80
+ 2078 244
= 17 2301
imp 2302 80
all 2303
imp 2304 80
imp 2305 80
imp 2300 2306
imp 2307 80
imp 2090 2280
all 2309
all 2310
all 2311
imp 2312 80
imp 2308 2313
imp 2314 80
imp 2315 80
imp 234 2316
imp 2317 80
imp 2318 80
all 2319
imp 2320 80
imp 2321 80
all 2322
imp 2323 80
imp 2324 719
imp 2296 2325
imp 2214 2326
all 2327
all 2328
all 2329
all 2330
all 2331
all 2332
all 2333
all 2334
* 247 2093
+ 2336 2223
v n38
* 2338 2108
* 2217 2112
+ 2339 2340
+ 2337 2341
+ 2342 17
* 235 2093
+ 2344 2215
* 2217 2108
* 2338 2112
+ 2346 2347
+ 2345 2348
+ 2349 93
= 2343 2350
* 182 2093
+ 2352 2235
+ 2092 2353
+ 2354 1
* 183 2093
+ 2356 2231
+ 2100 2357
+ 2358 5
= 2355 2359
imp 2360 80
imp 188 2361
imp 2362 80
imp 2363 80
imp 2351 2364
imp 2365 80
imp 2366 80
imp 187 2367
imp 2368 80
imp 2369 80
imp 322 2370
imp 2371 80
imp 2372 80
imp 312 2373
imp 2374 80
imp 2375 80
all 2376
imp 2377 80
imp 2378 80
all 2379
imp 2380 80
imp 2381 80
all 2382
imp 2383 80
imp 2384 80
all 2385
imp 2386 80
imp 2387 80
all 2388
imp 2389 80
imp 2390 80
all 2391
imp 2392 80
imp 2393 80
all 2394
imp 2395 80
imp 2396 80
all 2397
imp 2398 80
imp 301 2399
imp 285 2400
imp 573 2401
all 2402
all 2403
all 2404
imp 2405 80
imp 568 2406
imp 2407 80
imp 2408 80
imp 234 2409
imp 2410 80
imp 2411 80
all 2412
imp 2413 80
imp 2414 80
all 2415
imp 2416 80
imp 697 2401
all 2418
all 2419
all 2420
imp 2421 80
imp 692 2422
imp 2423 80
imp 2424 80
imp 234 2425
imp 2426 80
imp 2427 80
all 2428
imp 2429 80
imp 2430 80
all 2431
imp 2432 80
imp 2433 719
imp 2417 2434
imp 540 2435
all 2436
all 2437
all 2438
all 2439
all 2440
all 2441
all 2442
all 2443
all 2444
= 964 676
imp 2446 80
all 2447
imp 2448 80
+ 51 746
s 2450
+ 2451 1
= 2452 569
imp 2453 80
all 2454
imp 2455 80
* 746 746
* 676 676
+ 2457 2458
* 552 552
* 266 266
+ 2460 2461
* 569 2462
* 266 552
* 552 266
+ 2464 2465
* 693 2466
+ 2463 2467
+ 2459 2468
+ 2469 0
* 676 746
* 746 676
+ 2471 2472
* 693 2462
* 569 2466
+ 2474 2475
+ 2473 2476
+ 2477 51
= 2470 2478
= 2465 0
= 2472 0
* 693 569
= 2482 0
* 995 693
= 2484 0
* 569 746
= 2486 0
* 676 1
= 2488 0
* 569 569
+ 2490 2457
+ 2458 193
* 693 2492
* 1 676
+ 2494 2488
* 995 2495
+ 2493 2496
+ 2491 2497
+ 2498 0
* 746 569
+ 2500 2486
* 995 2492
* 693 2495
+ 2502 2503
+ 2501 2504
+ 2505 51
= 2499 2506
+ 51 569
s 2508
+ 2509 1
= 2510 693
imp 2511 80
all 2512
imp 2513 80
= 7 746
imp 2515 80
all 2516
imp 2517 80
* 247 2217
+ 2519 2344
v n39
+ 2231 582
* 2521 2522
+ 2235 587
* 2338 2524
+ 2523 2525
+ 2520 2526
+ 2527 17
* 235 2217
+ 2529 2336
* 2338 2522
* 2521 2524
+ 2531 2532
+ 2530 2533
+ 2534 93
= 2528 2535
+ 2215 603
* 182 2217
+ 2538 2356
+ 2537 2539
+ 2540 1
+ 2223 611
* 183 2217
+ 2543 2352
+ 2542 2544
+ 2545 5
= 2541 2546
imp 2547 80
imp 188 2548
imp 2549 80
imp 2550 80
imp 2536 2551
imp 2552 80
imp 2553 80
imp 187 2554
imp 2555 80
imp 2556 80
imp 322 2557
imp 2558 80
imp 2559 80
imp 312 2560
imp 2561 80
imp 2562 80
all 2563
imp 2564 80
imp 2565 80
all 2566
imp 2567 80
imp 2568 80
all 2569
imp 2570 80
imp 2571 80
all 2572
imp 2573 80
imp 2574 80
all 2575
imp 2576 80
imp 2577 80
all 2578
imp 2579 80
imp 2580 80
all 2581
imp 2582 80
imp 2583 80
all 2584
imp 2585 80
imp 301 2586
imp 285 2587
imp 573 2588
all 2589
all 2590
all 2591
imp 2592 80
imp 568 2593
imp 2594 80
imp 2595 80
imp 234 2596
imp 2597 80
imp 2598 80
all 2599
imp 2600 80
imp 2601 80
all 2602
imp 2603 80
imp 697 2588
all 2605
all 2606
all 2607
imp 2608 80
imp 692 2609
imp 2610 80
imp 2611 80
imp 234 2612
imp 2613 80
imp 2614 80
all 2615
imp 2616 80
imp 2617 80
all 2618
imp 2619 80
imp 2620 719
imp 2604 2621
imp 540 2622
all 2623
all 2624
all 2625
all 2626
all 2627
all 2628
all 2629
all 2630
all 2631
all 2632
imp 2518 2633
imp 2514 2634
imp 2507 2635
imp 2489 2636
imp 2487 2637
imp 2485 2638
* 1159 995
= 2640 0
* 693 693
+ 2642 2490
* 995 194
* 1159 196
+ 2644 2645
+ 2643 2646
+ 2647 0
* 569 693
+ 2649 2482
* 1159 194
* 995 196
+ 2651 2652
+ 2650 2653
+ 2654 51
= 2648 2655
+ 51 693
s 2657
+ 2658 1
= 2659 995
imp 2660 80
all 2661
imp 2662 80
* 247 2338
+ 2664 2529
v n40
* 2666 583
* 2521 588
+ 2667 2668
+ 2665 2669
+ 2670 17
* 235 2338
+ 2672 2519
* 2521 583
* 2666 588
+ 2674 2675
+ 2673 2676
+ 2677 93
= 2671 2678
* 182 2338
+ 2680 2543
+ 604 2681
+ 2682 1
* 183 2338
+ 2684 2538
+ 612 2685
+ 2686 5
= 2683 2687
imp 2688 80
imp 188 2689
imp 2690 80
imp 2691 80
imp 2679 2692
imp 2693 80
imp 2694 80
imp 187 2695
imp 2696 80
imp 2697 80
imp 322 2698
imp 2699 80
imp 2700 80
imp 312 2701
imp 2702 80
imp 2703 80
all 2704
imp 2705 80
imp 2706 80
all 2707
imp 2708 80
imp 2709 80
all 2710
imp 2711 80
imp 2712 80
all 2713
imp 2714 80
imp 2715 80
all 2716
imp 2717 80
imp 2718 80
all 2719
imp 2720 80
imp 2721 80
all 2722
imp 2723 80
imp 2724 80
all 2725
imp 2726 80
imp 301 2727
imp 285 2728
imp 573 2729
all 2730
all 2731
all 2732
imp 2733 80
imp 568 2734
imp 2735 80
imp 2736 80
imp 234 2737
imp 2738 80
imp 2739 80
all 2740
imp 2741 80
imp 2742 80
all 2743
imp 2744 80
imp 697 2729
all 2746
all 2747
all 2748
imp 2749 80
imp 692 2750
imp 2751 80
imp 2752 80
imp 234 2753
imp 2754 80
imp 2755 80
all 2756
imp 2757 80
imp 2758 80
all 2759
imp 2760 80
imp 2761 719
imp 2745 2762
imp 540 2763
all 2764
all 2765
all 2766
all 2767
all 2768
all 2769
all 2770
all 2771
all 2772
all 2773
imp 178 2774
imp 2663 2775
imp 2656 2776
imp 188 2777
imp 2483 2778
imp 2641 2779
all 2780
* 331 1159
= 2782 0
* 995 17
= 2784 0
* 995 995
+ 2786 190
* 331 196
+ 2651 2788
+ 2787 2789
+ 2790 0
* 17 995
+ 2792 2784
* 331 194
+ 2794 2645
+ 2793 2795
+ 2796 51
= 2791 2797
= 530 1159
imp 2799 80
all 2800
imp 2801 80
* 247 2521
+ 2803 577
v n41
* 2805 583
+ 2806 2675
+ 2804 2807
+ 2808 17
* 235 2521
+ 2810 594
* 2805 588
+ 2667 2812
+ 2811 2813
+ 2814 93
= 2809 2815
* 182 2521
+ 2817 606
+ 604 2818
+ 2819 1
* 183 2521
+ 2821 614
+ 612 2822
+ 2823 5
= 2820 2824
imp 2825 80
imp 188 2826
imp 2827 80
imp 2828 80
imp 2816 2829
imp 2830 80
imp 2831 80
imp 187 2832
imp 2833 80
imp 2834 80
imp 322 2835
imp 2836 80
imp 2837 80
imp 312 2838
imp 2839 80
imp 2840 80
all 2841
imp 2842 80
imp 2843 80
all 2844
imp 2845 80
imp 2846 80
all 2847
imp 2848 80
imp 2849 80
all 2850
imp 2851 80
imp 2852 80
all 2853
imp 2854 80
imp 2855 80
all 2856
imp 2857 80
imp 2858 80
all 2859
imp 2860 80
imp 2861 80
all 2862
imp 2863 80
imp 301 2864
imp 285 2865
imp 573 2866
all 2867
all 2868
all 2869
imp 2870 80
imp 568 2871
imp 2872 80
imp 2873 80
imp 234 2874
imp 2875 80
imp 2876 80
all 2877
imp 2878 80
imp 2879 80
all 2880
imp 2881 80
imp 697 2866
all 2883
all 2884
all 2885
imp 2886 80
imp 692 2887
imp 2888 80
imp 2889 80
imp 234 2890
imp 2891 80
imp 2892 80
all 2893
imp 2894 80
imp 2895 80
all 2896
imp 2897 80
imp 2898 719
imp 2882 2899
imp 540 2900
all 2901
all 2902
all 2903
all 2904
all 2905
all 2906
all 2907
all 2908
all 2909
all 2910
imp 178 2911
imp 2802 2912
imp 2798 2913
imp 188 2914
imp 2785 2915
imp 2783 2916
all 2917
all 2918
* 329 331
= 2920 0
* 329 196
+ 2794 2922
+ 191 2923
+ 2924 0
* 329 194
+ 2926 2788
+ 202 2927
+ 2928 51
= 2925 2929
v n42
* 2931 583
+ 2932 2812
+ 578 2933
+ 2934 17
* 2931 588
+ 2806 2936
+ 595 2937
+ 2938 93
= 2935 2939
imp 2940 622
imp 2941 80
imp 2942 80
imp 187 2943
imp 2944 80
imp 2945 80
imp 322 2946
imp 2947 80
imp 2948 80
imp 312 2949
imp 2950 80
imp 2951 80
all 2952
imp 2953 80
imp 2954 80
all 2955
imp 2956 80
imp 2957 80
all 2958
imp 2959 80
imp 2960 80
all 2961
imp 2962 80
imp 2963 80
all 2964
imp 2965 80
imp 2966 80
all 2967
imp 2968 80
imp 2969 80
all 2970
imp 2971 80
imp 2972 80
all 2973
imp 2974 80
imp 301 2975
imp 285 2976
imp 573 2977
all 2978
all 2979
all 2980
imp 2981 80
imp 568 2982
imp 2983 80
imp 2984 80
imp 234 2985
imp 2986 80
imp 2987 80
all 2988
imp 2989 80
imp 2990 80
all 2991
imp 2992 80
imp 697 2977
all 2994
all 2995
all 2996
imp 2997 80
imp 692 2998
imp 2999 80
imp 3000 80
imp 234 3001
imp 3002 80
imp 3003 80
all 3004
imp 3005 80
imp 3006 80
all 3007
imp 3008 80
imp 3009 719
imp 2993 3010
imp 540 3011
all 3012
all 3013
all 3014
all 3015
all 3016
all 3017
all 3018
all 3019
all 3020
all 3021
imp 178 3022
imp 534 3023
imp 2930 3024
imp 188 3025
imp 187 3026
imp 2921 3027
all 3028
all 3029
all 3030
* 325 183
= 3032 0
* 325 196
+ 195 3034
+ 191 3035
+ 3036 0
* 325 194
+ 3038 204
+ 202 3039
+ 3040 51
= 3037 3041
v n43
* 3043 583
+ 3044 589
+ 578 3045
+ 3046 17
* 3043 588
+ 596 3048
+ 595 3049
+ 3050 93
= 3047 3051
imp 3052 622
imp 3053 80
imp 3054 80
imp 187 3055
imp 3056 80
imp 3057 80
imp 322 3058
imp 3059 80
imp 3060 80
imp 312 3061
imp 3062 80
imp 3063 80
all 3064
imp 3065 80
imp 3066 80
all 3067
imp 3068 80
imp 3069 80
all 3070
imp 3071 80
imp 3072 80
all 3073
imp 3074 80
imp 3075 80
all 3076
imp 3077 80
imp 3078 80
all 3079
imp 3080 80
imp 3081 80
all 3082
imp 3083 80
imp 3084 80
all 3085
imp 3086 80
imp 301 3087
imp 285 3088
imp 573 3089
all 3090
all 3091
all 3092
imp 3093 80
imp 568 3094
imp 3095 80
imp 3096 80
imp 234 3097
imp 3098 80
imp 3099 80
all 3100
imp 3101 80
imp 3102 80
all 3103
imp 3104 80
imp 697 3089
all 3106
all 3107
all 3108
imp 3109 80
imp 692 3110
imp 3111 80
imp 3112 80
imp 234 3113
imp 3114 80
imp 3115 80
all 3116
imp 3117 80
imp 3118 80
all 3119
imp 3120 80
imp 3121 719
imp 3105 3122
imp 540 3123
all 3124
all 3125
all 3126
all 3127
all 3128
all 3129
all 3130
all 3131
all 3132
all 3133
imp 178 3134
imp 534 3135
imp 3042 3136
imp 188 3137
imp 187 3138
imp 3033 3139
all 3140
all 3141
all 3142
all 3143
mp 744 850 850
spec 743 693 3145
spec 3144 569 3146
spec 3031 746 3147
spec 2919 676 3148
spec 2781 552 3149
spec 2639 266 3150
mp 2483 3151 850
mp 2481 3152 850
mp 2480 3153 850
mp 2479 3154 850
mp 2456 3155 850
mp 2449 3156 850
spec 2445 313 3157
spec 2335 302 3158
spec 2210 247 3159
spec 2065 235 3160
spec 1913 182 3161
spec 1762 183 3162
spec 1602 93 3163
spec 1447 17 3164
spec 1286 5 3165
spec 1129 1 3166
mp 963 3167 850
mp 957 3168 850
mp 934 3169 850
mp 719 911 3170
= 8 833
= 18 1
imp 3173 893
spec 91 8 850
spec 3174 833 3175
= 18 42
+ 0 17
= 25 3178
+ 17 0
= 3180 1
+ 0 5
= 1 3178
spec 3 5 850
refl 3182
law 3185
subst 3183 3182 5 3184 3186
add0 5
law 3188
subst 3181 5 3182 3187 3189
subst 3179 0 1 872 3190
subst 3177 0 183 865 3191
mp 3172 3176 3192
mp 884 3171 3193
mp 806 880 3194
intro 3195
= 67 0
= 8 93
imp 3198 80
all 3199
imp 3200 80
imp 3201 123
imp 3197 3202
spec 526 5 850
spec 3203 1 3204
mp 188 3205 850
mp 136 3206 850
mp 123 3196 3207
intro 3208
* 235 1
= 3210 0
= 8 247
imp 3212 80
all 3213
imp 3214 80
imp 3215 123
imp 3211 3216
spec 526 182 850
spec 3217 183 3218
mp 185 3219 850
mp 800 3220 850
mp 801 3209 3221
intro 3222
* 676 552
= 3224 0
+ 2458 2460
* 693 3226
* 552 676
+ 3228 3224
* 995 3229
+ 3227 3230
+ 2491 3231
+ 3232 0
* 995 3226
* 693 3229
+ 3234 3235
+ 2501 3236
+ 3237 51
= 3233 3238
= 1130 746
imp 3240 80
all 3241
imp 3242 80
imp 1121 3201
imp 3243 3244
imp 2514 3245
imp 3239 3246
imp 3225 3247
imp 2487 3248
imp 2485 3249
* 995 2459
* 1159 2473
+ 3251 3252
+ 2643 3253
+ 3254 0
* 1159 2459
* 995 2473
+ 3256 3257
+ 2650 3258
+ 3259 51
= 3255 3260
imp 1278 136
imp 752 3262
imp 2663 3263
imp 3261 3264
imp 2481 3265
imp 2483 3266
imp 2641 3267
all 3268
+ 2786 2642
* 1159 2491
* 331 2501
+ 3271 3272
+ 3270 3273
+ 3274 0
* 693 995
+ 3276 2484
* 331 2491
* 1159 2501
+ 3278 3279
+ 3277 3280
+ 3281 51
= 3275 3282
+ 51 995
s 3284
+ 3285 1
= 3286 1159
imp 3287 80
all 3288
imp 3289 80
= 1448 693
imp 3291 80
all 3292
imp 3293 80
imp 1436 136
imp 3294 3295
imp 3290 3296
imp 3283 3297
imp 2487 3298
imp 2485 3299
imp 2783 3300
all 3301
all 3302
* 1159 1159
+ 3304 2786
* 331 2643
* 329 2650
+ 3306 3307
+ 3305 3308
+ 3309 0
* 995 1159
+ 3311 2640
* 329 2643
* 331 2650
+ 3313 3314
+ 3312 3315
+ 3316 51
= 3310 3317
+ 51 1159
s 3319
+ 3320 1
= 3321 331
imp 3322 80
all 3323
imp 3324 80
= 1603 995
imp 3326 80
all 3327
imp 3328 80
imp 1590 136
imp 3329 3330
imp 3325 3331
imp 3318 3332
imp 2483 3333
imp 2641 3334
imp 2921 3335
all 3336
all 3337
all 3338
* 325 329
= 3340 0
* 331 331
+ 3342 3304
* 329 3270
* 325 3277
+ 3344 3345
+ 3343 3346
+ 3347 0
* 1159 331
+ 3349 2782
* 325 3270
* 329 3277
+ 3351 3352
+ 3350 3353
+ 3354 51
= 3348 3355
+ 51 331
s 3357
+ 3358 1
= 3359 329
imp 3360 80
all 3361
imp 3362 80
= 1763 1159
imp 3364 80
all 3365
imp 3366 80
imp 270 1704
all 3368
all 3369
all 3370
imp 3371 80
imp 263 3372
imp 3373 80
imp 3374 80
imp 234 3375
imp 3376 80
imp 3377 80
all 3378
imp 3379 80
imp 3380 80
all 3381
imp 3382 80
imp 3383 136
imp 3367 3384
imp 3363 3385
imp 3356 3386
imp 2485 3387
imp 2783 3388
imp 3341 3389
all 3390
all 3391
all 3392
all 3393
* 323 325
= 3395 0
* 1159 182
= 3397 0
* 329 329
+ 3399 3342
+ 3304 470
* 325 3401
* 182 1159
+ 3403 3397
* 323 3404
+ 3402 3405
+ 3400 3406
+ 3407 0
* 331 329
+ 3409 2920
* 323 3401
* 325 3404
+ 3411 3412
+ 3410 3413
+ 3414 51
= 3408 3415
+ 51 329
s 3417
+ 3418 1
= 3419 325
imp 3420 80
all 3421
imp 3422 80
= 495 331
imp 3424 80
all 3425
imp 3426 80
+ 1497 332
* 1798 3428
+ 1501 337
* 1641 3430
+ 3429 3431
+ 1797 3432
+ 3433 17
* 1641 3428
* 1798 3430
+ 3435 3436
+ 1805 3437
+ 3438 93
= 3434 3439
+ 1481 353
+ 3441 1813
+ 3442 1
+ 1489 361
+ 3444 1817
+ 3445 5
= 3443 3446
imp 3447 80
imp 188 3448
imp 3449 80
imp 3450 80
imp 3440 3451
imp 3452 80
imp 3453 80
imp 187 3454
imp 3455 80
imp 3456 80
imp 322 3457
imp 3458 80
imp 3459 80
imp 312 3460
imp 3461 80
imp 3462 80
all 3463
imp 3464 80
imp 3465 80
all 3466
imp 3467 80
imp 3468 80
all 3469
imp 3470 80
imp 3471 80
all 3472
imp 3473 80
imp 3474 80
all 3475
imp 3476 80
imp 3477 80
all 3478
imp 3479 80
imp 3480 80
all 3481
imp 3482 80
imp 3483 80
all 3484
imp 3485 80
imp 301 3486
imp 285 3487
imp 270 3488
all 3489
all 3490
all 3491
imp 3492 80
imp 263 3493
imp 3494 80
imp 3495 80
imp 234 3496
imp 3497 80
imp 3498 80
all 3499
imp 3500 80
imp 3501 80
all 3502
imp 3503 80
imp 3504 136
imp 3427 3505
imp 3423 3506
imp 3416 3507
imp 3398 3508
imp 2921 3509
imp 3396 3510
all 3511
all 3512
all 3513
all 3514
all 3515
* 335 323
= 3517 0
* 325 325
+ 3519 3399
* 323 471
* 335 474
+ 3521 3522
+ 3520 3523
+ 3524 0
* 329 325
+ 3526 3340
* 335 471
* 323 474
+ 3528 3529
+ 3527 3530
+ 3531 51
= 3525 3532
+ 51 325
s 3534
+ 3535 1
= 3536 323
imp 3537 80
all 3538
imp 3539 80
* 1949 333
* 1798 338
+ 3541 3542
+ 1948 3543
+ 3544 17
* 1798 333
* 1949 338
+ 3546 3547
+ 1956 3548
+ 3549 93
= 3545 3550
+ 354 1964
+ 3552 1
+ 362 1968
+ 3554 5
= 3553 3555
imp 3556 80
imp 188 3557
imp 3558 80
imp 3559 80
imp 3551 3560
imp 3561 80
imp 3562 80
imp 187 3563
imp 3564 80
imp 3565 80
imp 322 3566
imp 3567 80
imp 3568 80
imp 312 3569
imp 3570 80
imp 3571 80
all 3572
imp 3573 80
imp 3574 80
all 3575
imp 3576 80
imp 3577 80
all 3578
imp 3579 80
imp 3580 80
all 3581
imp 3582 80
imp 3583 80
all 3584
imp 3585 80
imp 3586 80
all 3587
imp 3588 80
imp 3589 80
all 3590
imp 3591 80
imp 3592 80
all 3593
imp 3594 80
imp 301 3595
imp 285 3596
imp 270 3597
all 3598
all 3599
all 3600
imp 3601 80
imp 263 3602
imp 3603 80
imp 3604 80
imp 234 3605
imp 3606 80
imp 3607 80
all 3608
imp 3609 80
imp 3610 80
all 3611
imp 3612 80
imp 3613 136
imp 499 3614
imp 3540 3615
imp 3533 3616
imp 465 3617
imp 3341 3618
imp 3518 3619
all 3620
all 3621
all 3622
all 3623
all 3624
all 3625
* 328 335
= 3627 0
* 323 247
= 3629 0
* 323 323
+ 3631 467
* 328 474
+ 3528 3633
+ 3632 3634
+ 3635 0
+ 324 3629
* 328 471
+ 3638 3522
+ 3637 3639
+ 3640 51
= 3636 3641
= 489 335
imp 3643 80
all 3644
imp 3645 80
+ 2091 326
* 2093 333
+ 3648 3547
+ 3647 3649
+ 3650 17
+ 2099 344
* 2093 338
+ 3541 3653
+ 3652 3654
+ 3655 93
= 3651 3656
+ 2107 356
+ 354 3658
+ 3659 1
+ 2111 364
+ 362 3661
+ 3662 5
= 3660 3663
imp 3664 80
imp 188 3665
imp 3666 80
imp 3667 80
imp 3657 3668
imp 3669 80
imp 3670 80
imp 187 3671
imp 3672 80
imp 3673 80
imp 322 3674
imp 3675 80
imp 3676 80
imp 312 3677
imp 3678 80
imp 3679 80
all 3680
imp 3681 80
imp 3682 80
all 3683
imp 3684 80
imp 3685 80
all 3686
imp 3687 80
imp 3688 80
all 3689
imp 3690 80
imp 3691 80
all 3692
imp 3693 80
imp 3694 80
all 3695
imp 3696 80
imp 3697 80
all 3698
imp 3699 80
imp 3700 80
all 3701
imp 3702 80
imp 301 3703
imp 285 3704
imp 270 3705
all 3706
all 3707
all 3708
imp 3709 80
imp 263 3710
imp 3711 80
imp 3712 80
imp 234 3713
imp 3714 80
imp 3715 80
all 3716
imp 3717 80
imp 3718 80
all 3719
imp 3720 80
imp 3721 136
imp 499 3722
imp 3646 3723
imp 3642 3724
imp 465 3725
imp 3630 3726
imp 3628 3727
all 3728
all 3729
all 3730
all 3731
all 3732
all 3733
all 3734
* 580 328
= 3736 0
* 580 474
+ 3638 3738
+ 468 3739
+ 3740 0
* 580 471
+ 3742 3633
+ 480 3743
+ 3744 51
= 3741 3745
* 2217 333
+ 3747 3653
+ 327 3748
+ 3749 17
* 2217 338
+ 3648 3751
+ 345 3752
+ 3753 93
= 3750 3754
imp 3755 372
imp 3756 80
imp 3757 80
imp 187 3758
imp 3759 80
imp 3760 80
imp 322 3761
imp 3762 80
imp 3763 80
imp 312 3764
imp 3765 80
imp 3766 80
all 3767
imp 3768 80
imp 3769 80
all 3770
imp 3771 80
imp 3772 80
all 3773
imp 3774 80
imp 3775 80
all 3776
imp 3777 80
imp 3778 80
all 3779
imp 3780 80
imp 3781 80
all 3782
imp 3783 80
imp 3784 80
all 3785
imp 3786 80
imp 3787 80
all 3788
imp 3789 80
imp 301 3790
imp 285 3791
imp 270 3792
all 3793
all 3794
all 3795
imp 3796 80
imp 263 3797
imp 3798 80
imp 3799 80
imp 234 3800
imp 3801 80
imp 3802 80
all 3803
imp 3804 80
imp 3805 80
all 3806
imp 3807 80
imp 3808 136
imp 499 3809
imp 493 3810
imp 3746 3811
imp 465 3812
imp 463 3813
imp 3737 3814
all 3815
all 3816
all 3817
all 3818
all 3819
all 3820
all 3821
all 3822
* 576 302
= 3824 0
* 576 474
+ 472 3826
+ 468 3827
+ 3828 0
* 576 471
+ 3830 482
+ 480 3831
+ 3832 51
= 3829 3833
* 2338 333
+ 3835 339
+ 327 3836
+ 3837 17
* 2338 338
+ 346 3839
+ 345 3840
+ 3841 93
= 3838 3842
imp 3843 372
imp 3844 80
imp 3845 80
imp 187 3846
imp 3847 80
imp 3848 80
imp 322 3849
imp 3850 80
imp 3851 80
imp 312 3852
imp 3853 80
imp 3854 80
all 3855
imp 3856 80
imp 3857 80
all 3858
imp 3859 80
imp 3860 80
all 3861
imp 3862 80
imp 3863 80
all 3864
imp 3865 80
imp 3866 80
all 3867
imp 3868 80
imp 3869 80
all 3870
imp 3871 80
imp 3872 80
all 3873
imp 3874 80
imp 3875 80
all 3876
imp 3877 80
imp 301 3878
imp 285 3879
imp 270 3880
all 3881
all 3882
all 3883
imp 3884 80
imp 263 3885
imp 3886 80
imp 3887 80
imp 234 3888
imp 3889 80
imp 3890 80
all 3891
imp 3892 80
imp 3893 80
all 3894
imp 3895 80
imp 3896 136
imp 499 3897
imp 493 3898
imp 3834 3899
imp 465 3900
imp 463 3901
imp 3825 3902
all 3903
all 3904
all 3905
all 3906
all 3907
all 3908
all 3909
all 3910
all 3911
mp 517 850 850
spec 516 693 3913
spec 3912 569 3914
spec 3823 746 3915
spec 3735 676 3916
spec 3626 552 3917
spec 3516 266 3918
spec 3394 313 3919
spec 3339 93 3920
spec 3303 17 3921
spec 3269 5 3922
spec 3250 1 3923
mp 2483 3924 850
mp 2481 3925 850
mp 2480 3926 850
mp 2479 3927 850
mp 2456 3928 850
mp 2449 3929 850
mp 934 3930 850
mp 136 3223 3931
intro 3932
+ 302 93
* 3934 3934
+ 3935 302
+ 971 3936
* 3937 3937
+ 3938 971
s 3939
+ 3940 1
= 3941 981
imp 3942 80
all 3943
imp 3944 80
+ 986 3939
= 17 3946
imp 3947 80
all 3948
imp 3949 80
imp 3950 80
imp 3945 3951
imp 3952 80
imp 3953 1074
imp 3954 80
imp 3955 80
imp 234 3956
imp 3957 80
imp 3958 80
all 3959
imp 3960 80
imp 3961 80
all 3962
imp 3963 80
imp 3964 3215
imp 3243 3965
imp 2514 3966
imp 3239 3967
imp 3225 3968
imp 2487 3969
imp 2485 3970
+ 1137 241
* 3972 3972
+ 3973 1137
s 3974
+ 3975 1
= 3976 1145
imp 3977 80
all 3978
imp 3979 80
+ 1150 3974
= 17 3981
imp 3982 80
all 3983
imp 3984 80
imp 3985 80
imp 3980 3986
imp 3987 80
imp 3988 1234
imp 3989 80
imp 3990 80
imp 234 3991
imp 3992 80
imp 3993 80
all 3994
imp 3995 80
imp 3996 80
all 3997
imp 3998 80
imp 3999 136
imp 752 4000
imp 2663 4001
imp 3261 4002
imp 2481 4003
imp 2483 4004
imp 2641 4005
all 4006
+ 746 182
* 4008 4008
+ 4009 746
+ 4010 241
* 4011 4011
+ 4012 4010
s 4013
+ 4014 1
= 4015 1301
imp 4016 80
all 4017
imp 4018 80
+ 1306 4013
= 17 4020
imp 4021 80
all 4022
imp 4023 80
imp 4024 80
imp 4019 4025
imp 4026 80
imp 4027 1389
imp 4028 80
imp 4029 80
imp 234 4030
imp 4031 80
imp 4032 80
all 4033
imp 4034 80
imp 4035 80
all 4036
imp 4037 80
imp 4038 136
imp 3294 4039
imp 3290 4040
imp 3283 4041
imp 2487 4042
imp 2485 4043
imp 2783 4044
all 4045
all 4046
imp 1732 1551
imp 4048 80
imp 4049 80
imp 234 4050
imp 4051 80
imp 4052 80
all 4053
imp 4054 80
imp 4055 80
all 4056
imp 4057 80
imp 4058 136
imp 3329 4059
imp 3325 4060
imp 3318 4061
imp 2483 4062
imp 2641 4063
imp 2921 4064
all 4065
all 4066
all 4067
spec 3394 302 3919
spec 4068 247 4069
spec 4047 235 4070
spec 4007 182 4071
spec 3971 183 4072
mp 2483 4073 850
mp 2481 4074 850
mp 2480 4075 850
mp 2479 4076 850
mp 2456 4077 850
mp 2449 4078 850
mp 957 4079 850
mp 800 3933 4080
intro 4081
mp 789 850 850
intro 4083
intro 4084
mp 791 850 4085
intro 4086
dne 4087
mp 789 4082 4088
intro 4089
mp 188 850 850
intro 4091
intro 4092
mp 791 850 4093
intro 4094
dne 4095
mp 188 4090 4096
intro 4097
mp 792 850 850
intro 4099
intro 4100
mp 794 850 4101
intro 4102
dne 4103
mp 792 4098 4104
intro 4105
mp 187 850 850
intro 4107
intro 4108
mp 794 850 4109
intro 4110
dne 4111
mp 187 4106 4112
intro 4113
* 183 93
= 4115 0
+ 756 189
+ 190 193
* 693 4118
* 1 17
+ 4120 67
* 995 4121
+ 4119 4122
+ 4117 4123
+ 4124 0
* 93 183
+ 4126 4115
* 995 4118
* 693 4121
+ 4128 4129
+ 4127 4130
+ 4131 51
= 4125 4132
imp 4133 80
imp 3197 4134
imp 4135 80
imp 4136 80
imp 4116 4137
imp 4138 80
imp 1121 4139
+ 757 2646
+ 4141 0
+ 760 2653
+ 4143 51
= 4142 4144
imp 4145 80
imp 188 4146
imp 4147 80
imp 4148 80
imp 185 4149
imp 4150 80
imp 1278 4151
all 4152
* 235 17
= 4154 0
+ 469 190
+ 4156 2789
+ 4157 0
* 17 235
+ 4159 4154
+ 4160 2795
+ 4161 51
= 4158 4162
imp 4163 80
imp 188 4164
imp 4165 80
imp 4166 80
imp 4155 4167
imp 4168 80
imp 1436 4169
all 4170
all 4171
imp 2930 80
imp 188 4173
imp 4174 80
imp 4175 80
imp 187 4176
imp 4177 80
imp 1590 4178
all 4179
all 4180
all 4181
+ 2926 3034
+ 191 4183
+ 4184 0
+ 3038 2922
+ 202 4186
+ 4187 51
= 4185 4188
imp 4189 80
imp 188 4190
imp 4191 80
imp 4192 80
imp 187 4193
imp 4194 80
imp 3383 4195
all 4196
all 4197
all 4198
all 4199
* 323 196
+ 3038 4201
+ 191 4202
+ 4203 0
* 323 194
+ 4205 3034
+ 202 4206
+ 4207 51
= 4204 4208
imp 4209 80
imp 188 4210
imp 4211 80
imp 4212 80
imp 187 4213
imp 4214 80
imp 3504 4215
all 4216
all 4217
all 4218
all 4219
all 4220
imp 2507 4221
imp 2489 4222
imp 2487 4223
imp 2485 4224
* 335 196
+ 4205 4226
+ 191 4227
+ 4228 0
* 335 194
+ 4230 4201
+ 202 4231
+ 4232 51
= 4229 4233
imp 4234 80
imp 188 4235
imp 4236 80
imp 4237 80
imp 187 4238
imp 4239 80
imp 3613 4240
all 4241
all 4242
all 4243
all 4244
all 4245
imp 2656 4246
imp 188 4247
imp 2483 4248
imp 2641 4249
all 4250
* 328 196
+ 4230 4252
+ 191 4253
+ 4254 0
* 328 194
+ 4256 4226
+ 202 4257
+ 4258 51
= 4255 4259
imp 4260 80
imp 188 4261
imp 4262 80
imp 4263 80
imp 187 4264
imp 4265 80
imp 3721 4266
all 4267
all 4268
all 4269
all 4270
all 4271
imp 2798 4272
imp 188 4273
imp 2785 4274
imp 2783 4275
all 4276
all 4277
* 580 196
+ 4256 4279
+ 191 4280
+ 4281 0
* 580 194
+ 4283 4252
+ 202 4284
+ 4285 51
= 4282 4286
imp 4287 80
imp 188 4288
imp 4289 80
imp 4290 80
imp 187 4291
imp 4292 80
imp 3808 4293
all 4294
all 4295
all 4296
all 4297
all 4298
imp 2930 4299
imp 188 4300
imp 187 4301
imp 2921 4302
all 4303
all 4304
all 4305
* 576 196
+ 426 4307
+ 191 4308
+ 4309 0
* 576 194
+ 4311 432
+ 202 4312
+ 4313 51
= 4310 4314
imp 4315 80
imp 188 4316
imp 4317 80
imp 4318 80
imp 187 4319
imp 4320 80
imp 3896 4321
all 4322
all 4323
all 4324
all 4325
all 4326
imp 3042 4327
imp 188 4328
imp 187 4329
imp 3033 4330
all 4331
all 4332
all 4333
all 4334
mp 458 850 850
spec 457 693 4336
spec 4335 569 4337
spec 4306 746 4338
spec 4278 676 4339
spec 4251 552 4340
spec 4225 266 4341
mp 2483 4342 850
mp 2481 4343 850
mp 2480 4344 850
mp 2479 4345 850
spec 4200 313 4346
spec 4182 93 4347
spec 4172 17 4348
spec 4153 5 4349
spec 4140 1 4350
mp 934 4351 850
mp 795 4114 4352
intro 4353
mp 772 850 850
intro 4355
intro 4356
mp 774 850 4357
intro 4358
dne 4359
mp 772 4354 4360
intro 4361
mp 185 850 850
intro 4363
intro 4364
mp 774 850 4365
intro 4366
dne 4367
mp 185 4362 4368
intro 4369
mp 775 850 850
intro 4371
intro 4372
mp 777 850 4373
intro 4374
dne 4375
mp 775 4370 4376
intro 4377
mp 754 850 850
intro 4379
intro 4380
mp 777 850 4381
intro 4382
dne 4383
mp 754 4378 4384
intro 4385
+ 469 193
* 693 4387
* 1 235
+ 4389 3210
* 995 4390
+ 4388 4391
+ 468 4392
+ 4393 0
* 995 4387
* 693 4390
+ 4395 4396
+ 480 4397
+ 4398 51
= 4394 4399
imp 4400 80
imp 3211 4401
imp 4402 80
imp 4403 80
imp 463 4404
imp 4405 80
imp 3964 4406
* 302 313
= 4408 0
* 302 302
+ 4410 466
+ 4411 2646
+ 4412 0
* 313 302
+ 4414 4408
+ 4415 2653
+ 4416 51
= 4413 4417
imp 4418 80
imp 188 4419
imp 4420 80
imp 4421 80
imp 4409 4422
imp 4423 80
imp 3999 4424
all 4425
* 266 17
= 4427 0
+ 2461 190
+ 4429 2789
+ 4430 0
* 17 266
+ 4432 4427
+ 4433 2795
+ 4434 51
= 4431 4435
imp 4436 80
imp 188 4437
imp 4438 80
imp 4439 80
imp 4428 4440
imp 4441 80
imp 4038 4442
all 4443
all 4444
imp 4058 4178
all 4446
all 4447
all 4448
spec 4200 302 4346
spec 4449 247 4450
spec 4445 235 4451
spec 4426 182 4452
spec 4407 183 4453
mp 957 4454 850
mp 778 4386 4455
intro 4456
= 170 693
imp 4458 80
all 4459
imp 4460 80
= 7 693
imp 4462 80
all 4463
imp 4464 80
imp 4461 4465
spec 180 746 850
spec 4466 676 4467
mp 2456 4468 850
mp 752 4457 4469
intro 4470
intro 4471
intro 4472
intro 4473
intro 4474
intro 4475
intro 4476
intro 4477
intro 4478
gen 4479
gen 4480
gen 4481
gen 4482
gen 4483
gen 4484
gen 4485
gen 4486
gen 4487
gen 4488
gen 4489
gen 4490
gen 4491
gen 4492
gen 4493
gen 4494
intro 4495
intro 4496
intro 4497
intro 4498
intro 850
mp 745 4499 4500
intro 4501
+ 51 1
= 4503 0
imp 4504 80
all 4505
imp 4506 80
spec 121 0 850
imp 153 80
all 4509
imp 4510 80
= 4503 5
imp 4512 80
all 4513
imp 4514 80
= 4503 17
imp 4516 80
all 4517
imp 4518 80
imp 89 4515
imp 4519 4520
all 4521
spec 106 51 850
spec 4522 1 4523
spec 4521 0 4524
= 0 1
imp 4526 80
imp 4527 4515
imp 83 4528
spec 147 0 850
spec 4529 1 4530
spec 83 1 850
mp 83 4531 4532
refl 0
law 4534
subst 123 0 1 850 4535
mp 123 850 4536
intro 4537
mp 4527 4533 4538
mp 4515 4525 4539
spec 91 1 850
spec 90 0 4541
spec 151 1 850
spec 150 0 4543
subst 89 5 0 850 850
mp 4511 4544 4545
mp 83 4546 4532
mp 123 4542 4547
mp 4511 4540 4548
mp 4507 4508 4549
intro 4550
dne 4551
intro 4552
= 17 0
imp 124 4554
imp 3197 4555
spec 522 5 850
spec 4556 1 4557
mp 188 4558 850
mp 124 4559 850
mp 519 4553 4560
mp 123 850 4561
intro 4562
mp 123 850 850
intro 4564
mp 124 4563 4565
intro 4566
dne 4567
intro 4568
intro 4569
gen 4570
gen 4571
mp 527 4502 4572
intro 4573
spec 130 1 850
mp 124 4575 850
* 0 125
= 157 4577
* 93 125
= 4579 4577
= 93 0
imp 4580 4581
* 183 125
= 4583 158
= 183 5
imp 4584 4585
all 4586
spec 166 17 850
spec 4587 0 4588
spec 4582 1 4589
mp 4578 4590 850
intro 4591
* 93 6
= 4593 1
= 186 1
* 0 6
= 1 4596
spec 49 125 850
refl 4577
law 4599
subst 4597 4577 0 4598 4600
subst 4595 0 4577 4601 850
* 93 1
= 4593 4603
= 1 17
refl 5
law 4606
subst 4605 5 125 850 4607
refl 157
law 4609
subst 4604 125 5 4608 4610
subst 4594 66 4577 4602 4611
mp 4578 4592 4612
mp 4554 850 4613
intro 4614
gen 4615
mp 128 4576 4616
intro 4617
dne 4618
intro 4619
intro 4620
gen 4621
gen 4622
mp 523 4574 4623
intro 4624
mp 518 4625 4500
intro 4626
mp 459 4627 4500
intro 4628
= 7 169
imp 4630 80
all 4631
imp 4632 80
+ 51 17
s 4634
= 109 4635
imp 4636 80
all 4637
imp 4638 80
+ 4635 1
= 4640 5
imp 4641 80
all 4642
imp 4643 80
imp 4644 144
imp 4639 4645
= 265 17
imp 4647 80
all 4648
imp 4649 80
= 265 5
imp 4651 80
all 4652
imp 4653 80
imp 89 4654
imp 4650 4655
all 4656
s 4503
spec 106 125 850
spec 4657 4658 4659
spec 4646 5 4660
= 8 168
imp 4662 80
all 4663
imp 4664 80
spec 115 1 850
spec 114 4503 4666
+ 1 51
= 4668 4503
spec 4663 51 850
spec 15 1 850
spec 14 51 4671
mp 4669 4670 4672
intro 4673
mp 4665 4667 4674
mp 4633 4661 4675
mp 174 4676 850
intro 4677
gen 4678
gen 4679
mp 181 4629 4680
intro 4681
imp 98 80
= 158 157
= 25 93
imp 4685 80
all 4686
imp 4687 80
= 94 183
imp 4689 80
all 4690
imp 4691 80
= 157 4579
= 17 93
imp 4693 4694
imp 4692 4695
+ 183 1
= 4697 17
imp 4698 80
all 4699
imp 4700 80
= 4579 158
= 93 5
imp 4702 4703
imp 4701 4704
all 4705
spec 163 5 850
spec 4706 17 4707
spec 4696 1 4708
= 4697 5
imp 4710 80
all 4711
imp 4712 80
imp 4713 80
= 8 183
imp 4715 80
all 4716
imp 4717 80
imp 4714 4718
spec 138 17 850
spec 4719 5 4720
mp 4683 4721 850
mp 4688 4709 4722
= 1 4593
subst 4724 157 158 850 4610
mp 4684 4723 4725
subst 4605 5 17 4726 4607
mp 37 850 4727
intro 4728
= 4697 93
imp 4730 80
all 4731
imp 4732 80
= 4579 157
= 93 17
imp 4734 4735
imp 4733 4736
= 796 17
imp 4738 80
all 4739
imp 4740 80
imp 4741 4586
all 4742
spec 163 17 850
spec 4743 5 4744
spec 4737 1 4745
mp 98 4746 850
mp 159 4747 850
mp 37 850 4748
intro 4749
mp 4683 4729 4750
intro 4751
dne 4752
intro 4753
gen 4754
gen 4755
gen 4756
mp 167 4682 4757
intro 4758
* 1 6
= 4760 0
= 183 1
= 183 4697
+ 183 0
= 1 4764
+ 93 0
add0 93
law 4767
refl 4766
law 4769
subst 4765 4766 93 4768 4770
subst 4763 0 1 872 4771
subst 4762 94 17 850 4772
intro 4773
+ 61 1
= 4775 0
* 5 17
+ 4777 1
= 4778 0
imp 4779 123
spec 155 61 850
spec 4780 1 4781
+ 4777 5
= 4783 1
* 5 108
= 1 4785
mulS 1 5
law 4787
refl 4760
law 4789
subst 4786 4760 4775 4788 4790
subst 4784 4760 0 850 4791
mp 4776 4782 4792
mp 123 4774 4793
intro 4794
+ 4593 4760
+ 4593 0
= 4796 4797
+ 1 4785
+ 1 0
= 4799 4800
= 4785 0
imp 4801 4802
* 17 264
+ 1 4804
= 4805 13
= 4804 5
imp 4806 4807
all 4808
spec 46 4760 850
spec 4809 0 4810
spec 4803 4593 4811
* 183 108
+ 4813 4785
= 4814 1
* 94 6
* 833 108
= 4817 1
* 17 6
* 93 108
= 4820 1
+ 4813 0
= 1 4822
add0 4593
law 4824
refl 4797
law 4826
subst 4823 4797 4593 4825 4827
= 1 4813
refl 4593
law 4830
subst 4829 4593 4819 850 4831
subst 4821 4593 4797 4828 4832
* 1 108
= 4817 4834
refl 4816
law 4836
subst 4835 94 17 850 4837
subst 4818 4819 4797 4833 4838
* 5 93
+ 4840 93
+ 61 4841
+ 1 4842
= 1 4817
+ 1 93
* 4845 168
+ 5 183
* 4847 4634
= 4848 1
+ 1 61
+ 4850 4841
+ 5 4777
+ 4852 1
+ 5 4778
= 4853 4854
spec 23 1 850
spec 22 61 4856
spec 4855 4841 4857
* 1 168
* 93 168
+ 4859 4860
* 5 4634
* 183 4634
+ 4862 4863
= 4864 1
+ 4850 4860
+ 4852 4863
= 4867 4853
= 4863 1
+ 93 4840
+ 1 183
= 4697 4871
spec 15 93 850
spec 4872 4840 4873
* 93 51
* 93 5
+ 4875 4876
* 183 51
* 183 17
+ 4878 4879
= 4880 1
+ 93 4876
+ 183 4879
= 4883 4697
* 183 1
* 1 183
= 4885 4886
spec 63 93 850
spec 4887 5 4888
refl 4882
law 4890
subst 4884 4876 4840 4889 4891
+ 1 4879
= 4880 4893
spec 53 93 850
refl 4877
law 4896
subst 4894 4875 93 4895 4897
subst 4881 4882 4870 4892 4898
* 183 4503
+ 4878 4885
= 4900 4901
* 182 8
* 182 5
* 182 1
+ 4904 4905
= 4903 4906
all 4907
spec 71 93 850
spec 4908 51 4909
spec 4902 5 4910
subst 4869 4877 4870 4899 4911
subst 4869 4870 4841 4874 4912
refl 4866
law 4914
subst 4868 4860 4841 4913 4915
+ 1 4863
= 4864 4917
= 4862 1
+ 52 61
* 5 51
+ 4921 4777
+ 1 4777
= 4922 4923
spec 53 1 850
refl 4920
law 4926
subst 4924 52 1 4925 4927
* 5 4503
+ 4921 56
= 4929 4930
spec 71 1 850
spec 70 51 4932
spec 4931 5 4933
subst 4919 4920 4850 4928 4934
refl 4861
law 4936
subst 4918 4859 4850 4935 4937
subst 4865 4866 4851 4916 4938
* 4847 1
+ 56 4885
= 4940 4941
spec 77 1 850
spec 76 93 4943
spec 4942 168 4944
subst 4849 4861 4851 4939 4945
subst 4849 4851 4843 4858 4946
* 4845 6
* 4847 108
= 4949 4940
= 108 1
+ 5 51
= 25 42
spec 15 5 850
spec 4953 51 4954
+ 17 51
= 1 4956
= 4956 1
+ 5 0
s 4959
s 3180
= 4961 125
refl 4960
law 4963
subst 4962 4959 5 3189 4964
addS 5 0
law 4966
subst 4958 4960 6 4965 4967
refl 4952
law 4969
subst 4957 4952 6 4968 4970
subst 4951 4952 168 4955 4971
refl 4948
law 4973
subst 4950 6 168 4972 4974
spec 4872 1 4873
subst 4835 94 4845 4976 4837
subst 4818 4948 4846 4975 4977
subst 4818 4846 4843 4947 4978
subst 4844 4816 4843 4979 4837
+ 4841 4850
* 17 183
+ 4982 183
+ 4983 4852
= 4984 1
+ 61 93
+ 1 4986
+ 4840 4987
+ 4777 183
+ 5 4989
+ 4982 4990
= 4991 1
+ 4840 4986
+ 1 4993
+ 4982 4989
+ 5 4995
= 4996 8
+ 4982 4778
+ 4982 1
+ 4777 4999
= 4998 5000
* 93 182
+ 5002 8
+ 5002 1
+ 5 5004
= 5003 5005
all 5006
spec 34 4840 850
spec 5007 61 5008
spec 5001 93 5009
refl 4994
law 5011
subst 4997 4993 4842 5010 5012
+ 4982 8
+ 5 4999
= 5014 5015
spec 5007 1 5008
spec 5016 4986 5017
subst 4992 4994 4843 5013 5018
+ 93 4850
+ 4840 5020
+ 183 4852
+ 4982 5022
= 5023 4999
= 5022 1
+ 93 61
+ 1 5026
+ 183 4777
+ 5 5028
= 5029 8
spec 4872 61 4873
refl 5027
law 5032
subst 5030 5026 4986 5031 5033
+ 183 8
+ 5 4697
= 5035 5036
+ 182 8
+ 5 796
= 5038 5039
all 5040
spec 34 93 850
spec 5041 1 5042
spec 5037 61 5043
subst 5025 5027 4987 5034 5044
refl 5021
law 5046
subst 5024 5020 4987 5045 5047
+ 4983 1
+ 4982 4697
= 5049 5050
+ 5002 5
+ 5052 1
= 5053 5003
all 5054
spec 23 4840 850
spec 5055 93 5056
spec 5051 4850 5057
subst 4985 5021 4988 5048 5058
subst 4985 4988 4843 5019 5059
+ 4841 4760
+ 4983 4785
= 5062 5049
= 4785 1
= 4785 56
subst 5065 6 168 4972 4790
subst 5064 4859 4850 4935 5066
refl 5061
law 5068
subst 5063 4760 4850 5067 5069
= 4814 4799
= 4813 1
= 4813 4885
subst 5073 6 168 4972 4831
subst 5072 4860 4841 4913 5074
refl 4796
law 5076
subst 5071 4593 4841 5075 5077
subst 4815 5061 4981 5070 5078
subst 4815 4981 4843 5060 5079
subst 4815 4843 4816 4980 5080
subst 4815 4816 4797 4839 5081
mp 4798 4812 5082
mp 4761 4795 5083
mp 4735 850 5084
intro 5085
gen 5086
mp 97 850 5087
intro 5088
dne 5089
intro 5090
intro 5091
gen 5092
gen 5093
gen 5094
mp 164 4759 5095
intro 5096
+ 5 125
= 5098 0
= 125 0
imp 5099 5100
imp 154 5101
all 5102
= 4800 0
= 0 0
imp 5104 5105
ind 154
intro 4535
mp 5106 5107 5108
= 9 0
nz 8
law 5111
s 18
= 5113 1
+ 17 6
= 1 5115
addS 5 1
law 5117
refl 5098
law 5119
subst 5116 5098 9 5118 5120
subst 5114 5098 0 850 5121
mp 5110 5112 5122
intro 5123
dne 5124
intro 5125
intro 5126
gen 5127
mp 5103 5109 5128
gen 5129
mp 156 5097 5130
intro 5131
= 109 17
imp 5133 80
all 5134
imp 5135 80
spec 121 5 850
s 183
+ 5138 1
= 5139 17
imp 5140 80
all 5141
imp 5142 80
= 5139 5
imp 5144 80
all 5145
imp 5146 80
imp 89 5147
imp 5143 5148
all 5149
spec 106 6 850
spec 5150 1 5151
spec 4656 5 5152
= 17 1
imp 5154 80
imp 5155 4654
imp 102 5156
spec 147 5 850
spec 5157 1 5158
mp 89 5159 850
mp 140 5160 850
mp 144 5153 5161
mp 136 5162 850
mp 5136 5137 5163
intro 5164
dne 5165
intro 5166
intro 5167
gen 5168
gen 5169
mp 152 5132 5170
intro 5171
= 5139 93
imp 5173 80
all 5174
imp 5175 80
spec 5174 1 850
+ 5138 5
= 5178 1
= 1 93
+ 183 17
= 1 5181
refl 1122
law 5183
subst 5182 1122 17 850 5184
refl 17
law 5186
subst 5180 17 1122 5185 5187
= 5178 4697
+ 51 4845
+ 93 125
+ 183 6
= 1 5192
= 5192 1
+ 93 4503
+ 183 168
= 5196 1
+ 51 94
+ 51 833
= 5199 4503
refl 5198
law 5201
subst 5200 94 4845 4976 5202
+ 183 4503
+ 51 4697
= 5204 5205
spec 5041 51 5042
spec 5206 1 5207
subst 5197 5198 5190 5203 5208
= 5192 4697
= 6 1
= 1 4952
= 4952 1
s 4800
= 4960 125
add0 1
law 5216
refl 5214
law 5218
subst 5215 4800 1 5217 5219
addS 1 0
law 5221
subst 5213 5214 125 5220 5222
refl 4668
law 5224
subst 5212 4668 125 5223 5225
subst 5211 4668 4503 4672 5226
refl 5191
law 5228
subst 5210 125 4503 5227 5229
subst 5194 5195 5190 5209 5230
subst 5193 5191 5190 5231 5229
+ 528 1
+ 51 183
+ 5234 5
= 5235 1
+ 5234 1
= 5237 5205
+ 168 1
+ 51 8
= 5239 5240
all 5241
spec 23 51 850
spec 5242 93 5243
spec 5238 1 5244
subst 5236 5198 5190 5203 5245
= 5178 13
= 5138 1
+ 93 51
spec 4872 51 4873
+ 183 51
= 1 5251
= 5251 1
s 4766
s 4764
= 5255 125
refl 5254
law 5257
subst 5256 4766 93 4768 5258
addS 93 0
law 5260
subst 5253 5254 264 5259 5261
refl 5249
law 5263
subst 5252 5249 264 5262 5264
subst 5248 5249 528 5250 5265
refl 265
law 5267
subst 5247 264 528 5266 5268
subst 5179 5233 5190 5246 5269
subst 5179 5190 5191 5232 5270
subst 5189 125 5 4608 5271
subst 5179 1122 17 5188 5272
mp 4647 5177 5273
intro 5274
mp 5176 850 5275
intro 5276
gen 5277
mp 128 4576 5278
intro 5279
dne 5280
mp 4650 850 5281
intro 5282
= 93 1
= 93 94
= 1 4766
add0 17
law 5287
refl 3180
law 5289
subst 5286 3180 17 5288 5290
subst 5285 0 1 872 5291
subst 5284 25 5 850 5292
mp 37 850 5293
intro 5294
dne 5295
mp 4650 850 5296
intro 5297
mp 124 5283 5298
intro 5299
dne 5300
mp 4650 850 5301
intro 5302
gen 5303
mp 88 850 5304
intro 5305
dne 5306
intro 5307
intro 5308
gen 5309
gen 5310
mp 148 5172 5311
intro 5312
imp 144 80
= 8 108
imp 5315 80
all 5316
imp 5317 80
imp 5314 5318
all 5319
imp 138 5320
all 5321
imp 83 80
imp 5323 4511
all 5324
ind 138
mp 83 850 4532
intro 5327
dne 5328
intro 5329
gen 5330
mp 5325 5326 5331
= 25 264
imp 5333 80
all 5334
imp 5335 80
= 8 5138
imp 5337 80
all 5338
imp 5339 80
spec 114 17 4666
imp 102 80
spec 4719 1 850
= 5139 6
imp 5344 80
all 5345
imp 5346 80
imp 4713 5347
spec 115 17 850
spec 5348 1 5349
mp 102 5350 850
subst 5147 125 5 4608 5351
mp 4650 850 5352
intro 5353
mp 5342 5343 5354
mp 3201 5341 5355
subst 5340 125 5 4608 5356
mp 5336 850 5357
intro 5358
gen 5359
mp 128 4576 5360
intro 5361
dne 5362
mp 5318 850 5363
intro 5364
= 8 264
imp 5366 80
all 5367
imp 5368 80
spec 83 6 850
subst 5369 0 1 872 5370
mp 5318 850 5371
intro 5372
mp 124 5365 5373
intro 5374
dne 5375
intro 5376
gen 5377
intro 5378
gen 5379
mp 5322 5332 5380
mp 139 5313 5381
intro 5382
imp 5100 80
= 6 125
imp 5385 80
all 5386
imp 5387 80
imp 5384 5388
imp 130 5389
all 5390
imp 5105 80
= 0 125
imp 5393 80
all 5394
imp 5395 80
imp 5392 5396
ind 130
mp 5105 850 4535
intro 5399
dne 5400
intro 5401
mp 5397 5398 5402
= 125 125
spec 5386 1 850
refl 125
law 5406
mp 5404 5405 5407
intro 5408
intro 5409
intro 5410
gen 5411
mp 5391 5403 5412
mp 131 5383 5413
intro 5414
nz 1
law 5416
= 5098 4959
+ 1 6
= 5419 4800
= 6 0
imp 5420 5421
+ 1 108
= 5423 13
= 108 5
imp 5424 5425
all 5426
spec 46 125 850
spec 5427 0 5428
spec 5422 5 5429
= 5115 1
+ 108 5
= 5432 1
= 1 3180
refl 4959
law 5435
subst 5434 4959 5 3189 5436
subst 5433 5 4959 5437 850
+ 51 13
= 1 5432
+ 4634 5
= 5441 1
+ 51 18
= 5443 4503
spec 4953 1 4954
refl 5240
law 5446
subst 5444 8 13 5445 5447
+ 4634 1
+ 51 25
= 5449 5450
spec 5242 5 5243
spec 5451 1 5452
subst 5442 5240 5439 5448 5453
= 5432 13
refl 7
law 5456
subst 5455 6 168 4972 5457
subst 5433 5239 5439 5454 5458
subst 5440 7 5439 5459 5457
+ 5 4503
+ 17 168
= 5462 1
+ 17 4503
= 5464 5450
+ 93 8
+ 5 94
= 5466 5467
all 5468
spec 34 5 850
spec 5469 51 5470
spec 5465 1 5471
subst 5463 5240 5439 5448 5472
= 5115 25
subst 5474 125 4503 5227 5120
subst 5431 5461 5439 5473 5475
subst 5431 5439 7 5460 5476
subst 5431 7 4959 5438 5477
mp 5418 5430 5478
mp 5100 5417 5479
mp 80 850 5480
intro 5481
gen 5482
mp 119 850 5483
intro 5484
dne 5485
intro 5486
gen 5487
mp 122 5415 5488
intro 5489
= 265 108
imp 5491 80
all 5492
imp 5493 80
spec 5492 1 850
+ 264 5
= 5496 125
= 1 1122
refl 25
law 5499
subst 5498 25 5 850 5500
subst 4605 5 25 5501 4607
= 5496 1
+ 51 42
s 25
s 1122
= 1 5506
= 5506 1
+ 42 51
+ 5 93
+ 5510 51
= 5511 1
+ 1 4634
= 5461 5240
spec 34 1 850
spec 33 51 5515
spec 5514 17 5516
+ 1 4956
+ 5 5249
= 5519 8
= 94 4845
spec 15 17 850
spec 5521 51 5522
refl 5518
law 5524
subst 5520 4956 4634 5523 5525
+ 5510 1
= 5527 5467
spec 22 17 4856
spec 5528 51 5529
subst 5512 5518 5513 5526 5530
subst 5512 5513 5504 5517 5531
s 42
= 1 5511
+ 42 0
s 5535
+ 5510 0
s 5537
= 5538 125
add0 42
law 5540
refl 5536
law 5542
subst 5539 5535 42 5541 5543
addS 42 0
law 5545
subst 5512 5536 5533 5544 5546
refl 5509
law 5548
subst 5534 5509 5533 5547 5549
= 5506 125
spec 5521 1 5522
refl 5505
law 5553
subst 5551 25 42 5552 5554
subst 5508 5533 5509 5550 5555
subst 5508 5509 5504 5532 5556
subst 5507 5505 5504 5557 5554
+ 528 5
= 5559 1
+ 51 1122
= 5561 4503
refl 5450
law 5563
subst 5562 25 42 5552 5564
= 5233 5198
spec 5242 17 5243
spec 5566 1 5567
subst 5560 5450 5504 5565 5568
= 5496 13
= 264 1
= 1 5249
= 5249 1
= 5254 125
refl 4961
law 5575
subst 5574 3180 17 5288 5576
addS 17 0
law 5578
subst 5573 4961 108 5577 5579
refl 4956
law 5581
subst 5572 4956 108 5580 5582
subst 5571 4956 4634 5523 5583
refl 109
law 5585
subst 5570 108 4634 5584 5586
subst 5503 5449 5504 5569 5587
subst 5503 5504 5505 5558 5588
subst 5497 25 5 5502 5589
mp 110 5495 5590
intro 5591
mp 5494 850 5592
intro 5593
gen 5594
mp 88 850 5595
intro 5596
dne 5597
intro 5598
gen 5599
gen 5600
mp 116 5490 5601
intro 5602
= 796 93
imp 5604 80
all 5605
imp 5606 80
= 5035 17
spec 5605 8 850
+ 182 18
= 5610 1
= 1 833
refl 94
law 5613
subst 5612 94 17 850 5614
subst 5180 17 94 5615 5187
= 5610 13
= 1 183
= 1 802
refl 833
law 5620
subst 5619 833 93 850 5621
refl 93
law 5623
subst 5618 93 833 5622 5624
+ 1 4847
+ 833 1
+ 802 5
= 1 5628
= 5628 1
+ 4847 1
+ 17 182
+ 5632 5
= 5633 1
+ 5 4871
spec 5469 1 5470
spec 32 183 5636
+ 182 5
+ 17 5638
= 5639 25
+ 1 182
= 796 5641
spec 15 183 850
spec 5642 1 5643
refl 5036
law 5645
subst 5640 4697 4871 5644 5646
+ 5632 1
+ 17 796
= 5648 5649
+ 1122 1
= 5651 5466
all 5652
spec 23 5 850
spec 5653 183 5654
spec 5650 1 5655
subst 5634 5036 5635 5647 5656
subst 5634 5635 5626 5637 5657
= 5628 13
spec 5642 5 5643
refl 5627
law 5661
subst 5659 833 4847 5660 5662
subst 5630 5631 5626 5658 5663
subst 5629 5627 5626 5664 5662
+ 183 13
+ 5 17
+ 182 5667
= 5668 1
+ 1 833
+ 5 802
= 5671 8
refl 5670
law 5673
subst 5672 833 4847 5660 5674
+ 235 8
+ 5 859
= 5676 5677
all 5678
spec 34 183 850
spec 5679 1 5680
spec 5040 5 5681
subst 5669 5670 5626 5675 5682
= 5610 796
refl 5035
law 5685
subst 5684 8 13 5445 5686
subst 5611 5666 5626 5683 5687
subst 5611 5626 5627 5665 5688
subst 5617 833 93 5625 5689
subst 5611 94 17 5616 5690
mp 5608 5609 5691
intro 5692
mp 5607 850 5693
intro 5694
gen 5695
mp 97 850 5696
intro 5697
dne 5698
mp 4701 850 5699
intro 5700
gen 5701
mp 97 850 5702
intro 5703
dne 5704
intro 5705
intro 5706
gen 5707
gen 5708
gen 5709
mp 107 5603 5710
intro 5711
= 4959 1
spec 87 0 850
subst 3181 5 1 850 3189
mp 5713 5714 5715
intro 5716
intro 5717
gen 5718
gen 5719
mp 92 5712 5720
intro 5721
spec 81 1 850
spec 3 1 850
mp 3 5723 5724
intro 5725
gen 5726
mp 84 5722 5727
intro 5728
* 314 5
= 5730 1
* 1 18
* 5 314
= 5733 1
+ 4120 61
+ 4840 4777
= 5736 1
+ 67 61
+ 4876 4777
+ 4876 1
= 5739 5740
spec 63 1 850
spec 62 5 5742
refl 5738
law 5744
subst 5741 61 56 5743 5745
= 5736 4923
spec 62 17 5742
refl 5735
law 5749
subst 5747 4120 67 5748 5750
subst 5737 5738 74 5746 5751
* 5 94
+ 4840 56
= 5753 5754
spec 70 17 4932
spec 5755 5 5756
subst 5734 5735 74 5752 5757
* 314 1
* 1 314
= 5759 5760
spec 63 18 850
spec 5761 1 5762
subst 5731 5732 74 5758 5763
gen 5764
gen 5765
gen 5766
mp 78 5729 5767
intro 5768
* 17 5098
+ 66 157
= 5770 5771
imp 69 5772
all 5773
* 5 4800
* 5 0
+ 56 5776
= 5775 5777
ind 69
* 17 4959
= 5780 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5784 5785
* 17 0
= 1 5787
mul0 5
law 5789
refl 5776
law 5791
subst 5788 5776 0 5790 5792
refl 5783
law 5794
subst 5786 0 5776 5793 5795
= 1 5784
add0 56
law 5798
subst 5797 5783 56 5799 5795
subst 5782 5783 5777 5796 5800
= 5780 67
refl 5775
law 5803
subst 5802 4800 1 5217 5804
subst 5781 56 5777 5801 5805
mp 5778 5779 5806
* 93 5115
= 5808 1
* 17 9
* 93 5113
= 5811 1
+ 65 17
* 93 18
+ 5814 93
= 5815 1
+ 68 17
+ 186 4876
+ 5818 93
= 5819 1
+ 67 17
+ 66 5821
+ 4876 93
+ 186 5823
+ 186 1
= 5824 5825
mulS 17 1
law 5827
subst 4724 157 5821 5828 4610
refl 5822
law 5830
subst 5826 5821 157 5829 5831
+ 5818 1
+ 186 5740
= 5833 5834
+ 4115 5
+ 5836 1
+ 4115 8
= 5837 5838
all 5839
spec 23 66 850
spec 5840 67 5841
spec 5835 17 5842
subst 5820 5822 5771 5832 5843
= 5815 4845
refl 5813
law 5846
subst 5845 65 68 850 5847
subst 5816 5817 5771 5844 5848
mulS 17 8
law 5850
subst 5812 5813 5771 5849 5851
= 5808 4603
refl 5770
law 5854
subst 5853 5098 9 5118 5855
subst 5809 5810 5771 5852 5856
intro 5857
gen 5858
mp 5774 5807 5859
gen 5860
gen 5861
mp 72 5769 5862
intro 5863
* 125 5
= 158 5865
imp 62 5866
all 5867
* 1 0
= 5869 48
ind 62
= 5776 1
* 0 5
= 1 5873
spec 49 1 850
refl 48
law 5876
subst 5874 48 0 5875 5877
mul0 1
law 5879
subst 5872 0 48 5878 5880
mp 5870 5871 5881
= 4819 1
+ 56 5
+ 66 17
= 5885 1
+ 61 5
* 6 17
= 1 5888
spec 59 1 850
spec 58 5 5890
refl 5865
law 5892
subst 5889 5865 5887 5891 5893
= 5885 42
refl 5884
law 5896
subst 5895 56 61 850 5897
subst 5886 5887 5865 5894 5898
mulS 5 1
law 5900
subst 5883 5884 5865 5899 5901
intro 5902
gen 5903
mp 5868 5882 5904
gen 5905
mp 64 5864 5906
intro 5907
* 6 125
+ 158 125
= 5909 5910
imp 58 5911
all 5912
* 125 0
+ 5869 0
= 5914 5915
ind 58
* 6 0
= 5918 1
+ 5776 0
= 1 5920
add0 5869
law 5922
refl 5915
law 5924
subst 5921 5915 5869 5923 5925
= 1 5776
refl 5869
law 5928
subst 5927 5869 0 5880 5929
subst 4526 5869 5915 5926 5930
mul0 125
law 5932
subst 5919 0 5915 5931 5933
mp 5916 5917 5934
* 108 6
= 5936 1
+ 55 6
* 108 5
+ 5939 108
= 5940 1
+ 57 6
+ 66 5
+ 5943 108
= 5944 1
+ 57 5
s 5946
+ 5943 17
s 5948
= 5949 1
+ 5884 1
s 5951
+ 5885 5
s 5953
= 5954 1
+ 5884 125
+ 5885 6
= 5957 5419
= 1 4819
refl 158
law 5960
subst 5959 158 5884 5901 5961
refl 5956
law 5963
subst 5958 5884 158 5962 5964
= 1 5957
addS 5884 1
law 5967
subst 5966 5956 5952 5968 5964
subst 5955 5956 5910 5965 5969
= 5949 125
+ 5943 1
+ 5785 5
= 5972 5973
+ 186 5
+ 5975 1
+ 5825 5
= 5976 5977
all 5978
spec 29 56 850
spec 5979 1 5980
spec 5974 5 5981
refl 5947
law 5983
subst 5971 5946 5951 5982 5984
subst 5950 5952 5910 5970 5985
addS 57 5
law 5987
subst 5945 5947 5910 5986 5988
= 5940 5423
refl 5938
law 5991
subst 5990 55 57 850 5992
subst 5941 5942 5910 5989 5993
mulS 6 1
law 5995
subst 5937 5938 5910 5994 5996
intro 5997
gen 5998
mp 5913 5935 5999
gen 6000
mp 60 5908 6001
intro 6002
= 4921 1
+ 5869 1
+ 5776 5
= 6006 1
= 6006 13
refl 6005
law 6009
subst 6008 5869 0 5880 6010
subst 6007 2 1 5724 6011
mulS 1 0
law 6013
subst 6004 6005 1 6012 6014
gen 6015
mp 54 6003 6016
intro 6017
= 4577 0
imp 49 6019
all 6020
* 0 0
= 6022 0
ind 49
mul0 0
law 6025
mp 6023 6024 6026
= 4596 1
+ 48 0
+ 5873 0
= 6030 1
add0 48
law 6032
subst 6031 48 0 850 6033
mulS 0 1
law 6035
subst 6028 6029 0 6034 6036
intro 6037
gen 6038
mp 6021 6027 6039
mp 50 6018 6040
intro 6041
= 94 25
imp 6043 4735
= 4697 8
imp 6045 4585
all 6046
spec 40 17 850
spec 6047 5 6048
spec 6044 1 6049
= 1122 1
= 5510 1
spec 14 5 4671
subst 6052 13 8 6053 850
subst 6051 42 8 6054 5552
mp 36 6050 6055
intro 6056
gen 6057
gen 6058
gen 6059
mp 47 6042 6060
intro 6061
+ 17 125
= 6063 5098
imp 6064 37
imp 38 6065
all 6066
= 4959 4800
imp 6068 85
ind 38
subst 3181 4800 1 5217 850
subst 5154 4959 1 6071 5437
intro 6072
mp 6069 6070 6073
= 5505 9
inj 25 8
law 6076
+ 93 6
= 6078 1
subst 6079 5098 9 5118 850
= 1 6078
addS 17 1
law 6082
refl 6063
law 6084
subst 6081 6063 5505 6083 6085
subst 5508 6063 9 6080 6086
mp 6075 6077 6087
mp 36 850 6088
intro 6089
intro 6090
gen 6091
mp 6067 6074 6092
gen 6093
gen 6094
mp 41 6062 6095
intro 6096
+ 93 18
= 6098 1
+ 314 5
= 6100 1
+ 5667 1
+ 17 93
+ 6103 1
+ 17 94
= 6104 6105
spec 5653 17 5654
spec 6106 1 6107
= 6100 13
spec 5521 5 5522
refl 19
law 6111
subst 6109 18 5667 6110 6112
subst 6101 6102 31 6108 6113
= 1 6100
+ 93 25
= 889 6116
= 5627 5035
all 6118
spec 23 17 850
spec 6119 5 6120
spec 6117 1 6121
subst 6115 19 20 6122 6112
subst 6099 19 31 6114 6123
gen 6124
gen 6125
gen 6126
mp 35 6097 6127
intro 6128
+ 17 13
+ 1122 17
= 1 6131
spec 6119 1 6120
spec 5652 5 6133
refl 26
law 6135
subst 6132 26 6130 6134 6136
= 6098 94
refl 20
law 6139
subst 6138 8 13 5445 6140
subst 6099 6130 26 6137 6141
subst 6101 20 26 6142 6122
gen 6143
gen 6144
gen 6145
mp 30 6129 6146
intro 6147
+ 18 125
+ 17 5098
= 6149 6150
imp 21 6151
all 6152
+ 8 0
+ 5 4800
= 6154 6155
ind 21
+ 18 0
= 6158 1
= 18 25
= 1 4959
refl 4800
law 6162
subst 6161 4800 1 5217 6163
refl 8
law 6165
subst 6160 1 4800 6164 6166
add0 8
law 6168
subst 6159 8 6155 6167 6169
mp 6156 6157 6170
+ 314 6
= 6172 1
s 19
s 6100
= 6175 1
s 20
s 6098
= 6178 1
+ 17 9
+ 93 5113
= 6181 94
refl 6180
law 6183
subst 6182 9 5098 5121 6184
= 1 6181
addS 17 8
law 6187
subst 6186 6180 6177 6188 6184
subst 6179 6180 6150 6185 6189
= 6175 125
refl 6174
law 6192
subst 6191 19 20 850 6193
subst 6176 6177 6150 6190 6194
addS 18 1
law 6196
subst 6173 6174 6150 6195 6197
intro 6198
gen 6199
mp 6153 6171 6200
gen 6201
gen 6202
mp 24 6148 6203
intro 6204
+ 125 5
= 5098 6206
imp 14 6207
all 6208
= 4800 2
ind 14
= 1 3182
refl 2
law 6213
subst 6212 2 1 5724 6214
subst 5713 1 2 6215 5217
mp 6210 6211 6216
s 13
+ 6 17
= 1 6219
spec 11 1 850
spec 10 5 6221
refl 6206
law 6223
subst 6220 6206 6218 6222 6224
= 5113 125
refl 9
law 6227
subst 6226 8 13 850 6228
subst 5114 6218 6206 6225 6229
subst 5431 9 6206 6230 5118
intro 6231
gen 6232
mp 6209 6217 6233
gen 6234
mp 16 6205 6235
intro 6236
+ 6 125
s 5098
= 6238 6239
imp 10 6240
all 6241
+ 125 0
= 6243 5214
ind 10
+ 6 0
= 6246 1
subst 5385 1 4800 6164 5407
add0 125
law 6249
subst 6247 125 5214 6248 6250
mp 6244 6245 6251
+ 108 6
= 6253 1
s 7
s 5432
= 6256 1
s 9
s 5113
= 6259 125
refl 6258
law 6261
subst 6260 9 5098 5121 6262
= 6256 125
refl 6255
law 6265
subst 6264 7 9 850 6266
subst 6257 6258 6239 6263 6267
addS 6 1
law 6269
subst 6254 6255 6239 6268 6270
intro 6271
gen 6272
mp 6242 6252 6273
gen 6274
mp 12 6237 6275
intro 6276
+ 0 125
= 6278 125
imp 3 6279
all 6280
= 212 0
ind 3
add0 0
law 6284
mp 6282 6283 6285
+ 0 6
= 6287 1
s 2
s 3182
= 6290 125
refl 6289
law 6292
subst 6291 2 1 850 6293
addS 0 1
law 6295
subst 6288 6289 125 6294 6296
intro 6297
gen 6298
mp 6281 6286 6299
mp 4 6277 6300"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) = 0) → (((((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → False)) → False) → False)) → False))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n4) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n7) + n16) = n6) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ (n10 + n11)) + n16) = (n14 + n15)) → False)) → False)))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n16 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n16) = n2) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n5) + n16) = n4) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n6) + n16) = n7) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ (n10 + n15)) + n16) = (n11 + n14)) → False)) → False))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((n7 * n8) = 0) ∧ (((n9 * n10) = 0) ∧ (((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2)) → ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n4)) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n7) + n16) = n6)) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → (∃ n16 : Nat, (((Nat.succ (n10 + n11)) + n16) = (n14 + n15)))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n16) = n2)) → ((∃ n16 : Nat, (((Nat.succ n5) + n16) = n4)) → ((∃ n16 : Nat, (((Nat.succ n6) + n16) = n7)) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → (∃ n16 : Nat, (((Nat.succ (n10 + n15)) + n16) = (n11 + n14))))))))))))))))))))))))))))))) :=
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
