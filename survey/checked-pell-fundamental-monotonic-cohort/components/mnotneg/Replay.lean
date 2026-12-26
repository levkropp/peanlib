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
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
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
v n5
v n4
* 35 36
= 37 3
= 36 3
+ 32 3
* 40 40
+ 41 32
+ 3 3
* 43 43
+ 44 3
+ 42 45
* 46 46
+ 47 42
s 48
v n0
+ 49 50
v n1
* 32 52
s 53
= 51 54
bot
imp 55 56
all 57
imp 58 56
v n2
* 50 54
+ 61 48
= 60 62
imp 63 56
all 64
imp 65 56
imp 66 56
imp 59 67
imp 68 56
+ 10 35
* 70 70
+ 71 10
v n3
+ 36 73
* 74 74
+ 75 36
+ 72 76
* 77 77
+ 78 72
s 79
+ 80 50
s 6
* 82 52
s 83
= 81 84
imp 85 56
all 86
imp 87 56
* 50 84
+ 89 79
= 60 90
imp 91 56
all 92
imp 93 56
imp 94 56
imp 88 95
imp 96 56
s 73
+ 98 50
= 99 0
imp 100 56
all 101
imp 102 56
s 60
+ 104 50
* 98 36
s 106
= 105 107
imp 108 56
all 109
imp 110 56
* 50 107
+ 112 60
= 35 113
imp 114 56
all 115
imp 116 56
imp 117 56
imp 111 118
imp 119 56
s 52
+ 121 50
s 98
* 123 36
s 124
= 122 125
imp 126 56
all 127
imp 128 56
* 50 125
+ 130 52
= 35 131
imp 132 56
all 133
imp 134 56
imp 135 56
imp 129 136
imp 137 56
+ 9 10
* 139 139
+ 140 9
+ 35 36
* 142 142
+ 143 35
+ 141 144
* 145 145
+ 146 141
= 5 147
+ 73 60
* 149 149
+ 150 73
+ 52 50
* 152 152
+ 153 52
+ 151 154
* 155 155
+ 156 151
= 6 157
* 73 60
= 159 3
v n22
* 9 161
v n21
* 10 163
+ 162 164
v n24
v n20
* 35 167
v n19
* 36 169
+ 168 170
* 166 171
v n23
* 36 167
* 35 169
+ 174 175
* 173 176
+ 172 177
+ 165 178
+ 179 60
* 10 161
* 9 163
+ 181 182
* 173 171
* 166 176
+ 184 185
+ 183 186
+ 187 73
= 180 188
* 52 50
= 190 3
* 9 167
* 10 169
+ 192 193
* 35 161
* 36 163
+ 195 196
+ 194 197
+ 198 50
* 10 167
* 9 169
+ 200 201
* 36 161
* 35 163
+ 203 204
+ 202 205
+ 206 52
= 199 207
imp 208 56
imp 191 209
imp 210 56
imp 211 56
imp 189 212
imp 213 56
imp 214 56
imp 160 215
imp 216 56
imp 217 56
imp 158 218
imp 219 56
imp 220 56
imp 148 221
imp 222 56
imp 223 56
all 224
imp 225 56
imp 226 56
all 227
imp 228 56
imp 229 56
all 230
imp 231 56
imp 232 56
all 233
imp 234 56
imp 235 56
all 236
imp 237 56
imp 238 56
all 239
imp 240 56
imp 241 56
all 242
imp 243 56
imp 244 56
all 245
imp 246 56
imp 138 247
imp 120 248
imp 103 249
all 250
all 251
all 252
imp 253 56
imp 97 254
imp 255 56
imp 256 56
imp 69 257
imp 258 56
imp 259 56
all 260
imp 261 56
imp 262 56
all 263
imp 264 56
imp 39 265
= 35 3
+ 32 50
= 268 35
imp 269 56
all 270
imp 271 56
s 0
* 273 52
s 274
= 81 275
imp 276 56
all 277
imp 278 56
* 50 275
+ 280 79
= 60 281
imp 282 56
all 283
imp 284 56
imp 285 56
imp 279 286
imp 287 56
v n14
= 99 289
imp 290 56
all 291
imp 292 56
v n26
* 9 294
v n25
* 10 296
+ 295 297
v n28
* 35 166
* 36 173
+ 300 301
* 299 302
v n27
* 36 166
* 35 173
+ 305 306
* 304 307
+ 303 308
+ 298 309
+ 310 60
* 10 294
* 9 296
+ 312 313
* 304 302
* 299 307
+ 315 316
+ 314 317
+ 318 73
= 311 319
* 9 166
* 10 173
+ 321 322
* 35 294
* 36 296
+ 324 325
+ 323 326
+ 327 50
* 10 166
* 9 173
+ 329 330
* 36 294
* 35 296
+ 332 333
+ 331 334
+ 335 52
= 328 336
imp 337 56
imp 191 338
imp 339 56
imp 340 56
imp 320 341
imp 342 56
imp 343 56
imp 160 344
imp 345 56
imp 346 56
imp 158 347
imp 348 56
imp 349 56
imp 148 350
imp 351 56
imp 352 56
all 353
imp 354 56
imp 355 56
all 356
imp 357 56
imp 358 56
all 359
imp 360 56
imp 361 56
all 362
imp 363 56
imp 364 56
all 365
imp 366 56
imp 367 56
all 368
imp 369 56
imp 370 56
all 371
imp 372 56
imp 373 56
all 374
imp 375 56
imp 138 376
imp 120 377
imp 293 378
all 379
all 380
all 381
imp 382 56
imp 288 383
imp 384 56
imp 385 56
imp 69 386
imp 387 56
imp 388 56
all 389
imp 390 56
imp 391 56
all 392
imp 393 56
= 9 73
= 10 60
= 35 50
= 36 52
imp 398 56
imp 397 399
imp 400 56
imp 401 56
imp 396 402
imp 403 56
imp 404 56
imp 395 405
imp 406 56
imp 394 407
all 408
all 409
all 410
all 411
imp 272 412
imp 267 413
imp 414 56
imp 266 415
imp 416 56
s 5
+ 418 50
= 419 1
imp 420 56
all 421
imp 422 56
= 99 36
imp 424 56
all 425
imp 426 56
imp 423 427
imp 417 428
imp 38 429
imp 34 430
imp 12 431
imp 8 432
imp 4 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
v n17
v n16
* 447 448
= 449 3
v n15
* 451 289
= 452 3
v n13
v n12
* 454 455
= 456 3
* 451 451
* 289 289
+ 458 459
* 454 454
* 455 455
+ 461 462
* 448 463
* 455 454
+ 465 456
* 447 466
+ 464 467
+ 460 468
+ 469 3
* 289 451
+ 471 452
* 447 463
* 448 466
+ 473 474
+ 472 475
+ 476 32
= 470 477
+ 32 451
s 479
+ 480 50
= 481 448
imp 482 56
all 483
imp 484 56
s 454
+ 486 50
= 487 289
imp 488 56
all 489
imp 490 56
* 73 73
* 60 60
+ 492 493
* 52 52
* 50 50
+ 495 496
* 167 497
* 50 52
+ 499 190
* 163 500
+ 498 501
+ 494 502
+ 503 3
* 60 73
+ 505 159
* 163 497
* 167 500
+ 507 508
+ 506 509
+ 510 32
= 504 511
+ 32 73
s 513
+ 514 50
= 515 36
imp 516 56
all 517
imp 518 56
+ 167 169
+ 520 50
= 521 74
imp 522 56
all 523
imp 524 56
imp 519 525
imp 512 526
imp 191 527
imp 160 528
all 529
all 530
all 531
all 532
imp 533 56
imp 491 534
imp 535 56
imp 536 56
imp 485 537
imp 538 56
= 1 3
+ 1 5
* 541 541
+ 542 1
+ 6 9
* 544 544
+ 545 6
+ 543 546
* 547 547
+ 548 543
s 549
+ 550 50
s 289
* 552 52
s 553
= 551 554
imp 555 56
all 556
imp 557 56
* 50 554
+ 559 549
= 60 560
imp 561 56
all 562
imp 563 56
imp 564 56
imp 558 565
imp 566 56
= 99 447
imp 568 56
all 569
imp 570 56
* 9 299
* 10 304
+ 572 573
v n30
* 575 326
v n29
* 577 334
+ 576 578
+ 574 579
+ 580 60
* 10 299
* 9 304
+ 582 583
* 577 326
* 575 334
+ 585 586
+ 584 587
+ 588 73
= 581 589
* 35 299
* 36 304
+ 591 592
+ 298 593
+ 594 50
* 36 299
* 35 304
+ 596 597
+ 314 598
+ 599 52
= 595 600
imp 601 56
imp 191 602
imp 603 56
imp 604 56
imp 590 605
imp 606 56
imp 607 56
imp 160 608
imp 609 56
imp 610 56
imp 158 611
imp 612 56
imp 613 56
imp 148 614
imp 615 56
imp 616 56
all 617
imp 618 56
imp 619 56
all 620
imp 621 56
imp 622 56
all 623
imp 624 56
imp 625 56
all 626
imp 627 56
imp 628 56
all 629
imp 630 56
imp 631 56
all 632
imp 633 56
imp 634 56
all 635
imp 636 56
imp 637 56
all 638
imp 639 56
imp 138 640
imp 120 641
imp 571 642
all 643
all 644
all 645
imp 646 56
imp 567 647
imp 648 56
imp 649 56
imp 69 650
imp 651 56
imp 652 56
all 653
imp 654 56
imp 655 56
all 656
imp 657 56
imp 540 658
= 0 3
= 268 0
imp 661 56
all 662
imp 663 56
s 447
* 665 52
s 666
= 81 667
imp 668 56
all 669
imp 670 56
* 50 667
+ 672 79
= 60 673
imp 674 56
all 675
imp 676 56
imp 677 56
imp 671 678
imp 679 56
= 99 167
imp 681 56
all 682
imp 683 56
v n32
* 9 685
v n31
* 10 687
+ 686 688
v n34
* 35 575
* 36 577
+ 691 692
* 690 693
v n33
* 36 575
* 35 577
+ 696 697
* 695 698
+ 694 699
+ 689 700
+ 701 60
* 10 685
* 9 687
+ 703 704
* 695 693
* 690 698
+ 706 707
+ 705 708
+ 709 73
= 702 710
* 9 575
* 10 577
+ 712 713
* 35 685
* 36 687
+ 715 716
+ 714 717
+ 718 50
* 10 575
* 9 577
+ 720 721
* 36 685
* 35 687
+ 723 724
+ 722 725
+ 726 52
= 719 727
imp 728 56
imp 191 729
imp 730 56
imp 731 56
imp 711 732
imp 733 56
imp 734 56
imp 160 735
imp 736 56
imp 737 56
imp 158 738
imp 739 56
imp 740 56
imp 148 741
imp 742 56
imp 743 56
all 744
imp 745 56
imp 746 56
all 747
imp 748 56
imp 749 56
all 750
imp 751 56
imp 752 56
all 753
imp 754 56
imp 755 56
all 756
imp 757 56
imp 758 56
all 759
imp 760 56
imp 761 56
all 762
imp 763 56
imp 764 56
all 765
imp 766 56
imp 138 767
imp 120 768
imp 684 769
all 770
all 771
all 772
imp 773 56
imp 680 774
imp 775 56
imp 776 56
imp 69 777
imp 778 56
imp 779 56
all 780
imp 781 56
imp 782 56
all 783
imp 784 56
= 0 73
= 1 60
= 5 50
= 6 52
imp 789 56
imp 788 790
imp 791 56
imp 792 56
imp 787 793
imp 794 56
imp 795 56
imp 786 796
imp 797 56
imp 785 798
all 799
all 800
all 801
all 802
imp 664 803
imp 660 804
imp 805 56
imp 659 806
imp 807 56
= 6 3
s 455
* 810 52
s 811
= 81 812
imp 813 56
all 814
imp 815 56
* 50 812
+ 817 79
= 60 818
imp 819 56
all 820
imp 821 56
imp 822 56
imp 816 823
imp 824 56
= 99 451
imp 826 56
all 827
imp 828 56
imp 829 642
all 830
all 831
all 832
imp 833 56
imp 825 834
imp 835 56
imp 836 56
imp 69 837
imp 838 56
imp 839 56
all 840
imp 841 56
imp 842 56
all 843
imp 844 56
imp 809 845
= 5 3
= 268 5
imp 848 56
all 849
imp 850 56
s 451
* 852 52
s 853
= 81 854
imp 855 56
all 856
imp 857 56
* 50 854
+ 859 79
= 60 860
imp 861 56
all 862
imp 863 56
imp 864 56
imp 858 865
imp 866 56
v n18
= 99 868
imp 869 56
all 870
imp 871 56
imp 872 769
all 873
all 874
all 875
imp 876 56
imp 867 877
imp 878 56
imp 879 56
imp 69 880
imp 881 56
imp 882 56
all 883
imp 884 56
imp 885 56
all 886
imp 887 56
imp 888 407
all 889
all 890
all 891
all 892
imp 851 893
imp 847 894
imp 895 56
imp 846 896
imp 897 56
= 9 60
= 10 73
imp 900 402
imp 901 56
imp 902 56
imp 899 903
imp 904 56
imp 905 56
imp 898 906
imp 808 907
imp 8 908
imp 4 909
imp 539 910
imp 478 911
imp 457 912
imp 453 913
imp 450 914
all 915
all 916
all 917
all 918
all 919
all 920
all 921
all 922
all 923
all 924
all 925
all 926
all 927
all 928
all 929
all 930
all 931
all 932
imp 446 933"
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
= 8 6
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
s 17
+ 72 1
= 73 6
imp 74 44
all 75
imp 76 44
imp 53 77
all 78
all 79
= 7 5
imp 81 44
all 82
imp 83 44
imp 84 44
all 85
s 0
+ 87 5
s 88
+ 89 1
= 90 17
imp 91 44
all 92
imp 93 44
= 7 17
imp 95 44
all 96
imp 97 44
imp 94 98
all 99
all 100
v n11
v n10
* 102 103
= 104 0
v n9
v n8
* 106 107
= 108 0
v n7
v n6
* 110 111
= 112 0
* 106 106
* 107 107
+ 114 115
* 110 110
* 111 111
+ 117 118
* 103 119
* 111 110
+ 121 112
* 102 122
+ 120 123
+ 116 124
+ 125 0
* 107 106
+ 127 108
* 102 119
* 103 122
+ 129 130
+ 128 131
+ 132 87
= 126 133
v n5
v n4
* 135 136
= 137 0
= 136 0
+ 87 0
* 140 140
+ 141 87
+ 0 0
* 143 143
+ 144 0
+ 142 145
* 146 146
+ 147 142
s 148
+ 149 1
* 87 5
s 151
= 150 152
imp 153 44
all 154
imp 155 44
* 1 152
+ 157 148
= 17 158
imp 159 44
all 160
imp 161 44
imp 162 44
imp 156 163
imp 164 44
+ 111 135
* 166 166
+ 167 111
+ 136 57
* 169 169
+ 170 136
+ 168 171
* 172 172
+ 173 168
s 174
+ 175 1
s 107
* 177 5
s 178
= 176 179
imp 180 44
all 181
imp 182 44
* 1 179
+ 184 174
= 17 185
imp 186 44
all 187
imp 188 44
imp 189 44
imp 183 190
imp 191 44
s 57
+ 193 1
= 194 102
imp 195 44
all 196
imp 197 44
* 193 136
s 199
= 73 200
imp 201 44
all 202
imp 203 44
* 1 200
+ 205 17
= 135 206
imp 207 44
all 208
imp 209 44
imp 210 44
imp 204 211
imp 212 44
s 193
* 214 136
s 215
= 7 216
imp 217 44
all 218
imp 219 44
* 1 216
+ 221 5
= 135 222
imp 223 44
all 224
imp 225 44
imp 226 44
imp 220 227
imp 228 44
+ 110 111
* 230 230
+ 231 110
+ 135 136
* 233 233
+ 234 135
+ 232 235
* 236 236
+ 237 232
= 106 238
+ 57 17
* 240 240
+ 241 57
* 8 8
+ 243 5
+ 242 244
* 245 245
+ 246 242
= 107 247
* 57 17
= 249 0
v n22
* 110 251
v n21
* 111 253
+ 252 254
v n24
v n20
* 135 257
v n19
* 136 259
+ 258 260
* 256 261
v n23
* 136 257
* 135 259
+ 264 265
* 263 266
+ 262 267
+ 255 268
+ 269 17
* 111 251
* 110 253
+ 271 272
* 263 261
* 256 266
+ 274 275
+ 273 276
+ 277 57
= 270 278
* 5 1
= 280 0
* 110 257
* 111 259
+ 282 283
* 135 251
* 136 253
+ 285 286
+ 284 287
+ 288 1
* 111 257
* 110 259
+ 290 291
* 136 251
* 135 253
+ 293 294
+ 292 295
+ 296 5
= 289 297
imp 298 44
imp 281 299
imp 300 44
imp 301 44
imp 279 302
imp 303 44
imp 304 44
imp 250 305
imp 306 44
imp 307 44
imp 248 308
imp 309 44
imp 310 44
imp 239 311
imp 312 44
imp 313 44
all 314
imp 315 44
imp 316 44
all 317
imp 318 44
imp 319 44
all 320
imp 321 44
imp 322 44
all 323
imp 324 44
imp 325 44
all 326
imp 327 44
imp 328 44
all 329
imp 330 44
imp 331 44
all 332
imp 333 44
imp 334 44
all 335
imp 336 44
imp 229 337
imp 213 338
imp 198 339
all 340
all 341
all 342
imp 343 44
imp 192 344
imp 345 44
imp 346 44
imp 165 347
imp 348 44
imp 349 44
all 350
imp 351 44
imp 352 44
all 353
imp 354 44
imp 139 355
= 135 0
+ 87 1
= 358 135
imp 359 44
all 360
imp 361 44
s 102
* 363 5
s 364
= 176 365
imp 366 44
all 367
imp 368 44
* 1 365
+ 370 174
= 17 371
imp 372 44
all 373
imp 374 44
imp 375 44
imp 369 376
imp 377 44
v n14
= 194 379
imp 380 44
all 381
imp 382 44
v n26
* 110 384
v n25
* 111 386
+ 385 387
v n28
* 135 256
* 136 263
+ 390 391
* 389 392
v n27
* 136 256
* 135 263
+ 395 396
* 394 397
+ 393 398
+ 388 399
+ 400 17
* 111 384
* 110 386
+ 402 403
* 394 392
* 389 397
+ 405 406
+ 404 407
+ 408 57
= 401 409
* 110 256
* 111 263
+ 411 412
* 135 384
* 136 386
+ 414 415
+ 413 416
+ 417 1
* 111 256
* 110 263
+ 419 420
* 136 384
* 135 386
+ 422 423
+ 421 424
+ 425 5
= 418 426
imp 427 44
imp 281 428
imp 429 44
imp 430 44
imp 410 431
imp 432 44
imp 433 44
imp 250 434
imp 435 44
imp 436 44
imp 248 437
imp 438 44
imp 439 44
imp 239 440
imp 441 44
imp 442 44
all 443
imp 444 44
imp 445 44
all 446
imp 447 44
imp 448 44
all 449
imp 450 44
imp 451 44
all 452
imp 453 44
imp 454 44
all 455
imp 456 44
imp 457 44
all 458
imp 459 44
imp 460 44
all 461
imp 462 44
imp 463 44
all 464
imp 465 44
imp 229 466
imp 213 467
imp 383 468
all 469
all 470
all 471
imp 472 44
imp 378 473
imp 474 44
imp 475 44
imp 165 476
imp 477 44
imp 478 44
all 479
imp 480 44
imp 481 44
all 482
imp 483 44
= 110 57
= 111 17
= 135 1
= 136 5
imp 488 44
imp 487 489
imp 490 44
imp 491 44
imp 486 492
imp 493 44
imp 494 44
imp 485 495
imp 496 44
imp 484 497
all 498
all 499
all 500
all 501
imp 362 502
imp 357 503
imp 504 44
imp 356 505
imp 506 44
s 106
+ 508 1
= 509 103
imp 510 44
all 511
imp 512 44
= 194 136
imp 514 44
all 515
imp 516 44
imp 513 517
imp 507 518
imp 138 519
imp 134 520
imp 113 521
imp 109 522
imp 105 523
all 524
all 525
all 526
all 527
all 528
all 529
all 530
all 531
all 532
all 533
all 534
all 535
imp 536 536
v n15
+ 87 538
s 539
+ 540 1
v n16
= 541 542
imp 543 44
all 544
imp 545 44
v n13
s 547
+ 548 1
= 549 379
imp 550 44
all 551
imp 552 44
* 57 57
* 17 17
+ 554 555
* 5 5
* 1 1
+ 557 558
* 257 559
* 1 5
+ 561 280
* 253 562
+ 560 563
+ 556 564
+ 565 0
* 17 57
+ 567 249
* 253 559
* 257 562
+ 569 570
+ 568 571
+ 572 87
= 566 573
+ 87 57
s 575
+ 576 1
= 577 136
imp 578 44
all 579
imp 580 44
+ 257 259
+ 582 1
= 583 169
imp 584 44
all 585
imp 586 44
imp 581 587
imp 574 588
imp 281 589
imp 250 590
all 591
all 592
all 593
all 594
imp 595 44
imp 553 596
imp 597 44
imp 598 44
imp 546 599
imp 600 44
s 538
+ 602 1
= 603 542
imp 604 44
all 605
imp 606 44
= 110 17
= 111 57
imp 609 492
imp 610 44
imp 611 44
imp 608 612
imp 613 44
s 110
+ 615 1
= 616 110
imp 617 44
all 618
imp 619 44
hyp
spec 85 111 621
+ 107 1
= 623 110
imp 624 44
all 625
imp 626 44
= 616 107
imp 628 44
all 629
imp 630 44
+ 177 1
= 632 106
imp 633 44
all 634
imp 635 44
+ 106 1
= 637 5
imp 638 44
all 639
imp 640 44
= 632 5
imp 642 44
all 643
imp 644 44
imp 641 645
imp 636 646
= 509 17
imp 648 44
all 649
imp 650 44
= 509 5
imp 652 44
all 653
imp 654 44
imp 53 655
imp 651 656
all 657
s 111
spec 70 659 621
spec 658 110 660
spec 647 111 661
= 103 0
+ 103 106
* 664 664
+ 665 103
+ 107 110
* 667 667
+ 668 107
+ 666 669
* 670 670
+ 671 666
s 672
+ 673 1
s 379
* 675 5
s 676
= 674 677
imp 678 44
all 679
imp 680 44
* 1 677
+ 682 672
= 17 683
imp 684 44
all 685
imp 686 44
imp 687 44
imp 681 688
imp 689 44
v n17
= 194 691
imp 692 44
all 693
imp 694 44
* 110 389
* 111 394
+ 696 697
v n30
* 699 416
v n29
* 701 424
+ 700 702
+ 698 703
+ 704 17
* 111 389
* 110 394
+ 706 707
* 701 416
* 699 424
+ 709 710
+ 708 711
+ 712 57
= 705 713
* 135 389
* 136 394
+ 715 716
+ 388 717
+ 718 1
* 136 389
* 135 394
+ 720 721
+ 404 722
+ 723 5
= 719 724
imp 725 44
imp 281 726
imp 727 44
imp 728 44
imp 714 729
imp 730 44
imp 731 44
imp 250 732
imp 733 44
imp 734 44
imp 248 735
imp 736 44
imp 737 44
imp 239 738
imp 739 44
imp 740 44
all 741
imp 742 44
imp 743 44
all 744
imp 745 44
imp 746 44
all 747
imp 748 44
imp 749 44
all 750
imp 751 44
imp 752 44
all 753
imp 754 44
imp 755 44
all 756
imp 757 44
imp 758 44
all 759
imp 760 44
imp 761 44
all 762
imp 763 44
imp 229 764
imp 213 765
imp 695 766
all 767
all 768
all 769
imp 770 44
imp 690 771
imp 772 44
imp 773 44
imp 165 774
imp 775 44
imp 776 44
all 777
imp 778 44
imp 779 44
all 780
imp 781 44
imp 663 782
= 102 0
= 358 102
imp 785 44
all 786
imp 787 44
s 691
* 789 5
s 790
= 176 791
imp 792 44
all 793
imp 794 44
* 1 791
+ 796 174
= 17 797
imp 798 44
all 799
imp 800 44
imp 801 44
imp 795 802
imp 803 44
= 194 257
imp 805 44
all 806
imp 807 44
v n32
* 110 809
v n31
* 111 811
+ 810 812
v n34
* 135 699
* 136 701
+ 815 816
* 814 817
v n33
* 136 699
* 135 701
+ 820 821
* 819 822
+ 818 823
+ 813 824
+ 825 17
* 111 809
* 110 811
+ 827 828
* 819 817
* 814 822
+ 830 831
+ 829 832
+ 833 57
= 826 834
* 110 699
* 111 701
+ 836 837
* 135 809
* 136 811
+ 839 840
+ 838 841
+ 842 1
* 111 699
* 110 701
+ 844 845
* 136 809
* 135 811
+ 847 848
+ 846 849
+ 850 5
= 843 851
imp 852 44
imp 281 853
imp 854 44
imp 855 44
imp 835 856
imp 857 44
imp 858 44
imp 250 859
imp 860 44
imp 861 44
imp 248 862
imp 863 44
imp 864 44
imp 239 865
imp 866 44
imp 867 44
all 868
imp 869 44
imp 870 44
all 871
imp 872 44
imp 873 44
all 874
imp 875 44
imp 876 44
all 877
imp 878 44
imp 879 44
all 880
imp 881 44
imp 882 44
all 883
imp 884 44
imp 885 44
all 886
imp 887 44
imp 888 44
all 889
imp 890 44
imp 229 891
imp 213 892
imp 808 893
all 894
all 895
all 896
imp 897 44
imp 804 898
imp 899 44
imp 900 44
imp 165 901
imp 902 44
imp 903 44
all 904
imp 905 44
imp 906 44
all 907
imp 908 44
= 102 57
= 103 17
= 106 1
= 107 5
imp 913 44
imp 912 914
imp 915 44
imp 916 44
imp 911 917
imp 918 44
imp 919 44
imp 910 920
imp 921 44
imp 909 922
all 923
all 924
all 925
all 926
imp 788 927
imp 784 928
imp 929 44
imp 783 930
imp 931 44
* 538 538
* 379 379
+ 933 934
* 547 547
v n12
* 937 937
+ 936 938
* 542 939
* 937 547
* 547 937
+ 941 942
* 691 943
+ 940 944
+ 935 945
+ 946 0
* 379 538
* 538 379
+ 948 949
* 691 939
* 542 943
+ 951 952
+ 950 953
+ 954 87
= 947 955
= 942 0
= 949 0
* 691 542
= 959 0
v n18
* 961 691
= 962 0
* 542 538
= 964 0
* 379 547
= 966 0
* 542 542
+ 968 933
+ 934 936
* 691 970
* 547 379
+ 972 966
* 961 973
+ 971 974
+ 969 975
+ 976 0
* 538 542
+ 978 964
* 961 970
* 691 973
+ 980 981
+ 979 982
+ 983 87
= 977 984
* 937 102
= 986 0
+ 102 103
* 988 988
+ 989 102
+ 106 57
* 991 991
+ 992 106
+ 990 993
* 994 994
+ 995 990
s 996
+ 997 1
* 602 5
s 999
= 998 1000
imp 1001 44
all 1002
imp 1003 44
* 1 1000
+ 1005 996
= 17 1006
imp 1007 44
all 1008
imp 1009 44
imp 1010 44
imp 1004 1011
imp 1012 44
= 194 961
imp 1014 44
all 1015
imp 1016 44
+ 845 706
+ 721 422
* 811 1019
+ 716 414
* 699 1021
+ 1020 1022
+ 1018 1023
+ 1024 17
+ 837 696
* 699 1019
* 811 1021
+ 1027 1028
+ 1026 1029
+ 1030 57
= 1025 1031
+ 707 402
+ 821 720
+ 1033 1034
+ 1035 1
+ 697 385
+ 816 715
+ 1037 1038
+ 1039 5
= 1036 1040
imp 1041 44
imp 281 1042
imp 1043 44
imp 1044 44
imp 1032 1045
imp 1046 44
imp 1047 44
imp 250 1048
imp 1049 44
imp 1050 44
imp 248 1051
imp 1052 44
imp 1053 44
imp 239 1054
imp 1055 44
imp 1056 44
all 1057
imp 1058 44
imp 1059 44
all 1060
imp 1061 44
imp 1062 44
all 1063
imp 1064 44
imp 1065 44
all 1066
imp 1067 44
imp 1068 44
all 1069
imp 1070 44
imp 1071 44
all 1072
imp 1073 44
imp 1074 44
all 1075
imp 1076 44
imp 1077 44
all 1078
imp 1079 44
imp 229 1080
imp 213 1081
imp 1017 1082
all 1083
all 1084
all 1085
imp 1086 44
imp 1013 1087
imp 1088 44
imp 1089 44
imp 165 1090
imp 1091 44
imp 1092 44
all 1093
imp 1094 44
imp 1095 44
all 1096
imp 1097 44
imp 784 1098
= 937 0
= 358 937
imp 1101 44
all 1102
imp 1103 44
s 961
* 1105 5
s 1106
= 176 1107
imp 1108 44
all 1109
imp 1110 44
* 1 1107
+ 1112 174
= 17 1113
imp 1114 44
all 1115
imp 1116 44
imp 1117 44
imp 1111 1118
imp 1119 44
= 194 253
imp 1121 44
all 1122
imp 1123 44
* 110 819
+ 1125 827
v n35
+ 848 820
* 1127 1128
+ 840 815
* 814 1130
+ 1129 1131
+ 1126 1132
+ 1133 17
* 111 819
+ 1135 810
* 814 1128
* 1127 1130
+ 1137 1138
+ 1136 1139
+ 1140 57
= 1134 1141
+ 828 844
* 135 819
+ 1144 847
+ 1143 1145
+ 1146 1
+ 812 836
* 136 819
+ 1149 839
+ 1148 1150
+ 1151 5
= 1147 1152
imp 1153 44
imp 281 1154
imp 1155 44
imp 1156 44
imp 1142 1157
imp 1158 44
imp 1159 44
imp 250 1160
imp 1161 44
imp 1162 44
imp 248 1163
imp 1164 44
imp 1165 44
imp 239 1166
imp 1167 44
imp 1168 44
all 1169
imp 1170 44
imp 1171 44
all 1172
imp 1173 44
imp 1174 44
all 1175
imp 1176 44
imp 1177 44
all 1178
imp 1179 44
imp 1180 44
all 1181
imp 1182 44
imp 1183 44
all 1184
imp 1185 44
imp 1186 44
all 1187
imp 1188 44
imp 1189 44
all 1190
imp 1191 44
imp 229 1192
imp 213 1193
imp 1124 1194
all 1195
all 1196
all 1197
imp 1198 44
imp 1120 1199
imp 1200 44
imp 1201 44
imp 165 1202
imp 1203 44
imp 1204 44
all 1205
imp 1206 44
imp 1207 44
all 1208
imp 1209 44
= 937 57
= 102 17
= 103 1
imp 1213 489
imp 1214 44
imp 1215 44
imp 1212 1216
imp 1217 44
imp 1218 44
imp 1211 1219
imp 1220 44
imp 1210 1221
all 1222
all 1223
all 1224
all 1225
imp 1104 1226
imp 1100 1227
imp 1228 44
imp 1099 1229
imp 1230 44
s 542
+ 1232 1
= 1233 691
imp 1234 44
all 1235
imp 1236 44
imp 1237 636
imp 1231 1238
imp 987 1239
imp 985 1240
imp 967 1241
imp 965 1242
imp 963 1243
* 259 961
= 1245 0
* 691 691
+ 1247 968
* 961 935
* 259 950
+ 1249 1250
+ 1248 1251
+ 1252 0
* 542 691
+ 1254 959
* 259 935
* 961 950
+ 1256 1257
+ 1255 1258
+ 1259 87
= 1253 1260
+ 937 102
* 1262 1262
+ 1263 937
+ 1264 171
* 1265 1265
+ 1266 1264
s 1267
+ 1268 1
* 1232 5
s 1270
= 1269 1271
imp 1272 44
all 1273
imp 1274 44
* 1 1271
+ 1276 1267
= 17 1277
imp 1278 44
all 1279
imp 1280 44
imp 1281 44
imp 1275 1282
imp 1283 44
= 194 259
imp 1285 44
all 1286
imp 1287 44
* 809 717
* 811 722
+ 1289 1290
+ 838 1291
+ 1292 17
* 811 717
* 809 722
+ 1294 1295
+ 846 1296
+ 1297 57
= 1293 1298
+ 698 817
+ 1300 1
+ 708 822
+ 1302 5
= 1301 1303
imp 1304 44
imp 281 1305
imp 1306 44
imp 1307 44
imp 1299 1308
imp 1309 44
imp 1310 44
imp 250 1311
imp 1312 44
imp 1313 44
imp 248 1314
imp 1315 44
imp 1316 44
imp 239 1317
imp 1318 44
imp 1319 44
all 1320
imp 1321 44
imp 1322 44
all 1323
imp 1324 44
imp 1325 44
all 1326
imp 1327 44
imp 1328 44
all 1329
imp 1330 44
imp 1331 44
all 1332
imp 1333 44
imp 1334 44
all 1335
imp 1336 44
imp 1337 44
all 1338
imp 1339 44
imp 1340 44
all 1341
imp 1342 44
imp 229 1343
imp 213 1344
imp 1288 1345
all 1346
all 1347
all 1348
imp 1349 44
imp 1284 1350
imp 1351 44
imp 1352 44
imp 165 1353
imp 1354 44
imp 1355 44
all 1356
imp 1357 44
imp 1358 44
all 1359
imp 1360 44
imp 1100 1361
= 547 0
= 358 547
imp 1364 44
all 1365
imp 1366 44
s 259
* 1368 5
s 1369
= 176 1370
imp 1371 44
all 1372
imp 1373 44
* 1 1370
+ 1375 174
= 17 1376
imp 1377 44
all 1378
imp 1379 44
imp 1380 44
imp 1374 1381
imp 1382 44
= 194 251
imp 1384 44
all 1385
imp 1386 44
* 110 814
+ 1388 1135
v n36
* 1390 841
* 1127 849
+ 1391 1392
+ 1389 1393
+ 1394 17
* 111 814
+ 1396 1125
* 1127 841
* 1390 849
+ 1398 1399
+ 1397 1400
+ 1401 57
= 1395 1402
* 135 814
+ 1404 1149
+ 813 1405
+ 1406 1
* 136 814
+ 1408 1144
+ 829 1409
+ 1410 5
= 1407 1411
imp 1412 44
imp 281 1413
imp 1414 44
imp 1415 44
imp 1403 1416
imp 1417 44
imp 1418 44
imp 250 1419
imp 1420 44
imp 1421 44
imp 248 1422
imp 1423 44
imp 1424 44
imp 239 1425
imp 1426 44
imp 1427 44
all 1428
imp 1429 44
imp 1430 44
all 1431
imp 1432 44
imp 1433 44
all 1434
imp 1435 44
imp 1436 44
all 1437
imp 1438 44
imp 1439 44
all 1440
imp 1441 44
imp 1442 44
all 1443
imp 1444 44
imp 1445 44
all 1446
imp 1447 44
imp 1448 44
all 1449
imp 1450 44
imp 229 1451
imp 213 1452
imp 1387 1453
all 1454
all 1455
all 1456
imp 1457 44
imp 1383 1458
imp 1459 44
imp 1460 44
imp 165 1461
imp 1462 44
imp 1463 44
all 1464
imp 1465 44
imp 1466 44
all 1467
imp 1468 44
= 547 57
= 937 17
imp 1471 492
imp 1472 44
imp 1473 44
imp 1470 1474
imp 1475 44
imp 1469 1476
all 1477
all 1478
all 1479
all 1480
imp 1367 1481
imp 1363 1482
imp 1483 44
imp 1362 1484
imp 1485 44
+ 789 1
= 1487 961
imp 1488 44
all 1489
imp 1490 44
imp 1491 513
imp 1486 1492
imp 957 1493
imp 1261 1494
imp 958 1495
imp 960 1496
imp 1246 1497
all 1498
* 257 259
= 1500 0
* 961 961
+ 1502 1247
* 259 969
* 257 979
+ 1504 1505
+ 1503 1506
+ 1507 0
* 691 961
+ 1509 962
* 257 969
* 259 979
+ 1511 1512
+ 1510 1513
+ 1514 87
= 1508 1515
+ 547 135
* 1517 1517
+ 1518 547
+ 1519 171
* 1520 1520
+ 1521 1519
s 1522
+ 1523 1
= 1524 791
imp 1525 44
all 1526
imp 1527 44
+ 796 1522
= 17 1529
imp 1530 44
all 1531
imp 1532 44
imp 1533 44
imp 1528 1534
imp 1535 44
* 819 1034
* 809 1038
+ 1537 1538
+ 1143 1539
+ 1540 17
* 809 1034
* 819 1038
+ 1542 1543
+ 1148 1544
+ 1545 57
= 1541 1546
+ 1018 1128
+ 1548 1
+ 1026 1130
+ 1550 5
= 1549 1551
imp 1552 44
imp 281 1553
imp 1554 44
imp 1555 44
imp 1547 1556
imp 1557 44
imp 1558 44
imp 250 1559
imp 1560 44
imp 1561 44
imp 248 1562
imp 1563 44
imp 1564 44
imp 239 1565
imp 1566 44
imp 1567 44
all 1568
imp 1569 44
imp 1570 44
all 1571
imp 1572 44
imp 1573 44
all 1574
imp 1575 44
imp 1576 44
all 1577
imp 1578 44
imp 1579 44
all 1580
imp 1581 44
imp 1582 44
all 1583
imp 1584 44
imp 1585 44
all 1586
imp 1587 44
imp 1588 44
all 1589
imp 1590 44
imp 229 1591
imp 213 1592
imp 808 1593
all 1594
all 1595
all 1596
imp 1597 44
imp 1536 1598
imp 1599 44
imp 1600 44
imp 165 1601
imp 1602 44
imp 1603 44
all 1604
imp 1605 44
imp 1606 44
all 1607
imp 1608 44
imp 1363 1609
= 379 0
= 358 379
imp 1612 44
all 1613
imp 1614 44
s 257
* 1616 5
s 1617
= 176 1618
imp 1619 44
all 1620
imp 1621 44
* 1 1618
+ 1623 174
= 17 1624
imp 1625 44
all 1626
imp 1627 44
imp 1628 44
imp 1622 1629
imp 1630 44
= 194 263
imp 1632 44
all 1633
imp 1634 44
* 110 1127
+ 1636 1396
v n37
* 1638 1145
* 1390 1150
+ 1639 1640
+ 1637 1641
+ 1642 17
* 111 1127
+ 1644 1388
* 1390 1145
* 1638 1150
+ 1646 1647
+ 1645 1648
+ 1649 57
= 1643 1650
* 135 1127
+ 1652 1408
+ 1126 1653
+ 1654 1
* 136 1127
+ 1656 1404
+ 1136 1657
+ 1658 5
= 1655 1659
imp 1660 44
imp 281 1661
imp 1662 44
imp 1663 44
imp 1651 1664
imp 1665 44
imp 1666 44
imp 250 1667
imp 1668 44
imp 1669 44
imp 248 1670
imp 1671 44
imp 1672 44
imp 239 1673
imp 1674 44
imp 1675 44
all 1676
imp 1677 44
imp 1678 44
all 1679
imp 1680 44
imp 1681 44
all 1682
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
imp 229 1699
imp 213 1700
imp 1635 1701
all 1702
all 1703
all 1704
imp 1705 44
imp 1631 1706
imp 1707 44
imp 1708 44
imp 165 1709
imp 1710 44
imp 1711 44
all 1712
imp 1713 44
imp 1714 44
all 1715
imp 1716 44
= 379 57
imp 1718 495
imp 1719 44
imp 1717 1720
all 1721
all 1722
all 1723
all 1724
imp 1615 1725
imp 1611 1726
imp 1727 44
imp 1610 1728
imp 1729 44
+ 1105 1
= 1731 259
imp 1732 44
all 1733
imp 1734 44
imp 1735 198
imp 1730 1736
imp 967 1737
imp 1516 1738
imp 965 1739
imp 963 1740
imp 1501 1741
all 1742
all 1743
* 253 257
= 1745 0
* 259 259
+ 1747 1502
* 257 1248
* 253 1255
+ 1749 1750
+ 1748 1751
+ 1752 0
* 961 259
+ 1754 1245
* 253 1248
* 257 1255
+ 1756 1757
+ 1755 1758
+ 1759 87
= 1753 1760
imp 1124 893
all 1762
all 1763
all 1764
imp 1765 44
imp 1120 1766
imp 1767 44
imp 1768 44
imp 165 1769
imp 1770 44
imp 1771 44
all 1772
imp 1773 44
imp 1774 44
all 1775
imp 1776 44
imp 1611 1777
= 538 0
= 358 538
imp 1780 44
all 1781
imp 1782 44
s 253
* 1784 5
s 1785
= 176 1786
imp 1787 44
all 1788
imp 1789 44
* 1 1786
+ 1791 174
= 17 1792
imp 1793 44
all 1794
imp 1795 44
imp 1796 44
imp 1790 1797
imp 1798 44
= 194 256
imp 1800 44
all 1801
imp 1802 44
* 110 1390
+ 1804 1644
v n38
* 1806 1405
* 1638 1409
+ 1807 1808
+ 1805 1809
+ 1810 17
* 111 1390
+ 1812 1636
* 1638 1405
* 1806 1409
+ 1814 1815
+ 1813 1816
+ 1817 57
= 1811 1818
* 135 1390
+ 1820 1656
+ 1389 1821
+ 1822 1
* 136 1390
+ 1824 1652
+ 1397 1825
+ 1826 5
= 1823 1827
imp 1828 44
imp 281 1829
imp 1830 44
imp 1831 44
imp 1819 1832
imp 1833 44
imp 1834 44
imp 250 1835
imp 1836 44
imp 1837 44
imp 248 1838
imp 1839 44
imp 1840 44
imp 239 1841
imp 1842 44
imp 1843 44
all 1844
imp 1845 44
imp 1846 44
all 1847
imp 1848 44
imp 1849 44
all 1850
imp 1851 44
imp 1852 44
all 1853
imp 1854 44
imp 1855 44
all 1856
imp 1857 44
imp 1858 44
all 1859
imp 1860 44
imp 1861 44
all 1862
imp 1863 44
imp 1864 44
all 1865
imp 1866 44
imp 229 1867
imp 213 1868
imp 1803 1869
all 1870
all 1871
all 1872
imp 1873 44
imp 1799 1874
imp 1875 44
imp 1876 44
imp 165 1877
imp 1878 44
imp 1879 44
all 1880
imp 1881 44
imp 1882 44
all 1883
imp 1884 44
imp 1885 497
all 1886
all 1887
all 1888
all 1889
imp 1783 1890
imp 1779 1891
imp 1892 44
imp 1778 1893
imp 1894 44
+ 1368 1
= 1896 257
imp 1897 44
all 1898
imp 1899 44
imp 1900 517
imp 1895 1901
imp 958 1902
imp 1761 1903
imp 960 1904
imp 1246 1905
imp 1746 1906
all 1907
all 1908
all 1909
* 251 253
= 1911 0
* 257 257
+ 1913 1747
* 253 1503
* 251 1510
+ 1915 1916
+ 1914 1917
+ 1918 0
* 259 257
+ 1920 1500
* 251 1503
* 253 1510
+ 1922 1923
+ 1921 1924
+ 1925 87
= 1919 1926
* 542 136
= 1928 0
imp 1387 1194
all 1930
all 1931
all 1932
imp 1933 44
imp 1383 1934
imp 1935 44
imp 1936 44
imp 165 1937
imp 1938 44
imp 1939 44
all 1940
imp 1941 44
imp 1942 44
all 1943
imp 1944 44
imp 139 1945
= 542 0
* 110 1638
+ 1948 1812
v n39
* 1950 1653
* 1806 1657
+ 1951 1952
+ 1949 1953
+ 1954 17
* 111 1638
+ 1956 1804
* 1806 1653
* 1950 1657
+ 1958 1959
+ 1957 1960
+ 1961 57
= 1955 1962
* 135 1638
+ 1964 1824
+ 1637 1965
+ 1966 1
* 136 1638
+ 1968 1820
+ 1645 1969
+ 1970 5
= 1967 1971
imp 1972 44
imp 281 1973
imp 1974 44
imp 1975 44
imp 1963 1976
imp 1977 44
imp 1978 44
imp 250 1979
imp 1980 44
imp 1981 44
imp 248 1982
imp 1983 44
imp 1984 44
imp 239 1985
imp 1986 44
imp 1987 44
all 1988
imp 1989 44
imp 1990 44
all 1991
imp 1992 44
imp 1993 44
all 1994
imp 1995 44
imp 1996 44
all 1997
imp 1998 44
imp 1999 44
all 2000
imp 2001 44
imp 2002 44
all 2003
imp 2004 44
imp 2005 44
all 2006
imp 2007 44
imp 2008 44
all 2009
imp 2010 44
imp 229 2011
imp 213 2012
imp 383 2013
all 2014
all 2015
all 2016
imp 2017 44
imp 378 2018
imp 2019 44
imp 2020 44
imp 165 2021
imp 2022 44
imp 2023 44
all 2024
imp 2025 44
imp 2026 44
all 2027
imp 2028 44
imp 2029 497
all 2030
all 2031
all 2032
all 2033
imp 362 2034
imp 1947 2035
imp 2036 44
imp 1946 2037
imp 2038 44
+ 1616 1
= 2040 253
imp 2041 44
all 2042
imp 2043 44
imp 2044 517
imp 2039 2045
imp 1929 2046
imp 1927 2047
imp 963 2048
imp 1501 2049
imp 1912 2050
all 2051
all 2052
all 2053
all 2054
* 263 251
= 2056 0
* 253 253
+ 2058 1913
* 251 1748
* 263 1755
+ 2060 2061
+ 2059 2062
+ 2063 0
* 257 253
+ 2065 1745
* 263 1748
* 251 1755
+ 2067 2068
+ 2066 2069
+ 2070 87
= 2064 2071
imp 198 1453
all 2073
all 2074
all 2075
imp 2076 44
imp 192 2077
imp 2078 44
imp 2079 44
imp 165 2080
imp 2081 44
imp 2082 44
all 2083
imp 2084 44
imp 2085 44
all 2086
imp 2087 44
imp 139 2088
* 110 1806
+ 2090 1956
v n40
* 2092 1821
* 1950 1825
+ 2093 2094
+ 2091 2095
+ 2096 17
* 111 1806
+ 2098 1948
* 1950 1821
* 2092 1825
+ 2100 2101
+ 2099 2102
+ 2103 57
= 2097 2104
* 135 1806
+ 2106 1968
+ 1805 2107
+ 2108 1
* 136 1806
+ 2110 1964
+ 1813 2111
+ 2112 5
= 2109 2113
imp 2114 44
imp 281 2115
imp 2116 44
imp 2117 44
imp 2105 2118
imp 2119 44
imp 2120 44
imp 250 2121
imp 2122 44
imp 2123 44
imp 248 2124
imp 2125 44
imp 2126 44
imp 239 2127
imp 2128 44
imp 2129 44
all 2130
imp 2131 44
imp 2132 44
all 2133
imp 2134 44
imp 2135 44
all 2136
imp 2137 44
imp 2138 44
all 2139
imp 2140 44
imp 2141 44
all 2142
imp 2143 44
imp 2144 44
all 2145
imp 2146 44
imp 2147 44
all 2148
imp 2149 44
imp 2150 44
all 2151
imp 2152 44
imp 229 2153
imp 213 2154
imp 383 2155
all 2156
all 2157
all 2158
imp 2159 44
imp 378 2160
imp 2161 44
imp 2162 44
imp 165 2163
imp 2164 44
imp 2165 44
all 2166
imp 2167 44
imp 2168 44
all 2169
imp 2170 44
imp 2171 497
all 2172
all 2173
all 2174
all 2175
imp 362 2176
imp 357 2177
imp 2178 44
imp 2089 2179
imp 2180 44
+ 1784 1
= 2182 251
imp 2183 44
all 2184
imp 2185 44
imp 2186 517
imp 2181 2187
imp 138 2188
imp 2072 2189
imp 1246 2190
imp 1746 2191
imp 2057 2192
all 2193
all 2194
all 2195
all 2196
all 2197
* 256 263
= 2199 0
* 257 111
= 2201 0
* 251 251
+ 2203 2058
+ 1913 118
* 263 2205
+ 290 2201
* 256 2207
+ 2206 2208
+ 2204 2209
+ 2210 0
* 253 251
+ 2212 1911
* 256 2205
* 263 2207
+ 2214 2215
+ 2213 2216
+ 2217 87
= 2211 2218
+ 1144 260
* 1638 2220
+ 1149 265
* 1390 2222
+ 2221 2223
+ 1637 2224
+ 2225 17
* 1390 2220
* 1638 2222
+ 2227 2228
+ 1645 2229
+ 2230 57
= 2226 2231
+ 1125 283
+ 2233 1653
+ 2234 1
+ 1135 291
+ 2236 1657
+ 2237 5
= 2235 2238
imp 2239 44
imp 281 2240
imp 2241 44
imp 2242 44
imp 2232 2243
imp 2244 44
imp 2245 44
imp 250 2246
imp 2247 44
imp 2248 44
imp 248 2249
imp 2250 44
imp 2251 44
imp 239 2252
imp 2253 44
imp 2254 44
all 2255
imp 2256 44
imp 2257 44
all 2258
imp 2259 44
imp 2260 44
all 2261
imp 2262 44
imp 2263 44
all 2264
imp 2265 44
imp 2266 44
all 2267
imp 2268 44
imp 2269 44
all 2270
imp 2271 44
imp 2272 44
all 2273
imp 2274 44
imp 2275 44
all 2276
imp 2277 44
imp 229 2278
imp 213 2279
imp 198 2280
all 2281
all 2282
all 2283
imp 2284 44
imp 192 2285
imp 2286 44
imp 2287 44
imp 165 2288
imp 2289 44
imp 2290 44
all 2291
imp 2292 44
imp 2293 44
all 2294
imp 2295 44
imp 139 2296
* 110 1950
+ 2298 2098
v n41
+ 1964 391
* 2300 2301
+ 1968 396
* 2092 2303
+ 2302 2304
+ 2299 2305
+ 2306 17
* 111 1950
+ 2308 2090
* 2092 2301
* 2300 2303
+ 2310 2311
+ 2309 2312
+ 2313 57
= 2307 2314
+ 1948 412
* 135 1950
+ 2317 2110
+ 2316 2318
+ 2319 1
+ 1956 420
* 136 1950
+ 2322 2106
+ 2321 2323
+ 2324 5
= 2320 2325
imp 2326 44
imp 281 2327
imp 2328 44
imp 2329 44
imp 2315 2330
imp 2331 44
imp 2332 44
imp 250 2333
imp 2334 44
imp 2335 44
imp 248 2336
imp 2337 44
imp 2338 44
imp 239 2339
imp 2340 44
imp 2341 44
all 2342
imp 2343 44
imp 2344 44
all 2345
imp 2346 44
imp 2347 44
all 2348
imp 2349 44
imp 2350 44
all 2351
imp 2352 44
imp 2353 44
all 2354
imp 2355 44
imp 2356 44
all 2357
imp 2358 44
imp 2359 44
all 2360
imp 2361 44
imp 2362 44
all 2363
imp 2364 44
imp 229 2365
imp 213 2366
imp 383 2367
all 2368
all 2369
all 2370
imp 2371 44
imp 378 2372
imp 2373 44
imp 2374 44
imp 165 2375
imp 2376 44
imp 2377 44
all 2378
imp 2379 44
imp 2380 44
all 2381
imp 2382 44
imp 2383 497
all 2384
all 2385
all 2386
all 2387
imp 362 2388
imp 357 2389
imp 2390 44
imp 2297 2391
imp 2392 44
s 251
+ 2394 1
= 2395 263
imp 2396 44
all 2397
imp 2398 44
imp 2399 517
imp 2393 2400
imp 138 2401
imp 2219 2402
imp 2202 2403
imp 1912 2404
imp 2200 2405
all 2406
all 2407
all 2408
all 2409
all 2410
all 2411
* 386 256
= 2413 0
* 263 263
+ 2415 2203
* 256 119
* 386 122
+ 2417 2418
+ 2416 2419
+ 2420 0
* 251 263
+ 2422 2056
* 386 119
* 256 122
+ 2424 2425
+ 2423 2426
+ 2427 87
= 2421 2428
* 1806 261
* 1638 266
+ 2430 2431
+ 1805 2432
+ 2433 17
* 1638 261
* 1806 266
+ 2435 2436
+ 1813 2437
+ 2438 57
= 2434 2439
+ 284 1821
+ 2441 1
+ 292 1825
+ 2443 5
= 2442 2444
imp 2445 44
imp 281 2446
imp 2447 44
imp 2448 44
imp 2440 2449
imp 2450 44
imp 2451 44
imp 250 2452
imp 2453 44
imp 2454 44
imp 248 2455
imp 2456 44
imp 2457 44
imp 239 2458
imp 2459 44
imp 2460 44
all 2461
imp 2462 44
imp 2463 44
all 2464
imp 2465 44
imp 2466 44
all 2467
imp 2468 44
imp 2469 44
all 2470
imp 2471 44
imp 2472 44
all 2473
imp 2474 44
imp 2475 44
all 2476
imp 2477 44
imp 2478 44
all 2479
imp 2480 44
imp 2481 44
all 2482
imp 2483 44
imp 229 2484
imp 213 2485
imp 198 2486
all 2487
all 2488
all 2489
imp 2490 44
imp 192 2491
imp 2492 44
imp 2493 44
imp 165 2494
imp 2495 44
imp 2496 44
all 2497
imp 2498 44
imp 2499 44
all 2500
imp 2501 44
imp 139 2502
* 110 2092
+ 2504 2308
v n42
* 2506 392
* 2300 397
+ 2507 2508
+ 2505 2509
+ 2510 17
* 111 2092
+ 2512 2298
* 2300 392
* 2506 397
+ 2514 2515
+ 2513 2516
+ 2517 57
= 2511 2518
* 135 2092
+ 2520 2322
+ 413 2521
+ 2522 1
* 136 2092
+ 2524 2317
+ 421 2525
+ 2526 5
= 2523 2527
imp 2528 44
imp 281 2529
imp 2530 44
imp 2531 44
imp 2519 2532
imp 2533 44
imp 2534 44
imp 250 2535
imp 2536 44
imp 2537 44
imp 248 2538
imp 2539 44
imp 2540 44
imp 239 2541
imp 2542 44
imp 2543 44
all 2544
imp 2545 44
imp 2546 44
all 2547
imp 2548 44
imp 2549 44
all 2550
imp 2551 44
imp 2552 44
all 2553
imp 2554 44
imp 2555 44
all 2556
imp 2557 44
imp 2558 44
all 2559
imp 2560 44
imp 2561 44
all 2562
imp 2563 44
imp 2564 44
all 2565
imp 2566 44
imp 229 2567
imp 213 2568
imp 383 2569
all 2570
all 2571
all 2572
imp 2573 44
imp 378 2574
imp 2575 44
imp 2576 44
imp 165 2577
imp 2578 44
imp 2579 44
all 2580
imp 2581 44
imp 2582 44
all 2583
imp 2584 44
imp 2585 497
all 2586
all 2587
all 2588
all 2589
imp 362 2590
imp 357 2591
imp 2592 44
imp 2503 2593
imp 2594 44
s 263
+ 2596 1
= 2597 256
imp 2598 44
all 2599
imp 2600 44
imp 2601 517
imp 2595 2602
imp 138 2603
imp 2429 2604
imp 113 2605
imp 2057 2606
imp 2414 2607
all 2608
all 2609
all 2610
all 2611
all 2612
all 2613
all 2614
* 384 386
= 2616 0
* 256 107
= 2618 0
* 256 256
+ 2620 115
* 384 122
+ 2424 2622
+ 2621 2623
+ 2624 0
* 107 256
+ 2626 2618
* 384 119
+ 2628 2418
+ 2627 2629
+ 2630 87
= 2625 2631
+ 1948 254
* 1950 261
+ 2634 2436
+ 2633 2635
+ 2636 17
+ 1956 272
* 1950 266
+ 2430 2639
+ 2638 2640
+ 2641 57
= 2637 2642
+ 1964 286
+ 284 2644
+ 2645 1
+ 1968 294
+ 292 2647
+ 2648 5
= 2646 2649
imp 2650 44
imp 281 2651
imp 2652 44
imp 2653 44
imp 2643 2654
imp 2655 44
imp 2656 44
imp 250 2657
imp 2658 44
imp 2659 44
imp 248 2660
imp 2661 44
imp 2662 44
imp 239 2663
imp 2664 44
imp 2665 44
all 2666
imp 2667 44
imp 2668 44
all 2669
imp 2670 44
imp 2671 44
all 2672
imp 2673 44
imp 2674 44
all 2675
imp 2676 44
imp 2677 44
all 2678
imp 2679 44
imp 2680 44
all 2681
imp 2682 44
imp 2683 44
all 2684
imp 2685 44
imp 2686 44
all 2687
imp 2688 44
imp 229 2689
imp 213 2690
imp 198 2691
all 2692
all 2693
all 2694
imp 2695 44
imp 192 2696
imp 2697 44
imp 2698 44
imp 165 2699
imp 2700 44
imp 2701 44
all 2702
imp 2703 44
imp 2704 44
all 2705
imp 2706 44
imp 139 2707
* 110 2300
+ 2709 387
v n43
* 2711 392
+ 2712 2515
+ 2710 2713
+ 2714 17
* 111 2300
+ 2716 403
* 2711 397
+ 2507 2718
+ 2717 2719
+ 2720 57
= 2715 2721
* 135 2300
+ 2723 415
+ 413 2724
+ 2725 1
* 136 2300
+ 2727 423
+ 421 2728
+ 2729 5
= 2726 2730
imp 2731 44
imp 281 2732
imp 2733 44
imp 2734 44
imp 2722 2735
imp 2736 44
imp 2737 44
imp 250 2738
imp 2739 44
imp 2740 44
imp 248 2741
imp 2742 44
imp 2743 44
imp 239 2744
imp 2745 44
imp 2746 44
all 2747
imp 2748 44
imp 2749 44
all 2750
imp 2751 44
imp 2752 44
all 2753
imp 2754 44
imp 2755 44
all 2756
imp 2757 44
imp 2758 44
all 2759
imp 2760 44
imp 2761 44
all 2762
imp 2763 44
imp 2764 44
all 2765
imp 2766 44
imp 2767 44
all 2768
imp 2769 44
imp 229 2770
imp 213 2771
imp 383 2772
all 2773
all 2774
all 2775
imp 2776 44
imp 378 2777
imp 2778 44
imp 2779 44
imp 165 2780
imp 2781 44
imp 2782 44
all 2783
imp 2784 44
imp 2785 44
all 2786
imp 2787 44
imp 2788 497
all 2789
all 2790
all 2791
all 2792
imp 362 2793
imp 357 2794
imp 2795 44
imp 2708 2796
imp 2797 44
= 509 386
imp 2799 44
all 2800
imp 2801 44
imp 2802 517
imp 2798 2803
imp 138 2804
imp 2632 2805
imp 113 2806
imp 2619 2807
imp 2617 2808
all 2809
all 2810
all 2811
all 2812
all 2813
all 2814
all 2815
all 2816
* 394 384
= 2818 0
* 394 122
+ 2628 2820
+ 116 2821
+ 2822 0
* 394 119
+ 2824 2622
+ 128 2825
+ 2826 87
= 2823 2827
* 2092 261
+ 2829 2639
+ 255 2830
+ 2831 17
* 2092 266
+ 2634 2833
+ 273 2834
+ 2835 57
= 2832 2836
imp 2837 302
imp 2838 44
imp 2839 44
imp 250 2840
imp 2841 44
imp 2842 44
imp 248 2843
imp 2844 44
imp 2845 44
imp 239 2846
imp 2847 44
imp 2848 44
all 2849
imp 2850 44
imp 2851 44
all 2852
imp 2853 44
imp 2854 44
all 2855
imp 2856 44
imp 2857 44
all 2858
imp 2859 44
imp 2860 44
all 2861
imp 2862 44
imp 2863 44
all 2864
imp 2865 44
imp 2866 44
all 2867
imp 2868 44
imp 2869 44
all 2870
imp 2871 44
imp 229 2872
imp 213 2873
imp 198 2874
all 2875
all 2876
all 2877
imp 2878 44
imp 192 2879
imp 2880 44
imp 2881 44
imp 165 2882
imp 2883 44
imp 2884 44
all 2885
imp 2886 44
imp 2887 44
all 2888
imp 2889 44
imp 139 2890
v n44
* 2892 392
+ 2893 2718
+ 388 2894
+ 2895 17
* 2892 397
+ 2712 2897
+ 404 2898
+ 2899 57
= 2896 2900
imp 2901 431
imp 2902 44
imp 2903 44
imp 250 2904
imp 2905 44
imp 2906 44
imp 248 2907
imp 2908 44
imp 2909 44
imp 239 2910
imp 2911 44
imp 2912 44
all 2913
imp 2914 44
imp 2915 44
all 2916
imp 2917 44
imp 2918 44
all 2919
imp 2920 44
imp 2921 44
all 2922
imp 2923 44
imp 2924 44
all 2925
imp 2926 44
imp 2927 44
all 2928
imp 2929 44
imp 2930 44
all 2931
imp 2932 44
imp 2933 44
all 2934
imp 2935 44
imp 229 2936
imp 213 2937
imp 383 2938
all 2939
all 2940
all 2941
imp 2942 44
imp 378 2943
imp 2944 44
imp 2945 44
imp 165 2946
imp 2947 44
imp 2948 44
all 2949
imp 2950 44
imp 2951 44
all 2952
imp 2953 44
imp 2954 497
all 2955
all 2956
all 2957
all 2958
imp 362 2959
imp 357 2960
imp 2961 44
imp 2891 2962
imp 2963 44
imp 2964 518
imp 138 2965
imp 2828 2966
imp 113 2967
imp 109 2968
imp 2819 2969
all 2970
all 2971
all 2972
all 2973
all 2974
all 2975
all 2976
all 2977
all 2978
* 389 103
= 2980 0
* 389 122
+ 120 2982
+ 116 2983
+ 2984 0
* 389 119
+ 2986 130
+ 128 2987
+ 2988 87
= 2985 2989
* 2300 261
+ 2991 267
+ 255 2992
+ 2993 17
* 2300 266
+ 274 2995
+ 273 2996
+ 2997 57
= 2994 2998
imp 2999 302
imp 3000 44
imp 3001 44
imp 250 3002
imp 3003 44
imp 3004 44
imp 248 3005
imp 3006 44
imp 3007 44
imp 239 3008
imp 3009 44
imp 3010 44
all 3011
imp 3012 44
imp 3013 44
all 3014
imp 3015 44
imp 3016 44
all 3017
imp 3018 44
imp 3019 44
all 3020
imp 3021 44
imp 3022 44
all 3023
imp 3024 44
imp 3025 44
all 3026
imp 3027 44
imp 3028 44
all 3029
imp 3030 44
imp 3031 44
all 3032
imp 3033 44
imp 229 3034
imp 213 3035
imp 198 3036
all 3037
all 3038
all 3039
imp 3040 44
imp 192 3041
imp 3042 44
imp 3043 44
imp 165 3044
imp 3045 44
imp 3046 44
all 3047
imp 3048 44
imp 3049 44
all 3050
imp 3051 44
imp 139 3052
v n45
* 3054 392
+ 3055 398
+ 388 3056
+ 3057 17
* 3054 397
+ 405 3059
+ 404 3060
+ 3061 57
= 3058 3062
imp 3063 431
imp 3064 44
imp 3065 44
imp 250 3066
imp 3067 44
imp 3068 44
imp 248 3069
imp 3070 44
imp 3071 44
imp 239 3072
imp 3073 44
imp 3074 44
all 3075
imp 3076 44
imp 3077 44
all 3078
imp 3079 44
imp 3080 44
all 3081
imp 3082 44
imp 3083 44
all 3084
imp 3085 44
imp 3086 44
all 3087
imp 3088 44
imp 3089 44
all 3090
imp 3091 44
imp 3092 44
all 3093
imp 3094 44
imp 3095 44
all 3096
imp 3097 44
imp 229 3098
imp 213 3099
imp 383 3100
all 3101
all 3102
all 3103
imp 3104 44
imp 378 3105
imp 3106 44
imp 3107 44
imp 165 3108
imp 3109 44
imp 3110 44
all 3111
imp 3112 44
imp 3113 44
all 3114
imp 3115 44
imp 3116 497
all 3117
all 3118
all 3119
all 3120
imp 362 3121
imp 357 3122
imp 3123 44
imp 3053 3124
imp 3125 44
imp 3126 518
imp 138 3127
imp 2990 3128
imp 113 3129
imp 109 3130
imp 2981 3131
all 3132
all 3133
all 3134
all 3135
all 3136
all 3137
all 3138
all 3139
all 3140
all 3141
mp 536 621 621
spec 535 691 3143
spec 3142 542 3144
spec 2979 538 3145
spec 2817 379 3146
spec 2615 547 3147
spec 2412 937 3148
spec 2198 102 3149
spec 2055 103 3150
spec 1910 110 3151
spec 1744 111 3152
spec 1499 135 3153
spec 1244 136 3154
mp 960 3155 621
mp 958 3156 621
mp 957 3157 621
mp 956 3158 621
mp 105 3159 621
mp 932 3160 621
mp 607 3161 621
mp 631 662 3162
= 632 110
imp 3164 44
all 3165
imp 3166 44
= 623 177
imp 3168 44
all 3169
imp 3170 44
= 637 508
imp 3172 44
all 3173
imp 3174 44
imp 655 641
imp 3175 3176
+ 103 1
= 3178 17
imp 3179 44
all 3180
imp 3181 44
= 3178 5
imp 3183 44
all 3184
imp 3185 44
imp 53 3186
imp 3182 3187
all 3188
spec 70 110 621
spec 3189 615 3190
spec 3177 111 3191
spec 47 110 621
mp 3171 3192 3193
= 194 110
imp 3195 44
all 3196
imp 3197 44
= 632 193
imp 3199 44
all 3200
imp 3201 44
s 136
= 509 3203
imp 3204 44
all 3205
imp 3206 44
+ 3203 1
= 3208 5
imp 3209 44
all 3210
imp 3211 44
imp 3212 655
imp 3207 3213
s 103
+ 3215 1
= 3216 17
imp 3217 44
all 3218
imp 3219 44
= 3216 5
imp 3221 44
all 3222
imp 3223 44
imp 53 3224
imp 3220 3225
all 3226
spec 70 615 621
spec 3227 72 3228
spec 3214 111 3229
= 615 72
= 177 1
imp 3232 655
spec 55 615 621
spec 3233 72 3234
s 1
= 3236 193
= 1 107
refl 110
law 3239
subst 3238 110 17 621 3240
refl 72
law 3242
subst 3237 17 110 3241 3243
mp 3231 3235 3244
mp 3202 3230 3245
+ 136 1
= 3247 110
imp 3248 44
all 3249
imp 3250 44
= 3208 135
imp 3252 44
all 3253
imp 3254 44
+ 135 1
= 3256 5
imp 3257 44
all 3258
imp 3259 44
imp 3260 3212
imp 3255 3261
s 135
+ 3263 1
= 3264 17
imp 3265 44
all 3266
imp 3267 44
= 3264 5
imp 3269 44
all 3270
imp 3271 44
imp 53 3272
imp 3268 3273
all 3274
spec 70 72 621
spec 3275 57 3276
spec 3262 111 3277
= 107 0
s 937
* 3280 5
s 3281
= 176 3282
imp 3283 44
all 3284
imp 3285 44
* 1 3282
+ 3287 174
= 17 3288
imp 3289 44
all 3290
imp 3291 44
imp 3292 44
imp 3286 3293
imp 3294 44
= 194 538
imp 3296 44
all 3297
imp 3298 44
imp 3299 766
all 3300
all 3301
all 3302
imp 3303 44
imp 3295 3304
imp 3305 44
imp 3306 44
imp 165 3307
imp 3308 44
imp 3309 44
all 3310
imp 3311 44
imp 3312 44
all 3313
imp 3314 44
imp 3279 3315
= 106 0
= 358 106
imp 3318 44
all 3319
imp 3320 44
= 176 1000
imp 3322 44
all 3323
imp 3324 44
+ 1005 174
= 17 3326
imp 3327 44
all 3328
imp 3329 44
imp 3330 44
imp 3325 3331
imp 3332 44
imp 1017 893
all 3334
all 3335
all 3336
imp 3337 44
imp 3333 3338
imp 3339 44
imp 3340 44
imp 165 3341
imp 3342 44
imp 3343 44
all 3344
imp 3345 44
imp 3346 44
all 3347
imp 3348 44
imp 3349 497
all 3350
all 3351
all 3352
all 3353
imp 3321 3354
imp 3317 3355
imp 3356 44
imp 3316 3357
imp 3358 44
* 103 106
= 3360 0
+ 135 57
* 3362 3362
+ 3363 135
+ 232 3364
* 3365 3365
+ 3366 232
s 3367
+ 3368 1
* 548 5
s 3370
= 3369 3371
imp 3372 44
all 3373
imp 3374 44
* 1 3371
+ 3376 3367
= 17 3377
imp 3378 44
all 3379
imp 3380 44
imp 3381 44
imp 3375 3382
imp 3383 44
= 194 542
imp 3385 44
all 3386
imp 3387 44
imp 3388 1082
all 3389
all 3390
all 3391
imp 3392 44
imp 3384 3393
imp 3394 44
imp 3395 44
imp 165 3396
imp 3397 44
imp 3398 44
all 3399
imp 3400 44
imp 3401 44
all 3402
imp 3403 44
imp 3317 3404
= 358 103
imp 3406 44
all 3407
imp 3408 44
= 176 1271
imp 3410 44
all 3411
imp 3412 44
+ 1276 174
= 17 3414
imp 3415 44
all 3416
imp 3417 44
imp 3418 44
imp 3413 3419
imp 3420 44
imp 1288 1194
all 3422
all 3423
all 3424
imp 3425 44
imp 3421 3426
imp 3427 44
imp 3428 44
imp 165 3429
imp 3430 44
imp 3431 44
all 3432
imp 3433 44
imp 3434 44
all 3435
imp 3436 44
= 107 57
= 111 1
imp 3439 489
imp 3440 44
imp 3441 44
imp 608 3442
imp 3443 44
imp 3444 44
imp 3438 3445
imp 3446 44
imp 3437 3447
all 3448
all 3449
all 3450
all 3451
imp 3409 3452
imp 663 3453
imp 3454 44
imp 3405 3455
imp 3456 44
imp 1237 3255
imp 3457 3458
imp 3361 3459
imp 985 3460
imp 967 3461
imp 965 3462
imp 963 3463
+ 669 171
* 3465 3465
+ 3466 669
s 3467
+ 3468 1
= 3469 677
imp 3470 44
all 3471
imp 3472 44
+ 682 3467
= 17 3474
imp 3475 44
all 3476
imp 3477 44
imp 3478 44
imp 3473 3479
imp 3480 44
imp 695 1345
all 3482
all 3483
all 3484
imp 3485 44
imp 3481 3486
imp 3487 44
imp 3488 44
imp 165 3489
imp 3490 44
imp 3491 44
all 3492
imp 3493 44
imp 3494 44
all 3495
imp 3496 44
imp 663 3497
imp 808 1453
all 3499
all 3500
all 3501
imp 3502 44
imp 804 3503
imp 3504 44
imp 3505 44
imp 165 3506
imp 3507 44
imp 3508 44
all 3509
imp 3510 44
imp 3511 44
all 3512
imp 3513 44
= 106 57
= 107 17
imp 3516 492
imp 3517 44
imp 3518 44
imp 3515 3519
imp 3520 44
imp 3514 3521
all 3522
all 3523
all 3524
all 3525
imp 788 3526
imp 784 3527
imp 3528 44
imp 3498 3529
imp 3530 44
= 3264 111
imp 3532 44
all 3533
imp 3534 44
imp 1491 3535
imp 3531 3536
imp 105 3537
imp 1261 3538
imp 958 3539
imp 960 3540
imp 1246 3541
all 3542
+ 106 135
* 3544 3544
+ 3545 106
+ 3546 171
* 3547 3547
+ 3548 3546
s 3549
+ 3550 1
= 3551 1000
imp 3552 44
all 3553
imp 3554 44
+ 1005 3549
= 17 3556
imp 3557 44
all 3558
imp 3559 44
imp 3560 44
imp 3555 3561
imp 3562 44
imp 1017 1593
all 3564
all 3565
all 3566
imp 3567 44
imp 3563 3568
imp 3569 44
imp 3570 44
imp 165 3571
imp 3572 44
imp 3573 44
all 3574
imp 3575 44
imp 3576 44
all 3577
imp 3578 44
imp 784 3579
imp 1124 1701
all 3581
all 3582
all 3583
imp 3584 44
imp 1120 3585
imp 3586 44
imp 3587 44
imp 165 3588
imp 3589 44
imp 3590 44
all 3591
imp 3592 44
imp 3593 44
all 3594
imp 3595 44
= 103 57
imp 3597 495
imp 3598 44
imp 3596 3599
all 3600
all 3601
all 3602
all 3603
imp 1104 3604
imp 1100 3605
imp 3606 44
imp 3580 3607
imp 3608 44
imp 1735 3198
imp 3609 3610
imp 987 3611
imp 1516 3612
imp 965 3613
imp 963 3614
imp 1501 3615
all 3616
all 3617
imp 1288 893
all 3619
all 3620
all 3621
imp 3622 44
imp 3421 3623
imp 3624 44
imp 3625 44
imp 165 3626
imp 3627 44
imp 3628 44
all 3629
imp 3630 44
imp 3631 44
all 3632
imp 3633 44
imp 1100 3634
imp 1387 1869
all 3636
all 3637
all 3638
imp 3639 44
imp 1383 3640
imp 3641 44
imp 3642 44
imp 165 3643
imp 3644 44
imp 3645 44
all 3646
imp 3647 44
imp 3648 44
all 3649
imp 3650 44
imp 3651 497
all 3652
all 3653
all 3654
all 3655
imp 1367 3656
imp 1363 3657
imp 3658 44
imp 3635 3659
imp 3660 44
imp 3661 1901
imp 957 3662
imp 1761 3663
imp 960 3664
imp 1246 3665
imp 1746 3666
all 3667
all 3668
all 3669
* 379 136
= 3671 0
imp 808 1194
all 3673
all 3674
all 3675
imp 3676 44
imp 804 3677
imp 3678 44
imp 3679 44
imp 165 3680
imp 3681 44
imp 3682 44
all 3683
imp 3684 44
imp 3685 44
all 3686
imp 3687 44
imp 139 3688
imp 1611 2035
imp 3690 44
imp 3689 3691
imp 3692 44
imp 3693 2045
imp 3672 3694
imp 1927 3695
imp 963 3696
imp 1501 3697
imp 1912 3698
all 3699
all 3700
all 3701
all 3702
spec 2198 106 3149
spec 3703 107 3704
spec 3670 57 3705
spec 3618 17 3706
spec 3543 5 3707
spec 3464 1 3708
mp 960 3709 621
mp 958 3710 621
mp 957 3711 621
mp 956 3712 621
mp 109 3713 621
mp 3359 3714 621
mp 607 3715 621
mp 517 3278 3716
= 57 111
= 136 1
imp 3719 3260
spec 55 57 621
spec 3720 111 3721
= 1 110
refl 111
law 3724
subst 3723 111 57 621 3725
refl 57
law 3727
subst 3719 57 111 3726 3728
mp 3718 3722 3729
mp 3251 3717 3730
mp 3198 3246 3731
mp 3167 3194 3732
mp 627 3163 3733
mp 620 622 3734
intro 3735
dne 3736
intro 3737
mp 488 621 621
intro 3739
intro 3740
mp 490 621 3741
intro 3742
dne 3743
mp 488 3738 3744
intro 3745
mp 487 621 621
intro 3747
intro 3748
mp 490 621 3749
intro 3750
dne 3751
mp 487 3746 3752
intro 3753
mp 491 621 621
intro 3755
intro 3756
mp 610 621 3757
intro 3758
dne 3759
mp 491 3754 3760
intro 3761
mp 609 621 621
intro 3763
intro 3764
mp 610 621 3765
intro 3766
dne 3767
mp 609 3762 3768
intro 3769
mp 611 621 621
intro 3771
intro 3772
mp 613 621 3773
intro 3774
dne 3775
mp 611 3770 3776
intro 3777
mp 608 621 621
intro 3779
intro 3780
mp 613 621 3781
intro 3782
dne 3783
mp 608 3778 3784
intro 3785
mp 614 3786 621
intro 3787
= 90 691
imp 3789 44
all 3790
imp 3791 44
= 7 691
imp 3793 44
all 3794
imp 3795 44
imp 3792 3796
spec 100 538 621
spec 3797 379 3798
mp 546 3799 621
mp 607 3788 3800
intro 3801
mp 595 621 621
intro 3803
intro 3804
mp 597 621 3805
intro 3806
dne 3807
mp 595 3802 3808
intro 3809
mp 553 621 621
intro 3811
intro 3812
mp 597 621 3813
intro 3814
dne 3815
mp 553 3810 3816
intro 3817
mp 598 621 621
intro 3819
intro 3820
mp 600 621 3821
intro 3822
dne 3823
mp 598 3818 3824
intro 3825
mp 546 621 621
intro 3827
intro 3828
mp 600 621 3829
intro 3830
dne 3831
mp 546 3826 3832
intro 3833
mp 601 3834 621
intro 3835
intro 3836
intro 3837
intro 3838
intro 3839
intro 3840
intro 3841
intro 3842
intro 3843
intro 3844
gen 3845
gen 3846
gen 3847
gen 3848
gen 3849
gen 3850
gen 3851
gen 3852
gen 3853
gen 3854
gen 3855
gen 3856
gen 3857
gen 3858
gen 3859
gen 3860
gen 3861
gen 3862
intro 3863
intro 3864
intro 621
mp 537 3865 3866
intro 3867
= 7 89
imp 3869 44
all 3870
imp 3871 44
+ 87 17
s 3873
= 73 3874
imp 3875 44
all 3876
imp 3877 44
+ 3874 1
= 3879 5
imp 3880 44
all 3881
imp 3882 44
= 73 5
imp 3884 44
all 3885
imp 3886 44
imp 3883 3887
imp 3878 3888
= 194 17
imp 3890 44
all 3891
imp 3892 44
= 194 5
imp 3894 44
all 3895
imp 3896 44
imp 53 3897
imp 3893 3898
all 3899
s 358
spec 70 3236 621
spec 3900 3901 3902
spec 3889 5 3903
= 8 88
imp 3905 44
all 3906
imp 3907 44
spec 79 1 621
spec 78 358 3909
+ 1 87
= 3911 358
spec 3906 87 621
spec 15 1 621
spec 14 87 3914
mp 3912 3913 3915
intro 3916
mp 3908 3910 3917
mp 3872 3904 3918
mp 94 3919 621
intro 3920
gen 3921
gen 3922
mp 101 3868 3923
intro 3924
= 3236 0
nz 1
law 3927
+ 5 3236
+ 5 0
= 3929 3930
+ 1 6
+ 1 0
= 3932 3933
= 6 0
imp 3934 3935
+ 1 72
= 3937 13
= 72 5
imp 3938 3939
all 3940
spec 41 3236 621
spec 3941 0 3942
spec 3936 5 3943
+ 17 6
= 3945 1
+ 72 5
= 3947 1
+ 17 0
= 1 3949
add0 5
law 3951
refl 3930
law 3953
subst 3950 3930 5 3952 3954
subst 3948 5 3930 3955 621
+ 87 13
= 1 3947
+ 88 1
+ 3873 5
= 3960 1
+ 87 8
+ 87 18
= 3963 358
= 25 37
spec 15 5 621
spec 3965 1 3966
refl 3962
law 3968
subst 3964 8 13 3967 3969
+ 3873 1
+ 87 25
= 3971 3972
= 3959 3962
all 3974
spec 23 87 621
spec 3975 5 3976
spec 3973 1 3977
subst 3961 3962 3957 3970 3978
= 3947 13
= 72 1
+ 5 87
spec 3965 87 3966
+ 17 87
= 1 3984
= 3984 1
s 3930
s 3949
= 3988 3236
refl 3987
law 3990
subst 3989 3930 5 3952 3991
addS 5 0
law 3993
subst 3986 3987 6 3992 3994
refl 3982
law 3996
subst 3985 3982 6 3995 3997
subst 3981 3982 88 3983 3998
refl 7
law 4000
subst 3980 6 88 3999 4001
subst 3948 3959 3957 3979 4002
subst 3958 7 3957 4003 4001
+ 5 358
+ 17 88
= 4006 1
+ 17 358
= 4008 3972
+ 57 8
+ 5 58
= 4010 4011
all 4012
spec 29 5 621
spec 4013 87 4014
spec 4009 1 4015
subst 4007 3962 3957 3970 4016
= 3945 25
= 6 1
= 1 3982
= 3982 1
s 3933
= 3987 3236
add0 1
law 4024
refl 4022
law 4026
subst 4023 3933 1 4025 4027
addS 1 0
law 4029
subst 4021 4022 3236 4028 4030
refl 3911
law 4032
subst 4020 3911 3236 4031 4033
subst 4019 3911 358 3915 4034
refl 3929
law 4036
subst 4018 3236 358 4035 4037
subst 3946 4005 3957 4017 4038
subst 3946 3957 7 4004 4039
subst 3946 7 3930 3956 4040
mp 3931 3944 4041
mp 3926 3928 4042
mp 44 621 4043
intro 4044
gen 4045
mp 83 621 4046
intro 4047
dne 4048
intro 4049
gen 4050
mp 86 3925 4051
intro 4052
= 194 72
imp 4054 44
all 4055
imp 4056 44
spec 4055 1 621
+ 193 5
= 4059 3236
= 1 17
+ 57 5
= 1 4062
refl 25
law 4064
subst 4063 25 5 621 4065
refl 5
law 4067
subst 4061 5 25 4066 4068
= 4059 1
+ 87 37
s 25
s 4062
= 1 4073
= 4073 1
+ 37 87
+ 5 57
+ 4077 87
= 4078 1
+ 1 3873
= 4005 3962
spec 29 1 621
spec 28 87 4082
spec 4081 17 4083
+ 1 3984
+ 57 87
+ 5 4086
= 4087 8
+ 1 57
= 58 4089
spec 15 17 621
spec 4090 87 4091
refl 4085
law 4093
subst 4088 3984 3873 4092 4094
+ 4077 1
= 4096 4011
spec 23 1 621
spec 22 17 4098
spec 4097 87 4099
subst 4079 4085 4080 4095 4100
subst 4079 4080 4071 4084 4101
s 37
= 1 4078
+ 37 0
s 4105
+ 4077 0
s 4107
= 4108 3236
add0 37
law 4110
refl 4106
law 4112
subst 4109 4105 37 4111 4113
addS 37 0
law 4115
subst 4079 4106 4103 4114 4116
refl 4076
law 4118
subst 4104 4076 4103 4117 4119
= 4073 3236
spec 4090 1 4091
refl 4072
law 4123
subst 4121 25 37 4122 4124
subst 4075 4103 4076 4120 4125
subst 4075 4076 4071 4102 4126
subst 4074 4072 4071 4127 4124
+ 575 5
= 4129 1
+ 87 4062
= 4131 358
refl 3972
law 4133
subst 4132 25 37 4122 4134
+ 575 1
+ 87 58
= 4136 4137
spec 3975 17 3976
spec 4138 1 4139
subst 4130 3972 4071 4135 4140
= 4059 13
= 193 1
= 1 4086
= 4086 1
+ 57 0
s 4146
= 4147 3236
add0 17
law 4149
refl 3988
law 4151
subst 4148 3949 17 4150 4152
addS 17 0
law 4154
subst 4145 3988 72 4153 4155
refl 3984
law 4157
subst 4144 3984 72 4156 4158
subst 4143 3984 3873 4092 4159
refl 73
law 4161
subst 4142 72 3873 4160 4162
subst 4070 3971 4071 4141 4163
subst 4070 4071 4072 4128 4164
subst 4060 25 5 4069 4165
mp 74 4058 4166
intro 4167
mp 4057 621 4168
intro 4169
gen 4170
mp 52 621 4171
intro 4172
dne 4173
intro 4174
gen 4175
gen 4176
mp 80 4053 4177
intro 4178
= 3247 17
imp 4180 44
all 4181
imp 4182 44
= 3256 57
imp 4184 44
all 4185
imp 4186 44
+ 136 8
= 4188 17
spec 4185 8 621
+ 135 18
= 4191 1
= 1 57
+ 136 5
= 1 4194
refl 58
law 4196
subst 4195 58 17 621 4197
refl 17
law 4199
subst 4193 17 58 4198 4200
= 4191 13
= 1 136
+ 135 17
= 1 4204
refl 4194
law 4206
subst 4205 4194 57 621 4207
subst 4203 57 4194 4208 3728
+ 5 136
+ 1 4210
+ 4194 1
+ 4204 5
= 1 4213
= 4213 1
+ 4210 1
+ 17 135
+ 4217 5
= 4218 1
+ 1 136
+ 5 4220
spec 4013 1 4014
spec 27 136 4222
+ 5 3247
+ 135 5
+ 17 4225
= 4226 25
+ 1 135
= 3256 4228
spec 15 136 621
spec 4229 1 4230
refl 4224
law 4232
subst 4227 3247 4220 4231 4233
+ 4217 1
+ 17 3256
= 4235 4236
+ 4062 1
= 4238 4010
all 4239
spec 23 5 621
spec 4240 136 4241
spec 4237 1 4242
subst 4219 4224 4221 4234 4243
subst 4219 4221 4211 4223 4244
= 4213 13
spec 4229 5 4230
refl 4212
law 4248
subst 4246 4194 4210 4247 4249
subst 4215 4216 4211 4245 4250
subst 4214 4212 4211 4251 4249
+ 136 13
+ 5 17
+ 135 4254
= 4255 1
+ 1 4194
+ 5 4204
= 4258 8
refl 4257
law 4260
subst 4259 4194 4210 4247 4261
+ 135 8
+ 5 3256
= 4263 4264
+ 111 8
+ 111 1
+ 5 4267
= 4266 4268
all 4269
spec 29 136 621
spec 4270 1 4271
spec 4265 5 4272
subst 4256 4257 4211 4262 4273
= 4191 3256
refl 4188
law 4276
subst 4275 8 13 3967 4277
subst 4192 4253 4211 4274 4278
subst 4192 4211 4212 4252 4279
subst 4202 4194 57 4209 4280
subst 4192 58 17 4201 4281
mp 4189 4190 4282
intro 4283
mp 4187 621 4284
intro 4285
gen 4286
mp 61 621 4287
intro 4288
dne 4289
mp 4183 621 4290
intro 4291
gen 4292
mp 61 621 4293
intro 4294
dne 4295
intro 4296
intro 4297
gen 4298
gen 4299
gen 4300
mp 71 4179 4301
intro 4302
= 3930 1
spec 51 0 621
= 3949 1
subst 4306 5 1 621 3952
mp 4304 4305 4307
intro 4308
intro 4309
gen 4310
gen 4311
mp 56 4303 4312
intro 4313
= 3911 3236
spec 45 87 621
= 1 6
refl 3236
law 4318
subst 4317 3236 358 4035 4319
subst 4021 358 3236 4320 3915
mp 4315 4316 4321
intro 4322
gen 4323
mp 48 4314 4324
intro 4325
= 58 25
= 57 17
imp 4327 4328
= 3247 8
imp 4330 488
all 4331
spec 35 17 621
spec 4332 5 4333
spec 4329 1 4334
= 4062 1
= 4077 1
spec 14 5 3914
subst 4337 13 8 4338 621
subst 4336 37 8 4339 4122
mp 31 4335 4340
intro 4341
gen 4342
gen 4343
gen 4344
mp 42 4326 4345
intro 4346
+ 17 3236
= 4348 3929
imp 4349 32
imp 33 4350
all 4351
= 3930 3933
imp 4353 49
ind 33
= 17 1
subst 4306 3933 1 4025 621
subst 4356 3930 1 4357 3955
intro 4358
mp 4354 4355 4359
= 4072 9
inj 25 8
law 4362
+ 57 6
= 4364 1
addS 5 1
law 4366
subst 4365 3929 9 4367 621
= 1 4364
addS 17 1
law 4370
refl 4348
law 4372
subst 4369 4348 4072 4371 4373
subst 4075 4348 9 4368 4374
mp 4361 4363 4375
mp 31 621 4376
intro 4377
intro 4378
gen 4379
mp 4352 4360 4380
gen 4381
gen 4382
mp 36 4347 4383
intro 4384
+ 57 18
= 4386 1
+ 240 5
= 4388 1
+ 4254 1
+ 17 57
+ 4391 1
+ 17 58
= 4392 4393
spec 4240 17 4241
spec 4394 1 4395
= 4388 13
spec 4090 5 4091
refl 19
law 4399
subst 4397 18 4254 4398 4400
subst 4389 4390 26 4396 4401
= 1 4388
+ 240 1
+ 57 25
= 4404 4405
= 4212 4188
all 4407
spec 23 17 621
spec 4408 5 4409
spec 4406 1 4410
subst 4403 19 20 4411 4400
subst 4387 19 26 4402 4412
gen 4413
gen 4414
gen 4415
mp 30 4385 4416
intro 4417
+ 18 3236
+ 17 3929
= 4419 4420
imp 21 4421
all 4422
+ 8 0
+ 5 3933
= 4424 4425
ind 21
+ 18 0
= 4428 1
= 18 25
= 1 3930
refl 3933
law 4432
subst 4431 3933 1 4025 4433
refl 8
law 4435
subst 4430 1 3933 4434 4436
add0 8
law 4438
subst 4429 8 4425 4437 4439
mp 4426 4427 4440
+ 240 6
= 4442 1
s 19
s 4388
= 4445 1
s 20
s 4386
= 4448 1
+ 17 9
s 18
+ 57 4451
= 4452 58
= 1 3945
subst 4454 3929 9 4367 4037
refl 4450
law 4456
subst 4453 9 3929 4455 4457
= 1 4452
addS 17 8
law 4460
subst 4459 4450 4447 4461 4457
subst 4449 4450 4420 4458 4462
= 4445 3236
refl 4444
law 4465
subst 4464 19 20 621 4466
subst 4446 4447 4420 4463 4467
addS 18 1
law 4469
subst 4443 4444 4420 4468 4470
intro 4471
gen 4472
mp 4423 4441 4473
gen 4474
gen 4475
mp 24 4418 4476
intro 4477
+ 3236 5
= 3929 4479
imp 14 4480
all 4481
= 3933 2
ind 14
+ 0 5
= 1 4485
spec 3 1 621
refl 2
law 4488
subst 4486 2 1 4487 4489
subst 4304 1 2 4490 4025
mp 4483 4484 4491
= 4451 1
s 13
+ 6 17
= 1 4495
spec 11 1 621
spec 10 5 4497
refl 4479
law 4499
subst 4496 4479 4494 4498 4500
= 4451 3236
refl 9
law 4503
subst 4502 8 13 621 4504
subst 4493 4494 4479 4501 4505
subst 3946 9 4479 4506 4367
intro 4507
gen 4508
mp 4482 4492 4509
gen 4510
mp 16 4478 4511
intro 4512
+ 6 3236
s 3929
= 4514 4515
imp 10 4516
all 4517
+ 3236 0
= 4519 4022
ind 10
+ 6 0
= 4522 1
= 6 3236
subst 4524 1 3933 4434 4319
add0 3236
law 4526
subst 4523 3236 4022 4525 4527
mp 4520 4521 4528
+ 72 6
= 4530 1
s 7
s 3947
= 4533 1
s 9
s 4451
= 4536 3236
refl 4535
law 4538
subst 4537 9 3929 4455 4539
= 4533 3236
refl 4532
law 4542
subst 4541 7 9 621 4543
subst 4534 4535 4515 4540 4544
addS 6 1
law 4546
subst 4531 4532 4515 4545 4547
intro 4548
gen 4549
mp 4518 4529 4550
gen 4551
mp 12 4513 4552
intro 4553
+ 0 3236
= 4555 3236
imp 3 4556
all 4557
= 143 0
ind 3
add0 0
law 4561
mp 4559 4560 4562
+ 0 6
= 4564 1
s 2
s 4485
= 4567 3236
refl 4566
law 4569
subst 4568 2 1 621 4570
addS 0 1
law 4572
subst 4565 4566 3236 4571 4573
intro 4574
gen 4575
mp 4558 4563 4576
mp 4 4554 4577"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((n10 = n15) → ((((n11 = n14) → ((((n12 = n17) → ((n13 = n16) → False)) → False) → False)) → False) → False)) → False) → False))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ n3) + n12) = n2)) → (∃ n12 : Nat, (((Nat.succ n9) + n12) = n8))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → (((n10 = n15) ∧ ((n11 = n14) ∧ ((n12 = n17) ∧ (n13 = n16)))) → False))))))))))))))))))))))))))))) :=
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
