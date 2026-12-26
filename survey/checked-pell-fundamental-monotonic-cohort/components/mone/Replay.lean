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
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
s 254
* 255 14
s 256
= 46 257
imp 258 18
all 259
imp 260 18
* 12 257
+ 262 44
= 22 263
imp 264 18
all 265
imp 266 18
imp 267 18
imp 261 268
imp 269 18
v n10
s 271
= 60 272
imp 273 18
all 274
imp 275 18
* 101 137
+ 277 145
v n23
+ 168 138
* 279 280
+ 160 132
* 130 282
+ 281 283
+ 278 284
+ 285 22
* 32 137
+ 287 126
* 130 280
* 279 282
+ 289 290
+ 288 291
+ 292 38
= 286 293
+ 146 164
* 33 137
+ 296 167
+ 295 297
+ 298 12
+ 128 156
* 37 137
+ 301 159
+ 300 302
+ 303 14
= 299 304
imp 305 18
imp 155 306
imp 307 18
imp 308 18
imp 294 309
imp 310 18
imp 311 18
imp 124 312
imp 313 18
imp 314 18
imp 122 315
imp 316 18
imp 317 18
imp 111 318
imp 319 18
imp 320 18
all 321
imp 322 18
imp 323 18
all 324
imp 325 18
imp 326 18
all 327
imp 328 18
imp 329 18
all 330
imp 331 18
imp 332 18
all 333
imp 334 18
imp 335 18
all 336
imp 337 18
imp 338 18
all 339
imp 340 18
imp 341 18
all 342
imp 343 18
imp 99 344
imp 81 345
imp 276 346
all 347
all 348
all 349
imp 350 18
imp 270 351
imp 352 18
imp 353 18
imp 31 354
imp 355 18
imp 356 18
all 357
imp 358 18
imp 359 18
all 360
imp 361 18
v n11
s 363
* 364 14
s 365
= 46 366
imp 367 18
all 368
imp 369 18
* 12 366
+ 371 44
= 22 372
imp 373 18
all 374
imp 375 18
imp 376 18
imp 370 377
imp 378 18
v n14
= 60 380
imp 381 18
all 382
imp 383 18
v n25
* 101 385
v n24
* 32 387
+ 386 388
v n27
* 33 279
* 37 130
+ 391 392
* 390 393
v n26
* 37 279
* 33 130
+ 396 397
* 395 398
+ 394 399
+ 389 400
+ 401 22
* 32 385
* 101 387
+ 403 404
* 395 393
* 390 398
+ 406 407
+ 405 408
+ 409 38
= 402 410
* 101 279
* 32 130
+ 412 413
* 33 385
* 37 387
+ 415 416
+ 414 417
+ 418 12
* 32 279
* 101 130
+ 420 421
* 37 385
* 33 387
+ 423 424
+ 422 425
+ 426 14
= 419 427
imp 428 18
imp 155 429
imp 430 18
imp 431 18
imp 411 432
imp 433 18
imp 434 18
imp 124 435
imp 436 18
imp 437 18
imp 122 438
imp 439 18
imp 440 18
imp 111 441
imp 442 18
imp 443 18
all 444
imp 445 18
imp 446 18
all 447
imp 448 18
imp 449 18
all 450
imp 451 18
imp 452 18
all 453
imp 454 18
imp 455 18
all 456
imp 457 18
imp 458 18
all 459
imp 460 18
imp 461 18
all 462
imp 463 18
imp 464 18
all 465
imp 466 18
imp 99 467
imp 81 468
imp 384 469
all 470
all 471
all 472
imp 473 18
imp 379 474
imp 475 18
imp 476 18
imp 31 477
imp 478 18
imp 479 18
all 480
imp 481 18
imp 482 18
all 483
imp 484 18
* 101 32
= 486 0
v n12
* 38 488
* 22 363
+ 489 490
* 14 271
* 12 100
+ 492 493
* 380 494
v n13
* 12 271
* 14 100
+ 497 498
* 496 499
+ 495 500
+ 491 501
+ 502 32
* 22 488
* 38 363
+ 504 505
* 496 494
* 380 499
+ 507 508
+ 506 509
+ 510 101
= 503 511
* 33 37
= 513 0
* 38 271
* 22 100
+ 515 516
* 14 488
* 12 363
+ 518 519
+ 517 520
+ 521 37
* 22 271
* 38 100
+ 523 524
* 12 488
* 14 363
+ 526 527
+ 525 528
+ 529 33
= 522 530
imp 531 18
imp 514 532
imp 533 18
imp 534 18
imp 512 535
imp 536 18
imp 537 18
imp 487 538
imp 539 18
imp 540 18
imp 485 541
imp 542 18
imp 543 18
all 544
imp 545 18
imp 546 18
all 547
imp 548 18
imp 549 18
all 550
imp 551 18
imp 552 18
all 553
imp 554 18
imp 362 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
+ 271 100
* 568 568
+ 569 271
+ 112 101
* 571 571
+ 572 112
+ 570 573
* 574 574
+ 575 570
s 576
+ 577 12
= 578 366
imp 579 18
all 580
imp 581 18
+ 371 576
= 22 583
imp 584 18
all 585
imp 586 18
imp 587 18
imp 582 588
imp 589 18
imp 590 474
imp 591 18
imp 592 18
imp 31 593
imp 594 18
imp 595 18
all 596
imp 597 18
imp 598 18
all 599
imp 600 18
* 101 488
* 32 363
+ 602 603
* 33 271
* 37 100
+ 605 606
* 380 607
* 37 271
* 33 100
+ 609 610
* 496 611
+ 608 612
+ 604 613
+ 614 22
* 32 488
* 101 363
+ 616 617
* 496 607
* 380 611
+ 619 620
+ 618 621
+ 622 38
= 615 623
* 101 271
* 32 100
+ 625 626
* 33 488
* 37 363
+ 628 629
+ 627 630
+ 631 12
* 32 271
* 101 100
+ 633 634
* 37 488
* 33 363
+ 636 637
+ 635 638
+ 639 14
= 632 640
imp 641 18
imp 155 642
imp 643 18
imp 644 18
imp 624 645
imp 646 18
imp 647 18
imp 124 648
imp 649 18
s 364
* 651 14
s 652
= 46 653
imp 654 18
all 655
imp 656 18
* 12 653
+ 658 44
= 22 659
imp 660 18
all 661
imp 662 18
imp 663 18
imp 657 664
imp 665 18
s 380
= 60 667
imp 668 18
all 669
imp 670 18
imp 671 469
all 672
all 673
all 674
imp 675 18
imp 666 676
imp 677 18
imp 678 18
imp 31 679
imp 680 18
imp 681 18
all 682
imp 683 18
imp 684 18
all 685
imp 686 18
imp 650 687
imp 601 688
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
* 254 14
s 705
= 46 706
imp 707 18
all 708
imp 709 18
* 12 706
+ 711 44
= 22 712
imp 713 18
all 714
imp 715 18
imp 716 18
imp 710 717
imp 718 18
= 60 271
imp 720 18
all 721
imp 722 18
imp 723 346
all 724
all 725
all 726
imp 727 18
imp 719 728
imp 729 18
imp 730 18
imp 31 731
imp 732 18
imp 733 18
all 734
imp 735 18
imp 736 18
all 737
imp 738 18
imp 739 18
all 740
imp 741 18
imp 742 18
all 743
imp 744 18
imp 745 18
all 746
imp 747 18
imp 748 18
all 749
imp 750 18
all 751
all 752
all 753
all 754
all 755
all 756
all 757
= 101 38
= 32 22
= 33 14
= 37 12
imp 762 18
imp 761 763
imp 764 18
imp 765 18
imp 760 766
imp 767 18
imp 768 18
imp 759 769
imp 770 18
imp 485 771
imp 601 772
all 773
all 774
all 775
all 776
all 777
all 778
all 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
all 787
imp 687 650
imp 601 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
all 803
all 804
imp 805 18
imp 788 806
imp 807 18
imp 808 18
imp 758 809
imp 810 18
imp 811 18
imp 704 812
imp 813 18
imp 814 18
imp 567 815
imp 816 18
imp 817 18
imp 253 818
imp 819 18
* 363 271
= 821 0
* 100 112
= 823 0
* 100 100
* 112 112
+ 825 826
* 101 101
* 32 32
+ 828 829
* 271 830
* 32 101
+ 832 486
* 363 833
+ 831 834
+ 827 835
+ 836 0
* 112 100
+ 838 823
* 363 830
* 271 833
+ 840 841
+ 839 842
+ 843 1
= 837 844
= 37 0
s 112
* 847 14
s 848
= 46 849
imp 850 18
all 851
imp 852 18
* 12 849
+ 854 44
= 22 855
imp 856 18
all 857
imp 858 18
imp 859 18
imp 853 860
imp 861 18
= 60 363
imp 863 18
all 864
imp 865 18
+ 421 287
* 387 161
* 279 169
+ 868 869
+ 867 870
+ 871 22
+ 413 277
* 279 161
* 387 169
+ 874 875
+ 873 876
+ 877 38
= 872 878
+ 397 301
+ 129 880
+ 881 12
+ 392 296
+ 147 883
+ 884 14
= 882 885
imp 886 18
imp 155 887
imp 888 18
imp 889 18
imp 879 890
imp 891 18
imp 892 18
imp 124 893
imp 894 18
imp 895 18
imp 122 896
imp 897 18
imp 898 18
imp 111 899
imp 900 18
imp 901 18
all 902
imp 903 18
imp 904 18
all 905
imp 906 18
imp 907 18
all 908
imp 909 18
imp 910 18
all 911
imp 912 18
imp 913 18
all 914
imp 915 18
imp 916 18
all 917
imp 918 18
imp 919 18
all 920
imp 921 18
imp 922 18
all 923
imp 924 18
imp 99 925
imp 81 926
imp 866 927
all 928
all 929
all 930
imp 931 18
imp 862 932
imp 933 18
imp 934 18
imp 31 935
imp 936 18
imp 937 18
all 938
imp 939 18
imp 940 18
all 941
imp 942 18
imp 846 943
= 33 0
+ 1 12
= 946 33
imp 947 18
all 948
imp 949 18
* 101 395
+ 951 403
v n28
+ 424 396
* 953 954
+ 416 391
* 390 956
+ 955 957
+ 952 958
+ 959 22
* 32 395
+ 961 386
* 390 954
* 953 956
+ 963 964
+ 962 965
+ 966 38
= 960 967
+ 404 420
* 33 395
+ 970 423
+ 969 971
+ 972 12
+ 388 412
* 37 395
+ 975 415
+ 974 976
+ 977 14
= 973 978
imp 979 18
imp 155 980
imp 981 18
imp 982 18
imp 968 983
imp 984 18
imp 985 18
imp 124 986
imp 987 18
imp 988 18
imp 122 989
imp 990 18
imp 991 18
imp 111 992
imp 993 18
imp 994 18
all 995
imp 996 18
imp 997 18
all 998
imp 999 18
imp 1000 18
all 1001
imp 1002 18
imp 1003 18
all 1004
imp 1005 18
imp 1006 18
all 1007
imp 1008 18
imp 1009 18
all 1010
imp 1011 18
imp 1012 18
all 1013
imp 1014 18
imp 1015 18
all 1016
imp 1017 18
imp 99 1018
imp 81 1019
imp 384 1020
all 1021
all 1022
all 1023
imp 1024 18
imp 379 1025
imp 1026 18
imp 1027 18
imp 31 1028
imp 1029 18
imp 1030 18
all 1031
imp 1032 18
imp 1033 18
all 1034
imp 1035 18
= 33 12
= 37 14
imp 1038 18
imp 1037 1039
imp 1040 18
imp 1041 18
imp 760 1042
imp 1043 18
imp 1044 18
imp 759 1045
imp 1046 18
imp 1036 1047
all 1048
all 1049
all 1050
all 1051
imp 950 1052
imp 945 1053
imp 1054 18
imp 944 1055
imp 1056 18
s 100
+ 1058 12
= 1059 271
imp 1060 18
all 1061
imp 1062 18
+ 254 12
= 1064 112
imp 1065 18
all 1066
imp 1067 18
s 33
+ 1069 12
= 1070 32
imp 1071 18
all 1072
imp 1073 18
= 83 22
imp 1075 18
all 1076
imp 1077 18
imp 1074 1078
imp 1068 1079
imp 1063 1080
imp 1057 1081
imp 514 1082
imp 845 1083
imp 487 1084
imp 824 1085
imp 822 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
all 1094
all 1095
all 1096
all 1097
all 1098
s 32
+ 1100 12
= 1101 33
imp 1102 18
all 1103
imp 1104 18
= 66 14
imp 1106 18
all 1107
imp 1108 18
imp 1105 1109
imp 1068 1110
imp 1063 1111
imp 1057 1112
imp 514 1113
imp 845 1114
imp 487 1115
imp 824 1116
imp 822 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
+ 1 100
s 1131
+ 1132 12
= 1133 271
imp 1134 18
all 1135
imp 1136 18
* 38 38
* 22 22
+ 1138 1139
* 14 14
* 12 12
+ 1141 1142
* 380 1143
v n15
* 12 14
+ 1146 154
* 1145 1147
+ 1144 1148
+ 1140 1149
+ 1150 0
* 22 38
+ 1152 123
* 1145 1143
* 380 1147
+ 1154 1155
+ 1153 1156
+ 1157 1
= 1151 1158
+ 1 38
s 1160
+ 1161 12
= 1162 37
imp 1163 18
all 1164
imp 1165 18
+ 380 496
+ 1167 12
= 1168 39
imp 1169 18
all 1170
imp 1171 18
imp 1166 1172
imp 1159 1173
imp 155 1174
imp 124 1175
all 1176
all 1177
all 1178
all 1179
imp 1180 18
imp 1068 1181
imp 1182 18
imp 1183 18
imp 1137 1184
imp 1185 18
= 38 1
= 22 0
= 14 0
= 12 0
imp 1190 18
imp 1189 1191
imp 1192 18
imp 1193 18
imp 1188 1194
imp 1195 18
imp 1196 18
imp 1187 1197
imp 1198 18
+ 33 0
+ 37 0
= 1200 1201
imp 1199 1202
imp 1202 1199
imp 1204 18
imp 1203 1205
imp 1206 18
imp 1057 1207
imp 514 1208
imp 1186 1209
imp 845 1210
imp 487 1211
imp 824 1212
imp 822 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
imp 1130 1226
imp 1099 1227
imp 820 1228"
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
= 8 0
imp 149 123
all 150
all 151
* 17 125
* 5 125
= 153 154
imp 155 37
imp 98 156
all 157
all 158
all 159
all 156
all 161
all 162
+ 51 5
s 164
+ 165 1
= 166 17
imp 167 80
all 168
imp 169 80
= 7 17
imp 171 80
all 172
imp 173 80
imp 170 174
all 175
all 176
= 56 0
= 5 0
imp 124 179
imp 178 180
all 181
all 182
v n11
v n10
* 184 185
= 186 0
v n9
v n8
* 188 189
= 190 0
v n7
v n6
* 192 193
= 194 0
* 188 188
* 189 189
+ 196 197
* 192 192
* 193 193
+ 199 200
* 185 201
* 193 192
+ 203 194
* 184 204
+ 202 205
+ 198 206
+ 207 0
* 189 188
+ 209 190
* 184 201
* 185 204
+ 211 212
+ 210 213
+ 214 51
= 208 215
v n5
v n4
* 217 218
= 219 0
= 218 0
+ 51 0
* 222 222
+ 223 51
+ 0 0
* 225 225
+ 226 0
+ 224 227
* 228 228
+ 229 224
s 230
+ 231 1
* 51 5
s 233
= 232 234
imp 235 80
all 236
imp 237 80
* 1 234
+ 239 230
= 17 240
imp 241 80
all 242
imp 243 80
imp 244 80
imp 238 245
imp 246 80
+ 193 217
* 248 248
+ 249 193
+ 218 93
* 251 251
+ 252 218
+ 250 253
* 254 254
+ 255 250
s 256
+ 257 1
s 189
* 259 5
s 260
= 258 261
imp 262 80
all 263
imp 264 80
* 1 261
+ 266 256
= 17 267
imp 268 80
all 269
imp 270 80
imp 271 80
imp 265 272
imp 273 80
s 93
+ 275 1
= 276 184
imp 277 80
all 278
imp 279 80
* 275 218
s 281
= 109 282
imp 283 80
all 284
imp 285 80
* 1 282
+ 287 17
= 217 288
imp 289 80
all 290
imp 291 80
imp 292 80
imp 286 293
imp 294 80
s 275
* 296 218
s 297
= 7 298
imp 299 80
all 300
imp 301 80
* 1 298
+ 303 5
= 217 304
imp 305 80
all 306
imp 307 80
imp 308 80
imp 302 309
imp 310 80
+ 192 193
* 312 312
+ 313 192
+ 217 218
* 315 315
+ 316 217
+ 314 317
* 318 318
+ 319 314
= 188 320
+ 93 17
* 322 322
+ 323 93
* 8 8
+ 325 5
+ 324 326
* 327 327
+ 328 324
= 189 329
* 93 17
= 331 0
v n22
* 192 333
v n21
* 193 335
+ 334 336
v n24
v n20
* 217 339
v n19
* 218 341
+ 340 342
* 338 343
v n23
* 218 339
* 217 341
+ 346 347
* 345 348
+ 344 349
+ 337 350
+ 351 17
* 193 333
* 192 335
+ 353 354
* 345 343
* 338 348
+ 356 357
+ 355 358
+ 359 93
= 352 360
* 192 339
* 193 341
+ 362 363
* 217 333
* 218 335
+ 365 366
+ 364 367
+ 368 1
* 193 339
* 192 341
+ 370 371
* 218 333
* 217 335
+ 373 374
+ 372 375
+ 376 5
= 369 377
imp 378 80
imp 178 379
imp 380 80
imp 381 80
imp 361 382
imp 383 80
imp 384 80
imp 332 385
imp 386 80
imp 387 80
imp 330 388
imp 389 80
imp 390 80
imp 321 391
imp 392 80
imp 393 80
all 394
imp 395 80
imp 396 80
all 397
imp 398 80
imp 399 80
all 400
imp 401 80
imp 402 80
all 403
imp 404 80
imp 405 80
all 406
imp 407 80
imp 408 80
all 409
imp 410 80
imp 411 80
all 412
imp 413 80
imp 414 80
all 415
imp 416 80
imp 311 417
imp 295 418
imp 280 419
all 420
all 421
all 422
imp 423 80
imp 274 424
imp 425 80
imp 426 80
imp 247 427
imp 428 80
imp 429 80
all 430
imp 431 80
imp 432 80
all 433
imp 434 80
imp 221 435
= 217 0
+ 51 1
= 438 217
imp 439 80
all 440
imp 441 80
s 184
* 443 5
s 444
= 258 445
imp 446 80
all 447
imp 448 80
* 1 445
+ 450 256
= 17 451
imp 452 80
all 453
imp 454 80
imp 455 80
imp 449 456
imp 457 80
v n14
= 276 459
imp 460 80
all 461
imp 462 80
v n26
* 192 464
v n25
* 193 466
+ 465 467
v n28
* 217 338
* 218 345
+ 470 471
* 469 472
v n27
* 218 338
* 217 345
+ 475 476
* 474 477
+ 473 478
+ 468 479
+ 480 17
* 193 464
* 192 466
+ 482 483
* 474 472
* 469 477
+ 485 486
+ 484 487
+ 488 93
= 481 489
* 192 338
* 193 345
+ 491 492
* 217 464
* 218 466
+ 494 495
+ 493 496
+ 497 1
* 193 338
* 192 345
+ 499 500
* 218 464
* 217 466
+ 502 503
+ 501 504
+ 505 5
= 498 506
imp 507 80
imp 178 508
imp 509 80
imp 510 80
imp 490 511
imp 512 80
imp 513 80
imp 332 514
imp 515 80
imp 516 80
imp 330 517
imp 518 80
imp 519 80
imp 321 520
imp 521 80
imp 522 80
all 523
imp 524 80
imp 525 80
all 526
imp 527 80
imp 528 80
all 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 534 80
all 535
imp 536 80
imp 537 80
all 538
imp 539 80
imp 540 80
all 541
imp 542 80
imp 543 80
all 544
imp 545 80
imp 311 546
imp 295 547
imp 463 548
all 549
all 550
all 551
imp 552 80
imp 458 553
imp 554 80
imp 555 80
imp 247 556
imp 557 80
imp 558 80
all 559
imp 560 80
imp 561 80
all 562
imp 563 80
= 192 93
= 193 17
= 217 1
= 218 5
imp 568 80
imp 567 569
imp 570 80
imp 571 80
imp 566 572
imp 573 80
imp 574 80
imp 565 575
imp 576 80
imp 564 577
all 578
all 579
all 580
all 581
imp 442 582
imp 437 583
imp 584 80
imp 436 585
imp 586 80
s 188
+ 588 1
= 589 185
imp 590 80
all 591
imp 592 80
s 192
+ 594 1
= 595 189
imp 596 80
all 597
imp 598 80
s 193
+ 600 1
= 601 217
imp 602 80
all 603
imp 604 80
imp 605 144
imp 599 606
imp 593 607
imp 587 608
imp 220 609
imp 216 610
imp 195 611
imp 191 612
imp 187 613
all 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
all 624
all 625
imp 626 626
s 217
+ 628 1
= 629 193
imp 630 80
all 631
imp 632 80
imp 633 174
imp 599 634
imp 593 635
imp 587 636
imp 220 637
imp 216 638
imp 195 639
imp 191 640
imp 187 641
all 642
all 643
all 644
all 645
all 646
all 647
all 648
all 649
all 650
all 651
all 652
all 653
imp 654 654
+ 5 0
+ 1 0
= 656 657
imp 179 124
imp 659 80
imp 658 660
imp 178 661
all 662
all 663
= 258 234
imp 665 80
all 666
imp 667 80
+ 239 256
= 17 669
imp 670 80
all 671
imp 672 80
imp 673 80
imp 668 674
imp 675 80
= 276 0
imp 677 80
all 678
imp 679 80
v n18
* 217 681
v n17
* 218 683
+ 682 684
* 333 685
* 218 681
* 217 683
+ 687 688
* 335 689
+ 686 690
+ 364 691
+ 692 17
* 335 685
* 333 689
+ 694 695
+ 372 696
+ 697 93
= 693 698
* 192 681
* 193 683
+ 700 701
+ 702 343
+ 703 1
* 193 681
* 192 683
+ 705 706
+ 707 348
+ 708 5
= 704 709
imp 710 80
imp 178 711
imp 712 80
imp 713 80
imp 699 714
imp 715 80
imp 716 80
imp 332 717
imp 718 80
imp 719 80
imp 330 720
imp 721 80
imp 722 80
imp 321 723
imp 724 80
imp 725 80
all 726
imp 727 80
imp 728 80
all 729
imp 730 80
imp 731 80
all 732
imp 733 80
imp 734 80
all 735
imp 736 80
imp 737 80
all 738
imp 739 80
imp 740 80
all 741
imp 742 80
imp 743 80
all 744
imp 745 80
imp 746 80
all 747
imp 748 80
imp 311 749
imp 295 750
imp 680 751
all 752
all 753
all 754
imp 755 80
imp 676 756
imp 757 80
imp 758 80
imp 247 759
imp 760 80
imp 761 80
all 762
imp 763 80
imp 764 80
all 765
imp 766 80
= 51 93
= 0 17
= 0 5
= 0 1
imp 771 80
imp 770 772
imp 773 80
imp 774 80
imp 769 775
imp 776 80
imp 777 80
imp 768 778
imp 779 80
imp 767 780
all 781
all 782
all 783
all 784
all 785
all 786
all 787
all 788
all 789
all 790
s 594
* 792 5
s 793
= 258 794
imp 795 80
all 796
imp 797 80
* 1 794
+ 799 256
= 17 800
imp 801 80
all 802
imp 803 80
imp 804 80
imp 798 805
imp 806 80
s 185
= 276 808
imp 809 80
all 810
imp 811 80
+ 354 370
+ 347 687
* 345 814
+ 342 682
* 333 816
+ 815 817
+ 813 818
+ 819 17
+ 336 362
* 333 814
* 345 816
+ 822 823
+ 821 824
+ 825 93
= 820 826
+ 371 705
+ 374 346
+ 828 829
+ 830 1
+ 363 700
+ 366 340
+ 832 833
+ 834 5
= 831 835
imp 836 80
imp 178 837
imp 838 80
imp 839 80
imp 827 840
imp 841 80
imp 842 80
imp 332 843
imp 844 80
imp 845 80
imp 330 846
imp 847 80
imp 848 80
imp 321 849
imp 850 80
imp 851 80
all 852
imp 853 80
imp 854 80
all 855
imp 856 80
imp 857 80
all 858
imp 859 80
imp 860 80
all 861
imp 862 80
imp 863 80
all 864
imp 865 80
imp 866 80
all 867
imp 868 80
imp 869 80
all 870
imp 871 80
imp 872 80
all 873
imp 874 80
imp 311 875
imp 295 876
imp 812 877
all 878
all 879
all 880
imp 881 80
imp 807 882
imp 883 80
imp 884 80
imp 247 885
imp 886 80
imp 887 80
all 888
imp 889 80
imp 890 80
all 891
imp 892 80
+ 483 499
+ 476 373
* 474 895
+ 471 365
* 464 897
+ 896 898
+ 894 899
+ 900 17
+ 467 491
* 464 895
* 474 897
+ 903 904
+ 902 905
+ 906 93
= 901 907
+ 500 353
+ 503 475
+ 909 910
+ 911 1
+ 492 334
+ 495 470
+ 913 914
+ 915 5
= 912 916
imp 917 80
imp 178 918
imp 919 80
imp 920 80
imp 908 921
imp 922 80
imp 923 80
imp 332 924
imp 925 80
imp 926 80
imp 330 927
imp 928 80
imp 929 80
imp 321 930
imp 931 80
imp 932 80
all 933
imp 934 80
imp 935 80
all 936
imp 937 80
imp 938 80
all 939
imp 940 80
imp 941 80
all 942
imp 943 80
imp 944 80
all 945
imp 946 80
imp 947 80
all 948
imp 949 80
imp 950 80
all 951
imp 952 80
imp 953 80
all 954
imp 955 80
imp 311 956
imp 295 957
imp 463 958
all 959
all 960
all 961
imp 962 80
imp 458 963
imp 964 80
imp 965 80
imp 247 966
imp 967 80
imp 968 80
all 969
imp 970 80
imp 971 80
all 972
imp 973 80
v n12
* 93 975
* 17 184
+ 976 977
* 5 185
* 1 188
+ 979 980
* 459 981
v n13
* 1 185
* 5 188
+ 984 985
* 983 986
+ 982 987
+ 978 988
+ 989 193
* 17 975
* 93 184
+ 991 992
* 983 981
* 459 986
+ 994 995
+ 993 996
+ 997 192
= 990 998
* 93 185
* 17 188
+ 1000 1001
* 5 975
* 1 184
+ 1003 1004
+ 1002 1005
+ 1006 218
* 17 185
* 93 188
+ 1008 1009
* 1 975
* 5 184
+ 1011 1012
+ 1010 1013
+ 1014 217
= 1007 1015
imp 1016 80
imp 220 1017
imp 1018 80
imp 1019 80
imp 999 1020
imp 1021 80
imp 1022 80
imp 195 1023
imp 1024 80
imp 1025 80
imp 974 1026
imp 1027 80
imp 1028 80
all 1029
imp 1030 80
imp 1031 80
all 1032
imp 1033 80
imp 1034 80
all 1035
imp 1036 80
imp 1037 80
all 1038
imp 1039 80
imp 893 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
+ 185 188
* 1053 1053
+ 1054 185
+ 189 192
* 1056 1056
+ 1057 189
+ 1055 1058
* 1059 1059
+ 1060 1055
s 1061
+ 1062 1
= 1063 445
imp 1064 80
all 1065
imp 1066 80
+ 450 1061
= 17 1068
imp 1069 80
all 1070
imp 1071 80
imp 1072 80
imp 1067 1073
imp 1074 80
imp 1075 963
imp 1076 80
imp 1077 80
imp 247 1078
imp 1079 80
imp 1080 80
all 1081
imp 1082 80
imp 1083 80
all 1084
imp 1085 80
* 192 975
* 193 184
+ 1087 1088
* 217 185
* 218 188
+ 1090 1091
* 459 1092
* 218 185
* 217 188
+ 1094 1095
* 983 1096
+ 1093 1097
+ 1089 1098
+ 1099 17
* 193 975
* 192 184
+ 1101 1102
* 983 1092
* 459 1096
+ 1104 1105
+ 1103 1106
+ 1107 93
= 1100 1108
* 192 185
* 193 188
+ 1110 1111
* 217 975
* 218 184
+ 1113 1114
+ 1112 1115
+ 1116 1
* 193 185
* 192 188
+ 1118 1119
* 218 975
* 217 184
+ 1121 1122
+ 1120 1123
+ 1124 5
= 1117 1125
imp 1126 80
imp 178 1127
imp 1128 80
imp 1129 80
imp 1109 1130
imp 1131 80
imp 1132 80
imp 332 1133
imp 1134 80
s 443
* 1136 5
s 1137
= 258 1138
imp 1139 80
all 1140
imp 1141 80
* 1 1138
+ 1143 256
= 17 1144
imp 1145 80
all 1146
imp 1147 80
imp 1148 80
imp 1142 1149
imp 1150 80
s 459
= 276 1152
imp 1153 80
all 1154
imp 1155 80
imp 1156 958
all 1157
all 1158
all 1159
imp 1160 80
imp 1151 1161
imp 1162 80
imp 1163 80
imp 247 1164
imp 1165 80
imp 1166 80
all 1167
imp 1168 80
imp 1169 80
all 1170
imp 1171 80
imp 1135 1172
imp 1086 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
all 1187
all 1188
* 594 5
s 1190
= 258 1191
imp 1192 80
all 1193
imp 1194 80
* 1 1191
+ 1196 256
= 17 1197
imp 1198 80
all 1199
imp 1200 80
imp 1201 80
imp 1195 1202
imp 1203 80
= 276 185
imp 1205 80
all 1206
imp 1207 80
imp 1208 877
all 1209
all 1210
all 1211
imp 1212 80
imp 1204 1213
imp 1214 80
imp 1215 80
imp 247 1216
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
imp 1227 80
all 1228
imp 1229 80
imp 1230 80
all 1231
imp 1232 80
imp 1233 80
all 1234
imp 1235 80
all 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
= 217 5
= 218 1
imp 1245 80
imp 1244 1246
imp 1247 80
imp 1248 80
imp 566 1249
imp 1250 80
imp 1251 80
imp 565 1252
imp 1253 80
imp 974 1254
imp 1086 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270
imp 1172 1135
imp 1086 1272
all 1273
all 1274
all 1275
all 1276
all 1277
all 1278
all 1279
all 1280
all 1281
all 1282
all 1283
all 1284
all 1285
all 1286
all 1287
imp 1288 80
imp 1271 1289
imp 1290 80
imp 1291 80
imp 1243 1292
imp 1293 80
imp 1294 80
imp 1189 1295
imp 1296 80
imp 1297 80
imp 1052 1298
imp 1299 80
imp 1300 80
imp 791 1301
imp 1302 80
imp 1303 791
+ 217 0
+ 218 0
= 1305 1306
= 93 51
= 17 0
imp 660 80
imp 1309 1310
imp 1311 80
imp 1312 80
imp 1308 1313
imp 1314 80
imp 1307 1315
imp 1315 1307
hyp
+ 51 188
s 1319
+ 1320 1
= 1321 185
imp 1322 80
all 1323
imp 1324 80
* 93 93
* 17 17
+ 1326 1327
* 5 5
* 1 1
+ 1329 1330
* 459 1331
v n15
+ 61 56
* 1333 1334
+ 1332 1335
+ 1328 1336
+ 1337 0
* 17 93
+ 1339 331
* 1333 1331
* 459 1334
+ 1341 1342
+ 1340 1343
+ 1344 51
= 1338 1345
+ 51 93
s 1347
+ 1348 1
= 1349 218
imp 1350 80
all 1351
imp 1352 80
+ 459 983
+ 1354 1
= 1355 251
imp 1356 80
all 1357
imp 1358 80
imp 1353 1359
imp 1346 1360
imp 178 1361
imp 332 1362
all 1363
all 1364
all 1365
all 1366
imp 1367 80
imp 599 1368
imp 1369 80
imp 1370 80
imp 1325 1371
imp 1372 80
imp 221 80
= 109 17
imp 1375 80
all 1376
imp 1377 80
spec 121 5 1318
= 276 17
imp 1380 80
all 1381
imp 1382 80
= 276 5
imp 1384 80
all 1385
imp 1386 80
imp 89 1387
imp 1383 1388
s 218
+ 1390 1
= 1391 17
imp 1392 80
all 1393
imp 1394 80
= 1391 5
imp 1396 80
all 1397
imp 1398 80
imp 89 1399
imp 1395 1400
all 1401
spec 106 6 1318
spec 1402 1 1403
spec 1389 5 1404
* 975 184
= 1406 0
* 185 188
= 1408 0
* 189 192
= 1410 0
* 185 185
+ 1412 196
+ 197 199
* 184 1414
* 192 189
+ 1416 1410
* 975 1417
+ 1415 1418
+ 1413 1419
+ 1420 0
* 188 185
+ 1422 1408
* 975 1414
* 184 1417
+ 1424 1425
+ 1423 1426
+ 1427 51
= 1421 1428
* 193 217
= 1430 0
+ 217 93
* 1432 1432
+ 1433 217
+ 314 1434
* 1435 1435
+ 1436 314
s 1437
+ 1438 1
* 588 5
s 1440
= 1439 1441
imp 1442 80
all 1443
imp 1444 80
* 1 1441
+ 1446 1437
= 17 1447
imp 1448 80
all 1449
imp 1450 80
imp 1451 80
imp 1445 1452
imp 1453 80
= 276 975
imp 1455 80
all 1456
imp 1457 80
* 466 829
* 338 833
+ 1459 1460
+ 909 1461
+ 1462 17
* 338 829
* 466 833
+ 1464 1465
+ 913 1466
+ 1467 93
= 1463 1468
+ 813 895
+ 1470 1
+ 821 897
+ 1472 5
= 1471 1473
imp 1474 80
imp 178 1475
imp 1476 80
imp 1477 80
imp 1469 1478
imp 1479 80
imp 1480 80
imp 332 1481
imp 1482 80
imp 1483 80
imp 330 1484
imp 1485 80
imp 1486 80
imp 321 1487
imp 1488 80
imp 1489 80
all 1490
imp 1491 80
imp 1492 80
all 1493
imp 1494 80
imp 1495 80
all 1496
imp 1497 80
imp 1498 80
all 1499
imp 1500 80
imp 1501 80
all 1502
imp 1503 80
imp 1504 80
all 1505
imp 1506 80
imp 1507 80
all 1508
imp 1509 80
imp 1510 80
all 1511
imp 1512 80
imp 311 1513
imp 295 1514
imp 1458 1515
all 1516
all 1517
all 1518
imp 1519 80
imp 1454 1520
imp 1521 80
imp 1522 80
imp 247 1523
imp 1524 80
imp 1525 80
all 1526
imp 1527 80
imp 1528 80
all 1529
imp 1530 80
imp 437 1531
= 193 0
= 438 193
imp 1534 80
all 1535
imp 1536 80
s 975
* 1538 5
s 1539
= 258 1540
imp 1541 80
all 1542
imp 1543 80
* 1 1540
+ 1545 256
= 17 1546
imp 1547 80
all 1548
imp 1549 80
imp 1550 80
imp 1544 1551
imp 1552 80
= 276 1333
imp 1554 80
all 1555
imp 1556 80
* 192 474
+ 1558 482
v n29
* 1560 910
* 469 914
+ 1561 1562
+ 1559 1563
+ 1564 17
* 193 474
+ 1566 465
* 469 910
* 1560 914
+ 1568 1569
+ 1567 1570
+ 1571 93
= 1565 1572
* 217 474
+ 1574 502
+ 894 1575
+ 1576 1
* 218 474
+ 1578 494
+ 902 1579
+ 1580 5
= 1577 1581
imp 1582 80
imp 178 1583
imp 1584 80
imp 1585 80
imp 1573 1586
imp 1587 80
imp 1588 80
imp 332 1589
imp 1590 80
imp 1591 80
imp 330 1592
imp 1593 80
imp 1594 80
imp 321 1595
imp 1596 80
imp 1597 80
all 1598
imp 1599 80
imp 1600 80
all 1601
imp 1602 80
imp 1603 80
all 1604
imp 1605 80
imp 1606 80
all 1607
imp 1608 80
imp 1609 80
all 1610
imp 1611 80
imp 1612 80
all 1613
imp 1614 80
imp 1615 80
all 1616
imp 1617 80
imp 1618 80
all 1619
imp 1620 80
imp 311 1621
imp 295 1622
imp 1557 1623
all 1624
all 1625
all 1626
imp 1627 80
imp 1553 1628
imp 1629 80
imp 1630 80
imp 247 1631
imp 1632 80
imp 1633 80
all 1634
imp 1635 80
imp 1636 80
all 1637
imp 1638 80
= 189 93
= 192 17
= 193 1
imp 1642 569
imp 1643 80
imp 1644 80
imp 1641 1645
imp 1646 80
imp 1647 80
imp 1640 1648
imp 1649 80
imp 1639 1650
all 1651
all 1652
all 1653
all 1654
imp 1537 1655
imp 1533 1656
imp 1657 80
imp 1532 1658
imp 1659 80
+ 808 1
= 1661 184
imp 1662 80
all 1663
imp 1664 80
+ 259 1
= 1666 188
imp 1667 80
all 1668
imp 1669 80
= 595 193
imp 1671 80
all 1672
imp 1673 80
imp 1674 1387
imp 1670 1675
imp 1665 1676
imp 1660 1677
imp 1431 1678
imp 1429 1679
imp 1411 1680
imp 1409 1681
imp 1407 1682
* 983 975
= 1684 0
* 184 184
+ 1686 1412
* 975 198
* 983 210
+ 1688 1689
+ 1687 1690
+ 1691 0
* 185 184
+ 1693 186
* 983 198
* 975 210
+ 1695 1696
+ 1694 1697
+ 1698 51
= 1692 1699
+ 1058 253
* 1701 1701
+ 1702 1058
s 1703
+ 1704 1
* 808 5
s 1706
= 1705 1707
imp 1708 80
all 1709
imp 1710 80
* 1 1707
+ 1712 1703
= 17 1713
imp 1714 80
all 1715
imp 1716 80
imp 1717 80
imp 1711 1718
imp 1719 80
= 276 983
imp 1721 80
all 1722
imp 1723 80
* 464 367
* 466 375
+ 1725 1726
+ 493 1727
+ 1728 17
* 466 367
* 464 375
+ 1730 1731
+ 501 1732
+ 1733 93
= 1729 1734
+ 337 472
+ 1736 1
+ 355 477
+ 1738 5
= 1737 1739
imp 1740 80
imp 178 1741
imp 1742 80
imp 1743 80
imp 1735 1744
imp 1745 80
imp 1746 80
imp 332 1747
imp 1748 80
imp 1749 80
imp 330 1750
imp 1751 80
imp 1752 80
imp 321 1753
imp 1754 80
imp 1755 80
all 1756
imp 1757 80
imp 1758 80
all 1759
imp 1760 80
imp 1761 80
all 1762
imp 1763 80
imp 1764 80
all 1765
imp 1766 80
imp 1767 80
all 1768
imp 1769 80
imp 1770 80
all 1771
imp 1772 80
imp 1773 80
all 1774
imp 1775 80
imp 1776 80
all 1777
imp 1778 80
imp 311 1779
imp 295 1780
imp 1724 1781
all 1782
all 1783
all 1784
imp 1785 80
imp 1720 1786
imp 1787 80
imp 1788 80
imp 247 1789
imp 1790 80
imp 1791 80
all 1792
imp 1793 80
imp 1794 80
all 1795
imp 1796 80
imp 1533 1797
= 192 0
= 438 192
imp 1800 80
all 1801
imp 1802 80
s 983
* 1804 5
s 1805
= 258 1806
imp 1807 80
all 1808
imp 1809 80
* 1 1806
+ 1811 256
= 17 1812
imp 1813 80
all 1814
imp 1815 80
imp 1816 80
imp 1810 1817
imp 1818 80
v n16
= 276 1820
imp 1821 80
all 1822
imp 1823 80
* 192 469
+ 1825 1566
v n30
* 1827 496
* 1560 504
+ 1828 1829
+ 1826 1830
+ 1831 17
* 193 469
+ 1833 1558
* 1560 496
* 1827 504
+ 1835 1836
+ 1834 1837
+ 1838 93
= 1832 1839
* 217 469
+ 1841 1578
+ 468 1842
+ 1843 1
* 218 469
+ 1845 1574
+ 484 1846
+ 1847 5
= 1844 1848
imp 1849 80
imp 178 1850
imp 1851 80
imp 1852 80
imp 1840 1853
imp 1854 80
imp 1855 80
imp 332 1856
imp 1857 80
imp 1858 80
imp 330 1859
imp 1860 80
imp 1861 80
imp 321 1862
imp 1863 80
imp 1864 80
all 1865
imp 1866 80
imp 1867 80
all 1868
imp 1869 80
imp 1870 80
all 1871
imp 1872 80
imp 1873 80
all 1874
imp 1875 80
imp 1876 80
all 1877
imp 1878 80
imp 1879 80
all 1880
imp 1881 80
imp 1882 80
all 1883
imp 1884 80
imp 1885 80
all 1886
imp 1887 80
imp 311 1888
imp 295 1889
imp 1824 1890
all 1891
all 1892
all 1893
imp 1894 80
imp 1819 1895
imp 1896 80
imp 1897 80
imp 247 1898
imp 1899 80
imp 1900 80
all 1901
imp 1902 80
imp 1903 80
all 1904
imp 1905 80
= 188 93
= 189 17
imp 1908 572
imp 1909 80
imp 1910 80
imp 1907 1911
imp 1912 80
imp 1906 1913
all 1914
all 1915
all 1916
all 1917
imp 1803 1918
imp 1799 1919
imp 1920 80
imp 1798 1921
imp 1922 80
+ 443 1
= 1924 975
imp 1925 80
all 1926
imp 1927 80
= 1666 192
imp 1929 80
all 1930
imp 1931 80
imp 1932 144
imp 593 1933
imp 1928 1934
imp 1923 1935
imp 195 1936
imp 1700 1937
imp 191 1938
imp 187 1939
imp 1685 1940
all 1941
* 459 983
= 1943 0
* 975 975
+ 1945 1686
* 983 1413
* 459 1423
+ 1947 1948
+ 1946 1949
+ 1950 0
* 184 975
+ 1952 1406
* 459 1413
* 983 1423
+ 1954 1955
+ 1953 1956
+ 1957 51
= 1951 1958
+ 188 217
* 1960 1960
+ 1961 188
+ 1962 253
* 1963 1963
+ 1964 1962
s 1965
+ 1966 1
= 1967 445
imp 1968 80
all 1969
imp 1970 80
+ 450 1965
= 17 1972
imp 1973 80
all 1974
imp 1975 80
imp 1976 80
imp 1971 1977
imp 1978 80
imp 1979 963
imp 1980 80
imp 1981 80
imp 247 1982
imp 1983 80
imp 1984 80
all 1985
imp 1986 80
imp 1987 80
all 1988
imp 1989 80
imp 1799 1990
= 189 0
= 438 189
imp 1993 80
all 1994
imp 1995 80
* 1152 5
s 1997
= 258 1998
imp 1999 80
all 2000
imp 2001 80
* 1 1998
+ 2003 256
= 17 2004
imp 2005 80
all 2006
imp 2007 80
imp 2008 80
imp 2002 2009
imp 2010 80
= 276 683
imp 2012 80
all 2013
imp 2014 80
* 192 1560
+ 2016 1833
v n31
* 2018 1575
* 1827 1579
+ 2019 2020
+ 2017 2021
+ 2022 17
* 193 1560
+ 2024 1825
* 1827 1575
* 2018 1579
+ 2026 2027
+ 2025 2028
+ 2029 93
= 2023 2030
* 217 1560
+ 2032 1845
+ 1559 2033
+ 2034 1
* 218 1560
+ 2036 1841
+ 1567 2037
+ 2038 5
= 2035 2039
imp 2040 80
imp 178 2041
imp 2042 80
imp 2043 80
imp 2031 2044
imp 2045 80
imp 2046 80
imp 332 2047
imp 2048 80
imp 2049 80
imp 330 2050
imp 2051 80
imp 2052 80
imp 321 2053
imp 2054 80
imp 2055 80
all 2056
imp 2057 80
imp 2058 80
all 2059
imp 2060 80
imp 2061 80
all 2062
imp 2063 80
imp 2064 80
all 2065
imp 2066 80
imp 2067 80
all 2068
imp 2069 80
imp 2070 80
all 2071
imp 2072 80
imp 2073 80
all 2074
imp 2075 80
imp 2076 80
all 2077
imp 2078 80
imp 311 2079
imp 295 2080
imp 2015 2081
all 2082
all 2083
all 2084
imp 2085 80
imp 2011 2086
imp 2087 80
imp 2088 80
imp 247 2089
imp 2090 80
imp 2091 80
all 2092
imp 2093 80
imp 2094 80
all 2095
imp 2096 80
= 185 93
imp 2098 575
imp 2099 80
imp 2097 2100
all 2101
all 2102
all 2103
all 2104
imp 1996 2105
imp 1992 2106
imp 2107 80
imp 1991 2108
imp 2109 80
+ 1538 1
= 2111 983
imp 2112 80
all 2113
imp 2114 80
= 589 189
imp 2116 80
all 2117
imp 2118 80
imp 2119 144
imp 1665 2120
imp 2115 2121
imp 2110 2122
imp 1411 2123
imp 1959 2124
imp 1409 2125
imp 1407 2126
imp 1944 2127
all 2128
all 2129
* 1333 459
= 2131 0
* 983 983
+ 2133 1945
* 459 1687
* 1333 1694
+ 2135 2136
+ 2134 2137
+ 2138 0
* 975 983
+ 2140 1684
* 1333 1687
* 459 1694
+ 2142 2143
+ 2141 2144
+ 2145 51
= 2139 2146
imp 1557 548
all 2148
all 2149
all 2150
imp 2151 80
imp 1553 2152
imp 2153 80
imp 2154 80
imp 247 2155
imp 2156 80
imp 2157 80
all 2158
imp 2159 80
imp 2160 80
all 2161
imp 2162 80
imp 1992 2163
= 188 0
= 438 188
imp 2166 80
all 2167
imp 2168 80
s 1333
* 2170 5
s 2171
= 258 2172
imp 2173 80
all 2174
imp 2175 80
* 1 2172
+ 2177 256
= 17 2178
imp 2179 80
all 2180
imp 2181 80
imp 2182 80
imp 2176 2183
imp 2184 80
= 276 681
imp 2186 80
all 2187
imp 2188 80
* 192 1827
+ 2190 2024
v n32
* 2192 1842
* 2018 1846
+ 2193 2194
+ 2191 2195
+ 2196 17
* 193 1827
+ 2198 2016
* 2018 1842
* 2192 1846
+ 2200 2201
+ 2199 2202
+ 2203 93
= 2197 2204
* 217 1827
+ 2206 2036
+ 1826 2207
+ 2208 1
* 218 1827
+ 2210 2032
+ 1834 2211
+ 2212 5
= 2209 2213
imp 2214 80
imp 178 2215
imp 2216 80
imp 2217 80
imp 2205 2218
imp 2219 80
imp 2220 80
imp 332 2221
imp 2222 80
imp 2223 80
imp 330 2224
imp 2225 80
imp 2226 80
imp 321 2227
imp 2228 80
imp 2229 80
all 2230
imp 2231 80
imp 2232 80
all 2233
imp 2234 80
imp 2235 80
all 2236
imp 2237 80
imp 2238 80
all 2239
imp 2240 80
imp 2241 80
all 2242
imp 2243 80
imp 2244 80
all 2245
imp 2246 80
imp 2247 80
all 2248
imp 2249 80
imp 2250 80
all 2251
imp 2252 80
imp 311 2253
imp 295 2254
imp 2189 2255
all 2256
all 2257
all 2258
imp 2259 80
imp 2185 2260
imp 2261 80
imp 2262 80
imp 247 2263
imp 2264 80
imp 2265 80
all 2266
imp 2267 80
imp 2268 80
all 2269
imp 2270 80
imp 2271 577
all 2272
all 2273
all 2274
all 2275
imp 2169 2276
imp 2165 2277
imp 2278 80
imp 2164 2279
imp 2280 80
+ 1804 1
= 2282 459
imp 2283 80
all 2284
imp 2285 80
= 1661 188
imp 2287 80
all 2288
imp 2289 80
imp 2290 144
imp 1928 2291
imp 2286 2292
imp 2281 2293
imp 191 2294
imp 2147 2295
imp 187 2296
imp 1685 2297
imp 2132 2298
all 2299
all 2300
all 2301
* 1820 1333
= 2303 0
* 459 459
+ 2305 2133
* 1333 1946
* 1820 1953
+ 2307 2308
+ 2306 2309
+ 2310 0
* 983 459
+ 2312 1943
* 1820 1946
* 1333 1953
+ 2314 2315
+ 2313 2316
+ 2317 51
= 2311 2318
* 185 218
= 2320 0
imp 1824 1623
all 2322
all 2323
all 2324
imp 2325 80
imp 1819 2326
imp 2327 80
imp 2328 80
imp 247 2329
imp 2330 80
imp 2331 80
all 2332
imp 2333 80
imp 2334 80
all 2335
imp 2336 80
imp 221 2337
= 185 0
* 192 2018
+ 2340 2198
v n33
* 2342 2033
* 2192 2037
+ 2343 2344
+ 2341 2345
+ 2346 17
* 193 2018
+ 2348 2190
* 2192 2033
* 2342 2037
+ 2350 2351
+ 2349 2352
+ 2353 93
= 2347 2354
* 217 2018
+ 2356 2210
+ 2017 2357
+ 2358 1
* 218 2018
+ 2360 2206
+ 2025 2361
+ 2362 5
= 2359 2363
imp 2364 80
imp 178 2365
imp 2366 80
imp 2367 80
imp 2355 2368
imp 2369 80
imp 2370 80
imp 332 2371
imp 2372 80
imp 2373 80
imp 330 2374
imp 2375 80
imp 2376 80
imp 321 2377
imp 2378 80
imp 2379 80
all 2380
imp 2381 80
imp 2382 80
all 2383
imp 2384 80
imp 2385 80
all 2386
imp 2387 80
imp 2388 80
all 2389
imp 2390 80
imp 2391 80
all 2392
imp 2393 80
imp 2394 80
all 2395
imp 2396 80
imp 2397 80
all 2398
imp 2399 80
imp 2400 80
all 2401
imp 2402 80
imp 311 2403
imp 295 2404
imp 463 2405
all 2406
all 2407
all 2408
imp 2409 80
imp 458 2410
imp 2411 80
imp 2412 80
imp 247 2413
imp 2414 80
imp 2415 80
all 2416
imp 2417 80
imp 2418 80
all 2419
imp 2420 80
imp 2421 577
all 2422
all 2423
all 2424
all 2425
imp 442 2426
imp 2339 2427
imp 2428 80
imp 2338 2429
imp 2430 80
+ 1152 1
= 2432 1333
imp 2433 80
all 2434
imp 2435 80
= 1924 217
imp 2437 80
all 2438
imp 2439 80
imp 2440 144
imp 2115 2441
imp 2436 2442
imp 2431 2443
imp 2321 2444
imp 2319 2445
imp 1407 2446
imp 1944 2447
imp 2304 2448
all 2449
all 2450
all 2451
all 2452
* 683 1820
= 2454 0
* 1333 1333
+ 2456 2305
* 1820 2134
* 683 2141
+ 2458 2459
+ 2457 2460
+ 2461 0
* 459 1333
+ 2463 2131
* 683 2134
* 1820 2141
+ 2465 2466
+ 2464 2467
+ 2468 51
= 2462 2469
imp 280 1890
all 2471
all 2472
all 2473
imp 2474 80
imp 274 2475
imp 2476 80
imp 2477 80
imp 247 2478
imp 2479 80
imp 2480 80
all 2481
imp 2482 80
imp 2483 80
all 2484
imp 2485 80
imp 221 2486
* 192 2192
+ 2488 2348
v n34
* 2490 2207
* 2342 2211
+ 2491 2492
+ 2489 2493
+ 2494 17
* 193 2192
+ 2496 2340
* 2342 2207
* 2490 2211
+ 2498 2499
+ 2497 2500
+ 2501 93
= 2495 2502
* 217 2192
+ 2504 2360
+ 2191 2505
+ 2506 1
* 218 2192
+ 2508 2356
+ 2199 2509
+ 2510 5
= 2507 2511
imp 2512 80
imp 178 2513
imp 2514 80
imp 2515 80
imp 2503 2516
imp 2517 80
imp 2518 80
imp 332 2519
imp 2520 80
imp 2521 80
imp 330 2522
imp 2523 80
imp 2524 80
imp 321 2525
imp 2526 80
imp 2527 80
all 2528
imp 2529 80
imp 2530 80
all 2531
imp 2532 80
imp 2533 80
all 2534
imp 2535 80
imp 2536 80
all 2537
imp 2538 80
imp 2539 80
all 2540
imp 2541 80
imp 2542 80
all 2543
imp 2544 80
imp 2545 80
all 2546
imp 2547 80
imp 2548 80
all 2549
imp 2550 80
imp 311 2551
imp 295 2552
imp 463 2553
all 2554
all 2555
all 2556
imp 2557 80
imp 458 2558
imp 2559 80
imp 2560 80
imp 247 2561
imp 2562 80
imp 2563 80
all 2564
imp 2565 80
imp 2566 80
all 2567
imp 2568 80
imp 2569 577
all 2570
all 2571
all 2572
all 2573
imp 442 2574
imp 437 2575
imp 2576 80
imp 2487 2577
imp 2578 80
+ 2170 1
= 2580 1820
imp 2581 80
all 2582
imp 2583 80
imp 2286 606
imp 2584 2585
imp 2579 2586
imp 220 2587
imp 2470 2588
imp 1685 2589
imp 2132 2590
imp 2455 2591
all 2592
all 2593
all 2594
all 2595
all 2596
* 681 683
= 2598 0
* 459 193
= 2600 0
* 1820 1820
+ 2602 2456
+ 2305 200
* 683 2604
* 193 459
+ 2606 2600
* 681 2607
+ 2605 2608
+ 2603 2609
+ 2610 0
* 1333 1820
+ 2612 2303
* 681 2604
* 683 2607
+ 2614 2615
+ 2613 2616
+ 2617 51
= 2611 2618
+ 1574 342
* 2018 2620
+ 1578 347
* 1827 2622
+ 2621 2623
+ 2017 2624
+ 2625 17
* 1827 2620
* 2018 2622
+ 2627 2628
+ 2025 2629
+ 2630 93
= 2626 2631
+ 1558 363
+ 2633 2033
+ 2634 1
+ 1566 371
+ 2636 2037
+ 2637 5
= 2635 2638
imp 2639 80
imp 178 2640
imp 2641 80
imp 2642 80
imp 2632 2643
imp 2644 80
imp 2645 80
imp 332 2646
imp 2647 80
imp 2648 80
imp 330 2649
imp 2650 80
imp 2651 80
imp 321 2652
imp 2653 80
imp 2654 80
all 2655
imp 2656 80
imp 2657 80
all 2658
imp 2659 80
imp 2660 80
all 2661
imp 2662 80
imp 2663 80
all 2664
imp 2665 80
imp 2666 80
all 2667
imp 2668 80
imp 2669 80
all 2670
imp 2671 80
imp 2672 80
all 2673
imp 2674 80
imp 2675 80
all 2676
imp 2677 80
imp 311 2678
imp 295 2679
imp 280 2680
all 2681
all 2682
all 2683
imp 2684 80
imp 274 2685
imp 2686 80
imp 2687 80
imp 247 2688
imp 2689 80
imp 2690 80
all 2691
imp 2692 80
imp 2693 80
all 2694
imp 2695 80
imp 221 2696
* 192 2342
+ 2698 2496
v n35
+ 2356 471
* 2700 2701
+ 2360 476
* 2490 2703
+ 2702 2704
+ 2699 2705
+ 2706 17
* 193 2342
+ 2708 2488
* 2490 2701
* 2700 2703
+ 2710 2711
+ 2709 2712
+ 2713 93
= 2707 2714
+ 2340 492
* 217 2342
+ 2717 2508
+ 2716 2718
+ 2719 1
+ 2348 500
* 218 2342
+ 2722 2504
+ 2721 2723
+ 2724 5
= 2720 2725
imp 2726 80
imp 178 2727
imp 2728 80
imp 2729 80
imp 2715 2730
imp 2731 80
imp 2732 80
imp 332 2733
imp 2734 80
imp 2735 80
imp 330 2736
imp 2737 80
imp 2738 80
imp 321 2739
imp 2740 80
imp 2741 80
all 2742
imp 2743 80
imp 2744 80
all 2745
imp 2746 80
imp 2747 80
all 2748
imp 2749 80
imp 2750 80
all 2751
imp 2752 80
imp 2753 80
all 2754
imp 2755 80
imp 2756 80
all 2757
imp 2758 80
imp 2759 80
all 2760
imp 2761 80
imp 2762 80
all 2763
imp 2764 80
imp 311 2765
imp 295 2766
imp 463 2767
all 2768
all 2769
all 2770
imp 2771 80
imp 458 2772
imp 2773 80
imp 2774 80
imp 247 2775
imp 2776 80
imp 2777 80
all 2778
imp 2779 80
imp 2780 80
all 2781
imp 2782 80
imp 2783 577
all 2784
all 2785
all 2786
all 2787
imp 442 2788
imp 437 2789
imp 2790 80
imp 2697 2791
imp 2792 80
s 1820
+ 2794 1
= 2795 683
imp 2796 80
all 2797
imp 2798 80
= 595 1333
imp 2800 80
all 2801
imp 2802 80
imp 2803 606
imp 2799 2804
imp 2793 2805
imp 220 2806
imp 2619 2807
imp 2601 2808
imp 2304 2809
imp 2599 2810
all 2811
all 2812
all 2813
all 2814
all 2815
all 2816
* 341 681
= 2818 0
* 683 683
+ 2820 2602
* 681 201
* 341 204
+ 2822 2823
+ 2821 2824
+ 2825 0
* 1820 683
+ 2827 2454
* 341 201
* 681 204
+ 2829 2830
+ 2828 2831
+ 2832 51
= 2826 2833
* 2192 343
* 2018 348
+ 2835 2836
+ 2191 2837
+ 2838 17
* 2018 343
* 2192 348
+ 2840 2841
+ 2199 2842
+ 2843 93
= 2839 2844
+ 364 2207
+ 2846 1
+ 372 2211
+ 2848 5
= 2847 2849
imp 2850 80
imp 178 2851
imp 2852 80
imp 2853 80
imp 2845 2854
imp 2855 80
imp 2856 80
imp 332 2857
imp 2858 80
imp 2859 80
imp 330 2860
imp 2861 80
imp 2862 80
imp 321 2863
imp 2864 80
imp 2865 80
all 2866
imp 2867 80
imp 2868 80
all 2869
imp 2870 80
imp 2871 80
all 2872
imp 2873 80
imp 2874 80
all 2875
imp 2876 80
imp 2877 80
all 2878
imp 2879 80
imp 2880 80
all 2881
imp 2882 80
imp 2883 80
all 2884
imp 2885 80
imp 2886 80
all 2887
imp 2888 80
imp 311 2889
imp 295 2890
imp 280 2891
all 2892
all 2893
all 2894
imp 2895 80
imp 274 2896
imp 2897 80
imp 2898 80
imp 247 2899
imp 2900 80
imp 2901 80
all 2902
imp 2903 80
imp 2904 80
all 2905
imp 2906 80
imp 221 2907
* 192 2490
+ 2909 2708
v n36
* 2911 472
* 2700 477
+ 2912 2913
+ 2910 2914
+ 2915 17
* 193 2490
+ 2917 2698
* 2700 472
* 2911 477
+ 2919 2920
+ 2918 2921
+ 2922 93
= 2916 2923
* 217 2490
+ 2925 2722
+ 493 2926
+ 2927 1
* 218 2490
+ 2929 2717
+ 501 2930
+ 2931 5
= 2928 2932
imp 2933 80
imp 178 2934
imp 2935 80
imp 2936 80
imp 2924 2937
imp 2938 80
imp 2939 80
imp 332 2940
imp 2941 80
imp 2942 80
imp 330 2943
imp 2944 80
imp 2945 80
imp 321 2946
imp 2947 80
imp 2948 80
all 2949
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
imp 311 2972
imp 295 2973
imp 463 2974
all 2975
all 2976
all 2977
imp 2978 80
imp 458 2979
imp 2980 80
imp 2981 80
imp 247 2982
imp 2983 80
imp 2984 80
all 2985
imp 2986 80
imp 2987 80
all 2988
imp 2989 80
imp 2990 577
all 2991
all 2992
all 2993
all 2994
imp 442 2995
imp 437 2996
imp 2997 80
imp 2908 2998
imp 2999 80
s 683
+ 3001 1
= 3002 681
imp 3003 80
all 3004
imp 3005 80
imp 3006 607
imp 3000 3007
imp 220 3008
imp 2834 3009
imp 195 3010
imp 2455 3011
imp 2819 3012
all 3013
all 3014
all 3015
all 3016
all 3017
all 3018
all 3019
* 339 341
= 3021 0
* 681 189
= 3023 0
* 681 681
+ 3025 197
* 339 204
+ 2829 3027
+ 3026 3028
+ 3029 0
* 189 681
+ 3031 3023
* 339 201
+ 3033 2823
+ 3032 3034
+ 3035 51
= 3030 3036
+ 2340 336
* 2342 343
+ 3039 2841
+ 3038 3040
+ 3041 17
+ 2348 354
* 2342 348
+ 2835 3044
+ 3043 3045
+ 3046 93
= 3042 3047
+ 2356 366
+ 364 3049
+ 3050 1
+ 2360 374
+ 372 3052
+ 3053 5
= 3051 3054
imp 3055 80
imp 178 3056
imp 3057 80
imp 3058 80
imp 3048 3059
imp 3060 80
imp 3061 80
imp 332 3062
imp 3063 80
imp 3064 80
imp 330 3065
imp 3066 80
imp 3067 80
imp 321 3068
imp 3069 80
imp 3070 80
all 3071
imp 3072 80
imp 3073 80
all 3074
imp 3075 80
imp 3076 80
all 3077
imp 3078 80
imp 3079 80
all 3080
imp 3081 80
imp 3082 80
all 3083
imp 3084 80
imp 3085 80
all 3086
imp 3087 80
imp 3088 80
all 3089
imp 3090 80
imp 3091 80
all 3092
imp 3093 80
imp 311 3094
imp 295 3095
imp 280 3096
all 3097
all 3098
all 3099
imp 3100 80
imp 274 3101
imp 3102 80
imp 3103 80
imp 247 3104
imp 3105 80
imp 3106 80
all 3107
imp 3108 80
imp 3109 80
all 3110
imp 3111 80
imp 221 3112
* 192 2700
+ 3114 467
v n37
* 3116 472
+ 3117 2920
+ 3115 3118
+ 3119 17
* 193 2700
+ 3121 483
* 3116 477
+ 2912 3123
+ 3122 3124
+ 3125 93
= 3120 3126
* 217 2700
+ 3128 495
+ 493 3129
+ 3130 1
* 218 2700
+ 3132 503
+ 501 3133
+ 3134 5
= 3131 3135
imp 3136 80
imp 178 3137
imp 3138 80
imp 3139 80
imp 3127 3140
imp 3141 80
imp 3142 80
imp 332 3143
imp 3144 80
imp 3145 80
imp 330 3146
imp 3147 80
imp 3148 80
imp 321 3149
imp 3150 80
imp 3151 80
all 3152
imp 3153 80
imp 3154 80
all 3155
imp 3156 80
imp 3157 80
all 3158
imp 3159 80
imp 3160 80
all 3161
imp 3162 80
imp 3163 80
all 3164
imp 3165 80
imp 3166 80
all 3167
imp 3168 80
imp 3169 80
all 3170
imp 3171 80
imp 3172 80
all 3173
imp 3174 80
imp 311 3175
imp 295 3176
imp 463 3177
all 3178
all 3179
all 3180
imp 3181 80
imp 458 3182
imp 3183 80
imp 3184 80
imp 247 3185
imp 3186 80
imp 3187 80
all 3188
imp 3189 80
imp 3190 80
all 3191
imp 3192 80
imp 3193 577
all 3194
all 3195
all 3196
all 3197
imp 442 3198
imp 437 3199
imp 3200 80
imp 3113 3201
imp 3202 80
= 589 341
imp 3204 80
all 3205
imp 3206 80
imp 3207 607
imp 3203 3208
imp 220 3209
imp 3037 3210
imp 195 3211
imp 3024 3212
imp 3022 3213
all 3214
all 3215
all 3216
all 3217
all 3218
all 3219
all 3220
all 3221
* 335 339
= 3223 0
* 335 204
+ 3033 3225
+ 198 3226
+ 3227 0
* 335 201
+ 3229 3027
+ 210 3230
+ 3231 51
= 3228 3232
* 2490 343
+ 3234 3044
+ 337 3235
+ 3236 17
* 2490 348
+ 3039 3238
+ 355 3239
+ 3240 93
= 3237 3241
imp 3242 382
imp 3243 80
imp 3244 80
imp 332 3245
imp 3246 80
imp 3247 80
imp 330 3248
imp 3249 80
imp 3250 80
imp 321 3251
imp 3252 80
imp 3253 80
all 3254
imp 3255 80
imp 3256 80
all 3257
imp 3258 80
imp 3259 80
all 3260
imp 3261 80
imp 3262 80
all 3263
imp 3264 80
imp 3265 80
all 3266
imp 3267 80
imp 3268 80
all 3269
imp 3270 80
imp 3271 80
all 3272
imp 3273 80
imp 3274 80
all 3275
imp 3276 80
imp 311 3277
imp 295 3278
imp 280 3279
all 3280
all 3281
all 3282
imp 3283 80
imp 274 3284
imp 3285 80
imp 3286 80
imp 247 3287
imp 3288 80
imp 3289 80
all 3290
imp 3291 80
imp 3292 80
all 3293
imp 3294 80
imp 221 3295
v n38
* 3297 472
+ 3298 3123
+ 468 3299
+ 3300 17
* 3297 477
+ 3117 3302
+ 484 3303
+ 3304 93
= 3301 3305
imp 3306 511
imp 3307 80
imp 3308 80
imp 332 3309
imp 3310 80
imp 3311 80
imp 330 3312
imp 3313 80
imp 3314 80
imp 321 3315
imp 3316 80
imp 3317 80
all 3318
imp 3319 80
imp 3320 80
all 3321
imp 3322 80
imp 3323 80
all 3324
imp 3325 80
imp 3326 80
all 3327
imp 3328 80
imp 3329 80
all 3330
imp 3331 80
imp 3332 80
all 3333
imp 3334 80
imp 3335 80
all 3336
imp 3337 80
imp 3338 80
all 3339
imp 3340 80
imp 311 3341
imp 295 3342
imp 463 3343
all 3344
all 3345
all 3346
imp 3347 80
imp 458 3348
imp 3349 80
imp 3350 80
imp 247 3351
imp 3352 80
imp 3353 80
all 3354
imp 3355 80
imp 3356 80
all 3357
imp 3358 80
imp 3359 577
all 3360
all 3361
all 3362
all 3363
imp 442 3364
imp 437 3365
imp 3366 80
imp 3296 3367
imp 3368 80
imp 3369 608
imp 220 3370
imp 3233 3371
imp 195 3372
imp 191 3373
imp 3224 3374
all 3375
all 3376
all 3377
all 3378
all 3379
all 3380
all 3381
all 3382
all 3383
* 333 185
= 3385 0
* 333 204
+ 202 3387
+ 198 3388
+ 3389 0
* 333 201
+ 3391 212
+ 210 3392
+ 3393 51
= 3390 3394
* 2700 343
+ 3396 349
+ 337 3397
+ 3398 17
* 2700 348
+ 356 3400
+ 355 3401
+ 3402 93
= 3399 3403
imp 3404 382
imp 3405 80
imp 3406 80
imp 332 3407
imp 3408 80
imp 3409 80
imp 330 3410
imp 3411 80
imp 3412 80
imp 321 3413
imp 3414 80
imp 3415 80
all 3416
imp 3417 80
imp 3418 80
all 3419
imp 3420 80
imp 3421 80
all 3422
imp 3423 80
imp 3424 80
all 3425
imp 3426 80
imp 3427 80
all 3428
imp 3429 80
imp 3430 80
all 3431
imp 3432 80
imp 3433 80
all 3434
imp 3435 80
imp 3436 80
all 3437
imp 3438 80
imp 311 3439
imp 295 3440
imp 280 3441
all 3442
all 3443
all 3444
imp 3445 80
imp 274 3446
imp 3447 80
imp 3448 80
imp 247 3449
imp 3450 80
imp 3451 80
all 3452
imp 3453 80
imp 3454 80
all 3455
imp 3456 80
imp 221 3457
v n39
* 3459 472
+ 3460 478
+ 468 3461
+ 3462 17
* 3459 477
+ 485 3464
+ 484 3465
+ 3466 93
= 3463 3467
imp 3468 511
imp 3469 80
imp 3470 80
imp 332 3471
imp 3472 80
imp 3473 80
imp 330 3474
imp 3475 80
imp 3476 80
imp 321 3477
imp 3478 80
imp 3479 80
all 3480
imp 3481 80
imp 3482 80
all 3483
imp 3484 80
imp 3485 80
all 3486
imp 3487 80
imp 3488 80
all 3489
imp 3490 80
imp 3491 80
all 3492
imp 3493 80
imp 3494 80
all 3495
imp 3496 80
imp 3497 80
all 3498
imp 3499 80
imp 3500 80
all 3501
imp 3502 80
imp 311 3503
imp 295 3504
imp 463 3505
all 3506
all 3507
all 3508
imp 3509 80
imp 458 3510
imp 3511 80
imp 3512 80
imp 247 3513
imp 3514 80
imp 3515 80
all 3516
imp 3517 80
imp 3518 80
all 3519
imp 3520 80
imp 3521 577
all 3522
all 3523
all 3524
all 3525
imp 442 3526
imp 437 3527
imp 3528 80
imp 3458 3529
imp 3530 80
imp 3531 608
imp 220 3532
imp 3395 3533
imp 195 3534
imp 191 3535
imp 3386 3536
all 3537
all 3538
all 3539
all 3540
all 3541
all 3542
all 3543
all 3544
all 3545
all 3546
mp 626 1318 1318
spec 625 184 3548
spec 3547 185 3549
spec 3384 188 3550
spec 3222 189 3551
spec 3020 192 3552
spec 2817 193 3553
spec 2597 217 3554
spec 2453 218 3555
spec 2302 93 3556
spec 2130 17 3557
spec 1942 5 3558
spec 1683 1 3559
mp 187 3560 1318
mp 191 3561 1318
mp 195 3562 1318
mp 216 3563 1318
mp 220 3564 1318
mp 587 3565 1318
mp 593 3566 1318
mp 599 3567 1318
mp 605 3568 1318
mp 144 1405 3569
= 1 5
spec 91 1 1318
spec 90 5 3572
= 1 17
refl 5
law 3575
subst 3574 5 0 1318 3576
subst 85 0 5 3577 1318
mp 3571 3573 3578
mp 136 3570 3579
mp 1378 1379 3580
intro 3581
dne 3582
intro 3583
= 601 51
imp 3585 80
all 3586
imp 3587 80
= 595 51
imp 3589 80
all 3590
imp 3591 80
= 438 5
imp 3593 80
all 3594
imp 3595 80
= 595 5
imp 3597 80
all 3598
imp 3599 80
imp 3596 3600
imp 3592 3601
= 1666 17
imp 3603 80
all 3604
imp 3605 80
= 1666 5
imp 3607 80
all 3608
imp 3609 80
imp 89 3610
imp 3606 3611
all 3612
spec 106 628 1318
spec 3613 51 3614
spec 3602 218 3615
= 628 51
= 600 1
imp 3618 3600
spec 91 628 1318
spec 3619 51 3620
= 125 51
= 1 193
refl 217
law 3624
subst 3623 217 0 1318 3625
refl 51
law 3627
subst 3622 0 217 3626 3628
mp 3617 3621 3629
mp 3588 3616 3630
+ 217 1
= 3632 217
imp 3633 80
all 3634
imp 3635 80
+ 193 1
= 3637 5
imp 3638 80
all 3639
imp 3640 80
imp 3641 3596
imp 1537 3642
= 438 17
imp 3644 80
all 3645
imp 3646 80
imp 89 3596
imp 3647 3648
all 3649
spec 106 51 1318
spec 3650 218 3651
spec 3643 218 3652
= 0 218
imp 3654 80
= 2 217
imp 3656 80
all 3657
imp 3658 80
imp 772 3596
imp 83 3660
spec 147 0 1318
spec 3661 218 3662
spec 83 218 1318
mp 3659 3663 3664
refl 0
law 3666
subst 123 0 218 1318 3667
mp 221 1318 3668
intro 3669
mp 3655 3665 3670
mp 442 3653 3671
= 218 218
imp 567 3641
spec 91 218 1318
spec 3674 218 3675
refl 218
law 3677
mp 3673 3676 3678
mp 3636 3672 3679
mp 442 3631 3680
mp 605 3584 3681
intro 3682
* 193 1
= 3684 0
imp 124 1533
imp 3685 3686
spec 182 217 1318
spec 3687 218 3688
mp 220 3689 1318
mp 1374 3690 1318
mp 437 3683 3691
mp 1307 1318 3692
intro 3693
imp 437 80
spec 121 1 1318
= 109 93
imp 3697 80
all 3698
imp 3699 80
imp 102 144
imp 3700 3701
all 1389
spec 106 125 1318
spec 3703 5 3704
spec 3702 1 3705
= 601 192
imp 3707 80
all 3708
imp 3709 80
= 7 93
imp 3711 80
all 3712
imp 3713 80
imp 3710 3714
imp 1670 3715
imp 1665 3716
imp 1660 3717
imp 1431 3718
imp 1429 3719
imp 1411 3720
imp 1409 3721
imp 1407 3722
imp 599 174
imp 593 3724
imp 1928 3725
imp 1923 3726
imp 195 3727
imp 1700 3728
imp 191 3729
imp 187 3730
imp 1685 3731
all 3732
imp 1670 174
imp 1665 3734
imp 2115 3735
imp 2110 3736
imp 1411 3737
imp 1959 3738
imp 1409 3739
imp 1407 3740
imp 1944 3741
all 3742
all 3743
imp 593 174
imp 1928 3745
imp 2286 3746
imp 2281 3747
imp 191 3748
imp 2147 3749
imp 187 3750
imp 1685 3751
imp 2132 3752
all 3753
all 3754
all 3755
= 629 184
imp 3757 80
all 3758
imp 3759 80
imp 3760 174
imp 2115 3761
imp 2436 3762
imp 2431 3763
imp 2321 3764
imp 2319 3765
imp 1407 3766
imp 1944 3767
imp 2304 3768
all 3769
all 3770
all 3771
all 3772
imp 2286 634
imp 2584 3774
imp 2579 3775
imp 220 3776
imp 2470 3777
imp 1685 3778
imp 2132 3779
imp 2455 3780
all 3781
all 3782
all 3783
all 3784
all 3785
imp 2803 634
imp 2799 3787
imp 2793 3788
imp 220 3789
imp 2619 3790
imp 2601 3791
imp 2304 3792
imp 2599 3793
all 3794
all 3795
all 3796
all 3797
all 3798
all 3799
imp 3006 635
imp 3000 3801
imp 220 3802
imp 2834 3803
imp 195 3804
imp 2455 3805
imp 2819 3806
all 3807
all 3808
all 3809
all 3810
all 3811
all 3812
all 3813
imp 3207 635
imp 3203 3815
imp 220 3816
imp 3037 3817
imp 195 3818
imp 3024 3819
imp 3022 3820
all 3821
all 3822
all 3823
all 3824
all 3825
all 3826
all 3827
all 3828
imp 3369 636
imp 220 3830
imp 3233 3831
imp 195 3832
imp 191 3833
imp 3224 3834
all 3835
all 3836
all 3837
all 3838
all 3839
all 3840
all 3841
all 3842
all 3843
imp 3531 636
imp 220 3845
imp 3395 3846
imp 195 3847
imp 191 3848
imp 3386 3849
all 3850
all 3851
all 3852
all 3853
all 3854
all 3855
all 3856
all 3857
all 3858
all 3859
mp 654 1318 1318
spec 653 184 3861
spec 3860 185 3862
spec 3844 188 3863
spec 3829 189 3864
spec 3814 192 3865
spec 3800 193 3866
spec 3786 217 3867
spec 3773 218 3868
spec 3756 93 3869
spec 3744 17 3870
spec 3733 5 3871
spec 3723 1 3872
mp 187 3873 1318
mp 191 3874 1318
mp 195 3875 1318
mp 216 3876 1318
mp 220 3877 1318
mp 587 3878 1318
mp 593 3879 1318
mp 599 3880 1318
mp 633 3881 1318
mp 174 3706 3882
= 17 1
imp 3884 102
spec 91 5 1318
spec 3885 1 3886
refl 1
law 3888
subst 3571 1 0 1318 3889
subst 3884 0 1 3890 1318
mp 85 3887 3891
mp 89 3883 3892
mp 120 3696 3893
intro 3894
dne 3895
intro 3896
= 629 51
imp 3898 80
all 3899
imp 3900 80
= 601 5
imp 3902 80
all 3903
imp 3904 80
imp 3596 3905
imp 3588 3906
= 595 17
imp 3908 80
all 3909
imp 3910 80
imp 89 3600
imp 3911 3912
all 3913
spec 106 1390 1318
spec 3914 51 3915
spec 3907 217 3916
= 1390 51
= 628 1
imp 3919 3905
spec 91 1390 1318
spec 3920 51 3921
= 1 217
subst 3923 218 0 1318 3678
subst 3622 0 218 3924 3628
mp 3918 3922 3925
mp 3901 3917 3926
= 3637 193
imp 3928 80
all 3929
imp 3930 80
+ 192 1
= 3932 5
imp 3933 80
all 3934
imp 3935 80
imp 3936 3596
imp 1803 3937
spec 3650 217 3651
spec 3938 217 3939
= 0 217
imp 3941 80
= 2 193
imp 3943 80
all 3944
imp 3945 80
spec 3661 217 3662
spec 83 217 1318
mp 3946 3947 3948
subst 123 0 217 1318 3667
mp 437 1318 3950
intro 3951
mp 3942 3949 3952
mp 1537 3940 3953
= 217 217
imp 1642 3936
spec 91 217 1318
spec 3956 217 3957
mp 3955 3958 3625
mp 3931 3954 3959
mp 1537 3927 3960
mp 633 3897 3961
mp 1307 1318 3962
intro 3963
= 657 1305
= 225 657
refl 225
law 3967
subst 3966 0 218 3924 3968
subst 3965 0 217 3626 3969
mp 1307 1318 3970
intro 3971
mp 3695 3964 3972
intro 3973
dne 3974
mp 1307 1318 3975
intro 3976
mp 1374 3694 3977
intro 3978
dne 3979
intro 3980
mp 123 1318 1318
intro 3982
intro 3983
mp 659 1318 3984
intro 3985
dne 3986
mp 123 3981 3987
intro 3988
mp 179 1318 1318
intro 3990
intro 3991
mp 659 1318 3992
intro 3993
dne 3994
mp 179 3989 3995
intro 3996
mp 660 1318 1318
intro 3998
intro 3999
mp 1311 1318 4000
intro 4001
dne 4002
mp 660 3997 4003
intro 4004
mp 1309 1318 1318
intro 4006
intro 4007
mp 1311 1318 4008
intro 4009
dne 4010
mp 1309 4005 4011
intro 4012
mp 1312 1318 1318
intro 4014
intro 4015
mp 1314 1318 4016
intro 4017
dne 4018
mp 1312 4013 4019
intro 4020
mp 1308 1318 1318
intro 4022
intro 4023
mp 1314 1318 4024
intro 4025
dne 4026
mp 1308 4021 4027
intro 4028
mp 1315 4029 1318
intro 4030
= 166 184
imp 4032 80
all 4033
imp 4034 80
= 7 184
imp 4036 80
all 4037
imp 4038 80
imp 4035 4039
spec 176 188 1318
spec 4040 189 4041
mp 1325 4042 1318
mp 593 4031 4043
intro 4044
mp 1367 1318 1318
intro 4046
intro 4047
mp 1369 1318 4048
intro 4049
dne 4050
mp 1367 4045 4051
intro 4052
mp 599 1318 1318
intro 4054
intro 4055
mp 1369 1318 4056
intro 4057
dne 4058
mp 599 4053 4059
intro 4060
mp 1370 1318 1318
intro 4062
intro 4063
mp 1372 1318 4064
intro 4065
dne 4066
mp 1370 4061 4067
intro 4068
mp 1325 1318 1318
intro 4070
intro 4071
mp 1372 1318 4072
intro 4073
dne 4074
mp 1325 4069 4075
intro 4076
mp 1373 4077 1318
intro 4078
mp 1317 1318 4079
imp 437 1374
imp 4081 80
= 1 51
subst 4083 51 93 1318 3628
mp 1308 1318 4084
subst 123 0 17 1318 3667
mp 1309 1318 4086
subst 123 0 5 1318 3667
mp 179 1318 4088
subst 123 0 1 1318 3667
mp 123 4089 4090
intro 4091
mp 660 4087 4092
intro 4093
mp 1312 4085 4094
intro 4095
intro 4096
mp 771 1318 1318
intro 4098
intro 4099
mp 773 1318 4100
intro 4101
dne 4102
mp 771 4097 4103
intro 4104
mp 770 1318 1318
intro 4106
intro 4107
mp 773 1318 4108
intro 4109
dne 4110
mp 770 4105 4111
intro 4112
mp 774 1318 1318
intro 4114
intro 4115
mp 776 1318 4116
intro 4117
dne 4118
mp 774 4113 4119
intro 4120
mp 769 1318 1318
intro 4122
intro 4123
mp 776 1318 4124
intro 4125
dne 4126
mp 769 4121 4127
intro 4128
mp 777 1318 1318
intro 4130
intro 4131
mp 779 1318 4132
intro 4133
dne 4134
mp 777 4129 4135
intro 4136
mp 768 1318 1318
intro 4138
intro 4139
mp 779 1318 4140
intro 4141
dne 4142
mp 768 4137 4143
intro 4144
imp 680 419
all 4146
all 4147
all 4148
imp 4149 80
imp 676 4150
imp 4151 80
imp 4152 80
imp 247 4153
imp 4154 80
imp 4155 80
all 4156
imp 4157 80
imp 4158 80
all 4159
imp 4160 80
= 1439 234
imp 4162 80
all 4163
imp 4164 80
+ 239 1437
= 17 4166
imp 4167 80
all 4168
imp 4169 80
imp 4170 80
imp 4165 4171
imp 4172 80
imp 680 1515
all 4174
all 4175
all 4176
imp 4177 80
imp 4173 4178
imp 4179 80
imp 4180 80
imp 247 4181
imp 4182 80
imp 4183 80
all 4184
imp 4185 80
imp 4186 80
all 4187
imp 4188 80
= 51 218
= 0 93
imp 769 772
imp 4192 80
imp 4193 80
imp 4191 4194
imp 4195 80
imp 4196 80
imp 4190 4197
imp 4198 80
imp 4189 4199
= 1705 234
imp 4201 80
all 4202
imp 4203 80
+ 239 1703
= 17 4205
imp 4206 80
all 4207
imp 4208 80
imp 4209 80
imp 4204 4210
imp 4211 80
imp 680 1781
all 4213
all 4214
all 4215
imp 4216 80
imp 4212 4217
imp 4218 80
imp 4219 80
imp 247 4220
imp 4221 80
imp 4222 80
all 4223
imp 4224 80
imp 4225 80
all 4226
imp 4227 80
= 51 217
imp 3654 775
imp 4230 80
imp 4231 80
imp 4229 4232
imp 4233 80
imp 4228 4234
all 4235
= 1967 234
imp 4237 80
all 4238
imp 4239 80
+ 239 1965
= 17 4241
imp 4242 80
all 4243
imp 4244 80
imp 4245 80
imp 4240 4246
imp 4247 80
imp 680 958
all 4249
all 4250
all 4251
imp 4252 80
imp 4248 4253
imp 4254 80
imp 4255 80
imp 247 4256
imp 4257 80
imp 4258 80
all 4259
imp 4260 80
imp 4261 80
all 4262
imp 4263 80
= 51 193
imp 4265 778
imp 4266 80
imp 4264 4267
all 4268
all 4269
imp 680 548
all 4271
all 4272
all 4273
imp 4274 80
imp 676 4275
imp 4276 80
imp 4277 80
imp 247 4278
imp 4279 80
imp 4280 80
all 4281
imp 4282 80
imp 4283 80
all 4284
imp 4285 80
imp 4286 780
all 4287
all 4288
all 4289
+ 503 684
* 1560 4291
+ 495 688
* 469 4293
+ 4292 4294
+ 1559 4295
+ 4296 17
* 469 4291
* 1560 4293
+ 4298 4299
+ 1567 4300
+ 4301 93
= 4297 4302
+ 483 701
+ 4304 1575
+ 4305 1
+ 467 706
+ 4307 1579
+ 4308 5
= 4306 4309
imp 4310 80
imp 178 4311
imp 4312 80
imp 4313 80
imp 4303 4314
imp 4315 80
imp 4316 80
imp 332 4317
imp 4318 80
imp 4319 80
imp 330 4320
imp 4321 80
imp 4322 80
imp 321 4323
imp 4324 80
imp 4325 80
all 4326
imp 4327 80
imp 4328 80
all 4329
imp 4330 80
imp 4331 80
all 4332
imp 4333 80
imp 4334 80
all 4335
imp 4336 80
imp 4337 80
all 4338
imp 4339 80
imp 4340 80
all 4341
imp 4342 80
imp 4343 80
all 4344
imp 4345 80
imp 4346 80
all 4347
imp 4348 80
imp 311 4349
imp 295 4350
imp 680 4351
all 4352
all 4353
all 4354
imp 4355 80
imp 676 4356
imp 4357 80
imp 4358 80
imp 247 4359
imp 4360 80
imp 4361 80
all 4362
imp 4363 80
imp 4364 80
all 4365
imp 4366 80
imp 4367 780
all 4368
all 4369
all 4370
all 4371
* 1827 685
* 1560 689
+ 4373 4374
+ 1826 4375
+ 4376 17
* 1560 685
* 1827 689
+ 4378 4379
+ 1834 4380
+ 4381 93
= 4377 4382
+ 702 1842
+ 4384 1
+ 707 1846
+ 4386 5
= 4385 4387
imp 4388 80
imp 178 4389
imp 4390 80
imp 4391 80
imp 4383 4392
imp 4393 80
imp 4394 80
imp 332 4395
imp 4396 80
imp 4397 80
imp 330 4398
imp 4399 80
imp 4400 80
imp 321 4401
imp 4402 80
imp 4403 80
all 4404
imp 4405 80
imp 4406 80
all 4407
imp 4408 80
imp 4409 80
all 4410
imp 4411 80
imp 4412 80
all 4413
imp 4414 80
imp 4415 80
all 4416
imp 4417 80
imp 4418 80
all 4419
imp 4420 80
imp 4421 80
all 4422
imp 4423 80
imp 4424 80
all 4425
imp 4426 80
imp 311 4427
imp 295 4428
imp 680 4429
all 4430
all 4431
all 4432
imp 4433 80
imp 676 4434
imp 4435 80
imp 4436 80
imp 247 4437
imp 4438 80
imp 4439 80
all 4440
imp 4441 80
imp 4442 80
all 4443
imp 4444 80
imp 4445 780
all 4446
all 4447
all 4448
all 4449
all 4450
+ 2016 363
* 2018 685
+ 4453 4379
+ 4452 4454
+ 4455 17
+ 2024 371
* 2018 689
+ 4373 4458
+ 4457 4459
+ 4460 93
= 4456 4461
+ 2032 342
+ 702 4463
+ 4464 1
+ 2036 347
+ 707 4466
+ 4467 5
= 4465 4468
imp 4469 80
imp 178 4470
imp 4471 80
imp 4472 80
imp 4462 4473
imp 4474 80
imp 4475 80
imp 332 4476
imp 4477 80
imp 4478 80
imp 330 4479
imp 4480 80
imp 4481 80
imp 321 4482
imp 4483 80
imp 4484 80
all 4485
imp 4486 80
imp 4487 80
all 4488
imp 4489 80
imp 4490 80
all 4491
imp 4492 80
imp 4493 80
all 4494
imp 4495 80
imp 4496 80
all 4497
imp 4498 80
imp 4499 80
all 4500
imp 4501 80
imp 4502 80
all 4503
imp 4504 80
imp 4505 80
all 4506
imp 4507 80
imp 311 4508
imp 295 4509
imp 680 4510
all 4511
all 4512
all 4513
imp 4514 80
imp 676 4515
imp 4516 80
imp 4517 80
imp 247 4518
imp 4519 80
imp 4520 80
all 4521
imp 4522 80
imp 4523 80
all 4524
imp 4525 80
imp 4526 780
all 4527
all 4528
all 4529
all 4530
all 4531
all 4532
* 2192 685
+ 4534 4458
+ 364 4535
+ 4536 17
* 2192 689
+ 4453 4538
+ 372 4539
+ 4540 93
= 4537 4541
imp 4542 714
imp 4543 80
imp 4544 80
imp 332 4545
imp 4546 80
imp 4547 80
imp 330 4548
imp 4549 80
imp 4550 80
imp 321 4551
imp 4552 80
imp 4553 80
all 4554
imp 4555 80
imp 4556 80
all 4557
imp 4558 80
imp 4559 80
all 4560
imp 4561 80
imp 4562 80
all 4563
imp 4564 80
imp 4565 80
all 4566
imp 4567 80
imp 4568 80
all 4569
imp 4570 80
imp 4571 80
all 4572
imp 4573 80
imp 4574 80
all 4575
imp 4576 80
imp 311 4577
imp 295 4578
imp 680 4579
all 4580
all 4581
all 4582
imp 4583 80
imp 676 4584
imp 4585 80
imp 4586 80
imp 247 4587
imp 4588 80
imp 4589 80
all 4590
imp 4591 80
imp 4592 80
all 4593
imp 4594 80
imp 4595 780
all 4596
all 4597
all 4598
all 4599
all 4600
all 4601
all 4602
* 2342 685
+ 4604 690
+ 364 4605
+ 4606 17
* 2342 689
+ 694 4608
+ 372 4609
+ 4610 93
= 4607 4611
imp 4612 714
imp 4613 80
imp 4614 80
imp 332 4615
imp 4616 80
imp 4617 80
imp 330 4618
imp 4619 80
imp 4620 80
imp 321 4621
imp 4622 80
imp 4623 80
all 4624
imp 4625 80
imp 4626 80
all 4627
imp 4628 80
imp 4629 80
all 4630
imp 4631 80
imp 4632 80
all 4633
imp 4634 80
imp 4635 80
all 4636
imp 4637 80
imp 4638 80
all 4639
imp 4640 80
imp 4641 80
all 4642
imp 4643 80
imp 4644 80
all 4645
imp 4646 80
imp 311 4647
imp 295 4648
imp 680 4649
all 4650
all 4651
all 4652
imp 4653 80
imp 676 4654
imp 4655 80
imp 4656 80
imp 247 4657
imp 4658 80
imp 4659 80
all 4660
imp 4661 80
imp 4662 80
all 4663
imp 4664 80
imp 4665 780
all 4666
all 4667
all 4668
all 4669
all 4670
all 4671
all 4672
all 4673
mp 1303 1318 1318
spec 790 184 4675
spec 4674 185 4676
spec 4603 188 4677
spec 4533 189 4678
spec 4451 192 4679
spec 4372 193 4680
spec 4290 93 4681
spec 4270 17 4682
spec 4236 5 4683
spec 4200 1 4684
s 320
+ 4686 1
* 275 5
s 4688
= 4687 4689
imp 4690 80
all 4691
imp 4692 80
* 1 4689
+ 4694 320
= 17 4695
imp 4696 80
all 4697
imp 4698 80
imp 4699 80
imp 4693 4700
imp 4701 80
= 276 193
imp 4703 80
all 4704
imp 4705 80
imp 4706 1515
all 4707
all 4708
all 4709
imp 4710 80
imp 4702 4711
imp 4712 80
imp 4713 80
imp 247 4714
imp 4715 80
imp 4716 80
all 4717
imp 4718 80
imp 4719 80
all 4720
imp 4721 80
subst 4722 217 0 1318 1318
mp 4161 4685 4723
mp 780 4145 4724
intro 4725
mp 436 1318 1318
intro 4727
intro 4728
mp 586 1318 4729
intro 4730
dne 4731
mp 221 4732 1318
mp 435 4726 4733
intro 4734
mp 221 1318 1318
intro 4736
intro 4737
mp 4081 1318 4738
intro 4739
dne 4740
mp 221 4735 4741
intro 4742
mp 437 1318 1318
intro 4744
intro 4745
mp 4081 1318 4746
intro 4747
dne 4748
mp 437 4743 4749
intro 4750
+ 193 0
= 4752 657
imp 1533 124
imp 4754 80
imp 4753 4755
imp 3685 4756
spec 663 217 1318
spec 4757 218 4758
mp 220 4759 1318
mp 1307 4760 1318
mp 4082 4751 4761
intro 4762
mp 1316 4080 4763
intro 4764
intro 4765
intro 4766
intro 4767
intro 4768
intro 4769
intro 4770
intro 4771
gen 4772
gen 4773
gen 4774
gen 4775
gen 4776
gen 4777
gen 4778
gen 4779
gen 4780
gen 4781
gen 4782
gen 4783
intro 4784
intro 4785
intro 4786
intro 4787
mp 791 1318 1318
intro 4789
intro 4790
mp 1302 1318 4791
intro 4792
dne 4793
intro 4794
mp 1304 4788 4795
intro 4796
subst 3884 1 0 1318 1318
mp 179 1318 4798
mp 123 4799 1318
intro 4800
intro 4801
+ 17 0
= 4803 1
add0 1
law 4805
subst 4804 657 1 4806 1318
= 1 4803
add0 5
law 4809
refl 656
law 4811
subst 4808 656 5 4810 4812
subst 3884 656 1 4807 4813
subst 3574 5 1 4814 3576
subst 85 5 0 1318 4815
mp 123 1318 4816
intro 4817
dne 4818
intro 4819
= 67 0
imp 124 1309
imp 4821 4822
spec 182 5 1318
spec 4823 1 4824
mp 178 4825 1318
mp 124 4826 1318
mp 179 4820 4827
mp 123 1318 4828
intro 4829
mp 124 4830 3983
intro 4831
dne 4832
mp 123 4802 4833
intro 4834
mp 85 4835 4814
intro 4836
intro 4837
gen 4838
gen 4839
mp 664 4797 4840
intro 4841
intro 1318
mp 655 4842 4843
intro 4844
mp 627 4845 4843
intro 4846
spec 130 1 1318
mp 124 4848 1318
* 0 125
= 153 4850
* 93 125
= 4852 4850
= 93 0
imp 4853 4854
* 218 125
= 4856 154
imp 4857 568
all 4858
spec 162 17 1318
spec 4859 0 4860
spec 4855 1 4861
mp 4851 4862 1318
intro 4863
* 93 6
= 4865 1
= 331 1
* 0 6
= 1 4868
spec 49 125 1318
refl 4850
law 4871
subst 4869 4850 0 4870 4872
subst 4867 0 4850 4873 1318
* 93 1
= 4865 4875
subst 3574 5 125 1318 3576
refl 153
law 4878
subst 4876 125 5 4877 4879
subst 4866 66 4850 4874 4880
mp 4851 4864 4881
mp 1309 1318 4882
intro 4883
gen 4884
mp 128 4849 4885
intro 4886
dne 4887
intro 4888
intro 4889
gen 4890
gen 4891
mp 183 4847 4892
intro 4893
= 7 165
imp 4895 80
all 4896
imp 4897 80
+ 51 17
s 4899
= 109 4900
imp 4901 80
all 4902
imp 4903 80
+ 4900 1
= 4905 5
imp 4906 80
all 4907
imp 4908 80
imp 4909 144
imp 4904 4910
s 438
spec 3703 4912 3704
spec 4911 5 4913
= 8 164
imp 4915 80
all 4916
imp 4917 80
spec 115 1 1318
spec 114 438 4919
+ 1 51
= 4921 438
spec 4916 51 1318
spec 15 1 1318
spec 14 51 4924
mp 4922 4923 4925
intro 4926
mp 4918 4920 4927
mp 4898 4914 4928
mp 170 4929 1318
intro 4930
gen 4931
gen 4932
mp 177 4894 4933
intro 4934
imp 98 80
= 154 153
= 25 93
imp 4938 80
all 4939
imp 4940 80
= 94 218
imp 4942 80
all 4943
imp 4944 80
= 153 4852
= 17 93
imp 4946 4947
imp 4945 4948
+ 218 1
= 4950 17
imp 4951 80
all 4952
imp 4953 80
= 4852 154
= 93 5
imp 4955 4956
imp 4954 4957
all 4958
spec 159 5 1318
spec 4959 17 4960
spec 4949 1 4961
= 4950 5
imp 4963 80
all 4964
imp 4965 80
imp 4966 80
= 8 218
imp 4968 80
all 4969
imp 4970 80
imp 4967 4971
spec 138 17 1318
spec 4972 5 4973
mp 4936 4974 1318
mp 4941 4962 4975
= 1 4865
subst 4977 153 154 1318 4879
mp 4937 4976 4978
subst 3574 5 17 4979 3576
mp 37 1318 4980
intro 4981
= 4950 93
imp 4983 80
all 4984
imp 4985 80
= 4852 153
= 93 17
imp 4987 4988
imp 4986 4989
= 3632 17
imp 4991 80
all 4992
imp 4993 80
imp 4994 4858
all 4995
spec 159 17 1318
spec 4996 5 4997
spec 4990 1 4998
mp 98 4999 1318
mp 155 5000 1318
mp 37 1318 5001
intro 5002
mp 4936 4982 5003
intro 5004
dne 5005
intro 5006
gen 5007
gen 5008
gen 5009
mp 163 4935 5010
intro 5011
* 1 6
= 5013 0
= 218 4950
= 1 1306
+ 93 0
add0 93
law 5018
refl 5017
law 5020
subst 5016 5017 93 5019 5021
subst 5015 0 1 3890 5022
subst 1245 94 17 1318 5023
intro 5024
+ 61 1
= 5026 0
* 5 17
+ 5028 1
= 5029 0
imp 5030 123
spec 151 61 1318
spec 5031 1 5032
+ 5028 5
= 5034 1
* 5 108
= 1 5036
mulS 1 5
law 5038
refl 5013
law 5040
subst 5037 5013 5026 5039 5041
subst 5035 5013 0 1318 5042
mp 5027 5033 5043
mp 123 5025 5044
intro 5045
+ 4865 5013
+ 4865 0
= 5047 5048
+ 1 5036
= 5050 657
= 5036 0
imp 5051 5052
* 17 275
+ 1 5054
= 5055 13
= 5054 5
imp 5056 5057
all 5058
spec 46 5013 1318
spec 5059 0 5060
spec 5053 4865 5061
* 218 108
+ 5063 5036
= 5064 1
* 94 6
+ 218 5
* 5067 108
= 5068 1
* 17 6
* 93 108
= 5071 1
+ 5063 0
= 1 5073
add0 4865
law 5075
refl 5048
law 5077
subst 5074 5048 4865 5076 5078
= 1 5063
refl 4865
law 5081
subst 5080 4865 5070 1318 5082
subst 5072 4865 5048 5079 5083
* 1 108
= 5068 5085
refl 5066
law 5087
subst 5086 94 17 1318 5088
subst 5069 5070 5048 5084 5089
* 5 93
+ 5091 93
+ 61 5092
+ 1 5093
= 1 5068
+ 1 93
* 5096 164
+ 5 218
* 5098 4899
= 5099 1
+ 1 61
+ 5101 5092
+ 5 5028
+ 5103 1
+ 5 5029
= 5104 5105
spec 23 1 1318
spec 22 61 5107
spec 5106 5092 5108
* 1 164
* 93 164
+ 5110 5111
* 5 4899
* 218 4899
+ 5113 5114
= 5115 1
+ 5101 5111
+ 5103 5114
= 5118 5104
= 5114 1
+ 93 5091
+ 1 218
= 4950 5122
spec 15 93 1318
spec 5123 5091 5124
* 93 51
* 93 5
+ 5126 5127
* 218 51
* 218 17
+ 5129 5130
= 5131 1
+ 93 5127
+ 218 5130
= 5134 4950
* 218 1
* 1 218
= 5136 5137
spec 63 93 1318
spec 5138 5 5139
refl 5133
law 5141
subst 5135 5127 5091 5140 5142
+ 1 5130
= 5131 5144
spec 53 93 1318
refl 5128
law 5147
subst 5145 5126 93 5146 5148
subst 5132 5133 5121 5143 5149
* 218 438
+ 5129 5136
= 5151 5152
* 217 8
* 217 5
* 217 1
+ 5155 5156
= 5154 5157
all 5158
spec 71 93 1318
spec 5159 51 5160
spec 5153 5 5161
subst 5120 5128 5121 5150 5162
subst 5120 5121 5092 5125 5163
refl 5117
law 5165
subst 5119 5111 5092 5164 5166
+ 1 5114
= 5115 5168
= 5113 1
+ 52 61
* 5 51
+ 5172 5028
+ 1 5028
= 5173 5174
spec 53 1 1318
refl 5171
law 5177
subst 5175 52 1 5176 5178
* 5 438
+ 5172 56
= 5180 5181
spec 71 1 1318
spec 70 51 5183
spec 5182 5 5184
subst 5170 5171 5101 5179 5185
refl 5112
law 5187
subst 5169 5110 5101 5186 5188
subst 5116 5117 5102 5167 5189
* 5098 1
+ 56 5136
= 5191 5192
spec 77 1 1318
spec 76 93 5194
spec 5193 164 5195
subst 5100 5112 5102 5190 5196
subst 5100 5102 5094 5109 5197
* 5096 6
* 5098 108
= 5200 5191
= 108 1
+ 5 51
= 25 42
spec 15 5 1318
spec 5204 51 5205
+ 17 51
= 1 5207
= 5207 1
s 656
s 4803
= 5211 125
refl 5210
law 5213
subst 5212 656 5 4810 5214
addS 5 0
law 5216
subst 5209 5210 6 5215 5217
refl 5203
law 5219
subst 5208 5203 6 5218 5220
subst 5202 5203 164 5206 5221
refl 5199
law 5223
subst 5201 6 164 5222 5224
spec 5123 1 5124
subst 5086 94 5096 5226 5088
subst 5069 5199 5097 5225 5227
subst 5069 5097 5094 5198 5228
subst 5095 5066 5094 5229 5088
+ 5092 5101
* 17 218
+ 5232 218
+ 5233 5103
= 5234 1
+ 61 93
+ 1 5236
+ 5091 5237
+ 5028 218
+ 5 5239
+ 5232 5240
= 5241 1
+ 5091 5236
+ 1 5243
+ 5232 5239
+ 5 5245
= 5246 8
+ 5232 5029
+ 5232 1
+ 5028 5249
= 5248 5250
* 93 217
+ 5252 8
+ 5252 1
+ 5 5254
= 5253 5255
all 5256
spec 34 5091 1318
spec 5257 61 5258
spec 5251 93 5259
refl 5244
law 5261
subst 5247 5243 5093 5260 5262
+ 5232 8
+ 5 5249
= 5264 5265
spec 5257 1 5258
spec 5266 5236 5267
subst 5242 5244 5094 5263 5268
+ 93 5101
+ 5091 5270
+ 218 5103
+ 5232 5272
= 5273 5249
= 5272 1
+ 93 61
+ 1 5276
+ 218 5028
+ 5 5278
= 5279 8
spec 5123 61 5124
refl 5277
law 5282
subst 5280 5276 5236 5281 5283
+ 218 8
+ 5 4950
= 5285 5286
+ 217 8
+ 5 3632
= 5288 5289
all 5290
spec 34 93 1318
spec 5291 1 5292
spec 5287 61 5293
subst 5275 5277 5237 5284 5294
refl 5271
law 5296
subst 5274 5270 5237 5295 5297
+ 5233 1
+ 5232 4950
= 5299 5300
+ 5252 5
+ 5302 1
= 5303 5253
all 5304
spec 23 5091 1318
spec 5305 93 5306
spec 5301 5101 5307
subst 5235 5271 5238 5298 5308
subst 5235 5238 5094 5269 5309
+ 5092 5013
+ 5233 5036
= 5312 5299
= 5036 1
= 5036 56
subst 5315 6 164 5222 5041
subst 5314 5110 5101 5186 5316
refl 5311
law 5318
subst 5313 5013 5101 5317 5319
= 5064 5050
= 5063 1
= 5063 5136
subst 5323 6 164 5222 5082
subst 5322 5111 5092 5164 5324
refl 5047
law 5326
subst 5321 4865 5092 5325 5327
subst 5065 5311 5231 5320 5328
subst 5065 5231 5094 5310 5329
subst 5065 5094 5066 5230 5330
subst 5065 5066 5048 5090 5331
mp 5049 5062 5332
mp 5014 5046 5333
mp 4988 1318 5334
intro 5335
gen 5336
mp 97 1318 5337
intro 5338
dne 5339
intro 5340
intro 5341
gen 5342
gen 5343
gen 5344
mp 160 5012 5345
intro 5346
+ 5 125
= 5348 0
= 125 0
imp 5349 5350
imp 150 5351
all 5352
= 657 0
= 0 0
imp 5354 5355
ind 150
intro 3667
mp 5356 5357 5358
= 9 0
nz 8
law 5361
s 18
= 5363 1
+ 17 6
= 1 5365
addS 5 1
law 5367
refl 5348
law 5369
subst 5366 5348 9 5368 5370
subst 5364 5348 0 1318 5371
mp 5360 5362 5372
intro 5373
dne 5374
intro 5375
intro 5376
gen 5377
mp 5353 5359 5378
gen 5379
mp 152 5347 5380
intro 5381
= 1391 93
imp 5383 80
all 5384
imp 5385 80
spec 5384 1 1318
+ 1390 5
= 5388 1
+ 93 5
= 1 93
+ 218 17
= 1 5392
refl 5390
law 5394
subst 5393 5390 17 1318 5395
refl 17
law 5397
subst 5391 17 5390 5396 5398
= 5388 4950
+ 51 5096
+ 93 125
+ 218 6
= 1 5403
= 5403 1
+ 93 438
+ 218 164
= 5407 1
+ 51 94
+ 51 5067
= 5410 438
refl 5409
law 5412
subst 5411 94 5096 5226 5413
+ 218 438
+ 51 4950
= 5415 5416
spec 5291 51 5292
spec 5417 1 5418
subst 5408 5409 5401 5414 5419
= 5403 4950
= 6 1
= 1 5203
= 5203 1
s 657
= 5210 125
refl 5425
law 5427
subst 5426 657 1 4806 5428
addS 1 0
law 5430
subst 5424 5425 125 5429 5431
refl 4921
law 5433
subst 5423 4921 125 5432 5434
subst 5422 4921 438 4925 5435
refl 5402
law 5437
subst 5421 125 438 5436 5438
subst 5405 5406 5401 5420 5439
subst 5404 5402 5401 5440 5438
+ 1347 1
+ 51 218
+ 5443 5
= 5444 1
+ 5443 1
= 5446 5416
+ 164 1
+ 51 8
= 5448 5449
all 5450
spec 23 51 1318
spec 5451 93 5452
spec 5447 1 5453
subst 5445 5409 5401 5414 5454
= 5388 13
= 1390 1
+ 93 51
spec 5123 51 5124
+ 218 51
= 1 5460
= 5460 1
s 5017
s 1306
= 5464 125
refl 5463
law 5466
subst 5465 5017 93 5019 5467
addS 93 0
law 5469
subst 5462 5463 275 5468 5470
refl 5458
law 5472
subst 5461 5458 275 5471 5473
subst 5457 5458 1347 5459 5474
refl 276
law 5476
subst 5456 275 1347 5475 5477
subst 5389 5442 5401 5455 5478
subst 5389 5401 5402 5441 5479
subst 5400 125 5 4877 5480
subst 5389 5390 17 5399 5481
mp 1380 5387 5482
intro 5483
mp 5386 1318 5484
intro 5485
gen 5486
mp 128 4849 5487
intro 5488
dne 5489
mp 1383 1318 5490
intro 5491
= 93 1
= 93 94
= 1 5017
add0 17
law 5496
refl 4803
law 5498
subst 5495 4803 17 5497 5499
subst 5494 0 1 3890 5500
subst 5493 25 5 1318 5501
mp 37 1318 5502
intro 5503
dne 5504
mp 1383 1318 5505
intro 5506
mp 124 5492 5507
intro 5508
dne 5509
mp 1383 1318 5510
intro 5511
gen 5512
mp 88 1318 5513
intro 5514
dne 5515
intro 5516
intro 5517
gen 5518
gen 5519
mp 148 5382 5520
intro 5521
imp 144 80
= 8 108
imp 5524 80
all 5525
imp 5526 80
imp 5523 5527
all 5528
imp 138 5529
all 5530
imp 83 80
imp 149 80
all 5533
imp 5534 80
imp 5532 5535
all 5536
ind 138
spec 83 1 1318
mp 83 1318 5539
intro 5540
dne 5541
intro 5542
gen 5543
mp 5537 5538 5544
= 25 275
imp 5546 80
all 5547
imp 5548 80
= 8 1390
imp 5550 80
all 5551
imp 5552 80
= 8 93
imp 5554 80
all 5555
imp 5556 80
spec 114 17 4919
imp 102 80
spec 4972 1 1318
= 1391 6
imp 5561 80
all 5562
imp 5563 80
imp 4966 5564
spec 115 17 1318
spec 5565 1 5566
mp 102 5567 1318
subst 1399 125 5 4877 5568
mp 1383 1318 5569
intro 5570
mp 5559 5560 5571
mp 5557 5558 5572
subst 5553 125 5 4877 5573
mp 5549 1318 5574
intro 5575
gen 5576
mp 128 4849 5577
intro 5578
dne 5579
mp 5527 1318 5580
intro 5581
= 8 275
imp 5583 80
all 5584
imp 5585 80
spec 83 6 1318
subst 5586 0 1 3890 5587
mp 5527 1318 5588
intro 5589
mp 124 5582 5590
intro 5591
dne 5592
intro 5593
gen 5594
intro 5595
gen 5596
mp 5531 5545 5597
mp 139 5522 5598
intro 5599
imp 5350 80
= 6 125
imp 5602 80
all 5603
imp 5604 80
imp 5601 5605
imp 130 5606
all 5607
imp 5355 80
= 0 125
imp 5610 80
all 5611
imp 5612 80
imp 5609 5613
ind 130
mp 5355 1318 3667
intro 5616
dne 5617
intro 5618
mp 5614 5615 5619
= 125 125
spec 5603 1 1318
refl 125
law 5623
mp 5621 5622 5624
intro 5625
intro 5626
intro 5627
gen 5628
mp 5608 5620 5629
mp 131 5600 5630
intro 5631
nz 1
law 5633
= 5348 656
+ 1 6
= 5636 657
= 6 0
imp 5637 5638
+ 1 108
= 5640 13
= 108 5
imp 5641 5642
all 5643
spec 46 125 1318
spec 5644 0 5645
spec 5639 5 5646
= 5365 1
+ 108 5
= 5649 1
subst 5650 5 656 4813 1318
+ 51 13
= 1 5649
+ 4899 5
= 5654 1
+ 51 18
= 5656 438
spec 5204 1 5205
refl 5449
law 5659
subst 5657 8 13 5658 5660
+ 4899 1
+ 51 25
= 5662 5663
spec 5451 5 5452
spec 5664 1 5665
subst 5655 5449 5652 5661 5666
= 5649 13
refl 7
law 5669
subst 5668 6 164 5222 5670
subst 5650 5448 5652 5667 5671
subst 5653 7 5652 5672 5670
+ 5 438
+ 17 164
= 5675 1
+ 17 438
= 5677 5663
+ 93 8
+ 5 94
= 5679 5680
all 5681
spec 34 5 1318
spec 5682 51 5683
spec 5678 1 5684
subst 5676 5449 5652 5661 5685
= 5365 25
subst 5687 125 438 5436 5370
subst 5648 5674 5652 5686 5688
subst 5648 5652 7 5673 5689
subst 5648 7 656 5651 5690
mp 5635 5647 5691
mp 5350 5634 5692
mp 80 1318 5693
intro 5694
gen 5695
mp 119 1318 5696
intro 5697
dne 5698
intro 5699
gen 5700
mp 122 5632 5701
intro 5702
= 276 108
imp 5704 80
all 5705
imp 5706 80
spec 5705 1 1318
+ 275 5
= 5709 125
= 1 5390
refl 25
law 5712
subst 5711 25 5 1318 5713
subst 3574 5 25 5714 3576
= 5709 1
+ 51 42
s 25
s 5390
= 1 5719
= 5719 1
+ 42 51
+ 5 93
+ 5723 51
= 5724 1
+ 1 4899
= 5674 5449
spec 34 1 1318
spec 33 51 5728
spec 5727 17 5729
+ 1 5207
+ 5 5458
= 5732 8
= 94 5096
spec 15 17 1318
spec 5734 51 5735
refl 5731
law 5737
subst 5733 5207 4899 5736 5738
+ 5723 1
= 5740 5680
spec 22 17 5107
spec 5741 51 5742
subst 5725 5731 5726 5739 5743
subst 5725 5726 5717 5730 5744
s 42
= 1 5724
+ 42 0
s 5748
+ 5723 0
s 5750
= 5751 125
add0 42
law 5753
refl 5749
law 5755
subst 5752 5748 42 5754 5756
addS 42 0
law 5758
subst 5725 5749 5746 5757 5759
refl 5722
law 5761
subst 5747 5722 5746 5760 5762
= 5719 125
spec 5734 1 5735
refl 5718
law 5766
subst 5764 25 42 5765 5767
subst 5721 5746 5722 5763 5768
subst 5721 5722 5717 5745 5769
subst 5720 5718 5717 5770 5767
+ 1347 5
= 5772 1
+ 51 5390
= 5774 438
refl 5663
law 5776
subst 5775 25 42 5765 5777
= 5442 5409
spec 5451 17 5452
spec 5779 1 5780
subst 5773 5663 5717 5778 5781
= 5709 13
= 275 1
= 1 5458
= 5458 1
= 5463 125
refl 5211
law 5788
subst 5787 4803 17 5497 5789
addS 17 0
law 5791
subst 5786 5211 108 5790 5792
refl 5207
law 5794
subst 5785 5207 108 5793 5795
subst 5784 5207 4899 5736 5796
refl 109
law 5798
subst 5783 108 4899 5797 5799
subst 5716 5662 5717 5782 5800
subst 5716 5717 5718 5771 5801
subst 5710 25 5 5715 5802
mp 110 5708 5803
intro 5804
mp 5707 1318 5805
intro 5806
gen 5807
mp 88 1318 5808
intro 5809
dne 5810
intro 5811
gen 5812
gen 5813
mp 116 5703 5814
intro 5815
= 3632 93
imp 5817 80
all 5818
imp 5819 80
= 5285 17
spec 5818 8 1318
+ 217 18
= 5823 1
= 1 5067
refl 94
law 5826
subst 5825 94 17 1318 5827
subst 5391 17 94 5828 5398
= 5823 13
= 1 218
+ 217 17
= 1 5832
refl 5067
law 5834
subst 5833 5067 93 1318 5835
refl 93
law 5837
subst 5831 93 5067 5836 5838
+ 1 5098
+ 5067 1
+ 5832 5
= 1 5842
= 5842 1
+ 5098 1
+ 17 217
+ 5846 5
= 5847 1
+ 5 5122
spec 5682 1 5683
spec 32 218 5850
+ 217 5
+ 17 5852
= 5853 25
+ 1 217
= 3632 5855
spec 15 218 1318
spec 5856 1 5857
refl 5286
law 5859
subst 5854 4950 5122 5858 5860
+ 5846 1
+ 17 3632
= 5862 5863
+ 5390 1
= 5865 5679
all 5866
spec 23 5 1318
spec 5867 218 5868
spec 5864 1 5869
subst 5848 5286 5849 5861 5870
subst 5848 5849 5840 5851 5871
= 5842 13
spec 5856 5 5857
refl 5841
law 5875
subst 5873 5067 5098 5874 5876
subst 5844 5845 5840 5872 5877
subst 5843 5841 5840 5878 5876
+ 218 13
+ 5 17
+ 217 5881
= 5882 1
+ 1 5067
+ 5 5832
= 5885 8
refl 5884
law 5887
subst 5886 5067 5098 5874 5888
+ 193 8
+ 5 3637
= 5890 5891
all 5892
spec 34 218 1318
spec 5893 1 5894
spec 5290 5 5895
subst 5883 5884 5840 5889 5896
= 5823 3632
refl 5285
law 5899
subst 5898 8 13 5658 5900
subst 5824 5880 5840 5897 5901
subst 5824 5840 5841 5879 5902
subst 5830 5067 93 5839 5903
subst 5824 94 17 5829 5904
mp 5821 5822 5905
intro 5906
mp 5820 1318 5907
intro 5908
gen 5909
mp 97 1318 5910
intro 5911
dne 5912
mp 4954 1318 5913
intro 5914
gen 5915
mp 97 1318 5916
intro 5917
dne 5918
intro 5919
intro 5920
gen 5921
gen 5922
gen 5923
mp 107 5816 5924
intro 5925
= 656 1
spec 87 0 1318
subst 4804 5 1 1318 4810
mp 5927 5928 5929
intro 5930
intro 5931
gen 5932
gen 5933
mp 92 5926 5934
intro 5935
spec 81 1 1318
spec 3 1 1318
mp 3 5937 5938
intro 5939
gen 5940
mp 84 5936 5941
intro 5942
* 322 5
= 5944 1
* 1 18
* 5 322
= 5947 1
* 1 17
+ 5949 61
+ 5091 5028
= 5951 1
+ 67 61
+ 5127 5028
+ 5127 1
= 5954 5955
spec 63 1 1318
spec 62 5 5957
refl 5953
law 5959
subst 5956 61 56 5958 5960
= 5951 5174
spec 62 17 5957
refl 5950
law 5964
subst 5962 5949 67 5963 5965
subst 5952 5953 74 5961 5966
* 5 94
+ 5091 56
= 5968 5969
spec 70 17 5183
spec 5970 5 5971
subst 5948 5950 74 5967 5972
* 322 1
* 1 322
= 5974 5975
spec 63 18 1318
spec 5976 1 5977
subst 5945 5946 74 5973 5978
gen 5979
gen 5980
gen 5981
mp 78 5943 5982
intro 5983
* 17 5348
+ 66 153
= 5985 5986
imp 69 5987
all 5988
* 5 657
* 5 0
+ 56 5991
= 5990 5992
ind 69
* 17 656
= 5995 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5999 6000
* 17 0
= 1 6002
mul0 5
law 6004
refl 5991
law 6006
subst 6003 5991 0 6005 6007
refl 5998
law 6009
subst 6001 0 5991 6008 6010
= 1 5999
add0 56
law 6013
subst 6012 5998 56 6014 6010
subst 5997 5998 5992 6011 6015
= 5995 67
refl 5990
law 6018
subst 6017 657 1 4806 6019
subst 5996 56 5992 6016 6020
mp 5993 5994 6021
* 93 5365
= 6023 1
* 17 9
* 93 5363
= 6026 1
+ 65 17
* 93 18
+ 6029 93
= 6030 1
+ 68 17
+ 331 5127
+ 6033 93
= 6034 1
+ 67 17
+ 66 6036
+ 5127 93
+ 331 6038
+ 331 1
= 6039 6040
mulS 17 1
law 6042
subst 4977 153 6036 6043 4879
refl 6037
law 6045
subst 6041 6036 153 6044 6046
+ 6033 1
+ 331 5955
= 6048 6049
* 218 93
+ 6051 5
+ 6052 1
+ 6051 8
= 6053 6054
all 6055
spec 23 66 1318
spec 6056 67 6057
spec 6050 17 6058
subst 6035 6037 5986 6047 6059
= 6030 5096
refl 6028
law 6062
subst 6061 65 68 1318 6063
subst 6031 6032 5986 6060 6064
mulS 17 8
law 6066
subst 6027 6028 5986 6065 6067
= 6023 4875
refl 5985
law 6070
subst 6069 5348 9 5368 6071
subst 6024 6025 5986 6068 6072
intro 6073
gen 6074
mp 5989 6022 6075
gen 6076
gen 6077
mp 72 5984 6078
intro 6079
* 125 5
= 154 6081
imp 62 6082
all 6083
* 1 0
= 6085 48
ind 62
= 5991 1
* 0 5
= 1 6089
spec 49 1 1318
refl 48
law 6092
subst 6090 48 0 6091 6093
mul0 1
law 6095
subst 6088 0 48 6094 6096
mp 6086 6087 6097
= 5070 1
+ 56 5
+ 66 17
= 6101 1
+ 61 5
* 6 17
= 1 6104
spec 59 1 1318
spec 58 5 6106
refl 6081
law 6108
subst 6105 6081 6103 6107 6109
= 6101 42
refl 6100
law 6112
subst 6111 56 61 1318 6113
subst 6102 6103 6081 6110 6114
mulS 5 1
law 6116
subst 6099 6100 6081 6115 6117
intro 6118
gen 6119
mp 6084 6098 6120
gen 6121
mp 64 6080 6122
intro 6123
* 6 125
+ 154 125
= 6125 6126
imp 58 6127
all 6128
* 125 0
+ 6085 0
= 6130 6131
ind 58
* 6 0
= 6134 1
+ 5991 0
= 1 6136
add0 6085
law 6138
refl 6131
law 6140
subst 6137 6131 6085 6139 6141
= 1 5991
refl 6085
law 6144
subst 6143 6085 0 6096 6145
subst 771 6085 6131 6142 6146
mul0 125
law 6148
subst 6135 0 6131 6147 6149
mp 6132 6133 6150
* 108 6
= 6152 1
+ 55 6
* 108 5
+ 6155 108
= 6156 1
+ 57 6
+ 66 5
+ 6159 108
= 6160 1
+ 57 5
s 6162
+ 6159 17
s 6164
= 6165 1
+ 6100 1
s 6167
+ 6101 5
s 6169
= 6170 1
+ 6100 125
+ 6101 6
= 6173 5636
= 1 5070
refl 154
law 6176
subst 6175 154 6100 6117 6177
refl 6172
law 6179
subst 6174 6100 154 6178 6180
= 1 6173
addS 6100 1
law 6183
subst 6182 6172 6168 6184 6180
subst 6171 6172 6126 6181 6185
= 6165 125
+ 6159 1
+ 6000 5
= 6188 6189
+ 331 5
+ 6191 1
+ 6040 5
= 6192 6193
all 6194
spec 29 56 1318
spec 6195 1 6196
spec 6190 5 6197
refl 6163
law 6199
subst 6187 6162 6167 6198 6200
subst 6166 6168 6126 6186 6201
addS 57 5
law 6203
subst 6161 6163 6126 6202 6204
= 6156 5640
refl 6154
law 6207
subst 6206 55 57 1318 6208
subst 6157 6158 6126 6205 6209
mulS 6 1
law 6211
subst 6153 6154 6126 6210 6212
intro 6213
gen 6214
mp 6129 6151 6215
gen 6216
mp 60 6124 6217
intro 6218
= 5172 1
+ 6085 1
+ 5991 5
= 6222 1
= 6222 13
refl 6221
law 6225
subst 6224 6085 0 6096 6226
subst 6223 2 1 5938 6227
mulS 1 0
law 6229
subst 6220 6221 1 6228 6230
gen 6231
mp 54 6219 6232
intro 6233
= 4850 0
imp 49 6235
all 6236
* 0 0
= 6238 0
ind 49
mul0 0
law 6241
mp 6239 6240 6242
= 4868 1
+ 48 0
+ 6089 0
= 6246 1
add0 48
law 6248
subst 6247 48 0 1318 6249
mulS 0 1
law 6251
subst 6244 6245 0 6250 6252
intro 6253
gen 6254
mp 6237 6243 6255
mp 50 6234 6256
intro 6257
= 94 25
imp 6259 4988
= 4950 8
imp 6261 568
all 6262
spec 40 17 1318
spec 6263 5 6264
spec 6260 1 6265
= 5390 1
= 5723 1
spec 14 5 4924
subst 6268 13 8 6269 1318
subst 6267 42 8 6270 5765
mp 36 6266 6271
intro 6272
gen 6273
gen 6274
gen 6275
mp 47 6258 6276
intro 6277
+ 17 125
= 6279 5348
imp 6280 37
imp 38 6281
all 6282
imp 658 85
ind 38
intro 4814
mp 6284 6285 6286
= 5718 9
inj 25 8
law 6289
+ 93 6
= 6291 1
subst 6292 5348 9 5368 1318
= 1 6291
addS 17 1
law 6295
refl 6279
law 6297
subst 6294 6279 5718 6296 6298
subst 5721 6279 9 6293 6299
mp 6288 6290 6300
mp 36 1318 6301
intro 6302
intro 6303
gen 6304
mp 6283 6287 6305
gen 6306
gen 6307
mp 41 6278 6308
intro 6309
+ 93 18
= 6311 1
+ 322 5
= 6313 1
+ 5881 1
+ 17 93
+ 6316 1
+ 17 94
= 6317 6318
spec 5867 17 5868
spec 6319 1 6320
= 6313 13
spec 5734 5 5735
refl 19
law 6324
subst 6322 18 5881 6323 6325
subst 6314 6315 31 6321 6326
= 1 6313
+ 322 1
+ 93 25
= 6329 6330
= 5841 5285
all 6332
spec 23 17 1318
spec 6333 5 6334
spec 6331 1 6335
subst 6328 19 20 6336 6325
subst 6312 19 31 6327 6337
gen 6338
gen 6339
gen 6340
mp 35 6310 6341
intro 6342
+ 17 13
+ 5390 17
= 1 6345
spec 6333 1 6334
spec 5866 5 6347
refl 26
law 6349
subst 6346 26 6344 6348 6350
= 6311 94
refl 20
law 6353
subst 6352 8 13 5658 6354
subst 6312 6344 26 6351 6355
subst 6314 20 26 6356 6336
gen 6357
gen 6358
gen 6359
mp 30 6343 6360
intro 6361
+ 18 125
+ 17 5348
= 6363 6364
imp 21 6365
all 6366
+ 8 0
+ 5 657
= 6368 6369
ind 21
+ 18 0
= 6372 1
= 18 25
= 1 656
refl 657
law 6376
subst 6375 657 1 4806 6377
refl 8
law 6379
subst 6374 1 657 6378 6380
add0 8
law 6382
subst 6373 8 6369 6381 6383
mp 6370 6371 6384
+ 322 6
= 6386 1
s 19
s 6313
= 6389 1
s 20
s 6311
= 6392 1
+ 17 9
+ 93 5363
= 6395 94
refl 6394
law 6397
subst 6396 9 5348 5371 6398
= 1 6395
addS 17 8
law 6401
subst 6400 6394 6391 6402 6398
subst 6393 6394 6364 6399 6403
= 6389 125
refl 6388
law 6406
subst 6405 19 20 1318 6407
subst 6390 6391 6364 6404 6408
addS 18 1
law 6410
subst 6387 6388 6364 6409 6411
intro 6412
gen 6413
mp 6367 6385 6414
gen 6415
gen 6416
mp 24 6362 6417
intro 6418
+ 125 5
= 5348 6420
imp 14 6421
all 6422
= 657 2
ind 14
+ 0 5
= 1 6426
refl 2
law 6428
subst 6427 2 1 5938 6429
subst 5927 1 2 6430 4806
mp 6424 6425 6431
s 13
+ 6 17
= 1 6434
spec 11 1 1318
spec 10 5 6436
refl 6420
law 6438
subst 6435 6420 6433 6437 6439
= 5363 125
refl 9
law 6442
subst 6441 8 13 1318 6443
subst 5364 6433 6420 6440 6444
subst 5648 9 6420 6445 5368
intro 6446
gen 6447
mp 6423 6432 6448
gen 6449
mp 16 6419 6450
intro 6451
+ 6 125
s 5348
= 6453 6454
imp 10 6455
all 6456
+ 125 0
= 6458 5425
ind 10
+ 6 0
= 6461 1
subst 5602 1 657 6378 5624
add0 125
law 6464
subst 6462 125 5425 6463 6465
mp 6459 6460 6466
+ 108 6
= 6468 1
s 7
s 5649
= 6471 1
s 9
s 5363
= 6474 125
refl 6473
law 6476
subst 6475 9 5348 5371 6477
= 6471 125
refl 6470
law 6480
subst 6479 7 9 1318 6481
subst 6472 6473 6454 6478 6482
addS 6 1
law 6484
subst 6469 6470 6454 6483 6485
intro 6486
gen 6487
mp 6457 6467 6488
gen 6489
mp 12 6452 6490
intro 6491
+ 0 125
= 6493 125
imp 3 6494
all 6495
= 225 0
ind 3
add0 0
law 6499
mp 6497 6498 6500
+ 0 6
= 6502 1
s 2
s 6426
= 6505 125
refl 6504
law 6507
subst 6506 2 1 1318 6508
addS 0 1
law 6510
subst 6503 6504 125 6509 6511
intro 6512
gen 6513
mp 6496 6501 6514
mp 4 6492 6515"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n10) → False)) → False)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n6) + n12) = n7) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n11) → False)) → False)))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n12 * n13) = 0) → (((n14 * n15) = 0) → ((((((n12 * n12) + (n13 * n13)) + ((n1 * ((n14 * n14) + (n15 * n15))) + (n0 * ((n15 * n14) + (n14 * n15))))) + 0) = ((((n13 * n12) + (n12 * n13)) + ((n0 * ((n14 * n14) + (n15 * n15))) + (n1 * ((n15 * n14) + (n14 * n15))))) + (Nat.succ 0))) → (((∀ n16 : Nat, ((((Nat.succ ((Nat.succ 0) + n13)) + n16) = n12) → False)) → False) → ((∀ n16 : Nat, ((((n2 + n3) + n16) = (n12 + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → ((((((n8 = (Nat.succ 0)) → ((((n9 = 0) → ((((n10 = 0) → ((n11 = 0) → False)) → False) → False)) → False) → False)) → False) → ((n6 + 0) = (n7 + 0))) → ((((n6 + 0) = (n7 + 0)) → (((n8 = (Nat.succ 0)) → ((((n9 = 0) → ((((n10 = 0) → ((n11 = 0) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ n3) + n12) = n2)) → ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) → ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n6)) → (∃ n12 : Nat, (((Nat.succ n11) + n12) = n10))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ n3) + n12) = n2)) → ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) → ((∃ n12 : Nat, (((Nat.succ n6) + n12) = n7)) → (∃ n12 : Nat, (((Nat.succ n10) + n12) = n11))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n12 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n12) = n2)) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n12 * n13) = 0) → (((n14 * n15) = 0) → ((((((n12 * n12) + (n13 * n13)) + ((n1 * ((n14 * n14) + (n15 * n15))) + (n0 * ((n15 * n14) + (n14 * n15))))) + 0) = ((((n13 * n12) + (n12 * n13)) + ((n0 * ((n14 * n14) + (n15 * n15))) + (n1 * ((n15 * n14) + (n14 * n15))))) + (Nat.succ 0))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ 0) + n13)) + n16) = n12)) → (∃ n16 : Nat, (((n2 + n3) + n16) = (n12 + n13))))))))))))) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((((n8 = (Nat.succ 0)) ∧ ((n9 = 0) ∧ ((n10 = 0) ∧ (n11 = 0)))) → ((n6 + 0) = (n7 + 0))) ∧ (((n6 + 0) = (n7 + 0)) → ((n8 = (Nat.succ 0)) ∧ ((n9 = 0) ∧ ((n10 = 0) ∧ (n11 = 0)))))))))))))))))))))))))))) :=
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
