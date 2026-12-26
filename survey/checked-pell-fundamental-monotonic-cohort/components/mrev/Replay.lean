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
+ 110 115
= 603 145
+ 215 54
s 605
+ 606 37
+ 187 51
= 607 608
imp 609 40
all 610
imp 611 40
imp 612 40
imp 604 613
imp 602 614
imp 499 615
imp 117 616
imp 113 617
imp 109 618
imp 34 619
imp 12 620
imp 8 621
imp 4 622
all 623
all 624
all 625
all 626
all 627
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
+ 111 110
s 642
+ 643 37
+ 114 10
= 644 645
imp 646 40
all 647
imp 648 40
imp 649 613
imp 602 650
imp 499 651
imp 117 652
imp 113 653
imp 109 654
imp 34 655
imp 12 656
imp 8 657
imp 4 658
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
all 674
all 675
all 676
+ 10 114
s 678
+ 679 37
+ 110 111
= 680 681
imp 682 40
all 683
imp 684 40
imp 612 685
imp 602 686
imp 499 687
imp 117 688
imp 113 689
imp 109 690
imp 34 691
imp 12 692
imp 8 693
imp 4 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
all 704
all 705
all 706
all 707
all 708
all 709
all 710
all 711
all 712
imp 677 713
imp 641 714"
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
= 2 5
bot
imp 31 32
all 33
imp 34 32
all 35
= 5 1
= 25 5
imp 38 32
all 39
imp 40 32
imp 37 41
all 42
all 43
v n3
+ 45 1
= 46 17
imp 47 32
all 48
imp 49 32
= 46 5
imp 51 32
all 52
imp 53 32
imp 41 54
imp 50 55
all 56
all 57
all 58
s 17
+ 60 1
= 61 6
imp 62 32
all 63
imp 64 32
imp 41 65
all 66
all 67
= 1 0
imp 69 32
s 1
= 5 71
imp 72 32
all 73
imp 74 32
imp 70 75
all 76
imp 41 32
= 8 17
imp 79 32
all 80
imp 81 32
imp 78 82
all 83
all 84
imp 37 32
= 61 5
imp 87 32
all 88
imp 89 32
imp 86 90
imp 41 91
all 92
all 93
= 7 17
imp 95 32
all 96
imp 97 32
imp 78 98
all 99
all 100
imp 90 32
imp 102 82
all 103
all 104
v n12
v n9
+ 106 107
s 108
+ 109 1
v n11
v n10
+ 111 112
= 110 113
imp 114 32
all 115
imp 116 32
imp 117 32
hyp
v n8
+ 111 120
+ 112 107
= 121 122
imp 123 32
+ 112 111
s 125
+ 126 1
+ 107 106
= 127 128
imp 129 32
all 130
imp 131 32
v n6
+ 133 5
s 134
+ 135 1
v n5
+ 137 17
= 136 138
imp 139 32
all 140
imp 141 32
= 120 0
s 0
+ 144 0
* 145 145
+ 146 144
+ 0 0
* 148 148
+ 149 0
+ 147 150
* 151 151
+ 152 147
s 153
+ 154 1
* 144 5
s 156
= 155 157
imp 158 32
all 159
imp 160 32
* 1 157
+ 162 153
= 17 163
imp 164 32
all 165
imp 166 32
imp 167 32
imp 161 168
imp 169 32
+ 133 137
* 171 171
+ 172 133
v n4
+ 174 45
* 175 175
+ 176 174
+ 173 177
* 178 178
+ 179 173
s 180
+ 181 1
s 106
* 183 5
s 184
= 182 185
imp 186 32
all 187
imp 188 32
* 1 185
+ 190 180
= 17 191
imp 192 32
all 193
imp 194 32
imp 195 32
imp 189 196
imp 197 32
s 45
+ 199 1
v n15
= 200 201
imp 202 32
all 203
imp 204 32
* 199 174
s 206
= 61 207
imp 208 32
all 209
imp 210 32
* 1 207
+ 212 17
= 137 213
imp 214 32
all 215
imp 216 32
imp 217 32
imp 211 218
imp 219 32
s 199
* 221 174
s 222
= 7 223
imp 224 32
all 225
imp 226 32
* 1 223
+ 228 5
= 137 229
imp 230 32
all 231
imp 232 32
imp 233 32
imp 227 234
imp 235 32
v n7
+ 237 133
* 238 238
+ 239 237
+ 137 174
* 241 241
+ 242 137
+ 240 243
* 244 244
+ 245 240
= 107 246
+ 45 17
* 248 248
+ 249 45
* 8 8
+ 251 5
+ 250 252
* 253 253
+ 254 250
= 120 255
* 45 17
= 257 0
v n28
* 237 259
v n27
* 133 261
+ 260 262
v n30
v n26
* 137 265
v n25
* 174 267
+ 266 268
* 264 269
v n29
* 174 265
* 137 267
+ 272 273
* 271 274
+ 270 275
+ 263 276
+ 277 17
* 133 259
* 237 261
+ 279 280
* 271 269
* 264 274
+ 282 283
+ 281 284
+ 285 45
= 278 286
* 5 1
= 288 0
* 237 265
* 133 267
+ 290 291
* 137 259
* 174 261
+ 293 294
+ 292 295
+ 296 1
* 133 265
* 237 267
+ 298 299
* 174 259
* 137 261
+ 301 302
+ 300 303
+ 304 5
= 297 305
imp 306 32
imp 289 307
imp 308 32
imp 309 32
imp 287 310
imp 311 32
imp 312 32
imp 258 313
imp 314 32
imp 315 32
imp 256 316
imp 317 32
imp 318 32
imp 247 319
imp 320 32
imp 321 32
all 322
imp 323 32
imp 324 32
all 325
imp 326 32
imp 327 32
all 328
imp 329 32
imp 330 32
all 331
imp 332 32
imp 333 32
all 334
imp 335 32
imp 336 32
all 337
imp 338 32
imp 339 32
all 340
imp 341 32
imp 342 32
all 343
imp 344 32
imp 236 345
imp 220 346
imp 205 347
all 348
all 349
all 350
imp 351 32
imp 198 352
imp 353 32
imp 354 32
imp 170 355
imp 356 32
imp 357 32
all 358
imp 359 32
imp 360 32
all 361
imp 362 32
imp 143 363
= 107 0
+ 144 1
= 366 107
imp 367 32
all 368
imp 369 32
s 201
* 371 5
s 372
= 182 373
imp 374 32
all 375
imp 376 32
* 1 373
+ 378 180
= 17 379
imp 380 32
all 381
imp 382 32
imp 383 32
imp 377 384
imp 385 32
v n18
= 200 387
imp 388 32
all 389
imp 390 32
v n32
* 237 392
v n31
* 133 394
+ 393 395
v n34
* 137 264
* 174 271
+ 398 399
* 397 400
v n33
* 174 264
* 137 271
+ 403 404
* 402 405
+ 401 406
+ 396 407
+ 408 17
* 133 392
* 237 394
+ 410 411
* 402 400
* 397 405
+ 413 414
+ 412 415
+ 416 45
= 409 417
* 237 264
* 133 271
+ 419 420
* 137 392
* 174 394
+ 422 423
+ 421 424
+ 425 1
* 133 264
* 237 271
+ 427 428
* 174 392
* 137 394
+ 430 431
+ 429 432
+ 433 5
= 426 434
imp 435 32
imp 289 436
imp 437 32
imp 438 32
imp 418 439
imp 440 32
imp 441 32
imp 258 442
imp 443 32
imp 444 32
imp 256 445
imp 446 32
imp 447 32
imp 247 448
imp 449 32
imp 450 32
all 451
imp 452 32
imp 453 32
all 454
imp 455 32
imp 456 32
all 457
imp 458 32
imp 459 32
all 460
imp 461 32
imp 462 32
all 463
imp 464 32
imp 465 32
all 466
imp 467 32
imp 468 32
all 469
imp 470 32
imp 471 32
all 472
imp 473 32
imp 236 474
imp 220 475
imp 391 476
all 477
all 478
all 479
imp 480 32
imp 386 481
imp 482 32
imp 483 32
imp 170 484
imp 485 32
imp 486 32
all 487
imp 488 32
imp 489 32
all 490
imp 491 32
= 237 45
= 133 17
= 137 1
= 174 5
imp 496 32
imp 495 497
imp 498 32
imp 499 32
imp 494 500
imp 501 32
imp 502 32
imp 493 503
imp 504 32
imp 492 505
all 506
all 507
all 508
all 509
imp 370 510
imp 365 511
imp 512 32
imp 364 513
imp 514 32
= 112 0
* 122 122
+ 517 112
+ 120 237
* 519 519
+ 520 120
+ 518 521
* 522 522
+ 523 518
s 524
+ 525 1
v n14
s 527
* 528 5
s 529
= 526 530
imp 531 32
all 532
imp 533 32
* 1 530
+ 535 524
= 17 536
imp 537 32
all 538
imp 539 32
imp 540 32
imp 534 541
imp 542 32
v n17
= 200 544
imp 545 32
all 546
imp 547 32
imp 548 347
all 549
all 550
all 551
imp 552 32
imp 543 553
imp 554 32
imp 555 32
imp 170 556
imp 557 32
imp 558 32
all 559
imp 560 32
imp 561 32
all 562
imp 563 32
imp 516 564
= 111 0
= 366 111
imp 567 32
all 568
imp 569 32
s 544
* 571 5
s 572
= 182 573
imp 574 32
all 575
imp 576 32
* 1 573
+ 578 180
= 17 579
imp 580 32
all 581
imp 582 32
imp 583 32
imp 577 584
imp 585 32
v n20
= 200 587
imp 588 32
all 589
imp 590 32
imp 591 476
all 592
all 593
all 594
imp 595 32
imp 586 596
imp 597 32
imp 598 32
imp 170 599
imp 600 32
imp 601 32
all 602
imp 603 32
imp 604 32
all 605
imp 606 32
= 111 45
= 112 17
= 107 1
= 120 5
imp 611 32
imp 610 612
imp 613 32
imp 614 32
imp 609 615
imp 616 32
imp 617 32
imp 608 618
imp 619 32
imp 607 620
all 621
all 622
all 623
all 624
imp 570 625
imp 566 626
imp 627 32
imp 565 628
imp 629 32
* 107 120
= 631 0
* 111 112
= 633 0
+ 144 201
s 635
+ 636 1
v n16
= 637 638
imp 639 32
all 640
imp 641 32
v n13
s 643
+ 644 1
= 645 527
imp 646 32
all 647
imp 648 32
* 45 45
* 17 17
+ 650 651
* 5 5
* 1 1
+ 653 654
* 587 655
v n21
* 1 5
+ 658 288
* 657 659
+ 656 660
+ 652 661
+ 662 0
* 17 45
+ 664 257
* 657 655
* 587 659
+ 666 667
+ 665 668
+ 669 144
= 663 670
+ 144 45
s 672
+ 673 1
= 674 174
imp 675 32
all 676
imp 677 32
v n19
+ 587 679
+ 680 1
= 681 175
imp 682 32
all 683
imp 684 32
imp 678 685
imp 671 686
imp 289 687
imp 258 688
all 689
all 690
all 691
all 692
imp 693 32
imp 649 694
imp 695 32
imp 696 32
imp 642 697
imp 698 32
* 201 201
* 527 527
+ 700 701
* 643 643
* 106 106
+ 703 704
* 638 705
* 106 643
* 643 106
+ 707 708
* 544 709
+ 706 710
+ 702 711
+ 712 0
* 527 201
* 201 527
+ 714 715
* 544 705
* 638 709
+ 717 718
+ 716 719
+ 720 144
= 713 721
= 708 0
= 715 0
* 544 638
= 725 0
* 387 544
= 727 0
* 638 201
= 729 0
* 527 643
= 731 0
* 638 638
+ 733 700
+ 701 703
* 544 735
* 643 527
+ 737 731
* 387 738
+ 736 739
+ 734 740
+ 741 0
* 201 638
+ 743 729
* 387 735
* 544 738
+ 745 746
+ 744 747
+ 748 144
= 742 749
+ 144 638
s 751
+ 752 1
= 753 544
imp 754 32
all 755
imp 756 32
+ 528 1
= 758 201
imp 759 32
all 760
imp 761 32
v n22
* 763 659
+ 666 764
+ 652 765
+ 766 0
* 763 655
+ 768 660
+ 665 769
+ 770 144
= 767 771
+ 657 587
+ 773 1
= 774 175
imp 775 32
all 776
imp 777 32
imp 678 778
imp 772 779
imp 289 780
imp 258 781
all 782
all 783
all 784
all 785
imp 786 32
imp 762 787
imp 788 32
imp 789 32
imp 757 790
imp 791 32
* 106 111
= 793 0
* 112 107
= 795 0
* 113 113
+ 797 111
+ 107 120
* 799 799
+ 800 107
+ 798 801
* 802 802
+ 803 798
s 804
+ 805 1
= 806 373
imp 807 32
all 808
imp 809 32
+ 378 804
= 17 811
imp 812 32
all 813
imp 814 32
imp 815 32
imp 810 816
imp 817 32
+ 428 279
+ 302 272
* 394 820
+ 294 266
* 264 822
+ 821 823
+ 819 824
+ 825 17
+ 420 260
* 264 820
* 394 822
+ 828 829
+ 827 830
+ 831 45
= 826 832
+ 280 298
+ 404 301
+ 834 835
+ 836 1
+ 262 290
+ 399 293
+ 838 839
+ 840 5
= 837 841
imp 842 32
imp 289 843
imp 844 32
imp 845 32
imp 833 846
imp 847 32
imp 848 32
imp 258 849
imp 850 32
imp 851 32
imp 256 852
imp 853 32
imp 854 32
imp 247 855
imp 856 32
imp 857 32
all 858
imp 859 32
imp 860 32
all 861
imp 862 32
imp 863 32
all 864
imp 865 32
imp 866 32
all 867
imp 868 32
imp 869 32
all 870
imp 871 32
imp 872 32
all 873
imp 874 32
imp 875 32
all 876
imp 877 32
imp 878 32
all 879
imp 880 32
imp 236 881
imp 220 882
imp 391 883
all 884
all 885
all 886
imp 887 32
imp 818 888
imp 889 32
imp 890 32
imp 170 891
imp 892 32
imp 893 32
all 894
imp 895 32
imp 896 32
all 897
imp 898 32
imp 566 899
= 106 0
= 366 106
imp 902 32
all 903
imp 904 32
s 387
* 906 5
s 907
= 182 908
imp 909 32
all 910
imp 911 32
* 1 908
+ 913 180
= 17 914
imp 915 32
all 916
imp 917 32
imp 918 32
imp 912 919
imp 920 32
= 200 657
imp 922 32
all 923
imp 924 32
* 237 402
+ 926 410
v n35
+ 431 403
* 928 929
+ 423 398
* 397 931
+ 930 932
+ 927 933
+ 934 17
* 133 402
+ 936 393
* 397 929
* 928 931
+ 938 939
+ 937 940
+ 941 45
= 935 942
+ 411 427
* 137 402
+ 945 430
+ 944 946
+ 947 1
+ 395 419
* 174 402
+ 950 422
+ 949 951
+ 952 5
= 948 953
imp 954 32
imp 289 955
imp 956 32
imp 957 32
imp 943 958
imp 959 32
imp 960 32
imp 258 961
imp 962 32
imp 963 32
imp 256 964
imp 965 32
imp 966 32
imp 247 967
imp 968 32
imp 969 32
all 970
imp 971 32
imp 972 32
all 973
imp 974 32
imp 975 32
all 976
imp 977 32
imp 978 32
all 979
imp 980 32
imp 981 32
all 982
imp 983 32
imp 984 32
all 985
imp 986 32
imp 987 32
all 988
imp 989 32
imp 990 32
all 991
imp 992 32
imp 236 993
imp 220 994
imp 925 995
all 996
all 997
all 998
imp 999 32
imp 921 1000
imp 1001 32
imp 1002 32
imp 170 1003
imp 1004 32
imp 1005 32
all 1006
imp 1007 32
imp 1008 32
all 1009
imp 1010 32
= 106 45
= 111 17
= 112 1
= 107 5
imp 1015 32
imp 1014 1016
imp 1017 32
imp 1018 32
imp 1013 1019
imp 1020 32
imp 1021 32
imp 1012 1022
imp 1023 32
imp 1011 1024
all 1025
all 1026
all 1027
all 1028
imp 905 1029
imp 901 1030
imp 1031 32
imp 900 1032
imp 1033 32
+ 137 45
* 1035 1035
+ 1036 137
+ 240 1037
* 1038 1038
+ 1039 240
s 1040
+ 1041 1
* 644 5
s 1043
= 1042 1044
imp 1045 32
all 1046
imp 1047 32
* 1 1044
+ 1049 1040
= 17 1050
imp 1051 32
all 1052
imp 1053 32
imp 1054 32
imp 1048 1055
imp 1056 32
= 200 638
imp 1058 32
all 1059
imp 1060 32
imp 1061 883
all 1062
all 1063
all 1064
imp 1065 32
imp 1057 1066
imp 1067 32
imp 1068 32
imp 170 1069
imp 1070 32
imp 1071 32
all 1072
imp 1073 32
imp 1074 32
all 1075
imp 1076 32
imp 365 1077
= 366 112
imp 1079 32
all 1080
imp 1081 32
s 638
* 1083 5
s 1084
= 182 1085
imp 1086 32
all 1087
imp 1088 32
* 1 1085
+ 1090 180
= 17 1091
imp 1092 32
all 1093
imp 1094 32
imp 1095 32
imp 1089 1096
imp 1097 32
= 200 679
imp 1099 32
all 1100
imp 1101 32
imp 1102 995
all 1103
all 1104
all 1105
imp 1106 32
imp 1098 1107
imp 1108 32
imp 1109 32
imp 170 1110
imp 1111 32
imp 1112 32
all 1113
imp 1114 32
imp 1115 32
all 1116
imp 1117 32
= 120 45
= 237 17
= 133 1
imp 1121 497
imp 1122 32
imp 1123 32
imp 1120 1124
imp 1125 32
imp 1126 32
imp 1119 1127
imp 1128 32
imp 1118 1129
all 1130
all 1131
all 1132
all 1133
imp 1082 1134
imp 516 1135
imp 1136 32
imp 1078 1137
imp 1138 32
+ 111 106
s 1140
+ 1141 1
+ 112 643
= 1142 1143
imp 1144 32
all 1145
imp 1146 32
+ 237 5
s 1148
+ 1149 1
+ 133 45
= 1150 1151
imp 1152 32
all 1153
imp 1154 32
imp 1155 32
imp 1147 1156
imp 1139 1157
imp 1034 1158
imp 796 1159
imp 794 1160
imp 792 1161
imp 750 1162
imp 732 1163
imp 730 1164
imp 728 1165
* 679 387
= 1167 0
* 544 544
+ 1169 733
* 387 702
* 679 716
+ 1171 1172
+ 1170 1173
+ 1174 0
* 638 544
+ 1176 725
* 679 702
* 387 716
+ 1178 1179
+ 1177 1180
+ 1181 144
= 1175 1182
+ 144 544
s 1184
+ 1185 1
= 1186 387
imp 1187 32
all 1188
imp 1189 32
+ 371 1
= 1191 638
imp 1192 32
all 1193
imp 1194 32
v n23
* 1196 659
+ 768 1197
+ 652 1198
+ 1199 0
* 1196 655
+ 1201 764
+ 665 1202
+ 1203 144
= 1200 1204
+ 763 657
+ 1206 1
= 1207 175
imp 1208 32
all 1209
imp 1210 32
imp 678 1211
imp 1205 1212
imp 289 1213
imp 258 1214
all 1215
all 1216
all 1217
all 1218
imp 1219 32
imp 1195 1220
imp 1221 32
imp 1222 32
imp 1190 1223
imp 1224 32
+ 106 111
* 1226 1226
+ 1227 106
+ 1228 518
* 1229 1229
+ 1230 1228
s 1231
+ 1232 1
= 1233 1085
imp 1234 32
all 1235
imp 1236 32
+ 1090 1231
= 17 1238
imp 1239 32
all 1240
imp 1241 32
imp 1242 32
imp 1237 1243
imp 1244 32
* 392 295
* 394 303
+ 1246 1247
+ 421 1248
+ 1249 17
* 394 295
* 392 303
+ 1251 1252
+ 429 1253
+ 1254 45
= 1250 1255
+ 263 400
+ 1257 1
+ 281 405
+ 1259 5
= 1258 1260
imp 1261 32
imp 289 1262
imp 1263 32
imp 1264 32
imp 1256 1265
imp 1266 32
imp 1267 32
imp 258 1268
imp 1269 32
imp 1270 32
imp 256 1271
imp 1272 32
imp 1273 32
imp 247 1274
imp 1275 32
imp 1276 32
all 1277
imp 1278 32
imp 1279 32
all 1280
imp 1281 32
imp 1282 32
all 1283
imp 1284 32
imp 1285 32
all 1286
imp 1287 32
imp 1288 32
all 1289
imp 1290 32
imp 1291 32
all 1292
imp 1293 32
imp 1294 32
all 1295
imp 1296 32
imp 1297 32
all 1298
imp 1299 32
imp 236 1300
imp 220 1301
imp 1102 1302
all 1303
all 1304
all 1305
imp 1306 32
imp 1245 1307
imp 1308 32
imp 1309 32
imp 170 1310
imp 1311 32
imp 1312 32
all 1313
imp 1314 32
imp 1315 32
all 1316
imp 1317 32
imp 901 1318
= 643 0
= 366 643
imp 1321 32
all 1322
imp 1323 32
s 679
* 1325 5
s 1326
= 182 1327
imp 1328 32
all 1329
imp 1330 32
* 1 1327
+ 1332 180
= 17 1333
imp 1334 32
all 1335
imp 1336 32
imp 1337 32
imp 1331 1338
imp 1339 32
= 200 763
imp 1341 32
all 1342
imp 1343 32
* 237 397
+ 1345 936
v n36
* 1347 424
* 928 432
+ 1348 1349
+ 1346 1350
+ 1351 17
* 133 397
+ 1353 926
* 928 424
* 1347 432
+ 1355 1356
+ 1354 1357
+ 1358 45
= 1352 1359
* 137 397
+ 1361 950
+ 396 1362
+ 1363 1
* 174 397
+ 1365 945
+ 412 1366
+ 1367 5
= 1364 1368
imp 1369 32
imp 289 1370
imp 1371 32
imp 1372 32
imp 1360 1373
imp 1374 32
imp 1375 32
imp 258 1376
imp 1377 32
imp 1378 32
imp 256 1379
imp 1380 32
imp 1381 32
imp 247 1382
imp 1383 32
imp 1384 32
all 1385
imp 1386 32
imp 1387 32
all 1388
imp 1389 32
imp 1390 32
all 1391
imp 1392 32
imp 1393 32
all 1394
imp 1395 32
imp 1396 32
all 1397
imp 1398 32
imp 1399 32
all 1400
imp 1401 32
imp 1402 32
all 1403
imp 1404 32
imp 1405 32
all 1406
imp 1407 32
imp 236 1408
imp 220 1409
imp 1344 1410
all 1411
all 1412
all 1413
imp 1414 32
imp 1340 1415
imp 1416 32
imp 1417 32
imp 170 1418
imp 1419 32
imp 1420 32
all 1421
imp 1422 32
imp 1423 32
all 1424
imp 1425 32
= 643 45
= 106 17
= 111 1
= 112 5
imp 1430 32
imp 1429 1431
imp 1432 32
imp 1433 32
imp 1428 1434
imp 1435 32
imp 1436 32
imp 1427 1437
imp 1438 32
imp 1426 1439
all 1440
all 1441
all 1442
all 1443
imp 1324 1444
imp 1320 1445
imp 1446 32
imp 1319 1447
imp 1448 32
+ 521 177
* 1450 1450
+ 1451 521
s 1452
+ 1453 1
= 1454 530
imp 1455 32
all 1456
imp 1457 32
+ 535 1452
= 17 1459
imp 1460 32
all 1461
imp 1462 32
imp 1463 32
imp 1458 1464
imp 1465 32
imp 548 1302
all 1467
all 1468
all 1469
imp 1470 32
imp 1466 1471
imp 1472 32
imp 1473 32
imp 170 1474
imp 1475 32
imp 1476 32
all 1477
imp 1478 32
imp 1479 32
all 1480
imp 1481 32
imp 516 1482
imp 591 1410
all 1484
all 1485
all 1486
imp 1487 32
imp 586 1488
imp 1489 32
imp 1490 32
imp 170 1491
imp 1492 32
imp 1493 32
all 1494
imp 1495 32
imp 1496 32
all 1497
imp 1498 32
= 107 45
= 120 17
imp 1501 500
imp 1502 32
imp 1503 32
imp 1500 1504
imp 1505 32
imp 1499 1506
all 1507
all 1508
all 1509
all 1510
imp 570 1511
imp 566 1512
imp 1513 32
imp 1483 1514
imp 1515 32
+ 106 643
s 1517
+ 1518 1
+ 111 527
= 1519 1520
imp 1521 32
all 1522
imp 1523 32
+ 120 5
s 1525
+ 1526 1
+ 237 17
= 1527 1528
imp 1529 32
all 1530
imp 1531 32
imp 1532 32
imp 1524 1533
imp 1516 1534
imp 1449 1535
imp 634 1536
imp 723 1537
imp 1225 1538
imp 1183 1539
imp 724 1540
imp 726 1541
imp 1168 1542
all 1543
* 587 679
= 1545 0
* 387 387
+ 1547 1169
* 679 734
* 587 744
+ 1549 1550
+ 1548 1551
+ 1552 0
* 544 387
+ 1554 727
* 587 734
* 679 744
+ 1556 1557
+ 1555 1558
+ 1559 144
= 1553 1560
+ 144 387
s 1562
+ 1563 1
= 1564 679
imp 1565 32
all 1566
imp 1567 32
+ 1083 1
= 1569 544
imp 1570 32
all 1571
imp 1572 32
v n24
* 1574 659
+ 1201 1575
+ 652 1576
+ 1577 0
* 1574 655
+ 1579 1197
+ 665 1580
+ 1581 144
= 1578 1582
+ 1196 763
+ 1584 1
= 1585 175
imp 1586 32
all 1587
imp 1588 32
imp 678 1589
imp 1583 1590
imp 289 1591
imp 258 1592
all 1593
all 1594
all 1595
all 1596
imp 1597 32
imp 1573 1598
imp 1599 32
imp 1600 32
imp 1568 1601
imp 1602 32
+ 643 106
* 1604 1604
+ 1605 643
+ 1606 798
* 1607 1607
+ 1608 1606
s 1609
+ 1610 1
= 1611 573
imp 1612 32
all 1613
imp 1614 32
+ 578 1609
= 17 1616
imp 1617 32
all 1618
imp 1619 32
imp 1620 32
imp 1615 1621
imp 1622 32
* 402 835
* 392 839
+ 1624 1625
+ 944 1626
+ 1627 17
* 392 835
* 402 839
+ 1629 1630
+ 949 1631
+ 1632 45
= 1628 1633
+ 819 929
+ 1635 1
+ 827 931
+ 1637 5
= 1636 1638
imp 1639 32
imp 289 1640
imp 1641 32
imp 1642 32
imp 1634 1643
imp 1644 32
imp 1645 32
imp 258 1646
imp 1647 32
imp 1648 32
imp 256 1649
imp 1650 32
imp 1651 32
imp 247 1652
imp 1653 32
imp 1654 32
all 1655
imp 1656 32
imp 1657 32
all 1658
imp 1659 32
imp 1660 32
all 1661
imp 1662 32
imp 1663 32
all 1664
imp 1665 32
imp 1666 32
all 1667
imp 1668 32
imp 1669 32
all 1670
imp 1671 32
imp 1672 32
all 1673
imp 1674 32
imp 1675 32
all 1676
imp 1677 32
imp 236 1678
imp 220 1679
imp 591 1680
all 1681
all 1682
all 1683
imp 1684 32
imp 1623 1685
imp 1686 32
imp 1687 32
imp 170 1688
imp 1689 32
imp 1690 32
all 1691
imp 1692 32
imp 1693 32
all 1694
imp 1695 32
imp 1320 1696
= 527 0
= 366 527
imp 1699 32
all 1700
imp 1701 32
s 587
* 1703 5
s 1704
= 182 1705
imp 1706 32
all 1707
imp 1708 32
* 1 1705
+ 1710 180
= 17 1711
imp 1712 32
all 1713
imp 1714 32
imp 1715 32
imp 1709 1716
imp 1717 32
= 200 1196
imp 1719 32
all 1720
imp 1721 32
* 237 928
+ 1723 1353
v n37
* 1725 946
* 1347 951
+ 1726 1727
+ 1724 1728
+ 1729 17
* 133 928
+ 1731 1345
* 1347 946
* 1725 951
+ 1733 1734
+ 1732 1735
+ 1736 45
= 1730 1737
* 137 928
+ 1739 1365
+ 927 1740
+ 1741 1
* 174 928
+ 1743 1361
+ 937 1744
+ 1745 5
= 1742 1746
imp 1747 32
imp 289 1748
imp 1749 32
imp 1750 32
imp 1738 1751
imp 1752 32
imp 1753 32
imp 258 1754
imp 1755 32
imp 1756 32
imp 256 1757
imp 1758 32
imp 1759 32
imp 247 1760
imp 1761 32
imp 1762 32
all 1763
imp 1764 32
imp 1765 32
all 1766
imp 1767 32
imp 1768 32
all 1769
imp 1770 32
imp 1771 32
all 1772
imp 1773 32
imp 1774 32
all 1775
imp 1776 32
imp 1777 32
all 1778
imp 1779 32
imp 1780 32
all 1781
imp 1782 32
imp 1783 32
all 1784
imp 1785 32
imp 236 1786
imp 220 1787
imp 1722 1788
all 1789
all 1790
all 1791
imp 1792 32
imp 1718 1793
imp 1794 32
imp 1795 32
imp 170 1796
imp 1797 32
imp 1798 32
all 1799
imp 1800 32
imp 1801 32
all 1802
imp 1803 32
= 527 45
= 643 17
= 106 1
= 111 5
imp 1808 32
imp 1807 1809
imp 1810 32
imp 1811 32
imp 1806 1812
imp 1813 32
imp 1814 32
imp 1805 1815
imp 1816 32
imp 1804 1817
all 1818
all 1819
all 1820
all 1821
imp 1702 1822
imp 1698 1823
imp 1824 32
imp 1697 1825
imp 1826 32
+ 107 137
* 1828 1828
+ 1829 107
+ 1830 177
* 1831 1831
+ 1832 1830
s 1833
+ 1834 1
= 1835 373
imp 1836 32
all 1837
imp 1838 32
+ 378 1833
= 17 1840
imp 1841 32
all 1842
imp 1843 32
imp 1844 32
imp 1839 1845
imp 1846 32
imp 391 1680
all 1848
all 1849
all 1850
imp 1851 32
imp 1847 1852
imp 1853 32
imp 1854 32
imp 170 1855
imp 1856 32
imp 1857 32
all 1858
imp 1859 32
imp 1860 32
all 1861
imp 1862 32
imp 566 1863
imp 925 1788
all 1865
all 1866
all 1867
imp 1868 32
imp 921 1869
imp 1870 32
imp 1871 32
imp 170 1872
imp 1873 32
imp 1874 32
all 1875
imp 1876 32
imp 1877 32
all 1878
imp 1879 32
= 112 45
imp 1881 503
imp 1882 32
imp 1880 1883
all 1884
all 1885
all 1886
all 1887
imp 905 1888
imp 901 1889
imp 1890 32
imp 1864 1891
imp 1892 32
+ 643 527
s 1894
+ 1895 1
+ 106 201
= 1896 1897
imp 1898 32
all 1899
imp 1900 32
+ 107 5
s 1902
+ 1903 1
+ 120 17
= 1904 1905
imp 1906 32
all 1907
imp 1908 32
imp 1909 32
imp 1901 1910
imp 1893 1911
imp 1827 1912
imp 794 1913
imp 732 1914
imp 1603 1915
imp 1561 1916
imp 730 1917
imp 728 1918
imp 1546 1919
all 1920
all 1921
* 657 587
= 1923 0
* 679 679
+ 1925 1547
* 587 1170
* 657 1177
+ 1927 1928
+ 1926 1929
+ 1930 0
* 387 679
+ 1932 1167
* 657 1170
* 587 1177
+ 1934 1935
+ 1933 1936
+ 1937 144
= 1931 1938
+ 144 679
s 1940
+ 1941 1
= 1942 587
imp 1943 32
all 1944
imp 1945 32
+ 571 1
= 1947 387
imp 1948 32
all 1949
imp 1950 32
* 267 659
+ 1579 1952
+ 652 1953
+ 1954 0
* 267 655
+ 1956 1575
+ 665 1957
+ 1958 144
= 1955 1959
+ 1574 1196
+ 1961 1
= 1962 175
imp 1963 32
all 1964
imp 1965 32
imp 678 1966
imp 1960 1967
imp 289 1968
imp 258 1969
all 1970
all 1971
all 1972
all 1973
imp 1974 32
imp 1951 1975
imp 1976 32
imp 1977 32
imp 1946 1978
imp 1979 32
+ 527 643
* 1981 1981
+ 1982 527
+ 1983 1228
* 1984 1984
+ 1985 1983
s 1986
+ 1987 1
= 1988 908
imp 1989 32
all 1990
imp 1991 32
+ 913 1986
= 17 1993
imp 1994 32
all 1995
imp 1996 32
imp 1997 32
imp 1992 1998
imp 1999 32
imp 925 476
all 2001
all 2002
all 2003
imp 2004 32
imp 2000 2005
imp 2006 32
imp 2007 32
imp 170 2008
imp 2009 32
imp 2010 32
all 2011
imp 2012 32
imp 2013 32
all 2014
imp 2015 32
imp 1698 2016
= 201 0
= 366 201
imp 2019 32
all 2020
imp 2021 32
s 657
* 2023 5
s 2024
= 182 2025
imp 2026 32
all 2027
imp 2028 32
* 1 2025
+ 2030 180
= 17 2031
imp 2032 32
all 2033
imp 2034 32
imp 2035 32
imp 2029 2036
imp 2037 32
= 200 1574
imp 2039 32
all 2040
imp 2041 32
* 237 1347
+ 2043 1731
v n38
* 2045 1362
* 1725 1366
+ 2046 2047
+ 2044 2048
+ 2049 17
* 133 1347
+ 2051 1723
* 1725 1362
* 2045 1366
+ 2053 2054
+ 2052 2055
+ 2056 45
= 2050 2057
* 137 1347
+ 2059 1743
+ 1346 2060
+ 2061 1
* 174 1347
+ 2063 1739
+ 1354 2064
+ 2065 5
= 2062 2066
imp 2067 32
imp 289 2068
imp 2069 32
imp 2070 32
imp 2058 2071
imp 2072 32
imp 2073 32
imp 258 2074
imp 2075 32
imp 2076 32
imp 256 2077
imp 2078 32
imp 2079 32
imp 247 2080
imp 2081 32
imp 2082 32
all 2083
imp 2084 32
imp 2085 32
all 2086
imp 2087 32
imp 2088 32
all 2089
imp 2090 32
imp 2091 32
all 2092
imp 2093 32
imp 2094 32
all 2095
imp 2096 32
imp 2097 32
all 2098
imp 2099 32
imp 2100 32
all 2101
imp 2102 32
imp 2103 32
all 2104
imp 2105 32
imp 236 2106
imp 220 2107
imp 2042 2108
all 2109
all 2110
all 2111
imp 2112 32
imp 2038 2113
imp 2114 32
imp 2115 32
imp 170 2116
imp 2117 32
imp 2118 32
all 2119
imp 2120 32
imp 2121 32
all 2122
imp 2123 32
= 201 45
= 527 17
= 643 1
= 106 5
imp 2128 32
imp 2127 2129
imp 2130 32
imp 2131 32
imp 2126 2132
imp 2133 32
imp 2134 32
imp 2125 2135
imp 2136 32
imp 2124 2137
all 2138
all 2139
all 2140
all 2141
imp 2022 2142
imp 2018 2143
imp 2144 32
imp 2017 2145
imp 2146 32
imp 1102 476
all 2148
all 2149
all 2150
imp 2151 32
imp 1098 2152
imp 2153 32
imp 2154 32
imp 170 2155
imp 2156 32
imp 2157 32
all 2158
imp 2159 32
imp 2160 32
all 2161
imp 2162 32
imp 901 2163
imp 1344 2108
all 2165
all 2166
all 2167
imp 2168 32
imp 1340 2169
imp 2170 32
imp 2171 32
imp 170 2172
imp 2173 32
imp 2174 32
all 2175
imp 2176 32
imp 2177 32
all 2178
imp 2179 32
imp 2180 505
all 2181
all 2182
all 2183
all 2184
imp 1324 2185
imp 1320 2186
imp 2187 32
imp 2164 2188
imp 2189 32
+ 527 201
s 2191
+ 2192 1
+ 643 638
= 2193 2194
imp 2195 32
all 2196
imp 2197 32
+ 112 5
s 2199
+ 2200 1
+ 107 17
= 2201 2202
imp 2203 32
all 2204
imp 2205 32
imp 2206 32
imp 2198 2207
imp 2190 2208
imp 2147 2209
imp 723 2210
imp 724 2211
imp 1980 2212
imp 1939 2213
imp 726 2214
imp 1168 2215
imp 1924 2216
all 2217
all 2218
all 2219
* 763 657
= 2221 0
* 587 587
+ 2223 1925
* 657 1548
* 763 1555
+ 2225 2226
+ 2224 2227
+ 2228 0
* 679 587
+ 2230 1545
* 763 1548
* 657 1555
+ 2232 2233
+ 2231 2234
+ 2235 144
= 2229 2236
+ 144 587
s 2238
+ 2239 1
= 2240 657
imp 2241 32
all 2242
imp 2243 32
+ 906 1
= 2245 679
imp 2246 32
all 2247
imp 2248 32
* 265 659
+ 1956 2250
+ 652 2251
+ 2252 0
* 265 655
+ 2254 1952
+ 665 2255
+ 2256 144
= 2253 2257
+ 267 1574
+ 2259 1
= 2260 175
imp 2261 32
all 2262
imp 2263 32
imp 678 2264
imp 2258 2265
imp 289 2266
imp 258 2267
all 2268
all 2269
all 2270
all 2271
imp 2272 32
imp 2249 2273
imp 2274 32
imp 2275 32
imp 2244 2276
imp 2277 32
+ 201 527
* 2279 2279
+ 2280 201
+ 643 237
* 2282 2282
+ 2283 643
+ 2281 2284
* 2285 2285
+ 2286 2281
s 2287
+ 2288 1
= 2289 1327
imp 2290 32
all 2291
imp 2292 32
+ 1332 2287
= 17 2294
imp 2295 32
all 2296
imp 2297 32
imp 2298 32
imp 2293 2299
imp 2300 32
imp 1344 995
all 2302
all 2303
all 2304
imp 2305 32
imp 2301 2306
imp 2307 32
imp 2308 32
imp 170 2309
imp 2310 32
imp 2311 32
all 2312
imp 2313 32
imp 2314 32
all 2315
imp 2316 32
imp 2018 2317
= 638 0
= 366 638
imp 2320 32
all 2321
imp 2322 32
s 763
* 2324 5
s 2325
= 182 2326
imp 2327 32
all 2328
imp 2329 32
* 1 2326
+ 2331 180
= 17 2332
imp 2333 32
all 2334
imp 2335 32
imp 2336 32
imp 2330 2337
imp 2338 32
= 200 267
imp 2340 32
all 2341
imp 2342 32
* 237 1725
+ 2344 2051
v n39
* 2346 1740
* 2045 1744
+ 2347 2348
+ 2345 2349
+ 2350 17
* 133 1725
+ 2352 2043
* 2045 1740
* 2346 1744
+ 2354 2355
+ 2353 2356
+ 2357 45
= 2351 2358
* 137 1725
+ 2360 2063
+ 1724 2361
+ 2362 1
* 174 1725
+ 2364 2059
+ 1732 2365
+ 2366 5
= 2363 2367
imp 2368 32
imp 289 2369
imp 2370 32
imp 2371 32
imp 2359 2372
imp 2373 32
imp 2374 32
imp 258 2375
imp 2376 32
imp 2377 32
imp 256 2378
imp 2379 32
imp 2380 32
imp 247 2381
imp 2382 32
imp 2383 32
all 2384
imp 2385 32
imp 2386 32
all 2387
imp 2388 32
imp 2389 32
all 2390
imp 2391 32
imp 2392 32
all 2393
imp 2394 32
imp 2395 32
all 2396
imp 2397 32
imp 2398 32
all 2399
imp 2400 32
imp 2401 32
all 2402
imp 2403 32
imp 2404 32
all 2405
imp 2406 32
imp 236 2407
imp 220 2408
imp 2343 2409
all 2410
all 2411
all 2412
imp 2413 32
imp 2339 2414
imp 2415 32
imp 2416 32
imp 170 2417
imp 2418 32
imp 2419 32
all 2420
imp 2421 32
imp 2422 32
all 2423
imp 2424 32
= 638 45
= 201 17
= 527 1
imp 2428 612
imp 2429 32
imp 2430 32
imp 2427 2431
imp 2432 32
imp 2433 32
imp 2426 2434
imp 2435 32
imp 2425 2436
all 2437
all 2438
all 2439
all 2440
imp 2323 2441
imp 2319 2442
imp 2443 32
imp 2318 2444
imp 2445 32
imp 591 995
all 2447
all 2448
all 2449
imp 2450 32
imp 586 2451
imp 2452 32
imp 2453 32
imp 170 2454
imp 2455 32
imp 2456 32
all 2457
imp 2458 32
imp 2459 32
all 2460
imp 2461 32
imp 1320 2462
imp 1722 2409
all 2464
all 2465
all 2466
imp 2467 32
imp 1718 2468
imp 2469 32
imp 2470 32
imp 170 2471
imp 2472 32
imp 2473 32
all 2474
imp 2475 32
imp 2476 32
all 2477
imp 2478 32
imp 2479 505
all 2480
all 2481
all 2482
all 2483
imp 1702 2484
imp 1698 2485
imp 2486 32
imp 2463 2487
imp 2488 32
+ 201 638
s 2490
+ 2491 1
+ 527 544
= 2492 2493
imp 2494 32
all 2495
imp 2496 32
+ 111 5
s 2498
+ 2499 1
= 2500 138
imp 2501 32
all 2502
imp 2503 32
imp 2504 32
imp 2497 2505
imp 2489 2506
imp 2446 2507
imp 732 2508
imp 730 2509
imp 2278 2510
imp 2237 2511
imp 728 2512
imp 1546 2513
imp 2222 2514
all 2515
all 2516
all 2517
all 2518
* 1196 763
= 2520 0
* 657 657
+ 2522 2223
* 763 1926
* 1196 1933
+ 2524 2525
+ 2523 2526
+ 2527 0
* 587 657
+ 2529 1923
* 1196 1926
* 763 1933
+ 2531 2532
+ 2530 2533
+ 2534 144
= 2528 2535
+ 144 657
s 2537
+ 2538 1
= 2539 763
imp 2540 32
all 2541
imp 2542 32
+ 1325 1
= 2544 587
imp 2545 32
all 2546
imp 2547 32
* 261 659
+ 2254 2549
+ 652 2550
+ 2551 0
* 261 655
+ 2553 2250
+ 665 2554
+ 2555 144
= 2552 2556
+ 265 267
+ 2558 1
= 2559 175
imp 2560 32
all 2561
imp 2562 32
imp 678 2563
imp 2557 2564
imp 289 2565
imp 258 2566
all 2567
all 2568
all 2569
all 2570
imp 2571 32
imp 2548 2572
imp 2573 32
imp 2574 32
imp 2543 2575
imp 2576 32
+ 638 201
* 2578 2578
+ 2579 638
+ 2580 521
* 2581 2581
+ 2582 2580
s 2583
+ 2584 1
= 2585 1705
imp 2586 32
all 2587
imp 2588 32
+ 1710 2583
= 17 2590
imp 2591 32
all 2592
imp 2593 32
imp 2594 32
imp 2589 2595
imp 2596 32
imp 1722 1410
all 2598
all 2599
all 2600
imp 2601 32
imp 2597 2602
imp 2603 32
imp 2604 32
imp 170 2605
imp 2606 32
imp 2607 32
all 2608
imp 2609 32
imp 2610 32
all 2611
imp 2612 32
imp 2319 2613
= 544 0
= 366 544
imp 2616 32
all 2617
imp 2618 32
s 1196
* 2620 5
s 2621
= 182 2622
imp 2623 32
all 2624
imp 2625 32
* 1 2622
+ 2627 180
= 17 2628
imp 2629 32
all 2630
imp 2631 32
imp 2632 32
imp 2626 2633
imp 2634 32
= 200 265
imp 2636 32
all 2637
imp 2638 32
* 237 2045
+ 2640 2352
v n40
* 2642 2060
* 2346 2064
+ 2643 2644
+ 2641 2645
+ 2646 17
* 133 2045
+ 2648 2344
* 2346 2060
* 2642 2064
+ 2650 2651
+ 2649 2652
+ 2653 45
= 2647 2654
* 137 2045
+ 2656 2364
+ 2044 2657
+ 2658 1
* 174 2045
+ 2660 2360
+ 2052 2661
+ 2662 5
= 2659 2663
imp 2664 32
imp 289 2665
imp 2666 32
imp 2667 32
imp 2655 2668
imp 2669 32
imp 2670 32
imp 258 2671
imp 2672 32
imp 2673 32
imp 256 2674
imp 2675 32
imp 2676 32
imp 247 2677
imp 2678 32
imp 2679 32
all 2680
imp 2681 32
imp 2682 32
all 2683
imp 2684 32
imp 2685 32
all 2686
imp 2687 32
imp 2688 32
all 2689
imp 2690 32
imp 2691 32
all 2692
imp 2693 32
imp 2694 32
all 2695
imp 2696 32
imp 2697 32
all 2698
imp 2699 32
imp 2700 32
all 2701
imp 2702 32
imp 236 2703
imp 220 2704
imp 2639 2705
all 2706
all 2707
all 2708
imp 2709 32
imp 2635 2710
imp 2711 32
imp 2712 32
imp 170 2713
imp 2714 32
imp 2715 32
all 2716
imp 2717 32
imp 2718 32
all 2719
imp 2720 32
= 544 45
= 638 17
imp 2723 615
imp 2724 32
imp 2725 32
imp 2722 2726
imp 2727 32
imp 2721 2728
all 2729
all 2730
all 2731
all 2732
imp 2619 2733
imp 2615 2734
imp 2735 32
imp 2614 2736
imp 2737 32
imp 925 1410
all 2739
all 2740
all 2741
imp 2742 32
imp 921 2743
imp 2744 32
imp 2745 32
imp 170 2746
imp 2747 32
imp 2748 32
all 2749
imp 2750 32
imp 2751 32
all 2752
imp 2753 32
imp 1698 2754
imp 2042 2705
all 2756
all 2757
all 2758
imp 2759 32
imp 2038 2760
imp 2761 32
imp 2762 32
imp 170 2763
imp 2764 32
imp 2765 32
all 2766
imp 2767 32
imp 2768 32
all 2769
imp 2770 32
imp 2771 505
all 2772
all 2773
all 2774
all 2775
imp 2022 2776
imp 2018 2777
imp 2778 32
imp 2755 2779
imp 2780 32
+ 638 544
s 2782
+ 2783 1
+ 201 387
= 2784 2785
imp 2786 32
all 2787
imp 2788 32
imp 142 32
imp 2789 2790
imp 2781 2791
imp 2738 2792
imp 724 2793
imp 726 2794
imp 2577 2795
imp 2536 2796
imp 1168 2797
imp 1924 2798
imp 2521 2799
all 2800
all 2801
all 2802
all 2803
all 2804
* 1574 1196
= 2806 0
* 763 763
+ 2808 2522
* 1196 2224
* 1574 2231
+ 2810 2811
+ 2809 2812
+ 2813 0
* 657 763
+ 2815 2221
* 1574 2224
* 1196 2231
+ 2817 2818
+ 2816 2819
+ 2820 144
= 2814 2821
+ 144 763
s 2823
+ 2824 1
= 2825 1196
imp 2826 32
all 2827
imp 2828 32
+ 1703 1
= 2830 657
imp 2831 32
all 2832
imp 2833 32
* 259 659
+ 2553 2835
+ 652 2836
+ 2837 0
* 259 655
+ 2839 2549
+ 665 2840
+ 2841 144
= 2838 2842
+ 261 265
+ 2844 1
= 2845 175
imp 2846 32
all 2847
imp 2848 32
imp 678 2849
imp 2843 2850
imp 289 2851
imp 258 2852
all 2853
all 2854
all 2855
all 2856
imp 2857 32
imp 2834 2858
imp 2859 32
imp 2860 32
imp 2829 2861
imp 2862 32
+ 544 107
* 2864 2864
+ 2865 544
+ 2866 521
* 2867 2867
+ 2868 2866
s 2869
+ 2870 1
= 2871 2025
imp 2872 32
all 2873
imp 2874 32
+ 2030 2869
= 17 2876
imp 2877 32
all 2878
imp 2879 32
imp 2880 32
imp 2875 2881
imp 2882 32
imp 2042 1788
all 2884
all 2885
all 2886
imp 2887 32
imp 2883 2888
imp 2889 32
imp 2890 32
imp 170 2891
imp 2892 32
imp 2893 32
all 2894
imp 2895 32
imp 2896 32
all 2897
imp 2898 32
imp 2615 2899
= 387 0
= 366 387
imp 2902 32
all 2903
imp 2904 32
s 1574
* 2906 5
s 2907
= 182 2908
imp 2909 32
all 2910
imp 2911 32
* 1 2908
+ 2913 180
= 17 2914
imp 2915 32
all 2916
imp 2917 32
imp 2918 32
imp 2912 2919
imp 2920 32
= 200 261
imp 2922 32
all 2923
imp 2924 32
* 237 2346
+ 2926 2648
v n41
* 2928 2361
* 2642 2365
+ 2929 2930
+ 2927 2931
+ 2932 17
* 133 2346
+ 2934 2640
* 2642 2361
* 2928 2365
+ 2936 2937
+ 2935 2938
+ 2939 45
= 2933 2940
* 137 2346
+ 2942 2660
+ 2345 2943
+ 2944 1
* 174 2346
+ 2946 2656
+ 2353 2947
+ 2948 5
= 2945 2949
imp 2950 32
imp 289 2951
imp 2952 32
imp 2953 32
imp 2941 2954
imp 2955 32
imp 2956 32
imp 258 2957
imp 2958 32
imp 2959 32
imp 256 2960
imp 2961 32
imp 2962 32
imp 247 2963
imp 2964 32
imp 2965 32
all 2966
imp 2967 32
imp 2968 32
all 2969
imp 2970 32
imp 2971 32
all 2972
imp 2973 32
imp 2974 32
all 2975
imp 2976 32
imp 2977 32
all 2978
imp 2979 32
imp 2980 32
all 2981
imp 2982 32
imp 2983 32
all 2984
imp 2985 32
imp 2986 32
all 2987
imp 2988 32
imp 236 2989
imp 220 2990
imp 2925 2991
all 2992
all 2993
all 2994
imp 2995 32
imp 2921 2996
imp 2997 32
imp 2998 32
imp 170 2999
imp 3000 32
imp 3001 32
all 3002
imp 3003 32
imp 3004 32
all 3005
imp 3006 32
= 387 45
imp 3008 618
imp 3009 32
imp 3007 3010
all 3011
all 3012
all 3013
all 3014
imp 2905 3015
imp 2901 3016
imp 3017 32
imp 2900 3018
imp 3019 32
imp 1344 1788
all 3021
all 3022
all 3023
imp 3024 32
imp 1340 3025
imp 3026 32
imp 3027 32
imp 170 3028
imp 3029 32
imp 3030 32
all 3031
imp 3032 32
imp 3033 32
all 3034
imp 3035 32
imp 2018 3036
imp 2343 2991
all 3038
all 3039
all 3040
imp 3041 32
imp 2339 3042
imp 3043 32
imp 3044 32
imp 170 3045
imp 3046 32
imp 3047 32
all 3048
imp 3049 32
imp 3050 32
all 3051
imp 3052 32
imp 3053 505
all 3054
all 3055
all 3056
all 3057
imp 2323 3058
imp 2319 3059
imp 3060 32
imp 3037 3061
imp 3062 32
+ 544 387
s 3064
+ 3065 1
+ 638 679
= 3066 3067
imp 3068 32
all 3069
imp 3070 32
imp 3071 2790
imp 3063 3072
imp 3020 3073
imp 730 3074
imp 728 3075
imp 2863 3076
imp 2822 3077
imp 1546 3078
imp 2222 3079
imp 2807 3080
all 3081
all 3082
all 3083
all 3084
all 3085
all 3086
* 267 1574
= 3088 0
* 1196 1196
+ 3090 2808
* 1574 2523
* 267 2530
+ 3092 3093
+ 3091 3094
+ 3095 0
* 763 1196
+ 3097 2520
* 267 2523
* 1574 2530
+ 3099 3100
+ 3098 3101
+ 3102 144
= 3096 3103
+ 144 1196
s 3105
+ 3106 1
= 3107 1574
imp 3108 32
all 3109
imp 3110 32
+ 2023 1
= 3112 763
imp 3113 32
all 3114
imp 3115 32
* 271 659
+ 2839 3117
+ 652 3118
+ 3119 0
* 271 655
+ 3121 2835
+ 665 3122
+ 3123 144
= 3120 3124
+ 259 261
+ 3126 1
= 3127 175
imp 3128 32
all 3129
imp 3130 32
imp 678 3131
imp 3125 3132
imp 289 3133
imp 258 3134
all 3135
all 3136
all 3137
all 3138
imp 3139 32
imp 3116 3140
imp 3141 32
imp 3142 32
imp 3111 3143
imp 3144 32
= 526 2326
imp 3146 32
all 3147
imp 3148 32
+ 2331 524
= 17 3150
imp 3151 32
all 3152
imp 3153 32
imp 3154 32
imp 3149 3155
imp 3156 32
imp 2343 2108
all 3158
all 3159
all 3160
imp 3161 32
imp 3157 3162
imp 3163 32
imp 3164 32
imp 170 3165
imp 3166 32
imp 3167 32
all 3168
imp 3169 32
imp 3170 32
all 3171
imp 3172 32
imp 2901 3173
= 679 0
= 366 679
imp 3176 32
all 3177
imp 3178 32
s 267
* 3180 5
s 3181
= 182 3182
imp 3183 32
all 3184
imp 3185 32
* 1 3182
+ 3187 180
= 17 3188
imp 3189 32
all 3190
imp 3191 32
imp 3192 32
imp 3186 3193
imp 3194 32
= 200 259
imp 3196 32
all 3197
imp 3198 32
* 237 2642
+ 3200 2934
v n42
* 3202 2657
* 2928 2661
+ 3203 3204
+ 3201 3205
+ 3206 17
* 133 2642
+ 3208 2926
* 2928 2657
* 3202 2661
+ 3210 3211
+ 3209 3212
+ 3213 45
= 3207 3214
* 137 2642
+ 3216 2946
+ 2641 3217
+ 3218 1
* 174 2642
+ 3220 2942
+ 2649 3221
+ 3222 5
= 3219 3223
imp 3224 32
imp 289 3225
imp 3226 32
imp 3227 32
imp 3215 3228
imp 3229 32
imp 3230 32
imp 258 3231
imp 3232 32
imp 3233 32
imp 256 3234
imp 3235 32
imp 3236 32
imp 247 3237
imp 3238 32
imp 3239 32
all 3240
imp 3241 32
imp 3242 32
all 3243
imp 3244 32
imp 3245 32
all 3246
imp 3247 32
imp 3248 32
all 3249
imp 3250 32
imp 3251 32
all 3252
imp 3253 32
imp 3254 32
all 3255
imp 3256 32
imp 3257 32
all 3258
imp 3259 32
imp 3260 32
all 3261
imp 3262 32
imp 236 3263
imp 220 3264
imp 3199 3265
all 3266
all 3267
all 3268
imp 3269 32
imp 3195 3270
imp 3271 32
imp 3272 32
imp 170 3273
imp 3274 32
imp 3275 32
all 3276
imp 3277 32
imp 3278 32
all 3279
imp 3280 32
imp 3281 620
all 3282
all 3283
all 3284
all 3285
imp 3179 3286
imp 3175 3287
imp 3288 32
imp 3174 3289
imp 3290 32
imp 1722 2108
all 3292
all 3293
all 3294
imp 3295 32
imp 1718 3296
imp 3297 32
imp 3298 32
imp 170 3299
imp 3300 32
imp 3301 32
all 3302
imp 3303 32
imp 3304 32
all 3305
imp 3306 32
imp 2319 3307
imp 2639 3265
all 3309
all 3310
all 3311
imp 3312 32
imp 2635 3313
imp 3314 32
imp 3315 32
imp 170 3316
imp 3317 32
imp 3318 32
all 3319
imp 3320 32
imp 3321 32
all 3322
imp 3323 32
imp 3324 505
all 3325
all 3326
all 3327
all 3328
imp 2619 3329
imp 2615 3330
imp 3331 32
imp 3308 3332
imp 3333 32
+ 387 679
s 3335
+ 3336 1
+ 544 587
= 3337 3338
imp 3339 32
all 3340
imp 3341 32
imp 3342 2790
imp 3334 3343
imp 3291 3344
imp 726 3345
imp 1168 3346
imp 3145 3347
imp 3104 3348
imp 1924 3349
imp 2521 3350
imp 3089 3351
all 3352
all 3353
all 3354
all 3355
all 3356
all 3357
all 3358
* 265 267
= 3360 0
* 1574 1574
+ 3362 3090
* 267 2809
* 265 2816
+ 3364 3365
+ 3363 3366
+ 3367 0
* 1196 1574
+ 3369 2806
* 265 2809
* 267 2816
+ 3371 3372
+ 3370 3373
+ 3374 144
= 3368 3375
+ 144 1574
s 3377
+ 3378 1
= 3379 267
imp 3380 32
all 3381
imp 3382 32
+ 2324 1
= 3384 1196
imp 3385 32
all 3386
imp 3387 32
* 264 659
+ 3121 3389
+ 652 3390
+ 3391 0
* 264 655
+ 3393 3117
+ 665 3394
+ 3395 144
= 3392 3396
+ 271 259
+ 3398 1
= 3399 175
imp 3400 32
all 3401
imp 3402 32
imp 678 3403
imp 3397 3404
imp 289 3405
imp 258 3406
all 3407
all 3408
all 3409
all 3410
imp 3411 32
imp 3388 3412
imp 3413 32
imp 3414 32
imp 3383 3415
imp 3416 32
* 387 120
= 3418 0
= 526 2622
imp 3420 32
all 3421
imp 3422 32
+ 2627 524
= 17 3424
imp 3425 32
all 3426
imp 3427 32
imp 3428 32
imp 3423 3429
imp 3430 32
imp 2639 2409
all 3432
all 3433
all 3434
imp 3435 32
imp 3431 3436
imp 3437 32
imp 3438 32
imp 170 3439
imp 3440 32
imp 3441 32
all 3442
imp 3443 32
imp 3444 32
all 3445
imp 3446 32
imp 3175 3447
= 587 0
= 366 587
imp 3450 32
all 3451
imp 3452 32
s 265
* 3454 5
s 3455
= 182 3456
imp 3457 32
all 3458
imp 3459 32
* 1 3456
+ 3461 180
= 17 3462
imp 3463 32
all 3464
imp 3465 32
imp 3466 32
imp 3460 3467
imp 3468 32
= 200 271
imp 3470 32
all 3471
imp 3472 32
* 237 2928
+ 3474 3208
v n43
* 3476 2943
* 3202 2947
+ 3477 3478
+ 3475 3479
+ 3480 17
* 133 2928
+ 3482 3200
* 3202 2943
* 3476 2947
+ 3484 3485
+ 3483 3486
+ 3487 45
= 3481 3488
* 137 2928
+ 3490 3220
+ 2927 3491
+ 3492 1
* 174 2928
+ 3494 3216
+ 2935 3495
+ 3496 5
= 3493 3497
imp 3498 32
imp 289 3499
imp 3500 32
imp 3501 32
imp 3489 3502
imp 3503 32
imp 3504 32
imp 258 3505
imp 3506 32
imp 3507 32
imp 256 3508
imp 3509 32
imp 3510 32
imp 247 3511
imp 3512 32
imp 3513 32
all 3514
imp 3515 32
imp 3516 32
all 3517
imp 3518 32
imp 3519 32
all 3520
imp 3521 32
imp 3522 32
all 3523
imp 3524 32
imp 3525 32
all 3526
imp 3527 32
imp 3528 32
all 3529
imp 3530 32
imp 3531 32
all 3532
imp 3533 32
imp 3534 32
all 3535
imp 3536 32
imp 236 3537
imp 220 3538
imp 3473 3539
all 3540
all 3541
all 3542
imp 3543 32
imp 3469 3544
imp 3545 32
imp 3546 32
imp 170 3547
imp 3548 32
imp 3549 32
all 3550
imp 3551 32
imp 3552 32
all 3553
imp 3554 32
imp 3555 620
all 3556
all 3557
all 3558
all 3559
imp 3453 3560
imp 3449 3561
imp 3562 32
imp 3448 3563
imp 3564 32
imp 2042 2409
all 3566
all 3567
all 3568
imp 3569 32
imp 2038 3570
imp 3571 32
imp 3572 32
imp 170 3573
imp 3574 32
imp 3575 32
all 3576
imp 3577 32
imp 3578 32
all 3579
imp 3580 32
imp 143 3581
imp 391 3539
all 3583
all 3584
all 3585
imp 3586 32
imp 386 3587
imp 3588 32
imp 3589 32
imp 170 3590
imp 3591 32
imp 3592 32
all 3593
imp 3594 32
imp 3595 32
all 3596
imp 3597 32
imp 3598 505
all 3599
all 3600
all 3601
all 3602
imp 370 3603
imp 2901 3604
imp 3605 32
imp 3582 3606
imp 3607 32
+ 679 587
s 3609
+ 3610 1
+ 107 657
= 3611 3612
imp 3613 32
all 3614
imp 3615 32
imp 3616 2790
imp 3608 3617
imp 3565 3618
imp 3419 3619
imp 1546 3620
imp 3417 3621
imp 3376 3622
imp 2222 3623
imp 2807 3624
imp 3361 3625
all 3626
all 3627
all 3628
all 3629
all 3630
all 3631
all 3632
all 3633
* 261 265
= 3635 0
* 267 267
+ 3637 3362
* 265 3091
* 261 3098
+ 3639 3640
+ 3638 3641
+ 3642 0
* 1574 267
+ 3644 3088
* 261 3091
* 265 3098
+ 3646 3647
+ 3645 3648
+ 3649 144
= 3643 3650
+ 144 267
s 3652
+ 3653 1
= 3654 265
imp 3655 32
all 3656
imp 3657 32
+ 2620 1
= 3659 1574
imp 3660 32
all 3661
imp 3662 32
* 394 659
+ 3393 3664
+ 652 3665
+ 3666 0
* 394 655
+ 3668 3389
+ 665 3669
+ 3670 144
= 3667 3671
+ 264 271
+ 3673 1
= 3674 175
imp 3675 32
all 3676
imp 3677 32
imp 678 3678
imp 3672 3679
imp 289 3680
imp 258 3681
all 3682
all 3683
all 3684
all 3685
imp 3686 32
imp 3663 3687
imp 3688 32
imp 3689 32
imp 3658 3690
imp 3691 32
= 526 2908
imp 3693 32
all 3694
imp 3695 32
+ 2913 524
= 17 3697
imp 3698 32
all 3699
imp 3700 32
imp 3701 32
imp 3696 3702
imp 3703 32
imp 2925 2705
all 3705
all 3706
all 3707
imp 3708 32
imp 3704 3709
imp 3710 32
imp 3711 32
imp 170 3712
imp 3713 32
imp 3714 32
all 3715
imp 3716 32
imp 3717 32
all 3718
imp 3719 32
imp 3449 3720
= 657 0
= 366 657
imp 3723 32
all 3724
imp 3725 32
s 261
* 3727 5
s 3728
= 182 3729
imp 3730 32
all 3731
imp 3732 32
* 1 3729
+ 3734 180
= 17 3735
imp 3736 32
all 3737
imp 3738 32
imp 3739 32
imp 3733 3740
imp 3741 32
= 200 264
imp 3743 32
all 3744
imp 3745 32
* 237 3202
+ 3747 3482
v n44
* 3749 3217
* 3476 3221
+ 3750 3751
+ 3748 3752
+ 3753 17
* 133 3202
+ 3755 3474
* 3476 3217
* 3749 3221
+ 3757 3758
+ 3756 3759
+ 3760 45
= 3754 3761
* 137 3202
+ 3763 3494
+ 3201 3764
+ 3765 1
* 174 3202
+ 3767 3490
+ 3209 3768
+ 3769 5
= 3766 3770
imp 3771 32
imp 289 3772
imp 3773 32
imp 3774 32
imp 3762 3775
imp 3776 32
imp 3777 32
imp 258 3778
imp 3779 32
imp 3780 32
imp 256 3781
imp 3782 32
imp 3783 32
imp 247 3784
imp 3785 32
imp 3786 32
all 3787
imp 3788 32
imp 3789 32
all 3790
imp 3791 32
imp 3792 32
all 3793
imp 3794 32
imp 3795 32
all 3796
imp 3797 32
imp 3798 32
all 3799
imp 3800 32
imp 3801 32
all 3802
imp 3803 32
imp 3804 32
all 3805
imp 3806 32
imp 3807 32
all 3808
imp 3809 32
imp 236 3810
imp 220 3811
imp 3746 3812
all 3813
all 3814
all 3815
imp 3816 32
imp 3742 3817
imp 3818 32
imp 3819 32
imp 170 3820
imp 3821 32
imp 3822 32
all 3823
imp 3824 32
imp 3825 32
all 3826
imp 3827 32
imp 3828 620
all 3829
all 3830
all 3831
all 3832
imp 3726 3833
imp 3722 3834
imp 3835 32
imp 3721 3836
imp 3837 32
imp 205 2705
all 3839
all 3840
all 3841
imp 3842 32
imp 198 3843
imp 3844 32
imp 3845 32
imp 170 3846
imp 3847 32
imp 3848 32
all 3849
imp 3850 32
imp 3851 32
all 3852
imp 3853 32
imp 143 3854
imp 391 3812
all 3856
all 3857
all 3858
imp 3859 32
imp 386 3860
imp 3861 32
imp 3862 32
imp 170 3863
imp 3864 32
imp 3865 32
all 3866
imp 3867 32
imp 3868 32
all 3869
imp 3870 32
imp 3871 505
all 3872
all 3873
all 3874
all 3875
imp 370 3876
imp 365 3877
imp 3878 32
imp 3855 3879
imp 3880 32
+ 112 657
s 3882
+ 3883 1
+ 107 763
= 3884 3885
imp 3886 32
all 3887
imp 3888 32
imp 3889 2790
imp 3881 3890
imp 3838 3891
imp 632 3892
imp 1924 3893
imp 3692 3894
imp 3651 3895
imp 2521 3896
imp 3089 3897
imp 3636 3898
all 3899
all 3900
all 3901
all 3902
all 3903
all 3904
all 3905
all 3906
all 3907
* 259 261
= 3909 0
* 265 265
+ 3911 3637
* 261 3363
* 259 3370
+ 3913 3914
+ 3912 3915
+ 3916 0
* 267 265
+ 3918 3360
* 259 3363
* 261 3370
+ 3920 3921
+ 3919 3922
+ 3923 144
= 3917 3924
+ 144 265
s 3926
+ 3927 1
= 3928 261
imp 3929 32
all 3930
imp 3931 32
+ 2906 1
= 3933 267
imp 3934 32
all 3935
imp 3936 32
* 392 659
+ 3668 3938
+ 652 3939
+ 3940 0
* 392 655
+ 3942 3664
+ 665 3943
+ 3944 144
= 3941 3945
+ 394 264
+ 3947 1
= 3948 175
imp 3949 32
all 3950
imp 3951 32
imp 678 3952
imp 3946 3953
imp 289 3954
imp 258 3955
all 3956
all 3957
all 3958
all 3959
imp 3960 32
imp 3937 3961
imp 3962 32
imp 3963 32
imp 3932 3964
imp 3965 32
* 763 112
= 3967 0
= 526 3182
imp 3969 32
all 3970
imp 3971 32
+ 3187 524
= 17 3973
imp 3974 32
all 3975
imp 3976 32
imp 3977 32
imp 3972 3978
imp 3979 32
imp 3199 2991
all 3981
all 3982
all 3983
imp 3984 32
imp 3980 3985
imp 3986 32
imp 3987 32
imp 170 3988
imp 3989 32
imp 3990 32
all 3991
imp 3992 32
imp 3993 32
all 3994
imp 3995 32
imp 516 3996
= 763 0
* 237 3476
+ 3999 3755
v n45
* 4001 3491
* 3749 3495
+ 4002 4003
+ 4000 4004
+ 4005 17
* 133 3476
+ 4007 3747
* 3749 3491
* 4001 3495
+ 4009 4010
+ 4008 4011
+ 4012 45
= 4006 4013
* 137 3476
+ 4015 3767
+ 3475 4016
+ 4017 1
* 174 3476
+ 4019 3763
+ 3483 4020
+ 4021 5
= 4018 4022
imp 4023 32
imp 289 4024
imp 4025 32
imp 4026 32
imp 4014 4027
imp 4028 32
imp 4029 32
imp 258 4030
imp 4031 32
imp 4032 32
imp 256 4033
imp 4034 32
imp 4035 32
imp 247 4036
imp 4037 32
imp 4038 32
all 4039
imp 4040 32
imp 4041 32
all 4042
imp 4043 32
imp 4044 32
all 4045
imp 4046 32
imp 4047 32
all 4048
imp 4049 32
imp 4050 32
all 4051
imp 4052 32
imp 4053 32
all 4054
imp 4055 32
imp 4056 32
all 4057
imp 4058 32
imp 4059 32
all 4060
imp 4061 32
imp 236 4062
imp 220 4063
imp 591 4064
all 4065
all 4066
all 4067
imp 4068 32
imp 586 4069
imp 4070 32
imp 4071 32
imp 170 4072
imp 4073 32
imp 4074 32
all 4075
imp 4076 32
imp 4077 32
all 4078
imp 4079 32
imp 4080 620
all 4081
all 4082
all 4083
all 4084
imp 570 4085
imp 3998 4086
imp 4087 32
imp 3997 4088
imp 4089 32
imp 205 2991
all 4091
all 4092
all 4093
imp 4094 32
imp 198 4095
imp 4096 32
imp 4097 32
imp 170 4098
imp 4099 32
imp 4100 32
all 4101
imp 4102 32
imp 4103 32
all 4104
imp 4105 32
imp 143 4106
imp 391 4064
all 4108
all 4109
all 4110
imp 4111 32
imp 386 4112
imp 4113 32
imp 4114 32
imp 170 4115
imp 4116 32
imp 4117 32
all 4118
imp 4119 32
imp 4120 32
all 4121
imp 4122 32
imp 4123 505
all 4124
all 4125
all 4126
all 4127
imp 370 4128
imp 365 4129
imp 4130 32
imp 4107 4131
imp 4132 32
+ 107 1196
= 127 4134
imp 4135 32
all 4136
imp 4137 32
imp 4138 2790
imp 4133 4139
imp 4090 4140
imp 632 4141
imp 3968 4142
imp 3966 4143
imp 3925 4144
imp 2807 4145
imp 3361 4146
imp 3910 4147
all 4148
all 4149
all 4150
all 4151
all 4152
all 4153
all 4154
all 4155
all 4156
all 4157
* 271 259
= 4159 0
* 261 261
+ 4161 3911
* 259 3638
* 271 3645
+ 4163 4164
+ 4162 4165
+ 4166 0
* 265 261
+ 4168 3635
* 271 3638
* 259 3645
+ 4170 4171
+ 4169 4172
+ 4173 144
= 4167 4174
+ 144 261
s 4176
+ 4177 1
= 4178 259
imp 4179 32
all 4180
imp 4181 32
+ 3180 1
= 4183 265
imp 4184 32
all 4185
imp 4186 32
* 402 659
+ 3942 4188
+ 652 4189
+ 4190 0
* 402 655
+ 4192 3938
+ 665 4193
+ 4194 144
= 4191 4195
+ 392 394
+ 4197 1
= 4198 175
imp 4199 32
all 4200
imp 4201 32
imp 678 4202
imp 4196 4203
imp 289 4204
imp 258 4205
all 4206
all 4207
all 4208
all 4209
imp 4210 32
imp 4187 4211
imp 4212 32
imp 4213 32
imp 4182 4214
imp 4215 32
imp 548 3265
all 4217
all 4218
all 4219
imp 4220 32
imp 543 4221
imp 4222 32
imp 4223 32
imp 170 4224
imp 4225 32
imp 4226 32
all 4227
imp 4228 32
imp 4229 32
all 4230
imp 4231 32
imp 516 4232
* 237 3749
+ 4234 4007
v n46
* 4236 3764
* 4001 3768
+ 4237 4238
+ 4235 4239
+ 4240 17
* 133 3749
+ 4242 3999
* 4001 3764
* 4236 3768
+ 4244 4245
+ 4243 4246
+ 4247 45
= 4241 4248
* 137 3749
+ 4250 4019
+ 3748 4251
+ 4252 1
* 174 3749
+ 4254 4015
+ 3756 4255
+ 4256 5
= 4253 4257
imp 4258 32
imp 289 4259
imp 4260 32
imp 4261 32
imp 4249 4262
imp 4263 32
imp 4264 32
imp 258 4265
imp 4266 32
imp 4267 32
imp 256 4268
imp 4269 32
imp 4270 32
imp 247 4271
imp 4272 32
imp 4273 32
all 4274
imp 4275 32
imp 4276 32
all 4277
imp 4278 32
imp 4279 32
all 4280
imp 4281 32
imp 4282 32
all 4283
imp 4284 32
imp 4285 32
all 4286
imp 4287 32
imp 4288 32
all 4289
imp 4290 32
imp 4291 32
all 4292
imp 4293 32
imp 4294 32
all 4295
imp 4296 32
imp 236 4297
imp 220 4298
imp 591 4299
all 4300
all 4301
all 4302
imp 4303 32
imp 586 4304
imp 4305 32
imp 4306 32
imp 170 4307
imp 4308 32
imp 4309 32
all 4310
imp 4311 32
imp 4312 32
all 4313
imp 4314 32
imp 4315 620
all 4316
all 4317
all 4318
all 4319
imp 570 4320
imp 566 4321
imp 4322 32
imp 4233 4323
imp 4324 32
imp 205 3265
all 4326
all 4327
all 4328
imp 4329 32
imp 198 4330
imp 4331 32
imp 4332 32
imp 170 4333
imp 4334 32
imp 4335 32
all 4336
imp 4337 32
imp 4338 32
all 4339
imp 4340 32
imp 143 4341
imp 391 4299
all 4343
all 4344
all 4345
imp 4346 32
imp 386 4347
imp 4348 32
imp 4349 32
imp 170 4350
imp 4351 32
imp 4352 32
all 4353
imp 4354 32
imp 4355 32
all 4356
imp 4357 32
imp 4358 505
all 4359
all 4360
all 4361
all 4362
imp 370 4363
imp 365 4364
imp 4365 32
imp 4342 4366
imp 4367 32
imp 132 2790
imp 4368 4369
imp 4325 4370
imp 632 4371
imp 634 4372
imp 4216 4373
imp 4175 4374
imp 3089 4375
imp 3636 4376
imp 4160 4377
all 4378
all 4379
all 4380
all 4381
all 4382
all 4383
all 4384
all 4385
all 4386
all 4387
all 4388
* 264 271
= 4390 0
* 265 106
= 4392 0
* 259 259
+ 4394 4161
+ 3911 704
* 271 4396
* 106 265
+ 4398 4392
* 264 4399
+ 4397 4400
+ 4395 4401
+ 4402 0
* 261 259
+ 4404 3909
* 264 4396
* 271 4399
+ 4406 4407
+ 4405 4408
+ 4409 144
= 4403 4410
+ 144 259
s 4412
+ 4413 1
= 4414 271
imp 4415 32
all 4416
imp 4417 32
= 645 261
imp 4419 32
all 4420
imp 4421 32
* 397 659
+ 4192 4423
+ 652 4424
+ 4425 0
* 397 655
+ 4427 4188
+ 665 4428
+ 4429 144
= 4426 4430
+ 402 392
+ 4432 1
= 4433 175
imp 4434 32
all 4435
imp 4436 32
imp 678 4437
imp 4431 4438
imp 289 4439
imp 258 4440
all 4441
all 4442
all 4443
all 4444
imp 4445 32
imp 4422 4446
imp 4447 32
imp 4448 32
imp 4418 4449
imp 4450 32
+ 2942 268
* 3476 4452
+ 2946 273
* 3202 4454
+ 4453 4455
+ 3475 4456
+ 4457 17
* 3202 4452
* 3476 4454
+ 4459 4460
+ 3483 4461
+ 4462 45
= 4458 4463
+ 2926 291
+ 4465 3491
+ 4466 1
+ 2934 299
+ 4468 3495
+ 4469 5
= 4467 4470
imp 4471 32
imp 289 4472
imp 4473 32
imp 4474 32
imp 4464 4475
imp 4476 32
imp 4477 32
imp 258 4478
imp 4479 32
imp 4480 32
imp 256 4481
imp 4482 32
imp 4483 32
imp 247 4484
imp 4485 32
imp 4486 32
all 4487
imp 4488 32
imp 4489 32
all 4490
imp 4491 32
imp 4492 32
all 4493
imp 4494 32
imp 4495 32
all 4496
imp 4497 32
imp 4498 32
all 4499
imp 4500 32
imp 4501 32
all 4502
imp 4503 32
imp 4504 32
all 4505
imp 4506 32
imp 4507 32
all 4508
imp 4509 32
imp 236 4510
imp 220 4511
imp 548 4512
all 4513
all 4514
all 4515
imp 4516 32
imp 543 4517
imp 4518 32
imp 4519 32
imp 170 4520
imp 4521 32
imp 4522 32
all 4523
imp 4524 32
imp 4525 32
all 4526
imp 4527 32
imp 516 4528
* 237 4001
+ 4530 4242
v n47
+ 4015 399
* 4532 4533
+ 4019 404
* 4236 4535
+ 4534 4536
+ 4531 4537
+ 4538 17
* 133 4001
+ 4540 4234
* 4236 4533
* 4532 4535
+ 4542 4543
+ 4541 4544
+ 4545 45
= 4539 4546
+ 3999 420
* 137 4001
+ 4549 4254
+ 4548 4550
+ 4551 1
+ 4007 428
* 174 4001
+ 4554 4250
+ 4553 4555
+ 4556 5
= 4552 4557
imp 4558 32
imp 289 4559
imp 4560 32
imp 4561 32
imp 4547 4562
imp 4563 32
imp 4564 32
imp 258 4565
imp 4566 32
imp 4567 32
imp 256 4568
imp 4569 32
imp 4570 32
imp 247 4571
imp 4572 32
imp 4573 32
all 4574
imp 4575 32
imp 4576 32
all 4577
imp 4578 32
imp 4579 32
all 4580
imp 4581 32
imp 4582 32
all 4583
imp 4584 32
imp 4585 32
all 4586
imp 4587 32
imp 4588 32
all 4589
imp 4590 32
imp 4591 32
all 4592
imp 4593 32
imp 4594 32
all 4595
imp 4596 32
imp 236 4597
imp 220 4598
imp 591 4599
all 4600
all 4601
all 4602
imp 4603 32
imp 586 4604
imp 4605 32
imp 4606 32
imp 170 4607
imp 4608 32
imp 4609 32
all 4610
imp 4611 32
imp 4612 32
all 4613
imp 4614 32
imp 4615 620
all 4616
all 4617
all 4618
all 4619
imp 570 4620
imp 566 4621
imp 4622 32
imp 4529 4623
imp 4624 32
imp 205 4512
all 4626
all 4627
all 4628
imp 4629 32
imp 198 4630
imp 4631 32
imp 4632 32
imp 170 4633
imp 4634 32
imp 4635 32
all 4636
imp 4637 32
imp 4638 32
all 4639
imp 4640 32
imp 143 4641
imp 391 4599
all 4643
all 4644
all 4645
imp 4646 32
imp 386 4647
imp 4648 32
imp 4649 32
imp 170 4650
imp 4651 32
imp 4652 32
all 4653
imp 4654 32
imp 4655 32
all 4656
imp 4657 32
imp 4658 505
all 4659
all 4660
all 4661
all 4662
imp 370 4663
imp 365 4664
imp 4665 32
imp 4642 4666
imp 4667 32
imp 4668 4369
imp 4625 4669
imp 632 4670
imp 634 4671
imp 4451 4672
imp 4411 4673
imp 4393 4674
imp 3910 4675
imp 4391 4676
all 4677
all 4678
all 4679
all 4680
all 4681
all 4682
all 4683
all 4684
all 4685
all 4686
all 4687
all 4688
* 394 264
= 4690 0
* 271 271
+ 4692 4394
* 264 705
* 394 709
+ 4694 4695
+ 4693 4696
+ 4697 0
* 259 271
+ 4699 4159
* 394 705
* 264 709
+ 4701 4702
+ 4700 4703
+ 4704 144
= 4698 4705
+ 144 271
s 4707
+ 4708 1
= 4709 264
imp 4710 32
all 4711
imp 4712 32
* 928 659
+ 4427 4714
+ 652 4715
+ 4716 0
* 928 655
+ 4718 4423
+ 665 4719
+ 4720 144
= 4717 4721
+ 397 402
+ 4723 1
= 4724 175
imp 4725 32
all 4726
imp 4727 32
imp 678 4728
imp 4722 4729
imp 289 4730
imp 258 4731
all 4732
all 4733
all 4734
all 4735
imp 4736 32
imp 649 4737
imp 4738 32
imp 4739 32
imp 4713 4740
imp 4741 32
* 3749 269
* 3476 274
+ 4743 4744
+ 3748 4745
+ 4746 17
* 3476 269
* 3749 274
+ 4748 4749
+ 3756 4750
+ 4751 45
= 4747 4752
+ 292 3764
+ 4754 1
+ 300 3768
+ 4756 5
= 4755 4757
imp 4758 32
imp 289 4759
imp 4760 32
imp 4761 32
imp 4753 4762
imp 4763 32
imp 4764 32
imp 258 4765
imp 4766 32
imp 4767 32
imp 256 4768
imp 4769 32
imp 4770 32
imp 247 4771
imp 4772 32
imp 4773 32
all 4774
imp 4775 32
imp 4776 32
all 4777
imp 4778 32
imp 4779 32
all 4780
imp 4781 32
imp 4782 32
all 4783
imp 4784 32
imp 4785 32
all 4786
imp 4787 32
imp 4788 32
all 4789
imp 4790 32
imp 4791 32
all 4792
imp 4793 32
imp 4794 32
all 4795
imp 4796 32
imp 236 4797
imp 220 4798
imp 548 4799
all 4800
all 4801
all 4802
imp 4803 32
imp 543 4804
imp 4805 32
imp 4806 32
imp 170 4807
imp 4808 32
imp 4809 32
all 4810
imp 4811 32
imp 4812 32
all 4813
imp 4814 32
imp 516 4815
* 237 4236
+ 4817 4540
v n48
* 4819 400
* 4532 405
+ 4820 4821
+ 4818 4822
+ 4823 17
* 133 4236
+ 4825 4530
* 4532 400
* 4819 405
+ 4827 4828
+ 4826 4829
+ 4830 45
= 4824 4831
* 137 4236
+ 4833 4554
+ 421 4834
+ 4835 1
* 174 4236
+ 4837 4549
+ 429 4838
+ 4839 5
= 4836 4840
imp 4841 32
imp 289 4842
imp 4843 32
imp 4844 32
imp 4832 4845
imp 4846 32
imp 4847 32
imp 258 4848
imp 4849 32
imp 4850 32
imp 256 4851
imp 4852 32
imp 4853 32
imp 247 4854
imp 4855 32
imp 4856 32
all 4857
imp 4858 32
imp 4859 32
all 4860
imp 4861 32
imp 4862 32
all 4863
imp 4864 32
imp 4865 32
all 4866
imp 4867 32
imp 4868 32
all 4869
imp 4870 32
imp 4871 32
all 4872
imp 4873 32
imp 4874 32
all 4875
imp 4876 32
imp 4877 32
all 4878
imp 4879 32
imp 236 4880
imp 220 4881
imp 591 4882
all 4883
all 4884
all 4885
imp 4886 32
imp 586 4887
imp 4888 32
imp 4889 32
imp 170 4890
imp 4891 32
imp 4892 32
all 4893
imp 4894 32
imp 4895 32
all 4896
imp 4897 32
imp 4898 620
all 4899
all 4900
all 4901
all 4902
imp 570 4903
imp 566 4904
imp 4905 32
imp 4816 4906
imp 4907 32
imp 205 4799
all 4909
all 4910
all 4911
imp 4912 32
imp 198 4913
imp 4914 32
imp 4915 32
imp 170 4916
imp 4917 32
imp 4918 32
all 4919
imp 4920 32
imp 4921 32
all 4922
imp 4923 32
imp 143 4924
imp 391 4882
all 4926
all 4927
all 4928
imp 4929 32
imp 386 4930
imp 4931 32
imp 4932 32
imp 170 4933
imp 4934 32
imp 4935 32
all 4936
imp 4937 32
imp 4938 32
all 4939
imp 4940 32
imp 4941 505
all 4942
all 4943
all 4944
all 4945
imp 370 4946
imp 365 4947
imp 4948 32
imp 4925 4949
imp 4950 32
imp 4951 4369
imp 4908 4952
imp 632 4953
imp 634 4954
imp 4742 4955
imp 4706 4956
imp 723 4957
imp 4160 4958
imp 4691 4959
all 4960
all 4961
all 4962
all 4963
all 4964
all 4965
all 4966
all 4967
all 4968
all 4969
all 4970
all 4971
all 4972
* 392 394
= 4974 0
* 264 527
= 4976 0
* 264 264
+ 4978 701
* 392 709
+ 4701 4980
+ 4979 4981
+ 4982 0
* 527 264
+ 4984 4976
* 392 705
+ 4986 4695
+ 4985 4987
+ 4988 144
= 4983 4989
= 637 394
imp 4991 32
all 4992
imp 4993 32
* 1347 659
+ 4718 4995
+ 652 4996
+ 4997 0
* 1347 655
+ 4999 4714
+ 665 5000
+ 5001 144
= 4998 5002
+ 928 679
+ 5004 1
= 5005 175
imp 5006 32
all 5007
imp 5008 32
imp 678 5009
imp 5003 5010
imp 289 5011
imp 258 5012
all 5013
all 5014
all 5015
all 5016
imp 5017 32
imp 649 5018
imp 5019 32
imp 5020 32
imp 4994 5021
imp 5022 32
+ 3999 262
* 4001 269
+ 5025 4749
+ 5024 5026
+ 5027 17
+ 4007 280
* 4001 274
+ 4743 5030
+ 5029 5031
+ 5032 45
= 5028 5033
+ 4015 294
+ 292 5035
+ 5036 1
+ 4019 302
+ 300 5038
+ 5039 5
= 5037 5040
imp 5041 32
imp 289 5042
imp 5043 32
imp 5044 32
imp 5034 5045
imp 5046 32
imp 5047 32
imp 258 5048
imp 5049 32
imp 5050 32
imp 256 5051
imp 5052 32
imp 5053 32
imp 247 5054
imp 5055 32
imp 5056 32
all 5057
imp 5058 32
imp 5059 32
all 5060
imp 5061 32
imp 5062 32
all 5063
imp 5064 32
imp 5065 32
all 5066
imp 5067 32
imp 5068 32
all 5069
imp 5070 32
imp 5071 32
all 5072
imp 5073 32
imp 5074 32
all 5075
imp 5076 32
imp 5077 32
all 5078
imp 5079 32
imp 236 5080
imp 220 5081
imp 548 5082
all 5083
all 5084
all 5085
imp 5086 32
imp 543 5087
imp 5088 32
imp 5089 32
imp 170 5090
imp 5091 32
imp 5092 32
all 5093
imp 5094 32
imp 5095 32
all 5096
imp 5097 32
imp 516 5098
* 237 4532
+ 5100 395
v n49
* 5102 400
+ 5103 4828
+ 5101 5104
+ 5105 17
* 133 4532
+ 5107 411
* 5102 405
+ 4820 5109
+ 5108 5110
+ 5111 45
= 5106 5112
* 137 4532
+ 5114 423
+ 421 5115
+ 5116 1
* 174 4532
+ 5118 431
+ 429 5119
+ 5120 5
= 5117 5121
imp 5122 32
imp 289 5123
imp 5124 32
imp 5125 32
imp 5113 5126
imp 5127 32
imp 5128 32
imp 258 5129
imp 5130 32
imp 5131 32
imp 256 5132
imp 5133 32
imp 5134 32
imp 247 5135
imp 5136 32
imp 5137 32
all 5138
imp 5139 32
imp 5140 32
all 5141
imp 5142 32
imp 5143 32
all 5144
imp 5145 32
imp 5146 32
all 5147
imp 5148 32
imp 5149 32
all 5150
imp 5151 32
imp 5152 32
all 5153
imp 5154 32
imp 5155 32
all 5156
imp 5157 32
imp 5158 32
all 5159
imp 5160 32
imp 236 5161
imp 220 5162
imp 591 5163
all 5164
all 5165
all 5166
imp 5167 32
imp 586 5168
imp 5169 32
imp 5170 32
imp 170 5171
imp 5172 32
imp 5173 32
all 5174
imp 5175 32
imp 5176 32
all 5177
imp 5178 32
imp 5179 620
all 5180
all 5181
all 5182
all 5183
imp 570 5184
imp 566 5185
imp 5186 32
imp 5099 5187
imp 5188 32
imp 205 5082
all 5190
all 5191
all 5192
imp 5193 32
imp 198 5194
imp 5195 32
imp 5196 32
imp 170 5197
imp 5198 32
imp 5199 32
all 5200
imp 5201 32
imp 5202 32
all 5203
imp 5204 32
imp 143 5205
imp 391 5163
all 5207
all 5208
all 5209
imp 5210 32
imp 386 5211
imp 5212 32
imp 5213 32
imp 170 5214
imp 5215 32
imp 5216 32
all 5217
imp 5218 32
imp 5219 32
all 5220
imp 5221 32
imp 5222 505
all 5223
all 5224
all 5225
all 5226
imp 370 5227
imp 365 5228
imp 5229 32
imp 5206 5230
imp 5231 32
imp 5232 4369
imp 5189 5233
imp 632 5234
imp 634 5235
imp 5023 5236
imp 4990 5237
imp 723 5238
imp 4977 5239
imp 4975 5240
all 5241
all 5242
all 5243
all 5244
all 5245
all 5246
all 5247
all 5248
all 5249
all 5250
all 5251
all 5252
all 5253
all 5254
* 402 392
= 5256 0
* 402 709
+ 4986 5258
+ 702 5259
+ 5260 0
* 402 705
+ 5262 4980
+ 716 5263
+ 5264 144
= 5261 5265
* 1725 659
+ 4999 5267
+ 652 5268
+ 5269 0
* 1725 655
+ 5271 4995
+ 665 5272
+ 5273 144
= 5270 5274
imp 5275 686
imp 289 5276
imp 258 5277
all 5278
all 5279
all 5280
all 5281
imp 5282 32
imp 649 5283
imp 5284 32
imp 5285 32
imp 642 5286
imp 5287 32
* 4236 269
+ 5289 5030
+ 263 5290
+ 5291 17
* 4236 274
+ 5025 5293
+ 281 5294
+ 5295 45
= 5292 5296
imp 5297 310
imp 5298 32
imp 5299 32
imp 258 5300
imp 5301 32
imp 5302 32
imp 256 5303
imp 5304 32
imp 5305 32
imp 247 5306
imp 5307 32
imp 5308 32
all 5309
imp 5310 32
imp 5311 32
all 5312
imp 5313 32
imp 5314 32
all 5315
imp 5316 32
imp 5317 32
all 5318
imp 5319 32
imp 5320 32
all 5321
imp 5322 32
imp 5323 32
all 5324
imp 5325 32
imp 5326 32
all 5327
imp 5328 32
imp 5329 32
all 5330
imp 5331 32
imp 236 5332
imp 220 5333
imp 548 5334
all 5335
all 5336
all 5337
imp 5338 32
imp 543 5339
imp 5340 32
imp 5341 32
imp 170 5342
imp 5343 32
imp 5344 32
all 5345
imp 5346 32
imp 5347 32
all 5348
imp 5349 32
imp 516 5350
v n50
* 5352 400
+ 5353 5109
+ 396 5354
+ 5355 17
* 5352 405
+ 5103 5357
+ 412 5358
+ 5359 45
= 5356 5360
imp 5361 439
imp 5362 32
imp 5363 32
imp 258 5364
imp 5365 32
imp 5366 32
imp 256 5367
imp 5368 32
imp 5369 32
imp 247 5370
imp 5371 32
imp 5372 32
all 5373
imp 5374 32
imp 5375 32
all 5376
imp 5377 32
imp 5378 32
all 5379
imp 5380 32
imp 5381 32
all 5382
imp 5383 32
imp 5384 32
all 5385
imp 5386 32
imp 5387 32
all 5388
imp 5389 32
imp 5390 32
all 5391
imp 5392 32
imp 5393 32
all 5394
imp 5395 32
imp 236 5396
imp 220 5397
imp 591 5398
all 5399
all 5400
all 5401
imp 5402 32
imp 586 5403
imp 5404 32
imp 5405 32
imp 170 5406
imp 5407 32
imp 5408 32
all 5409
imp 5410 32
imp 5411 32
all 5412
imp 5413 32
imp 5414 620
all 5415
all 5416
all 5417
all 5418
imp 570 5419
imp 566 5420
imp 5421 32
imp 5351 5422
imp 5423 32
imp 205 5334
all 5425
all 5426
all 5427
imp 5428 32
imp 198 5429
imp 5430 32
imp 5431 32
imp 170 5432
imp 5433 32
imp 5434 32
all 5435
imp 5436 32
imp 5437 32
all 5438
imp 5439 32
imp 143 5440
imp 391 5398
all 5442
all 5443
all 5444
imp 5445 32
imp 386 5446
imp 5447 32
imp 5448 32
imp 170 5449
imp 5450 32
imp 5451 32
all 5452
imp 5453 32
imp 5454 32
all 5455
imp 5456 32
imp 5457 505
all 5458
all 5459
all 5460
all 5461
imp 370 5462
imp 365 5463
imp 5464 32
imp 5441 5465
imp 5466 32
imp 5467 4369
imp 5424 5468
imp 632 5469
imp 634 5470
imp 5288 5471
imp 5266 5472
imp 723 5473
imp 724 5474
imp 5257 5475
all 5476
all 5477
all 5478
all 5479
all 5480
all 5481
all 5482
all 5483
all 5484
all 5485
all 5486
all 5487
all 5488
all 5489
all 5490
* 397 638
= 5492 0
* 397 709
+ 706 5494
+ 702 5495
+ 5496 0
* 397 705
+ 5498 718
+ 716 5499
+ 5500 144
= 5497 5501
* 2045 659
+ 656 5503
+ 652 5504
+ 5505 0
* 2045 655
+ 5507 667
+ 665 5508
+ 5509 144
= 5506 5510
imp 5511 686
imp 289 5512
imp 258 5513
all 5514
all 5515
all 5516
all 5517
imp 5518 32
imp 649 5519
imp 5520 32
imp 5521 32
imp 642 5522
imp 5523 32
* 4532 269
+ 5525 275
+ 263 5526
+ 5527 17
* 4532 274
+ 282 5529
+ 281 5530
+ 5531 45
= 5528 5532
imp 5533 310
imp 5534 32
imp 5535 32
imp 258 5536
imp 5537 32
imp 5538 32
imp 256 5539
imp 5540 32
imp 5541 32
imp 247 5542
imp 5543 32
imp 5544 32
all 5545
imp 5546 32
imp 5547 32
all 5548
imp 5549 32
imp 5550 32
all 5551
imp 5552 32
imp 5553 32
all 5554
imp 5555 32
imp 5556 32
all 5557
imp 5558 32
imp 5559 32
all 5560
imp 5561 32
imp 5562 32
all 5563
imp 5564 32
imp 5565 32
all 5566
imp 5567 32
imp 236 5568
imp 220 5569
imp 548 5570
all 5571
all 5572
all 5573
imp 5574 32
imp 543 5575
imp 5576 32
imp 5577 32
imp 170 5578
imp 5579 32
imp 5580 32
all 5581
imp 5582 32
imp 5583 32
all 5584
imp 5585 32
imp 516 5586
v n51
* 5588 400
+ 5589 406
+ 396 5590
+ 5591 17
* 5588 405
+ 413 5593
+ 412 5594
+ 5595 45
= 5592 5596
imp 5597 439
imp 5598 32
imp 5599 32
imp 258 5600
imp 5601 32
imp 5602 32
imp 256 5603
imp 5604 32
imp 5605 32
imp 247 5606
imp 5607 32
imp 5608 32
all 5609
imp 5610 32
imp 5611 32
all 5612
imp 5613 32
imp 5614 32
all 5615
imp 5616 32
imp 5617 32
all 5618
imp 5619 32
imp 5620 32
all 5621
imp 5622 32
imp 5623 32
all 5624
imp 5625 32
imp 5626 32
all 5627
imp 5628 32
imp 5629 32
all 5630
imp 5631 32
imp 236 5632
imp 220 5633
imp 591 5634
all 5635
all 5636
all 5637
imp 5638 32
imp 586 5639
imp 5640 32
imp 5641 32
imp 170 5642
imp 5643 32
imp 5644 32
all 5645
imp 5646 32
imp 5647 32
all 5648
imp 5649 32
imp 5650 620
all 5651
all 5652
all 5653
all 5654
imp 570 5655
imp 566 5656
imp 5657 32
imp 5587 5658
imp 5659 32
imp 205 5570
all 5661
all 5662
all 5663
imp 5664 32
imp 198 5665
imp 5666 32
imp 5667 32
imp 170 5668
imp 5669 32
imp 5670 32
all 5671
imp 5672 32
imp 5673 32
all 5674
imp 5675 32
imp 143 5676
imp 391 5634
all 5678
all 5679
all 5680
imp 5681 32
imp 386 5682
imp 5683 32
imp 5684 32
imp 170 5685
imp 5686 32
imp 5687 32
all 5688
imp 5689 32
imp 5690 32
all 5691
imp 5692 32
imp 5693 505
all 5694
all 5695
all 5696
all 5697
imp 370 5698
imp 365 5699
imp 5700 32
imp 5677 5701
imp 5702 32
imp 5703 4369
imp 5660 5704
imp 632 5705
imp 634 5706
imp 5524 5707
imp 5502 5708
imp 723 5709
imp 724 5710
imp 5493 5711
all 5712
all 5713
all 5714
all 5715
all 5716
all 5717
all 5718
all 5719
all 5720
all 5721
all 5722
all 5723
all 5724
all 5725
all 5726
all 5727
imp 515 4369
imp 630 5729
imp 632 5730
imp 634 5731
imp 699 5732
imp 722 5733
imp 723 5734
imp 724 5735
imp 726 5736
all 5737
all 5738
all 5739
all 5740
all 5741
all 5742
all 5743
all 5744
all 5745
all 5746
all 5747
all 5748
all 5749
all 5750
all 5751
all 5752
all 5753
spec 5754 544 119
spec 5728 638 5755
spec 5491 201 5756
spec 5255 527 5757
spec 4973 643 5758
spec 4689 106 5759
spec 4389 111 5760
spec 4158 112 5761
spec 3908 107 5762
spec 3634 120 5763
spec 3359 237 5764
spec 3087 133 5765
spec 2805 137 5766
spec 2519 174 5767
spec 2220 45 5768
spec 1922 17 5769
spec 1544 5 5770
spec 1166 1 5771
mp 726 5772 119
mp 724 5773 119
mp 723 5774 119
mp 722 5775 119
mp 699 5776 119
mp 634 5777 119
mp 632 5778 119
mp 630 5779 119
mp 515 5780 119
mp 132 5781 119
mp 142 5782 119
intro 5783
dne 5784
intro 5785
s 113
+ 5787 1
= 5788 128
imp 5789 32
all 5790
imp 5791 32
= 127 5787
imp 5793 32
all 5794
imp 5795 32
s 1226
= 1142 5797
imp 5798 32
all 5799
imp 5800 32
+ 5797 1
= 5802 5
imp 5803 32
all 5804
imp 5805 32
= 1142 5
imp 5807 32
all 5808
imp 5809 32
imp 5806 5810
imp 5801 5811
+ 120 111
= 1519 17
imp 5814 32
all 5815
imp 5816 32
= 1519 5
imp 5818 32
all 5819
imp 5820 32
imp 41 5821
imp 5817 5822
all 5823
s 122
+ 107 112
s 5826
spec 58 5827 119
spec 5824 5825 5828
spec 5812 5813 5829
= 5827 5825
= 126 1
imp 5832 5810
spec 43 5827 119
spec 5833 5825 5834
+ 144 5826
= 1 5787
= 5787 1
+ 5826 144
+ 125 144
= 5840 1
+ 144 112
+ 107 5842
+ 112 366
+ 112 1
+ 144 5845
= 5844 5846
+ 111 8
+ 111 1
+ 5 5849
= 5848 5850
all 5851
spec 29 107 119
spec 5852 144 5853
spec 5847 112 5854
+ 112 144
+ 107 5856
+ 111 144
+ 112 5858
= 5859 5845
+ 1 111
= 5849 5861
spec 15 112 119
spec 5862 144 5863
refl 5857
law 5865
subst 5860 5856 5842 5864 5866
+ 125 1
+ 112 5849
= 5868 5869
+ 2498 1
= 5871 5848
all 5872
spec 23 107 119
spec 5873 112 5874
spec 5870 144 5875
subst 5841 5857 5843 5867 5876
subst 5841 5843 5836 5855 5877
= 1 5840
+ 5826 0
s 5880
+ 125 0
s 5882
= 5883 71
add0 5826
law 5885
refl 5881
law 5887
subst 5884 5880 5826 5886 5888
addS 5826 0
law 5890
subst 5841 5881 5827 5889 5891
refl 5839
law 5893
subst 5879 5839 5827 5892 5894
= 5787 71
spec 5862 107 5863
refl 5825
law 5898
subst 5896 122 5826 5897 5899
subst 5838 5827 5839 5895 5900
subst 5838 5839 5836 5878 5901
subst 5837 5825 5836 5902 5899
subst 5832 5839 5836 5878 5895
subst 5832 5836 5825 5903 5904
mp 5831 5835 5905
mp 5796 5830 5906
+ 108 1
= 5908 128
imp 5909 32
all 5910
imp 5911 32
= 5788 108
imp 5913 32
all 5914
imp 5915 32
+ 643 112
= 5802 5917
imp 5918 32
all 5919
imp 5920 32
+ 5917 1
= 5922 5
imp 5923 32
all 5924
imp 5925 32
imp 5926 5806
imp 5921 5927
s 1604
+ 5929 1
= 5930 17
imp 5931 32
all 5932
imp 5933 32
= 5930 5
imp 5935 32
all 5936
imp 5937 32
imp 41 5938
imp 5934 5939
all 5940
spec 58 5825 119
spec 5941 121 5942
spec 5928 5813 5943
= 122 121
imp 5945 32
+ 113 1
= 5947 108
imp 5948 32
all 5949
imp 5950 32
+ 1226 1
= 5952 5
imp 5953 32
all 5954
imp 5955 32
= 113 1
imp 5957 32
imp 5958 5806
imp 5956 5959
spec 93 122 119
spec 5960 121 5961
s 5917
+ 5963 1
= 5964 5
imp 5965 32
all 5966
imp 5967 32
imp 5968 32
= 8 5917
imp 5970 32
all 5971
imp 5972 32
imp 5969 5973
spec 104 121 119
spec 5974 122 5975
mp 118 5976 119
mp 5951 5962 5977
= 1 113
refl 122
law 5980
subst 5979 122 121 119 5981
mp 123 119 5982
intro 5983
mp 5946 5978 5984
mp 5916 5944 5985
= 121 5813
= 108 1
imp 5988 5926
spec 43 121 119
spec 5989 5813 5990
+ 106 1
+ 1 106
= 5992 5993
spec 15 111 119
spec 5994 120 5995
mp 5987 5991 5996
mp 5912 5986 5997
mp 5792 5907 5998
mp 132 5786 5999
mp 117 119 6000
intro 6001
= 108 113
imp 6003 1156
imp 1139 6004
imp 1034 6005
imp 796 6006
imp 794 6007
imp 792 6008
imp 750 6009
imp 732 6010
imp 730 6011
imp 728 6012
= 5917 1226
imp 6014 1533
imp 1516 6015
imp 1449 6016
imp 634 6017
imp 723 6018
imp 1225 6019
imp 1183 6020
imp 724 6021
imp 726 6022
imp 1168 6023
all 6024
+ 527 111
= 6026 1604
imp 6027 1910
imp 1893 6028
imp 1827 6029
imp 794 6030
imp 732 6031
imp 1603 6032
imp 1561 6033
imp 730 6034
imp 728 6035
imp 1546 6036
all 6037
all 6038
+ 201 106
= 6040 1981
imp 6041 2207
imp 2190 6042
imp 2147 6043
imp 723 6044
imp 724 6045
imp 1980 6046
imp 1939 6047
imp 726 6048
imp 1168 6049
imp 1924 6050
all 6051
all 6052
all 6053
+ 638 643
= 6055 2279
imp 6056 2505
imp 2489 6057
imp 2446 6058
imp 732 6059
imp 730 6060
imp 2278 6061
imp 2237 6062
imp 728 6063
imp 1546 6064
imp 2222 6065
all 6066
all 6067
all 6068
all 6069
+ 544 527
= 6071 2578
imp 6072 2790
imp 2781 6073
imp 2738 6074
imp 724 6075
imp 726 6076
imp 2577 6077
imp 2536 6078
imp 1168 6079
imp 1924 6080
imp 2521 6081
all 6082
all 6083
all 6084
all 6085
all 6086
+ 387 201
+ 544 638
= 6088 6089
imp 6090 2790
imp 3063 6091
imp 3020 6092
imp 730 6093
imp 728 6094
imp 2863 6095
imp 2822 6096
imp 1546 6097
imp 2222 6098
imp 2807 6099
all 6100
all 6101
all 6102
all 6103
all 6104
all 6105
+ 679 638
+ 387 544
= 6107 6108
imp 6109 2790
imp 3334 6110
imp 3291 6111
imp 726 6112
imp 1168 6113
imp 3145 6114
imp 3104 6115
imp 1924 6116
imp 2521 6117
imp 3089 6118
all 6119
all 6120
all 6121
all 6122
all 6123
all 6124
all 6125
+ 587 120
+ 679 387
= 6127 6128
imp 6129 2790
imp 3608 6130
imp 3565 6131
imp 3419 6132
imp 1546 6133
imp 3417 6134
imp 3376 6135
imp 2222 6136
imp 2807 6137
imp 3361 6138
all 6139
all 6140
all 6141
all 6142
all 6143
all 6144
all 6145
all 6146
+ 657 120
+ 587 107
= 6148 6149
imp 6150 2790
imp 3881 6151
imp 3838 6152
imp 632 6153
imp 1924 6154
imp 3692 6155
imp 3651 6156
imp 2521 6157
imp 3089 6158
imp 3636 6159
all 6160
all 6161
all 6162
all 6163
all 6164
all 6165
all 6166
all 6167
all 6168
+ 763 120
= 6170 122
imp 6171 2790
imp 4133 6172
imp 4090 6173
imp 632 6174
imp 3968 6175
imp 3966 6176
imp 3925 6177
imp 2807 6178
imp 3361 6179
imp 3910 6180
all 6181
all 6182
all 6183
all 6184
all 6185
all 6186
all 6187
all 6188
all 6189
all 6190
imp 123 2790
imp 4368 6192
imp 4325 6193
imp 632 6194
imp 634 6195
imp 4216 6196
imp 4175 6197
imp 3089 6198
imp 3636 6199
imp 4160 6200
all 6201
all 6202
all 6203
all 6204
all 6205
all 6206
all 6207
all 6208
all 6209
all 6210
all 6211
imp 4668 6192
imp 4625 6213
imp 632 6214
imp 634 6215
imp 4451 6216
imp 4411 6217
imp 4393 6218
imp 3910 6219
imp 4391 6220
all 6221
all 6222
all 6223
all 6224
all 6225
all 6226
all 6227
all 6228
all 6229
all 6230
all 6231
all 6232
imp 4951 6192
imp 4908 6234
imp 632 6235
imp 634 6236
imp 4742 6237
imp 4706 6238
imp 723 6239
imp 4160 6240
imp 4691 6241
all 6242
all 6243
all 6244
all 6245
all 6246
all 6247
all 6248
all 6249
all 6250
all 6251
all 6252
all 6253
all 6254
imp 5232 6192
imp 5189 6256
imp 632 6257
imp 634 6258
imp 5023 6259
imp 4990 6260
imp 723 6261
imp 4977 6262
imp 4975 6263
all 6264
all 6265
all 6266
all 6267
all 6268
all 6269
all 6270
all 6271
all 6272
all 6273
all 6274
all 6275
all 6276
all 6277
imp 5467 6192
imp 5424 6279
imp 632 6280
imp 634 6281
imp 5288 6282
imp 5266 6283
imp 723 6284
imp 724 6285
imp 5257 6286
all 6287
all 6288
all 6289
all 6290
all 6291
all 6292
all 6293
all 6294
all 6295
all 6296
all 6297
all 6298
all 6299
all 6300
all 6301
imp 5703 6192
imp 5660 6303
imp 632 6304
imp 634 6305
imp 5524 6306
imp 5502 6307
imp 723 6308
imp 724 6309
imp 5493 6310
all 6311
all 6312
all 6313
all 6314
all 6315
all 6316
all 6317
all 6318
all 6319
all 6320
all 6321
all 6322
all 6323
all 6324
all 6325
all 6326
imp 515 6192
imp 630 6328
imp 632 6329
imp 634 6330
imp 699 6331
imp 722 6332
imp 723 6333
imp 724 6334
imp 726 6335
all 6336
all 6337
all 6338
all 6339
all 6340
all 6341
all 6342
all 6343
all 6344
all 6345
all 6346
all 6347
all 6348
all 6349
all 6350
all 6351
all 6352
spec 6353 544 119
spec 6327 638 6354
spec 6302 201 6355
spec 6278 527 6356
spec 6255 643 6357
spec 6233 106 6358
spec 6212 111 6359
spec 6191 112 6360
spec 6169 107 6361
spec 6147 120 6362
spec 6126 237 6363
spec 6106 133 6364
spec 6087 137 6365
spec 6070 174 6366
spec 6054 45 6367
spec 6039 17 6368
spec 6025 5 6369
spec 6013 1 6370
mp 726 6371 119
mp 724 6372 119
mp 723 6373 119
mp 722 6374 119
mp 699 6375 119
mp 634 6376 119
mp 632 6377 119
mp 630 6378 119
mp 515 6379 119
mp 123 6380 119
mp 142 6381 119
intro 6382
dne 6383
mp 117 119 6384
intro 6385
mp 124 6002 6386
intro 6387
dne 6388
mp 117 119 6389
intro 6390
mp 117 119 119
intro 6392
mp 118 6391 6393
intro 6394
dne 6395
intro 6396
intro 6397
intro 6398
intro 6399
intro 6400
intro 6401
intro 6402
intro 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
gen 6409
gen 6410
gen 6411
gen 6412
gen 6413
gen 6414
gen 6415
gen 6416
gen 6417
gen 6418
gen 6419
gen 6420
gen 6421
gen 6422
gen 6423
intro 6424
intro 6425
intro 6426
imp 82 32
spec 100 1 119
spec 99 5 6429
mp 6428 6430 119
mp 90 119 6431
intro 6432
dne 6433
intro 6434
gen 6435
gen 6436
mp 105 6427 6437
intro 6438
= 1 5
imp 6440 32
spec 93 1 119
spec 92 5 6442
imp 54 32
= 8 45
imp 6445 32
all 6446
imp 6447 32
imp 6444 6448
spec 84 5 119
spec 6449 1 6450
mp 78 6451 119
mp 82 6443 6452
= 17 1
imp 6454 54
spec 43 5 119
spec 6455 1 6456
refl 1
law 6458
subst 6440 1 5 119 6459
mp 37 6457 6460
mp 41 119 6461
intro 6462
mp 6441 6453 6463
intro 6464
gen 6465
gen 6466
mp 101 6439 6467
intro 6468
= 200 17
imp 6470 32
all 6471
imp 6472 32
spec 76 1 119
mp 70 6474 119
s 174
+ 6476 1
= 6477 45
imp 6478 32
all 6479
imp 6480 32
spec 6479 1 119
+ 6476 5
= 6483 1
+ 45 5
= 1 45
+ 174 17
= 1 6487
refl 6485
law 6489
subst 6488 6485 17 119 6490
refl 17
law 6492
subst 6486 17 6485 6491 6493
+ 174 1
= 6483 6495
= 1 17
refl 5
law 6498
subst 6497 5 71 119 6499
+ 1 45
+ 144 6501
+ 45 71
+ 174 6
= 1 6504
= 6504 1
+ 45 366
+ 144 5
+ 174 6508
= 6509 1
+ 144 46
+ 174 5
+ 144 6512
= 6513 366
+ 1 174
= 6495 6515
spec 15 45 119
spec 6516 1 6517
refl 6511
law 6519
subst 6514 46 6501 6518 6520
+ 174 366
+ 144 6495
= 6522 6523
+ 137 8
+ 137 1
+ 5 6526
= 6525 6527
all 6528
spec 29 45 119
spec 6529 144 6530
spec 6524 1 6531
subst 6510 6511 6502 6521 6532
= 6504 6495
= 6 1
+ 1 144
spec 15 1 119
spec 14 144 6537
+ 5 144
= 1 6539
= 6539 1
+ 1 0
s 6542
+ 5 0
s 6544
= 6545 71
add0 1
law 6547
refl 6543
law 6549
subst 6546 6542 1 6548 6550
addS 1 0
law 6552
subst 6541 6543 71 6551 6553
refl 6536
law 6555
subst 6540 6536 71 6554 6556
subst 6535 6536 366 6538 6557
refl 6503
law 6559
subst 6534 71 366 6558 6560
subst 6506 6507 6502 6533 6561
subst 6505 6503 6502 6562 6560
+ 672 1
+ 144 174
+ 6565 5
= 6566 1
+ 6565 1
= 6568 6523
+ 6508 1
+ 144 8
= 6570 6571
all 6572
spec 23 144 119
spec 6573 45 6574
spec 6569 1 6575
subst 6567 6511 6502 6521 6576
= 6483 13
= 6476 1
+ 45 144
spec 6516 144 6517
+ 174 144
= 1 6582
= 6582 1
+ 45 0
s 6585
+ 174 0
s 6587
= 6588 71
add0 45
law 6590
refl 6586
law 6592
subst 6589 6585 45 6591 6593
addS 45 0
law 6595
subst 6584 6586 199 6594 6596
refl 6580
law 6598
subst 6583 6580 199 6597 6599
subst 6579 6580 672 6581 6600
refl 200
law 6602
subst 6578 199 672 6601 6603
subst 6484 6564 6502 6577 6604
subst 6484 6502 6503 6563 6605
subst 6496 71 5 6500 6606
subst 6484 6485 17 6494 6607
mp 6470 6482 6608
intro 6609
mp 6481 119 6610
intro 6611
gen 6612
mp 74 6475 6613
intro 6614
dne 6615
mp 6473 119 6616
intro 6617
= 17 5
= 45 1
= 45 46
subst 6440 1 0 119 6459
= 1 6585
+ 17 0
add0 17
law 6625
refl 6624
law 6627
subst 6623 6624 17 6626 6628
subst 6621 0 1 6622 6629
subst 6620 25 5 119 6630
mp 6619 119 6631
intro 6632
dne 6633
mp 6473 119 6634
intro 6635
mp 70 6618 6636
intro 6637
dne 6638
mp 6473 119 6639
intro 6640
gen 6641
mp 40 119 6642
intro 6643
dne 6644
intro 6645
intro 6646
gen 6647
gen 6648
mp 94 6469 6649
intro 6650
= 8 60
imp 6652 32
all 6653
imp 6654 32
imp 102 6655
all 6656
imp 84 6657
all 6658
imp 35 32
= 8 0
imp 6661 32
all 6662
imp 6663 32
imp 6660 6664
all 6665
ind 84
spec 35 1 119
mp 35 119 6668
intro 6669
dne 6670
intro 6671
gen 6672
mp 6666 6667 6673
= 25 199
imp 6675 32
all 6676
imp 6677 32
= 8 6476
imp 6679 32
all 6680
imp 6681 32
spec 67 1 119
spec 66 17 6683
= 6495 5
imp 6685 32
all 6686
imp 6687 32
imp 6688 32
= 8 174
imp 6690 32
all 6691
imp 6692 32
imp 6689 6693
spec 6694 1 119
= 6477 5
imp 6696 32
all 6697
imp 6698 32
= 6477 6
imp 6700 32
all 6701
imp 6702 32
imp 6688 6703
spec 67 17 119
spec 6704 1 6705
mp 54 6706 119
subst 6699 71 5 6500 6707
mp 6473 119 6708
intro 6709
mp 6444 6695 6710
mp 6448 6684 6711
subst 6682 71 5 6500 6712
mp 6678 119 6713
intro 6714
gen 6715
mp 74 6475 6716
intro 6717
dne 6718
mp 6655 119 6719
intro 6720
= 8 199
imp 6722 32
all 6723
imp 6724 32
spec 35 6 119
subst 6725 0 1 6622 6726
mp 6655 119 6727
intro 6728
mp 70 6721 6729
intro 6730
dne 6731
intro 6732
gen 6733
intro 6734
gen 6735
mp 6659 6674 6736
mp 85 6651 6737
intro 6738
= 71 0
imp 6740 32
= 6 71
imp 6742 32
all 6743
imp 6744 32
imp 6741 6745
imp 76 6746
all 6747
= 0 0
imp 6749 32
= 0 71
imp 6751 32
all 6752
imp 6753 32
imp 6750 6754
ind 76
refl 0
law 6757
mp 6749 119 6758
intro 6759
dne 6760
intro 6761
mp 6755 6756 6762
= 71 71
spec 6743 1 119
refl 71
law 6766
mp 6764 6765 6767
intro 6768
intro 6769
intro 6770
gen 6771
mp 6748 6763 6772
mp 77 6739 6773
intro 6774
= 200 60
imp 6776 32
all 6777
imp 6778 32
spec 6777 1 119
+ 199 5
= 6781 71
= 1 6485
refl 25
law 6784
subst 6783 25 5 119 6785
subst 6497 5 25 6786 6499
= 6781 1
+ 1 17
+ 144 6789
s 25
s 6485
= 1 6792
= 6792 1
+ 6789 144
+ 5 45
+ 6796 144
= 6797 1
+ 144 17
+ 1 6799
+ 5 366
= 6801 6571
spec 29 1 119
spec 28 144 6803
spec 6802 17 6804
+ 17 144
+ 1 6806
+ 5 6580
= 6808 8
= 46 6501
spec 15 17 119
spec 6810 144 6811
refl 6807
law 6813
subst 6809 6806 6799 6812 6814
+ 6796 1
+ 5 46
= 6816 6817
spec 23 1 119
spec 22 17 6819
spec 6818 144 6820
subst 6798 6807 6800 6815 6821
subst 6798 6800 6790 6805 6822
s 6789
= 1 6797
+ 6789 0
s 6826
+ 6796 0
s 6828
= 6829 71
add0 6789
law 6831
refl 6827
law 6833
subst 6830 6826 6789 6832 6834
addS 6789 0
law 6836
subst 6798 6827 6824 6835 6837
refl 6795
law 6839
subst 6825 6795 6824 6838 6840
= 6792 71
spec 6810 1 6811
refl 6791
law 6844
subst 6842 25 6789 6843 6845
subst 6794 6824 6795 6841 6846
subst 6794 6795 6790 6823 6847
subst 6793 6791 6790 6848 6845
+ 6799 1
+ 672 5
= 6851 1
+ 144 25
+ 144 6485
= 6854 366
refl 6853
law 6856
subst 6855 25 6789 6843 6857
= 6564 6511
spec 6573 17 6574
spec 6859 1 6860
subst 6852 6853 6790 6858 6861
= 6781 13
= 199 1
= 1 6580
= 6580 1
s 6624
= 6586 71
refl 6867
law 6869
subst 6868 6624 17 6626 6870
addS 17 0
law 6872
subst 6866 6867 60 6871 6873
refl 6806
law 6875
subst 6865 6806 60 6874 6876
subst 6864 6806 6799 6812 6877
refl 61
law 6879
subst 6863 60 6799 6878 6880
subst 6788 6850 6790 6862 6881
subst 6788 6790 6791 6849 6882
subst 6782 25 5 6787 6883
mp 62 6780 6884
intro 6885
mp 6779 119 6886
intro 6887
gen 6888
mp 40 119 6889
intro 6890
dne 6891
intro 6892
gen 6893
gen 6894
mp 68 6775 6895
intro 6896
= 6495 17
imp 6898 32
all 6899
imp 6900 32
= 6526 45
imp 6902 32
all 6903
imp 6904 32
+ 174 8
= 6906 17
spec 6903 8 119
+ 137 18
= 6909 1
= 1 6512
refl 46
law 6912
subst 6911 46 17 119 6913
subst 6486 17 46 6914 6493
= 6909 13
= 1 174
= 1 138
refl 6512
law 6919
subst 6918 6512 45 119 6920
refl 45
law 6922
subst 6917 45 6512 6921 6923
+ 5 174
+ 1 6925
+ 6512 1
+ 138 5
= 1 6928
= 6928 1
+ 6925 1
+ 17 137
+ 6932 5
= 6933 1
+ 5 6515
+ 45 8
= 6936 6817
all 6937
spec 29 5 119
spec 6938 1 6939
spec 27 174 6940
+ 5 6495
+ 137 5
+ 17 6943
= 6944 25
+ 1 137
= 6526 6946
spec 15 174 119
spec 6947 1 6948
refl 6942
law 6950
subst 6945 6495 6515 6949 6951
+ 6932 1
+ 17 6526
= 6953 6954
+ 6485 1
= 6956 6936
all 6957
spec 23 5 119
spec 6958 174 6959
spec 6955 1 6960
subst 6934 6942 6935 6952 6961
subst 6934 6935 6926 6941 6962
= 6928 13
spec 6947 5 6948
refl 6927
law 6966
subst 6964 6512 6925 6965 6967
subst 6930 6931 6926 6963 6968
subst 6929 6927 6926 6969 6967
+ 174 13
+ 5 17
+ 137 6972
= 6973 1
+ 1 6512
+ 5 138
= 6976 8
refl 6975
law 6978
subst 6977 6512 6925 6965 6979
+ 133 8
+ 133 1
+ 5 6982
= 6981 6983
all 6984
spec 29 174 119
spec 6985 1 6986
spec 6528 5 6987
subst 6974 6975 6926 6980 6988
= 6909 6526
= 25 6789
spec 15 5 119
spec 6991 1 6992
refl 6906
law 6994
subst 6990 8 13 6993 6995
subst 6910 6971 6926 6989 6996
subst 6910 6926 6927 6970 6997
subst 6916 6512 45 6924 6998
subst 6910 46 17 6915 6999
mp 6907 6908 7000
intro 7001
mp 6905 119 7002
intro 7003
gen 7004
mp 49 119 7005
intro 7006
dne 7007
mp 6901 119 7008
intro 7009
gen 7010
mp 49 119 7011
intro 7012
dne 7013
intro 7014
intro 7015
gen 7016
gen 7017
gen 7018
mp 59 6897 7019
intro 7020
= 6544 1
spec 39 0 119
= 6624 1
add0 5
law 7025
subst 7024 5 1 119 7026
mp 7022 7023 7027
intro 7028
intro 7029
gen 7030
gen 7031
mp 44 7021 7032
intro 7033
spec 33 1 119
spec 3 1 119
mp 3 7035 7036
intro 7037
gen 7038
mp 36 7034 7039
intro 7040
+ 45 18
= 7042 1
+ 248 5
= 7044 1
+ 6972 1
+ 17 45
+ 7047 1
+ 17 46
= 7048 7049
spec 6958 17 6959
spec 7050 1 7051
= 7044 13
spec 6810 5 6811
refl 19
law 7055
subst 7053 18 6972 7054 7056
subst 7045 7046 26 7052 7057
= 1 7044
+ 248 1
+ 45 25
= 7060 7061
= 6927 6906
all 7063
spec 23 17 119
spec 7064 5 7065
spec 7062 1 7066
subst 7059 19 20 7067 7056
subst 7043 19 26 7058 7068
gen 7069
gen 7070
gen 7071
mp 30 7041 7072
intro 7073
+ 18 71
+ 5 71
+ 17 7076
= 7075 7077
imp 21 7078
all 7079
+ 8 0
+ 5 6542
= 7081 7082
ind 21
+ 18 0
= 7085 1
= 18 25
= 1 6544
refl 6542
law 7089
subst 7088 6542 1 6548 7090
refl 8
law 7092
subst 7087 1 6542 7091 7093
add0 8
law 7095
subst 7086 8 7082 7094 7096
mp 7083 7084 7097
+ 248 6
= 7099 1
s 19
s 7044
= 7102 1
s 20
s 7042
= 7105 1
+ 17 9
s 18
+ 45 7108
= 7109 46
+ 17 6
= 1 7111
addS 5 1
law 7113
refl 7076
law 7115
subst 7112 7076 9 7114 7116
refl 7107
law 7118
subst 7110 9 7076 7117 7119
= 1 7109
addS 17 8
law 7122
subst 7121 7107 7104 7123 7119
subst 7106 7107 7077 7120 7124
= 7102 71
refl 7101
law 7127
subst 7126 19 20 119 7128
subst 7103 7104 7077 7125 7129
addS 18 1
law 7131
subst 7100 7101 7077 7130 7132
intro 7133
gen 7134
mp 7080 7098 7135
gen 7136
gen 7137
mp 24 7074 7138
intro 7139
+ 71 5
= 7076 7141
imp 14 7142
all 7143
= 6542 2
ind 14
+ 0 5
= 1 7147
refl 2
law 7149
subst 7148 2 1 7036 7150
subst 7022 1 2 7151 6548
mp 7145 7146 7152
= 7111 1
= 7108 1
s 13
+ 6 17
= 1 7157
spec 11 1 119
spec 10 5 7159
refl 7141
law 7161
subst 7158 7141 7156 7160 7162
= 7108 71
refl 9
law 7165
subst 7164 8 13 119 7166
subst 7155 7156 7141 7163 7167
subst 7154 9 7141 7168 7114
intro 7169
gen 7170
mp 7144 7153 7171
gen 7172
mp 16 7140 7173
intro 7174
+ 6 71
s 7076
= 7176 7177
imp 10 7178
all 7179
+ 71 0
= 7181 6543
ind 10
+ 6 0
= 7184 1
subst 6742 1 6542 7091 6767
add0 71
law 7187
subst 7185 71 6543 7186 7188
mp 7182 7183 7189
+ 60 6
= 7191 1
s 7
+ 60 5
s 7194
= 7195 1
s 9
s 7108
= 7198 71
refl 7197
law 7200
subst 7199 9 7076 7117 7201
= 7195 71
refl 7193
law 7204
subst 7203 7 9 119 7205
subst 7196 7197 7177 7202 7206
addS 6 1
law 7208
subst 7192 7193 7177 7207 7209
intro 7210
gen 7211
mp 7180 7190 7212
gen 7213
mp 12 7175 7214
intro 7215
+ 0 71
= 7217 71
imp 3 7218
all 7219
= 148 0
ind 3
add0 0
law 7223
mp 7221 7222 7224
+ 0 6
= 7226 1
s 2
s 7147
= 7229 71
refl 7228
law 7231
subst 7230 2 1 119 7232
addS 0 1
law 7234
subst 7227 7228 71 7233 7235
intro 7236
gen 7237
mp 7220 7225 7238
mp 4 7216 7239"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((n6 + n9) = (n7 + n8)) → (((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False) → False))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n8 + n7)) + n18) = (n9 + n6)) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False) → False))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False) → ((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → (((n6 + n9) = (n7 + n8)) → ((∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))) → False))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n8 + n7)) + n18) = (n9 + n6))) → ((∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))) → False))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))) → (∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8))))))))))))))))))))))))))))))))) :=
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
