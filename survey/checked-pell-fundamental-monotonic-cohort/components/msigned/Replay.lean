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
imp 500 618
imp 118 619
imp 610 620
imp 602 621
imp 499 622
imp 117 623
imp 113 624
imp 109 625
imp 34 626
imp 12 627
imp 8 628
imp 4 629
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
all 646
all 647
imp 500 40
imp 649 618
imp 118 650
imp 610 651
imp 602 652
imp 499 653
imp 117 654
imp 113 655
imp 109 656
imp 34 657
imp 12 658
imp 8 659
imp 4 660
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
all 677
all 678
imp 118 40
imp 680 619
imp 610 681
imp 602 682
imp 499 683
imp 117 684
imp 113 685
imp 109 686
imp 34 687
imp 12 688
imp 8 689
imp 4 690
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
all 704
all 705
all 706
all 707
all 708
imp 680 650
imp 610 710
imp 602 711
imp 499 712
imp 117 713
imp 113 714
imp 109 715
imp 34 716
imp 12 717
imp 8 718
imp 4 719
all 720
all 721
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
all 732
all 733
all 734
all 735
all 736
all 737
imp 610 618
imp 602 739
imp 499 740
imp 117 741
imp 113 742
imp 109 743
imp 34 744
imp 12 745
imp 8 746
imp 4 747
all 748
all 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
all 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
imp 738 766
imp 709 767
imp 679 768
imp 648 769"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n10
z
= 0 1
bot
imp 2 3
v n6
v n1
+ 5 6
s 7
v n0
+ 8 9
v n5
v n2
+ 11 12
= 10 13
imp 14 3
all 15
imp 16 3
hyp
v n8
= 19 1
imp 20 3
v n12
v n9
+ 22 23
s 24
+ 25 9
v n11
+ 27 0
= 26 28
imp 29 3
all 30
imp 31 3
s 1
+ 33 1
* 34 34
+ 35 33
+ 1 1
* 37 37
+ 38 1
+ 36 39
* 40 40
+ 41 36
s 42
+ 43 9
* 33 6
s 45
= 44 46
imp 47 3
all 48
imp 49 3
* 9 46
+ 51 42
= 12 52
imp 53 3
all 54
imp 55 3
imp 56 3
imp 50 57
imp 58 3
+ 5 11
* 60 60
+ 61 5
v n4
v n3
+ 63 64
* 65 65
+ 66 63
+ 62 67
* 68 68
+ 69 62
s 70
+ 71 9
s 22
* 73 6
s 74
= 72 75
imp 76 3
all 77
imp 78 3
* 9 75
+ 80 70
= 12 81
imp 82 3
all 83
imp 84 3
imp 85 3
imp 79 86
imp 87 3
s 64
+ 89 9
v n15
= 90 91
imp 92 3
all 93
imp 94 3
s 12
+ 96 9
* 89 63
s 98
= 97 99
imp 100 3
all 101
imp 102 3
* 9 99
+ 104 12
= 11 105
imp 106 3
all 107
imp 108 3
imp 109 3
imp 103 110
imp 111 3
s 6
+ 113 9
s 89
* 115 63
s 116
= 114 117
imp 118 3
all 119
imp 120 3
* 9 117
+ 122 6
= 11 123
imp 124 3
all 125
imp 126 3
imp 127 3
imp 121 128
imp 129 3
v n7
+ 131 5
* 132 132
+ 133 131
+ 11 63
* 135 135
+ 136 11
+ 134 137
* 138 138
+ 139 134
= 23 140
+ 64 12
* 142 142
+ 143 64
+ 6 9
* 145 145
+ 146 6
+ 144 147
* 148 148
+ 149 144
= 19 150
* 64 12
= 152 1
v n28
* 131 154
v n27
* 5 156
+ 155 157
v n30
v n26
* 11 160
v n25
* 63 162
+ 161 163
* 159 164
v n29
* 63 160
* 11 162
+ 167 168
* 166 169
+ 165 170
+ 158 171
+ 172 12
* 5 154
* 131 156
+ 174 175
* 166 164
* 159 169
+ 177 178
+ 176 179
+ 180 64
= 173 181
* 6 9
= 183 1
* 131 160
* 5 162
+ 185 186
* 11 154
* 63 156
+ 188 189
+ 187 190
+ 191 9
* 5 160
* 131 162
+ 193 194
* 63 154
* 11 156
+ 196 197
+ 195 198
+ 199 6
= 192 200
imp 201 3
imp 184 202
imp 203 3
imp 204 3
imp 182 205
imp 206 3
imp 207 3
imp 153 208
imp 209 3
imp 210 3
imp 151 211
imp 212 3
imp 213 3
imp 141 214
imp 215 3
imp 216 3
all 217
imp 218 3
imp 219 3
all 220
imp 221 3
imp 222 3
all 223
imp 224 3
imp 225 3
all 226
imp 227 3
imp 228 3
all 229
imp 230 3
imp 231 3
all 232
imp 233 3
imp 234 3
all 235
imp 236 3
imp 237 3
all 238
imp 239 3
imp 130 240
imp 112 241
imp 95 242
all 243
all 244
all 245
imp 246 3
imp 88 247
imp 248 3
imp 249 3
imp 59 250
imp 251 3
imp 252 3
all 253
imp 254 3
imp 255 3
all 256
imp 257 3
imp 20 258
= 23 1
+ 33 9
= 261 23
imp 262 3
all 263
imp 264 3
s 91
* 266 6
s 267
= 72 268
imp 269 3
all 270
imp 271 3
* 9 268
+ 273 70
= 12 274
imp 275 3
all 276
imp 277 3
imp 278 3
imp 272 279
imp 280 3
v n18
= 90 282
imp 283 3
all 284
imp 285 3
v n32
* 131 287
v n31
* 5 289
+ 288 290
v n34
* 11 159
* 63 166
+ 293 294
* 292 295
v n33
* 63 159
* 11 166
+ 298 299
* 297 300
+ 296 301
+ 291 302
+ 303 12
* 5 287
* 131 289
+ 305 306
* 297 295
* 292 300
+ 308 309
+ 307 310
+ 311 64
= 304 312
* 131 159
* 5 166
+ 314 315
* 11 287
* 63 289
+ 317 318
+ 316 319
+ 320 9
* 5 159
* 131 166
+ 322 323
* 63 287
* 11 289
+ 325 326
+ 324 327
+ 328 6
= 321 329
imp 330 3
imp 184 331
imp 332 3
imp 333 3
imp 313 334
imp 335 3
imp 336 3
imp 153 337
imp 338 3
imp 339 3
imp 151 340
imp 341 3
imp 342 3
imp 141 343
imp 344 3
imp 345 3
all 346
imp 347 3
imp 348 3
all 349
imp 350 3
imp 351 3
all 352
imp 353 3
imp 354 3
all 355
imp 356 3
imp 357 3
all 358
imp 359 3
imp 360 3
all 361
imp 362 3
imp 363 3
all 364
imp 365 3
imp 366 3
all 367
imp 368 3
imp 130 369
imp 112 370
imp 286 371
all 372
all 373
all 374
imp 375 3
imp 281 376
imp 377 3
imp 378 3
imp 59 379
imp 380 3
imp 381 3
all 382
imp 383 3
imp 384 3
all 385
imp 386 3
= 131 64
= 5 12
= 11 9
= 63 6
imp 391 3
imp 390 392
imp 393 3
imp 394 3
imp 389 395
imp 396 3
imp 397 3
imp 388 398
imp 399 3
imp 387 400
all 401
all 402
all 403
all 404
imp 265 405
imp 260 406
imp 407 3
imp 259 408
imp 409 3
+ 0 23
* 411 411
+ 412 0
+ 19 131
* 414 414
+ 415 19
+ 413 416
* 417 417
+ 418 413
s 419
+ 420 9
v n14
s 422
* 423 6
s 424
= 421 425
imp 426 3
all 427
imp 428 3
* 9 425
+ 430 419
= 12 431
imp 432 3
all 433
imp 434 3
imp 435 3
imp 429 436
imp 437 3
v n17
= 90 439
imp 440 3
all 441
imp 442 3
imp 443 242
all 444
all 445
all 446
imp 447 3
imp 438 448
imp 449 3
imp 450 3
imp 59 451
imp 452 3
imp 453 3
all 454
imp 455 3
imp 456 3
all 457
imp 458 3
imp 2 459
= 27 1
= 261 27
imp 462 3
all 463
imp 464 3
s 439
* 466 6
s 467
= 72 468
imp 469 3
all 470
imp 471 3
* 9 468
+ 473 70
= 12 474
imp 475 3
all 476
imp 477 3
imp 478 3
imp 472 479
imp 480 3
v n20
= 90 482
imp 483 3
all 484
imp 485 3
imp 486 371
all 487
all 488
all 489
imp 490 3
imp 481 491
imp 492 3
imp 493 3
imp 59 494
imp 495 3
imp 496 3
all 497
imp 498 3
imp 499 3
all 500
imp 501 3
= 27 64
= 0 12
= 23 9
= 19 6
imp 506 3
imp 505 507
imp 508 3
imp 509 3
imp 504 510
imp 511 3
imp 512 3
imp 503 513
imp 514 3
imp 502 515
all 516
all 517
all 518
all 519
imp 465 520
imp 461 521
imp 522 3
imp 460 523
imp 524 3
* 23 19
= 526 1
* 27 0
= 528 1
+ 33 91
s 530
+ 531 9
v n16
= 532 533
imp 534 3
all 535
imp 536 3
v n13
s 538
+ 539 9
= 540 422
imp 541 3
all 542
imp 543 3
* 64 64
* 12 12
+ 545 546
* 6 6
* 9 9
+ 548 549
* 482 550
v n21
* 9 6
+ 553 183
* 552 554
+ 551 555
+ 547 556
+ 557 1
* 12 64
+ 559 152
* 552 550
* 482 554
+ 561 562
+ 560 563
+ 564 33
= 558 565
+ 33 64
s 567
+ 568 9
= 569 63
imp 570 3
all 571
imp 572 3
v n19
+ 482 574
+ 575 9
= 576 65
imp 577 3
all 578
imp 579 3
imp 573 580
imp 566 581
imp 184 582
imp 153 583
all 584
all 585
all 586
all 587
imp 588 3
imp 544 589
imp 590 3
imp 591 3
imp 537 592
imp 593 3
* 91 91
* 422 422
+ 595 596
* 538 538
* 22 22
+ 598 599
* 533 600
* 22 538
* 538 22
+ 602 603
* 439 604
+ 601 605
+ 597 606
+ 607 1
* 422 91
* 91 422
+ 609 610
* 439 600
* 533 604
+ 612 613
+ 611 614
+ 615 33
= 608 616
= 603 1
= 610 1
* 439 533
= 620 1
* 282 439
= 622 1
* 533 91
= 624 1
* 422 538
= 626 1
* 533 533
+ 628 595
+ 596 598
* 439 630
* 538 422
+ 632 626
* 282 633
+ 631 634
+ 629 635
+ 636 1
* 91 533
+ 638 624
* 282 630
* 439 633
+ 640 641
+ 639 642
+ 643 33
= 637 644
+ 33 533
s 646
+ 647 9
= 648 439
imp 649 3
all 650
imp 651 3
+ 423 9
= 653 91
imp 654 3
all 655
imp 656 3
v n22
* 658 554
+ 561 659
+ 547 660
+ 661 1
* 658 550
+ 663 555
+ 560 664
+ 665 33
= 662 666
+ 552 482
+ 668 9
= 669 65
imp 670 3
all 671
imp 672 3
imp 573 673
imp 667 674
imp 184 675
imp 153 676
all 677
all 678
all 679
all 680
imp 681 3
imp 657 682
imp 683 3
imp 684 3
imp 652 685
imp 686 3
* 22 27
= 688 1
* 0 23
= 690 1
* 28 28
+ 692 27
+ 23 19
* 694 694
+ 695 23
+ 693 696
* 697 697
+ 698 693
s 699
+ 700 9
= 701 268
imp 702 3
all 703
imp 704 3
+ 273 699
= 12 706
imp 707 3
all 708
imp 709 3
imp 710 3
imp 705 711
imp 712 3
+ 323 174
+ 197 167
* 289 715
+ 189 161
* 159 717
+ 716 718
+ 714 719
+ 720 12
+ 315 155
* 159 715
* 289 717
+ 723 724
+ 722 725
+ 726 64
= 721 727
+ 175 193
+ 299 196
+ 729 730
+ 731 9
+ 157 185
+ 294 188
+ 733 734
+ 735 6
= 732 736
imp 737 3
imp 184 738
imp 739 3
imp 740 3
imp 728 741
imp 742 3
imp 743 3
imp 153 744
imp 745 3
imp 746 3
imp 151 747
imp 748 3
imp 749 3
imp 141 750
imp 751 3
imp 752 3
all 753
imp 754 3
imp 755 3
all 756
imp 757 3
imp 758 3
all 759
imp 760 3
imp 761 3
all 762
imp 763 3
imp 764 3
all 765
imp 766 3
imp 767 3
all 768
imp 769 3
imp 770 3
all 771
imp 772 3
imp 773 3
all 774
imp 775 3
imp 130 776
imp 112 777
imp 286 778
all 779
all 780
all 781
imp 782 3
imp 713 783
imp 784 3
imp 785 3
imp 59 786
imp 787 3
imp 788 3
all 789
imp 790 3
imp 791 3
all 792
imp 793 3
imp 461 794
= 22 1
= 261 22
imp 797 3
all 798
imp 799 3
s 282
* 801 6
s 802
= 72 803
imp 804 3
all 805
imp 806 3
* 9 803
+ 808 70
= 12 809
imp 810 3
all 811
imp 812 3
imp 813 3
imp 807 814
imp 815 3
= 90 552
imp 817 3
all 818
imp 819 3
* 131 297
+ 821 305
v n35
+ 326 298
* 823 824
+ 318 293
* 292 826
+ 825 827
+ 822 828
+ 829 12
* 5 297
+ 831 288
* 292 824
* 823 826
+ 833 834
+ 832 835
+ 836 64
= 830 837
+ 306 322
* 11 297
+ 840 325
+ 839 841
+ 842 9
+ 290 314
* 63 297
+ 845 317
+ 844 846
+ 847 6
= 843 848
imp 849 3
imp 184 850
imp 851 3
imp 852 3
imp 838 853
imp 854 3
imp 855 3
imp 153 856
imp 857 3
imp 858 3
imp 151 859
imp 860 3
imp 861 3
imp 141 862
imp 863 3
imp 864 3
all 865
imp 866 3
imp 867 3
all 868
imp 869 3
imp 870 3
all 871
imp 872 3
imp 873 3
all 874
imp 875 3
imp 876 3
all 877
imp 878 3
imp 879 3
all 880
imp 881 3
imp 882 3
all 883
imp 884 3
imp 885 3
all 886
imp 887 3
imp 130 888
imp 112 889
imp 820 890
all 891
all 892
all 893
imp 894 3
imp 816 895
imp 896 3
imp 897 3
imp 59 898
imp 899 3
imp 900 3
all 901
imp 902 3
imp 903 3
all 904
imp 905 3
= 22 64
= 27 12
= 0 9
= 23 6
imp 910 3
imp 909 911
imp 912 3
imp 913 3
imp 908 914
imp 915 3
imp 916 3
imp 907 917
imp 918 3
imp 906 919
all 920
all 921
all 922
all 923
imp 800 924
imp 796 925
imp 926 3
imp 795 927
imp 928 3
+ 11 64
* 930 930
+ 931 11
+ 134 932
* 933 933
+ 934 134
s 935
+ 936 9
* 539 6
s 938
= 937 939
imp 940 3
all 941
imp 942 3
* 9 939
+ 944 935
= 12 945
imp 946 3
all 947
imp 948 3
imp 949 3
imp 943 950
imp 951 3
= 90 533
imp 953 3
all 954
imp 955 3
imp 956 778
all 957
all 958
all 959
imp 960 3
imp 952 961
imp 962 3
imp 963 3
imp 59 964
imp 965 3
imp 966 3
all 967
imp 968 3
imp 969 3
all 970
imp 971 3
imp 260 972
= 261 0
imp 974 3
all 975
imp 976 3
s 533
* 978 6
s 979
= 72 980
imp 981 3
all 982
imp 983 3
* 9 980
+ 985 70
= 12 986
imp 987 3
all 988
imp 989 3
imp 990 3
imp 984 991
imp 992 3
= 90 574
imp 994 3
all 995
imp 996 3
imp 997 890
all 998
all 999
all 1000
imp 1001 3
imp 993 1002
imp 1003 3
imp 1004 3
imp 59 1005
imp 1006 3
imp 1007 3
all 1008
imp 1009 3
imp 1010 3
all 1011
imp 1012 3
= 19 64
= 131 12
= 5 9
imp 1016 392
imp 1017 3
imp 1018 3
imp 1015 1019
imp 1020 3
imp 1021 3
imp 1014 1022
imp 1023 3
imp 1013 1024
all 1025
all 1026
all 1027
all 1028
imp 977 1029
imp 2 1030
imp 1031 3
imp 973 1032
imp 1033 3
+ 538 0
s 1035
+ 1036 9
+ 22 27
= 1037 1038
imp 1039 3
all 1040
imp 1041 3
imp 461 3
imp 260 3
+ 131 6
s 1045
+ 1046 9
+ 5 64
= 1047 1048
imp 1049 3
all 1050
imp 1051 3
imp 1044 1052
imp 1043 1053
imp 1042 1054
imp 1034 1055
imp 929 1056
imp 691 1057
imp 689 1058
imp 687 1059
imp 645 1060
imp 627 1061
imp 625 1062
imp 623 1063
* 574 282
= 1065 1
* 439 439
+ 1067 628
* 282 597
* 574 611
+ 1069 1070
+ 1068 1071
+ 1072 1
* 533 439
+ 1074 620
* 574 597
* 282 611
+ 1076 1077
+ 1075 1078
+ 1079 33
= 1073 1080
+ 33 439
s 1082
+ 1083 9
= 1084 282
imp 1085 3
all 1086
imp 1087 3
+ 266 9
= 1089 533
imp 1090 3
all 1091
imp 1092 3
v n23
* 1094 554
+ 663 1095
+ 547 1096
+ 1097 1
* 1094 550
+ 1099 659
+ 560 1100
+ 1101 33
= 1098 1102
+ 658 552
+ 1104 9
= 1105 65
imp 1106 3
all 1107
imp 1108 3
imp 573 1109
imp 1103 1110
imp 184 1111
imp 153 1112
all 1113
all 1114
all 1115
all 1116
imp 1117 3
imp 1093 1118
imp 1119 3
imp 1120 3
imp 1088 1121
imp 1122 3
* 1038 1038
+ 1124 22
+ 1125 413
* 1126 1126
+ 1127 1125
s 1128
+ 1129 9
= 1130 980
imp 1131 3
all 1132
imp 1133 3
+ 985 1128
= 12 1135
imp 1136 3
all 1137
imp 1138 3
imp 1139 3
imp 1134 1140
imp 1141 3
* 287 190
* 289 198
+ 1143 1144
+ 316 1145
+ 1146 12
* 289 190
* 287 198
+ 1148 1149
+ 324 1150
+ 1151 64
= 1147 1152
+ 158 295
+ 1154 9
+ 176 300
+ 1156 6
= 1155 1157
imp 1158 3
imp 184 1159
imp 1160 3
imp 1161 3
imp 1153 1162
imp 1163 3
imp 1164 3
imp 153 1165
imp 1166 3
imp 1167 3
imp 151 1168
imp 1169 3
imp 1170 3
imp 141 1171
imp 1172 3
imp 1173 3
all 1174
imp 1175 3
imp 1176 3
all 1177
imp 1178 3
imp 1179 3
all 1180
imp 1181 3
imp 1182 3
all 1183
imp 1184 3
imp 1185 3
all 1186
imp 1187 3
imp 1188 3
all 1189
imp 1190 3
imp 1191 3
all 1192
imp 1193 3
imp 1194 3
all 1195
imp 1196 3
imp 130 1197
imp 112 1198
imp 997 1199
all 1200
all 1201
all 1202
imp 1203 3
imp 1142 1204
imp 1205 3
imp 1206 3
imp 59 1207
imp 1208 3
imp 1209 3
all 1210
imp 1211 3
imp 1212 3
all 1213
imp 1214 3
imp 796 1215
= 538 1
= 261 538
imp 1218 3
all 1219
imp 1220 3
s 574
* 1222 6
s 1223
= 72 1224
imp 1225 3
all 1226
imp 1227 3
* 9 1224
+ 1229 70
= 12 1230
imp 1231 3
all 1232
imp 1233 3
imp 1234 3
imp 1228 1235
imp 1236 3
= 90 658
imp 1238 3
all 1239
imp 1240 3
* 131 292
+ 1242 831
v n36
* 1244 319
* 823 327
+ 1245 1246
+ 1243 1247
+ 1248 12
* 5 292
+ 1250 821
* 823 319
* 1244 327
+ 1252 1253
+ 1251 1254
+ 1255 64
= 1249 1256
* 11 292
+ 1258 845
+ 291 1259
+ 1260 9
* 63 292
+ 1262 840
+ 307 1263
+ 1264 6
= 1261 1265
imp 1266 3
imp 184 1267
imp 1268 3
imp 1269 3
imp 1257 1270
imp 1271 3
imp 1272 3
imp 153 1273
imp 1274 3
imp 1275 3
imp 151 1276
imp 1277 3
imp 1278 3
imp 141 1279
imp 1280 3
imp 1281 3
all 1282
imp 1283 3
imp 1284 3
all 1285
imp 1286 3
imp 1287 3
all 1288
imp 1289 3
imp 1290 3
all 1291
imp 1292 3
imp 1293 3
all 1294
imp 1295 3
imp 1296 3
all 1297
imp 1298 3
imp 1299 3
all 1300
imp 1301 3
imp 1302 3
all 1303
imp 1304 3
imp 130 1305
imp 112 1306
imp 1241 1307
all 1308
all 1309
all 1310
imp 1311 3
imp 1237 1312
imp 1313 3
imp 1314 3
imp 59 1315
imp 1316 3
imp 1317 3
all 1318
imp 1319 3
imp 1320 3
all 1321
imp 1322 3
= 538 64
= 22 12
= 27 9
= 0 6
imp 1327 3
imp 1326 1328
imp 1329 3
imp 1330 3
imp 1325 1331
imp 1332 3
imp 1333 3
imp 1324 1334
imp 1335 3
imp 1323 1336
all 1337
all 1338
all 1339
all 1340
imp 1221 1341
imp 1217 1342
imp 1343 3
imp 1216 1344
imp 1345 3
+ 416 67
* 1347 1347
+ 1348 416
s 1349
+ 1350 9
= 1351 425
imp 1352 3
all 1353
imp 1354 3
+ 430 1349
= 12 1356
imp 1357 3
all 1358
imp 1359 3
imp 1360 3
imp 1355 1361
imp 1362 3
imp 443 1199
all 1364
all 1365
all 1366
imp 1367 3
imp 1363 1368
imp 1369 3
imp 1370 3
imp 59 1371
imp 1372 3
imp 1373 3
all 1374
imp 1375 3
imp 1376 3
all 1377
imp 1378 3
imp 2 1379
imp 486 1307
all 1381
all 1382
all 1383
imp 1384 3
imp 481 1385
imp 1386 3
imp 1387 3
imp 59 1388
imp 1389 3
imp 1390 3
all 1391
imp 1392 3
imp 1393 3
all 1394
imp 1395 3
= 23 64
= 19 12
imp 1398 395
imp 1399 3
imp 1400 3
imp 1397 1401
imp 1402 3
imp 1396 1403
all 1404
all 1405
all 1406
all 1407
imp 465 1408
imp 461 1409
imp 1410 3
imp 1380 1411
imp 1412 3
+ 422 27
s 1414
+ 1415 9
+ 538 22
= 1416 1417
imp 1418 3
all 1419
imp 1420 3
imp 796 3
+ 19 6
s 1423
+ 1424 9
+ 131 12
= 1425 1426
imp 1427 3
all 1428
imp 1429 3
imp 4 1430
imp 1422 1431
imp 1421 1432
imp 1413 1433
imp 1346 1434
imp 529 1435
imp 618 1436
imp 1123 1437
imp 1081 1438
imp 619 1439
imp 621 1440
imp 1066 1441
all 1442
* 482 574
= 1444 1
* 282 282
+ 1446 1067
* 574 629
* 482 639
+ 1448 1449
+ 1447 1450
+ 1451 1
* 439 282
+ 1453 622
* 482 629
* 574 639
+ 1455 1456
+ 1454 1457
+ 1458 33
= 1452 1459
+ 33 282
s 1461
+ 1462 9
= 1463 574
imp 1464 3
all 1465
imp 1466 3
+ 978 9
= 1468 439
imp 1469 3
all 1470
imp 1471 3
v n24
* 1473 554
+ 1099 1474
+ 547 1475
+ 1476 1
* 1473 550
+ 1478 1095
+ 560 1479
+ 1480 33
= 1477 1481
+ 1094 658
+ 1483 9
= 1484 65
imp 1485 3
all 1486
imp 1487 3
imp 573 1488
imp 1482 1489
imp 184 1490
imp 153 1491
all 1492
all 1493
all 1494
all 1495
imp 1496 3
imp 1472 1497
imp 1498 3
imp 1499 3
imp 1467 1500
imp 1501 3
* 1417 1417
+ 1503 538
+ 1504 693
* 1505 1505
+ 1506 1504
s 1507
+ 1508 9
= 1509 468
imp 1510 3
all 1511
imp 1512 3
+ 473 1507
= 12 1514
imp 1515 3
all 1516
imp 1517 3
imp 1518 3
imp 1513 1519
imp 1520 3
* 297 730
* 287 734
+ 1522 1523
+ 839 1524
+ 1525 12
* 287 730
* 297 734
+ 1527 1528
+ 844 1529
+ 1530 64
= 1526 1531
+ 714 824
+ 1533 9
+ 722 826
+ 1535 6
= 1534 1536
imp 1537 3
imp 184 1538
imp 1539 3
imp 1540 3
imp 1532 1541
imp 1542 3
imp 1543 3
imp 153 1544
imp 1545 3
imp 1546 3
imp 151 1547
imp 1548 3
imp 1549 3
imp 141 1550
imp 1551 3
imp 1552 3
all 1553
imp 1554 3
imp 1555 3
all 1556
imp 1557 3
imp 1558 3
all 1559
imp 1560 3
imp 1561 3
all 1562
imp 1563 3
imp 1564 3
all 1565
imp 1566 3
imp 1567 3
all 1568
imp 1569 3
imp 1570 3
all 1571
imp 1572 3
imp 1573 3
all 1574
imp 1575 3
imp 130 1576
imp 112 1577
imp 486 1578
all 1579
all 1580
all 1581
imp 1582 3
imp 1521 1583
imp 1584 3
imp 1585 3
imp 59 1586
imp 1587 3
imp 1588 3
all 1589
imp 1590 3
imp 1591 3
all 1592
imp 1593 3
imp 1217 1594
= 422 1
= 261 422
imp 1597 3
all 1598
imp 1599 3
s 482
* 1601 6
s 1602
= 72 1603
imp 1604 3
all 1605
imp 1606 3
* 9 1603
+ 1608 70
= 12 1609
imp 1610 3
all 1611
imp 1612 3
imp 1613 3
imp 1607 1614
imp 1615 3
= 90 1094
imp 1617 3
all 1618
imp 1619 3
* 131 823
+ 1621 1250
v n37
* 1623 841
* 1244 846
+ 1624 1625
+ 1622 1626
+ 1627 12
* 5 823
+ 1629 1242
* 1244 841
* 1623 846
+ 1631 1632
+ 1630 1633
+ 1634 64
= 1628 1635
* 11 823
+ 1637 1262
+ 822 1638
+ 1639 9
* 63 823
+ 1641 1258
+ 832 1642
+ 1643 6
= 1640 1644
imp 1645 3
imp 184 1646
imp 1647 3
imp 1648 3
imp 1636 1649
imp 1650 3
imp 1651 3
imp 153 1652
imp 1653 3
imp 1654 3
imp 151 1655
imp 1656 3
imp 1657 3
imp 141 1658
imp 1659 3
imp 1660 3
all 1661
imp 1662 3
imp 1663 3
all 1664
imp 1665 3
imp 1666 3
all 1667
imp 1668 3
imp 1669 3
all 1670
imp 1671 3
imp 1672 3
all 1673
imp 1674 3
imp 1675 3
all 1676
imp 1677 3
imp 1678 3
all 1679
imp 1680 3
imp 1681 3
all 1682
imp 1683 3
imp 130 1684
imp 112 1685
imp 1620 1686
all 1687
all 1688
all 1689
imp 1690 3
imp 1616 1691
imp 1692 3
imp 1693 3
imp 59 1694
imp 1695 3
imp 1696 3
all 1697
imp 1698 3
imp 1699 3
all 1700
imp 1701 3
= 422 64
= 538 12
= 22 9
= 27 6
imp 1706 3
imp 1705 1707
imp 1708 3
imp 1709 3
imp 1704 1710
imp 1711 3
imp 1712 3
imp 1703 1713
imp 1714 3
imp 1702 1715
all 1716
all 1717
all 1718
all 1719
imp 1600 1720
imp 1596 1721
imp 1722 3
imp 1595 1723
imp 1724 3
+ 23 11
* 1726 1726
+ 1727 23
+ 1728 67
* 1729 1729
+ 1730 1728
s 1731
+ 1732 9
= 1733 268
imp 1734 3
all 1735
imp 1736 3
+ 273 1731
= 12 1738
imp 1739 3
all 1740
imp 1741 3
imp 1742 3
imp 1737 1743
imp 1744 3
imp 286 1578
all 1746
all 1747
all 1748
imp 1749 3
imp 1745 1750
imp 1751 3
imp 1752 3
imp 59 1753
imp 1754 3
imp 1755 3
all 1756
imp 1757 3
imp 1758 3
all 1759
imp 1760 3
imp 461 1761
imp 820 1686
all 1763
all 1764
all 1765
imp 1766 3
imp 816 1767
imp 1768 3
imp 1769 3
imp 59 1770
imp 1771 3
imp 1772 3
all 1773
imp 1774 3
imp 1775 3
all 1776
imp 1777 3
= 0 64
imp 1779 398
imp 1780 3
imp 1778 1781
all 1782
all 1783
all 1784
all 1785
imp 800 1786
imp 796 1787
imp 1788 3
imp 1762 1789
imp 1790 3
+ 91 22
s 1792
+ 1793 9
+ 422 538
= 1794 1795
imp 1796 3
all 1797
imp 1798 3
imp 1217 3
+ 23 6
s 1801
+ 1802 9
+ 19 12
= 1803 1804
imp 1805 3
all 1806
imp 1807 3
imp 1043 1808
imp 1800 1809
imp 1799 1810
imp 1791 1811
imp 1725 1812
imp 689 1813
imp 627 1814
imp 1502 1815
imp 1460 1816
imp 625 1817
imp 623 1818
imp 1445 1819
all 1820
all 1821
* 552 482
= 1823 1
* 574 574
+ 1825 1446
* 482 1068
* 552 1075
+ 1827 1828
+ 1826 1829
+ 1830 1
* 282 574
+ 1832 1065
* 552 1068
* 482 1075
+ 1834 1835
+ 1833 1836
+ 1837 33
= 1831 1838
+ 33 574
s 1840
+ 1841 9
= 1842 482
imp 1843 3
all 1844
imp 1845 3
+ 466 9
= 1847 282
imp 1848 3
all 1849
imp 1850 3
* 162 554
+ 1478 1852
+ 547 1853
+ 1854 1
* 162 550
+ 1856 1474
+ 560 1857
+ 1858 33
= 1855 1859
+ 1473 1094
+ 1861 9
= 1862 65
imp 1863 3
all 1864
imp 1865 3
imp 573 1866
imp 1860 1867
imp 184 1868
imp 153 1869
all 1870
all 1871
all 1872
all 1873
imp 1874 3
imp 1851 1875
imp 1876 3
imp 1877 3
imp 1846 1878
imp 1879 3
* 1795 1795
+ 1881 422
+ 1882 1125
* 1883 1883
+ 1884 1882
s 1885
+ 1886 9
= 1887 803
imp 1888 3
all 1889
imp 1890 3
+ 808 1885
= 12 1892
imp 1893 3
all 1894
imp 1895 3
imp 1896 3
imp 1891 1897
imp 1898 3
imp 820 371
all 1900
all 1901
all 1902
imp 1903 3
imp 1899 1904
imp 1905 3
imp 1906 3
imp 59 1907
imp 1908 3
imp 1909 3
all 1910
imp 1911 3
imp 1912 3
all 1913
imp 1914 3
imp 1596 1915
= 91 1
= 261 91
imp 1918 3
all 1919
imp 1920 3
s 552
* 1922 6
s 1923
= 72 1924
imp 1925 3
all 1926
imp 1927 3
* 9 1924
+ 1929 70
= 12 1930
imp 1931 3
all 1932
imp 1933 3
imp 1934 3
imp 1928 1935
imp 1936 3
= 90 1473
imp 1938 3
all 1939
imp 1940 3
* 131 1244
+ 1942 1629
v n38
* 1944 1259
* 1623 1263
+ 1945 1946
+ 1943 1947
+ 1948 12
* 5 1244
+ 1950 1621
* 1623 1259
* 1944 1263
+ 1952 1953
+ 1951 1954
+ 1955 64
= 1949 1956
* 11 1244
+ 1958 1641
+ 1243 1959
+ 1960 9
* 63 1244
+ 1962 1637
+ 1251 1963
+ 1964 6
= 1961 1965
imp 1966 3
imp 184 1967
imp 1968 3
imp 1969 3
imp 1957 1970
imp 1971 3
imp 1972 3
imp 153 1973
imp 1974 3
imp 1975 3
imp 151 1976
imp 1977 3
imp 1978 3
imp 141 1979
imp 1980 3
imp 1981 3
all 1982
imp 1983 3
imp 1984 3
all 1985
imp 1986 3
imp 1987 3
all 1988
imp 1989 3
imp 1990 3
all 1991
imp 1992 3
imp 1993 3
all 1994
imp 1995 3
imp 1996 3
all 1997
imp 1998 3
imp 1999 3
all 2000
imp 2001 3
imp 2002 3
all 2003
imp 2004 3
imp 130 2005
imp 112 2006
imp 1941 2007
all 2008
all 2009
all 2010
imp 2011 3
imp 1937 2012
imp 2013 3
imp 2014 3
imp 59 2015
imp 2016 3
imp 2017 3
all 2018
imp 2019 3
imp 2020 3
all 2021
imp 2022 3
= 91 64
= 422 12
= 538 9
= 22 6
imp 2027 3
imp 2026 2028
imp 2029 3
imp 2030 3
imp 2025 2031
imp 2032 3
imp 2033 3
imp 2024 2034
imp 2035 3
imp 2023 2036
all 2037
all 2038
all 2039
all 2040
imp 1921 2041
imp 1917 2042
imp 2043 3
imp 1916 2044
imp 2045 3
imp 997 371
all 2047
all 2048
all 2049
imp 2050 3
imp 993 2051
imp 2052 3
imp 2053 3
imp 59 2054
imp 2055 3
imp 2056 3
all 2057
imp 2058 3
imp 2059 3
all 2060
imp 2061 3
imp 796 2062
imp 1241 2007
all 2064
all 2065
all 2066
imp 2067 3
imp 1237 2068
imp 2069 3
imp 2070 3
imp 59 2071
imp 2072 3
imp 2073 3
all 2074
imp 2075 3
imp 2076 3
all 2077
imp 2078 3
imp 2079 400
all 2080
all 2081
all 2082
all 2083
imp 1221 2084
imp 1217 2085
imp 2086 3
imp 2063 2087
imp 2088 3
+ 533 538
s 2090
+ 2091 9
+ 91 422
= 2092 2093
imp 2094 3
all 2095
imp 2096 3
imp 1596 3
+ 0 6
s 2099
+ 2100 9
+ 23 12
= 2101 2102
imp 2103 3
all 2104
imp 2105 3
imp 1422 2106
imp 2098 2107
imp 2097 2108
imp 2089 2109
imp 2046 2110
imp 618 2111
imp 619 2112
imp 1880 2113
imp 1839 2114
imp 621 2115
imp 1066 2116
imp 1824 2117
all 2118
all 2119
all 2120
* 658 552
= 2122 1
* 482 482
+ 2124 1825
* 552 1447
* 658 1454
+ 2126 2127
+ 2125 2128
+ 2129 1
* 574 482
+ 2131 1444
* 658 1447
* 552 1454
+ 2133 2134
+ 2132 2135
+ 2136 33
= 2130 2137
+ 33 482
s 2139
+ 2140 9
= 2141 552
imp 2142 3
all 2143
imp 2144 3
+ 801 9
= 2146 574
imp 2147 3
all 2148
imp 2149 3
* 160 554
+ 1856 2151
+ 547 2152
+ 2153 1
* 160 550
+ 2155 1852
+ 560 2156
+ 2157 33
= 2154 2158
+ 162 1473
+ 2160 9
= 2161 65
imp 2162 3
all 2163
imp 2164 3
imp 573 2165
imp 2159 2166
imp 184 2167
imp 153 2168
all 2169
all 2170
all 2171
all 2172
imp 2173 3
imp 2150 2174
imp 2175 3
imp 2176 3
imp 2145 2177
imp 2178 3
* 2093 2093
+ 2180 91
+ 538 131
* 2182 2182
+ 2183 538
+ 2181 2184
* 2185 2185
+ 2186 2181
s 2187
+ 2188 9
= 2189 1224
imp 2190 3
all 2191
imp 2192 3
+ 1229 2187
= 12 2194
imp 2195 3
all 2196
imp 2197 3
imp 2198 3
imp 2193 2199
imp 2200 3
imp 1241 890
all 2202
all 2203
all 2204
imp 2205 3
imp 2201 2206
imp 2207 3
imp 2208 3
imp 59 2209
imp 2210 3
imp 2211 3
all 2212
imp 2213 3
imp 2214 3
all 2215
imp 2216 3
imp 1917 2217
= 533 1
= 261 533
imp 2220 3
all 2221
imp 2222 3
s 658
* 2224 6
s 2225
= 72 2226
imp 2227 3
all 2228
imp 2229 3
* 9 2226
+ 2231 70
= 12 2232
imp 2233 3
all 2234
imp 2235 3
imp 2236 3
imp 2230 2237
imp 2238 3
= 90 162
imp 2240 3
all 2241
imp 2242 3
* 131 1623
+ 2244 1950
v n39
* 2246 1638
* 1944 1642
+ 2247 2248
+ 2245 2249
+ 2250 12
* 5 1623
+ 2252 1942
* 1944 1638
* 2246 1642
+ 2254 2255
+ 2253 2256
+ 2257 64
= 2251 2258
* 11 1623
+ 2260 1962
+ 1622 2261
+ 2262 9
* 63 1623
+ 2264 1958
+ 1630 2265
+ 2266 6
= 2263 2267
imp 2268 3
imp 184 2269
imp 2270 3
imp 2271 3
imp 2259 2272
imp 2273 3
imp 2274 3
imp 153 2275
imp 2276 3
imp 2277 3
imp 151 2278
imp 2279 3
imp 2280 3
imp 141 2281
imp 2282 3
imp 2283 3
all 2284
imp 2285 3
imp 2286 3
all 2287
imp 2288 3
imp 2289 3
all 2290
imp 2291 3
imp 2292 3
all 2293
imp 2294 3
imp 2295 3
all 2296
imp 2297 3
imp 2298 3
all 2299
imp 2300 3
imp 2301 3
all 2302
imp 2303 3
imp 2304 3
all 2305
imp 2306 3
imp 130 2307
imp 112 2308
imp 2243 2309
all 2310
all 2311
all 2312
imp 2313 3
imp 2239 2314
imp 2315 3
imp 2316 3
imp 59 2317
imp 2318 3
imp 2319 3
all 2320
imp 2321 3
imp 2322 3
all 2323
imp 2324 3
= 533 64
= 91 12
= 422 9
imp 2328 507
imp 2329 3
imp 2330 3
imp 2327 2331
imp 2332 3
imp 2333 3
imp 2326 2334
imp 2335 3
imp 2325 2336
all 2337
all 2338
all 2339
all 2340
imp 2223 2341
imp 2219 2342
imp 2343 3
imp 2218 2344
imp 2345 3
imp 486 890
all 2347
all 2348
all 2349
imp 2350 3
imp 481 2351
imp 2352 3
imp 2353 3
imp 59 2354
imp 2355 3
imp 2356 3
all 2357
imp 2358 3
imp 2359 3
all 2360
imp 2361 3
imp 1217 2362
imp 1620 2309
all 2364
all 2365
all 2366
imp 2367 3
imp 1616 2368
imp 2369 3
imp 2370 3
imp 59 2371
imp 2372 3
imp 2373 3
all 2374
imp 2375 3
imp 2376 3
all 2377
imp 2378 3
imp 2379 400
all 2380
all 2381
all 2382
all 2383
imp 1600 2384
imp 1596 2385
imp 2386 3
imp 2363 2387
imp 2388 3
+ 439 422
s 2390
+ 2391 9
+ 533 91
= 2392 2393
imp 2394 3
all 2395
imp 2396 3
imp 1917 3
+ 27 6
s 2399
+ 2400 9
= 2401 13
imp 2402 3
all 2403
imp 2404 3
imp 1800 2405
imp 2398 2406
imp 2397 2407
imp 2389 2408
imp 2346 2409
imp 627 2410
imp 625 2411
imp 2179 2412
imp 2138 2413
imp 623 2414
imp 1445 2415
imp 2123 2416
all 2417
all 2418
all 2419
all 2420
* 1094 658
= 2422 1
* 552 552
+ 2424 2124
* 658 1826
* 1094 1833
+ 2426 2427
+ 2425 2428
+ 2429 1
* 482 552
+ 2431 1823
* 1094 1826
* 658 1833
+ 2433 2434
+ 2432 2435
+ 2436 33
= 2430 2437
+ 33 552
s 2439
+ 2440 9
= 2441 658
imp 2442 3
all 2443
imp 2444 3
+ 1222 9
= 2446 482
imp 2447 3
all 2448
imp 2449 3
* 156 554
+ 2155 2451
+ 547 2452
+ 2453 1
* 156 550
+ 2455 2151
+ 560 2456
+ 2457 33
= 2454 2458
+ 160 162
+ 2460 9
= 2461 65
imp 2462 3
all 2463
imp 2464 3
imp 573 2465
imp 2459 2466
imp 184 2467
imp 153 2468
all 2469
all 2470
all 2471
all 2472
imp 2473 3
imp 2450 2474
imp 2475 3
imp 2476 3
imp 2445 2477
imp 2478 3
* 2393 2393
+ 2480 533
+ 2481 416
* 2482 2482
+ 2483 2481
s 2484
+ 2485 9
= 2486 1603
imp 2487 3
all 2488
imp 2489 3
+ 1608 2484
= 12 2491
imp 2492 3
all 2493
imp 2494 3
imp 2495 3
imp 2490 2496
imp 2497 3
imp 1620 1307
all 2499
all 2500
all 2501
imp 2502 3
imp 2498 2503
imp 2504 3
imp 2505 3
imp 59 2506
imp 2507 3
imp 2508 3
all 2509
imp 2510 3
imp 2511 3
all 2512
imp 2513 3
imp 2219 2514
= 439 1
= 261 439
imp 2517 3
all 2518
imp 2519 3
s 1094
* 2521 6
s 2522
= 72 2523
imp 2524 3
all 2525
imp 2526 3
* 9 2523
+ 2528 70
= 12 2529
imp 2530 3
all 2531
imp 2532 3
imp 2533 3
imp 2527 2534
imp 2535 3
= 90 160
imp 2537 3
all 2538
imp 2539 3
* 131 1944
+ 2541 2252
v n40
* 2543 1959
* 2246 1963
+ 2544 2545
+ 2542 2546
+ 2547 12
* 5 1944
+ 2549 2244
* 2246 1959
* 2543 1963
+ 2551 2552
+ 2550 2553
+ 2554 64
= 2548 2555
* 11 1944
+ 2557 2264
+ 1943 2558
+ 2559 9
* 63 1944
+ 2561 2260
+ 1951 2562
+ 2563 6
= 2560 2564
imp 2565 3
imp 184 2566
imp 2567 3
imp 2568 3
imp 2556 2569
imp 2570 3
imp 2571 3
imp 153 2572
imp 2573 3
imp 2574 3
imp 151 2575
imp 2576 3
imp 2577 3
imp 141 2578
imp 2579 3
imp 2580 3
all 2581
imp 2582 3
imp 2583 3
all 2584
imp 2585 3
imp 2586 3
all 2587
imp 2588 3
imp 2589 3
all 2590
imp 2591 3
imp 2592 3
all 2593
imp 2594 3
imp 2595 3
all 2596
imp 2597 3
imp 2598 3
all 2599
imp 2600 3
imp 2601 3
all 2602
imp 2603 3
imp 130 2604
imp 112 2605
imp 2540 2606
all 2607
all 2608
all 2609
imp 2610 3
imp 2536 2611
imp 2612 3
imp 2613 3
imp 59 2614
imp 2615 3
imp 2616 3
all 2617
imp 2618 3
imp 2619 3
all 2620
imp 2621 3
= 439 64
= 533 12
imp 2624 510
imp 2625 3
imp 2626 3
imp 2623 2627
imp 2628 3
imp 2622 2629
all 2630
all 2631
all 2632
all 2633
imp 2520 2634
imp 2516 2635
imp 2636 3
imp 2515 2637
imp 2638 3
imp 820 1307
all 2640
all 2641
all 2642
imp 2643 3
imp 816 2644
imp 2645 3
imp 2646 3
imp 59 2647
imp 2648 3
imp 2649 3
all 2650
imp 2651 3
imp 2652 3
all 2653
imp 2654 3
imp 1596 2655
imp 1941 2606
all 2657
all 2658
all 2659
imp 2660 3
imp 1937 2661
imp 2662 3
imp 2663 3
imp 59 2664
imp 2665 3
imp 2666 3
all 2667
imp 2668 3
imp 2669 3
all 2670
imp 2671 3
imp 2672 400
all 2673
all 2674
all 2675
all 2676
imp 1921 2677
imp 1917 2678
imp 2679 3
imp 2656 2680
imp 2681 3
+ 282 91
s 2683
+ 2684 9
+ 439 533
= 2685 2686
imp 2687 3
all 2688
imp 2689 3
imp 2219 3
imp 2098 17
imp 2691 2692
imp 2690 2693
imp 2682 2694
imp 2639 2695
imp 619 2696
imp 621 2697
imp 2479 2698
imp 2438 2699
imp 1066 2700
imp 1824 2701
imp 2423 2702
all 2703
all 2704
all 2705
all 2706
all 2707
* 1473 1094
= 2709 1
* 658 658
+ 2711 2424
* 1094 2125
* 1473 2132
+ 2713 2714
+ 2712 2715
+ 2716 1
* 552 658
+ 2718 2122
* 1473 2125
* 1094 2132
+ 2720 2721
+ 2719 2722
+ 2723 33
= 2717 2724
+ 33 658
s 2726
+ 2727 9
= 2728 1094
imp 2729 3
all 2730
imp 2731 3
+ 1601 9
= 2733 552
imp 2734 3
all 2735
imp 2736 3
* 154 554
+ 2455 2738
+ 547 2739
+ 2740 1
* 154 550
+ 2742 2451
+ 560 2743
+ 2744 33
= 2741 2745
+ 156 160
+ 2747 9
= 2748 65
imp 2749 3
all 2750
imp 2751 3
imp 573 2752
imp 2746 2753
imp 184 2754
imp 153 2755
all 2756
all 2757
all 2758
all 2759
imp 2760 3
imp 2737 2761
imp 2762 3
imp 2763 3
imp 2732 2764
imp 2765 3
+ 439 23
* 2767 2767
+ 2768 439
+ 2769 416
* 2770 2770
+ 2771 2769
s 2772
+ 2773 9
= 2774 1924
imp 2775 3
all 2776
imp 2777 3
+ 1929 2772
= 12 2779
imp 2780 3
all 2781
imp 2782 3
imp 2783 3
imp 2778 2784
imp 2785 3
imp 1941 1686
all 2787
all 2788
all 2789
imp 2790 3
imp 2786 2791
imp 2792 3
imp 2793 3
imp 59 2794
imp 2795 3
imp 2796 3
all 2797
imp 2798 3
imp 2799 3
all 2800
imp 2801 3
imp 2516 2802
= 282 1
= 261 282
imp 2805 3
all 2806
imp 2807 3
s 1473
* 2809 6
s 2810
= 72 2811
imp 2812 3
all 2813
imp 2814 3
* 9 2811
+ 2816 70
= 12 2817
imp 2818 3
all 2819
imp 2820 3
imp 2821 3
imp 2815 2822
imp 2823 3
= 90 156
imp 2825 3
all 2826
imp 2827 3
* 131 2246
+ 2829 2549
v n41
* 2831 2261
* 2543 2265
+ 2832 2833
+ 2830 2834
+ 2835 12
* 5 2246
+ 2837 2541
* 2543 2261
* 2831 2265
+ 2839 2840
+ 2838 2841
+ 2842 64
= 2836 2843
* 11 2246
+ 2845 2561
+ 2245 2846
+ 2847 9
* 63 2246
+ 2849 2557
+ 2253 2850
+ 2851 6
= 2848 2852
imp 2853 3
imp 184 2854
imp 2855 3
imp 2856 3
imp 2844 2857
imp 2858 3
imp 2859 3
imp 153 2860
imp 2861 3
imp 2862 3
imp 151 2863
imp 2864 3
imp 2865 3
imp 141 2866
imp 2867 3
imp 2868 3
all 2869
imp 2870 3
imp 2871 3
all 2872
imp 2873 3
imp 2874 3
all 2875
imp 2876 3
imp 2877 3
all 2878
imp 2879 3
imp 2880 3
all 2881
imp 2882 3
imp 2883 3
all 2884
imp 2885 3
imp 2886 3
all 2887
imp 2888 3
imp 2889 3
all 2890
imp 2891 3
imp 130 2892
imp 112 2893
imp 2828 2894
all 2895
all 2896
all 2897
imp 2898 3
imp 2824 2899
imp 2900 3
imp 2901 3
imp 59 2902
imp 2903 3
imp 2904 3
all 2905
imp 2906 3
imp 2907 3
all 2908
imp 2909 3
= 282 64
imp 2911 513
imp 2912 3
imp 2910 2913
all 2914
all 2915
all 2916
all 2917
imp 2808 2918
imp 2804 2919
imp 2920 3
imp 2803 2921
imp 2922 3
imp 1241 1686
all 2924
all 2925
all 2926
imp 2927 3
imp 1237 2928
imp 2929 3
imp 2930 3
imp 59 2931
imp 2932 3
imp 2933 3
all 2934
imp 2935 3
imp 2936 3
all 2937
imp 2938 3
imp 1917 2939
imp 2243 2894
all 2941
all 2942
all 2943
imp 2944 3
imp 2239 2945
imp 2946 3
imp 2947 3
imp 59 2948
imp 2949 3
imp 2950 3
all 2951
imp 2952 3
imp 2953 3
all 2954
imp 2955 3
imp 2956 400
all 2957
all 2958
all 2959
all 2960
imp 2223 2961
imp 2219 2962
imp 2963 3
imp 2940 2964
imp 2965 3
+ 574 533
s 2967
+ 2968 9
+ 282 439
= 2969 2970
imp 2971 3
all 2972
imp 2973 3
imp 2516 3
imp 2398 17
imp 2975 2976
imp 2974 2977
imp 2966 2978
imp 2923 2979
imp 625 2980
imp 623 2981
imp 2766 2982
imp 2725 2983
imp 1445 2984
imp 2123 2985
imp 2710 2986
all 2987
all 2988
all 2989
all 2990
all 2991
all 2992
* 162 1473
= 2994 1
* 1094 1094
+ 2996 2711
* 1473 2425
* 162 2432
+ 2998 2999
+ 2997 3000
+ 3001 1
* 658 1094
+ 3003 2422
* 162 2425
* 1473 2432
+ 3005 3006
+ 3004 3007
+ 3008 33
= 3002 3009
+ 33 1094
s 3011
+ 3012 9
= 3013 1473
imp 3014 3
all 3015
imp 3016 3
+ 1922 9
= 3018 658
imp 3019 3
all 3020
imp 3021 3
* 166 554
+ 2742 3023
+ 547 3024
+ 3025 1
* 166 550
+ 3027 2738
+ 560 3028
+ 3029 33
= 3026 3030
+ 154 156
+ 3032 9
= 3033 65
imp 3034 3
all 3035
imp 3036 3
imp 573 3037
imp 3031 3038
imp 184 3039
imp 153 3040
all 3041
all 3042
all 3043
all 3044
imp 3045 3
imp 3022 3046
imp 3047 3
imp 3048 3
imp 3017 3049
imp 3050 3
= 421 2226
imp 3052 3
all 3053
imp 3054 3
+ 2231 419
= 12 3056
imp 3057 3
all 3058
imp 3059 3
imp 3060 3
imp 3055 3061
imp 3062 3
imp 2243 2007
all 3064
all 3065
all 3066
imp 3067 3
imp 3063 3068
imp 3069 3
imp 3070 3
imp 59 3071
imp 3072 3
imp 3073 3
all 3074
imp 3075 3
imp 3076 3
all 3077
imp 3078 3
imp 2804 3079
= 574 1
= 261 574
imp 3082 3
all 3083
imp 3084 3
s 162
* 3086 6
s 3087
= 72 3088
imp 3089 3
all 3090
imp 3091 3
* 9 3088
+ 3093 70
= 12 3094
imp 3095 3
all 3096
imp 3097 3
imp 3098 3
imp 3092 3099
imp 3100 3
= 90 154
imp 3102 3
all 3103
imp 3104 3
* 131 2543
+ 3106 2837
v n42
* 3108 2558
* 2831 2562
+ 3109 3110
+ 3107 3111
+ 3112 12
* 5 2543
+ 3114 2829
* 2831 2558
* 3108 2562
+ 3116 3117
+ 3115 3118
+ 3119 64
= 3113 3120
* 11 2543
+ 3122 2849
+ 2542 3123
+ 3124 9
* 63 2543
+ 3126 2845
+ 2550 3127
+ 3128 6
= 3125 3129
imp 3130 3
imp 184 3131
imp 3132 3
imp 3133 3
imp 3121 3134
imp 3135 3
imp 3136 3
imp 153 3137
imp 3138 3
imp 3139 3
imp 151 3140
imp 3141 3
imp 3142 3
imp 141 3143
imp 3144 3
imp 3145 3
all 3146
imp 3147 3
imp 3148 3
all 3149
imp 3150 3
imp 3151 3
all 3152
imp 3153 3
imp 3154 3
all 3155
imp 3156 3
imp 3157 3
all 3158
imp 3159 3
imp 3160 3
all 3161
imp 3162 3
imp 3163 3
all 3164
imp 3165 3
imp 3166 3
all 3167
imp 3168 3
imp 130 3169
imp 112 3170
imp 3105 3171
all 3172
all 3173
all 3174
imp 3175 3
imp 3101 3176
imp 3177 3
imp 3178 3
imp 59 3179
imp 3180 3
imp 3181 3
all 3182
imp 3183 3
imp 3184 3
all 3185
imp 3186 3
imp 3187 515
all 3188
all 3189
all 3190
all 3191
imp 3085 3192
imp 3081 3193
imp 3194 3
imp 3080 3195
imp 3196 3
imp 1620 2007
all 3198
all 3199
all 3200
imp 3201 3
imp 1616 3202
imp 3203 3
imp 3204 3
imp 59 3205
imp 3206 3
imp 3207 3
all 3208
imp 3209 3
imp 3210 3
all 3211
imp 3212 3
imp 2219 3213
imp 2540 3171
all 3215
all 3216
all 3217
imp 3218 3
imp 2536 3219
imp 3220 3
imp 3221 3
imp 59 3222
imp 3223 3
imp 3224 3
all 3225
imp 3226 3
imp 3227 3
all 3228
imp 3229 3
imp 3230 400
all 3231
all 3232
all 3233
all 3234
imp 2520 3235
imp 2516 3236
imp 3237 3
imp 3214 3238
imp 3239 3
+ 482 439
s 3241
+ 3242 9
+ 574 282
= 3243 3244
imp 3245 3
all 3246
imp 3247 3
imp 2804 3
imp 2691 17
imp 3249 3250
imp 3248 3251
imp 3240 3252
imp 3197 3253
imp 621 3254
imp 1066 3255
imp 3051 3256
imp 3010 3257
imp 1824 3258
imp 2423 3259
imp 2995 3260
all 3261
all 3262
all 3263
all 3264
all 3265
all 3266
all 3267
* 160 162
= 3269 1
* 1473 1473
+ 3271 2996
* 162 2712
* 160 2719
+ 3273 3274
+ 3272 3275
+ 3276 1
* 1094 1473
+ 3278 2709
* 160 2712
* 162 2719
+ 3280 3281
+ 3279 3282
+ 3283 33
= 3277 3284
+ 33 1473
s 3286
+ 3287 9
= 3288 162
imp 3289 3
all 3290
imp 3291 3
+ 2224 9
= 3293 1094
imp 3294 3
all 3295
imp 3296 3
* 159 554
+ 3027 3298
+ 547 3299
+ 3300 1
* 159 550
+ 3302 3023
+ 560 3303
+ 3304 33
= 3301 3305
+ 166 154
+ 3307 9
= 3308 65
imp 3309 3
all 3310
imp 3311 3
imp 573 3312
imp 3306 3313
imp 184 3314
imp 153 3315
all 3316
all 3317
all 3318
all 3319
imp 3320 3
imp 3297 3321
imp 3322 3
imp 3323 3
imp 3292 3324
imp 3325 3
* 282 19
= 3327 1
= 421 2523
imp 3329 3
all 3330
imp 3331 3
+ 2528 419
= 12 3333
imp 3334 3
all 3335
imp 3336 3
imp 3337 3
imp 3332 3338
imp 3339 3
imp 2540 2309
all 3341
all 3342
all 3343
imp 3344 3
imp 3340 3345
imp 3346 3
imp 3347 3
imp 59 3348
imp 3349 3
imp 3350 3
all 3351
imp 3352 3
imp 3353 3
all 3354
imp 3355 3
imp 3081 3356
= 482 1
= 261 482
imp 3359 3
all 3360
imp 3361 3
s 160
* 3363 6
s 3364
= 72 3365
imp 3366 3
all 3367
imp 3368 3
* 9 3365
+ 3370 70
= 12 3371
imp 3372 3
all 3373
imp 3374 3
imp 3375 3
imp 3369 3376
imp 3377 3
= 90 166
imp 3379 3
all 3380
imp 3381 3
* 131 2831
+ 3383 3114
v n43
* 3385 2846
* 3108 2850
+ 3386 3387
+ 3384 3388
+ 3389 12
* 5 2831
+ 3391 3106
* 3108 2846
* 3385 2850
+ 3393 3394
+ 3392 3395
+ 3396 64
= 3390 3397
* 11 2831
+ 3399 3126
+ 2830 3400
+ 3401 9
* 63 2831
+ 3403 3122
+ 2838 3404
+ 3405 6
= 3402 3406
imp 3407 3
imp 184 3408
imp 3409 3
imp 3410 3
imp 3398 3411
imp 3412 3
imp 3413 3
imp 153 3414
imp 3415 3
imp 3416 3
imp 151 3417
imp 3418 3
imp 3419 3
imp 141 3420
imp 3421 3
imp 3422 3
all 3423
imp 3424 3
imp 3425 3
all 3426
imp 3427 3
imp 3428 3
all 3429
imp 3430 3
imp 3431 3
all 3432
imp 3433 3
imp 3434 3
all 3435
imp 3436 3
imp 3437 3
all 3438
imp 3439 3
imp 3440 3
all 3441
imp 3442 3
imp 3443 3
all 3444
imp 3445 3
imp 130 3446
imp 112 3447
imp 3382 3448
all 3449
all 3450
all 3451
imp 3452 3
imp 3378 3453
imp 3454 3
imp 3455 3
imp 59 3456
imp 3457 3
imp 3458 3
all 3459
imp 3460 3
imp 3461 3
all 3462
imp 3463 3
imp 3464 515
all 3465
all 3466
all 3467
all 3468
imp 3362 3469
imp 3358 3470
imp 3471 3
imp 3357 3472
imp 3473 3
imp 1941 2309
all 3475
all 3476
all 3477
imp 3478 3
imp 1937 3479
imp 3480 3
imp 3481 3
imp 59 3482
imp 3483 3
imp 3484 3
all 3485
imp 3486 3
imp 3487 3
all 3488
imp 3489 3
imp 20 3490
imp 286 3448
all 3492
all 3493
all 3494
imp 3495 3
imp 281 3496
imp 3497 3
imp 3498 3
imp 59 3499
imp 3500 3
imp 3501 3
all 3502
imp 3503 3
imp 3504 3
all 3505
imp 3506 3
imp 3507 400
all 3508
all 3509
all 3510
all 3511
imp 265 3512
imp 2804 3513
imp 3514 3
imp 3491 3515
imp 3516 3
+ 552 23
s 3518
+ 3519 9
= 3520 575
imp 3521 3
all 3522
imp 3523 3
imp 3081 3
imp 21 17
imp 3525 3526
imp 3524 3527
imp 3517 3528
imp 3474 3529
imp 3328 3530
imp 1445 3531
imp 3326 3532
imp 3285 3533
imp 2123 3534
imp 2710 3535
imp 3270 3536
all 3537
all 3538
all 3539
all 3540
all 3541
all 3542
all 3543
all 3544
* 156 160
= 3546 1
* 162 162
+ 3548 3271
* 160 2997
* 156 3004
+ 3550 3551
+ 3549 3552
+ 3553 1
* 1473 162
+ 3555 2994
* 156 2997
* 160 3004
+ 3557 3558
+ 3556 3559
+ 3560 33
= 3554 3561
+ 33 162
s 3563
+ 3564 9
= 3565 160
imp 3566 3
all 3567
imp 3568 3
+ 2521 9
= 3570 1473
imp 3571 3
all 3572
imp 3573 3
* 289 554
+ 3302 3575
+ 547 3576
+ 3577 1
* 289 550
+ 3579 3298
+ 560 3580
+ 3581 33
= 3578 3582
+ 159 166
+ 3584 9
= 3585 65
imp 3586 3
all 3587
imp 3588 3
imp 573 3589
imp 3583 3590
imp 184 3591
imp 153 3592
all 3593
all 3594
all 3595
all 3596
imp 3597 3
imp 3574 3598
imp 3599 3
imp 3600 3
imp 3569 3601
imp 3602 3
= 421 2811
imp 3604 3
all 3605
imp 3606 3
+ 2816 419
= 12 3608
imp 3609 3
all 3610
imp 3611 3
imp 3612 3
imp 3607 3613
imp 3614 3
imp 2828 2606
all 3616
all 3617
all 3618
imp 3619 3
imp 3615 3620
imp 3621 3
imp 3622 3
imp 59 3623
imp 3624 3
imp 3625 3
all 3626
imp 3627 3
imp 3628 3
all 3629
imp 3630 3
imp 3358 3631
= 552 1
= 261 552
imp 3634 3
all 3635
imp 3636 3
s 156
* 3638 6
s 3639
= 72 3640
imp 3641 3
all 3642
imp 3643 3
* 9 3640
+ 3645 70
= 12 3646
imp 3647 3
all 3648
imp 3649 3
imp 3650 3
imp 3644 3651
imp 3652 3
= 90 159
imp 3654 3
all 3655
imp 3656 3
* 131 3108
+ 3658 3391
v n44
* 3660 3123
* 3385 3127
+ 3661 3662
+ 3659 3663
+ 3664 12
* 5 3108
+ 3666 3383
* 3385 3123
* 3660 3127
+ 3668 3669
+ 3667 3670
+ 3671 64
= 3665 3672
* 11 3108
+ 3674 3403
+ 3107 3675
+ 3676 9
* 63 3108
+ 3678 3399
+ 3115 3679
+ 3680 6
= 3677 3681
imp 3682 3
imp 184 3683
imp 3684 3
imp 3685 3
imp 3673 3686
imp 3687 3
imp 3688 3
imp 153 3689
imp 3690 3
imp 3691 3
imp 151 3692
imp 3693 3
imp 3694 3
imp 141 3695
imp 3696 3
imp 3697 3
all 3698
imp 3699 3
imp 3700 3
all 3701
imp 3702 3
imp 3703 3
all 3704
imp 3705 3
imp 3706 3
all 3707
imp 3708 3
imp 3709 3
all 3710
imp 3711 3
imp 3712 3
all 3713
imp 3714 3
imp 3715 3
all 3716
imp 3717 3
imp 3718 3
all 3719
imp 3720 3
imp 130 3721
imp 112 3722
imp 3657 3723
all 3724
all 3725
all 3726
imp 3727 3
imp 3653 3728
imp 3729 3
imp 3730 3
imp 59 3731
imp 3732 3
imp 3733 3
all 3734
imp 3735 3
imp 3736 3
all 3737
imp 3738 3
imp 3739 515
all 3740
all 3741
all 3742
all 3743
imp 3637 3744
imp 3633 3745
imp 3746 3
imp 3632 3747
imp 3748 3
imp 95 2606
all 3750
all 3751
all 3752
imp 3753 3
imp 88 3754
imp 3755 3
imp 3756 3
imp 59 3757
imp 3758 3
imp 3759 3
all 3760
imp 3761 3
imp 3762 3
all 3763
imp 3764 3
imp 20 3765
imp 286 3723
all 3767
all 3768
all 3769
imp 3770 3
imp 281 3771
imp 3772 3
imp 3773 3
imp 59 3774
imp 3775 3
imp 3776 3
all 3777
imp 3778 3
imp 3779 3
all 3780
imp 3781 3
imp 3782 400
all 3783
all 3784
all 3785
all 3786
imp 265 3787
imp 260 3788
imp 3789 3
imp 3766 3790
imp 3791 3
+ 658 23
s 3793
+ 3794 9
+ 552 0
= 3795 3796
imp 3797 3
all 3798
imp 3799 3
imp 3358 3
imp 3801 3526
imp 3800 3802
imp 3792 3803
imp 3749 3804
imp 527 3805
imp 1824 3806
imp 3603 3807
imp 3562 3808
imp 2423 3809
imp 2995 3810
imp 3547 3811
all 3812
all 3813
all 3814
all 3815
all 3816
all 3817
all 3818
all 3819
all 3820
* 154 156
= 3822 1
* 160 160
+ 3824 3548
* 156 3272
* 154 3279
+ 3826 3827
+ 3825 3828
+ 3829 1
* 162 160
+ 3831 3269
* 154 3272
* 156 3279
+ 3833 3834
+ 3832 3835
+ 3836 33
= 3830 3837
+ 33 160
s 3839
+ 3840 9
= 3841 156
imp 3842 3
all 3843
imp 3844 3
+ 2809 9
= 3846 162
imp 3847 3
all 3848
imp 3849 3
* 287 554
+ 3579 3851
+ 547 3852
+ 3853 1
* 287 550
+ 3855 3575
+ 560 3856
+ 3857 33
= 3854 3858
+ 289 159
+ 3860 9
= 3861 65
imp 3862 3
all 3863
imp 3864 3
imp 573 3865
imp 3859 3866
imp 184 3867
imp 153 3868
all 3869
all 3870
all 3871
all 3872
imp 3873 3
imp 3850 3874
imp 3875 3
imp 3876 3
imp 3845 3877
imp 3878 3
* 658 0
= 3880 1
= 421 3088
imp 3882 3
all 3883
imp 3884 3
+ 3093 419
= 12 3886
imp 3887 3
all 3888
imp 3889 3
imp 3890 3
imp 3885 3891
imp 3892 3
imp 3105 2894
all 3894
all 3895
all 3896
imp 3897 3
imp 3893 3898
imp 3899 3
imp 3900 3
imp 59 3901
imp 3902 3
imp 3903 3
all 3904
imp 3905 3
imp 3906 3
all 3907
imp 3908 3
imp 2 3909
= 658 1
* 131 3385
+ 3912 3666
v n45
* 3914 3400
* 3660 3404
+ 3915 3916
+ 3913 3917
+ 3918 12
* 5 3385
+ 3920 3658
* 3660 3400
* 3914 3404
+ 3922 3923
+ 3921 3924
+ 3925 64
= 3919 3926
* 11 3385
+ 3928 3678
+ 3384 3929
+ 3930 9
* 63 3385
+ 3932 3674
+ 3392 3933
+ 3934 6
= 3931 3935
imp 3936 3
imp 184 3937
imp 3938 3
imp 3939 3
imp 3927 3940
imp 3941 3
imp 3942 3
imp 153 3943
imp 3944 3
imp 3945 3
imp 151 3946
imp 3947 3
imp 3948 3
imp 141 3949
imp 3950 3
imp 3951 3
all 3952
imp 3953 3
imp 3954 3
all 3955
imp 3956 3
imp 3957 3
all 3958
imp 3959 3
imp 3960 3
all 3961
imp 3962 3
imp 3963 3
all 3964
imp 3965 3
imp 3966 3
all 3967
imp 3968 3
imp 3969 3
all 3970
imp 3971 3
imp 3972 3
all 3973
imp 3974 3
imp 130 3975
imp 112 3976
imp 486 3977
all 3978
all 3979
all 3980
imp 3981 3
imp 481 3982
imp 3983 3
imp 3984 3
imp 59 3985
imp 3986 3
imp 3987 3
all 3988
imp 3989 3
imp 3990 3
all 3991
imp 3992 3
imp 3993 515
all 3994
all 3995
all 3996
all 3997
imp 465 3998
imp 3911 3999
imp 4000 3
imp 3910 4001
imp 4002 3
imp 95 2894
all 4004
all 4005
all 4006
imp 4007 3
imp 88 4008
imp 4009 3
imp 4010 3
imp 59 4011
imp 4012 3
imp 4013 3
all 4014
imp 4015 3
imp 4016 3
all 4017
imp 4018 3
imp 20 4019
imp 286 3977
all 4021
all 4022
all 4023
imp 4024 3
imp 281 4025
imp 4026 3
imp 4027 3
imp 59 4028
imp 4029 3
imp 4030 3
all 4031
imp 4032 3
imp 4033 3
all 4034
imp 4035 3
imp 4036 400
all 4037
all 4038
all 4039
all 4040
imp 265 4041
imp 260 4042
imp 4043 3
imp 4020 4044
imp 4045 3
+ 1094 23
s 4047
+ 4048 9
= 4049 28
imp 4050 3
all 4051
imp 4052 3
imp 4 3526
imp 4053 4054
imp 4046 4055
imp 4003 4056
imp 527 4057
imp 3881 4058
imp 3879 4059
imp 3838 4060
imp 2710 4061
imp 3270 4062
imp 3823 4063
all 4064
all 4065
all 4066
all 4067
all 4068
all 4069
all 4070
all 4071
all 4072
all 4073
* 166 154
= 4075 1
* 156 156
+ 4077 3824
* 154 3549
* 166 3556
+ 4079 4080
+ 4078 4081
+ 4082 1
* 160 156
+ 4084 3546
* 166 3549
* 154 3556
+ 4086 4087
+ 4085 4088
+ 4089 33
= 4083 4090
+ 33 156
s 4092
+ 4093 9
= 4094 154
imp 4095 3
all 4096
imp 4097 3
+ 3086 9
= 4099 160
imp 4100 3
all 4101
imp 4102 3
* 297 554
+ 3855 4104
+ 547 4105
+ 4106 1
* 297 550
+ 4108 3851
+ 560 4109
+ 4110 33
= 4107 4111
+ 287 289
+ 4113 9
= 4114 65
imp 4115 3
all 4116
imp 4117 3
imp 573 4118
imp 4112 4119
imp 184 4120
imp 153 4121
all 4122
all 4123
all 4124
all 4125
imp 4126 3
imp 4103 4127
imp 4128 3
imp 4129 3
imp 4098 4130
imp 4131 3
imp 443 3171
all 4133
all 4134
all 4135
imp 4136 3
imp 438 4137
imp 4138 3
imp 4139 3
imp 59 4140
imp 4141 3
imp 4142 3
all 4143
imp 4144 3
imp 4145 3
all 4146
imp 4147 3
imp 2 4148
* 131 3660
+ 4150 3920
v n46
* 4152 3675
* 3914 3679
+ 4153 4154
+ 4151 4155
+ 4156 12
* 5 3660
+ 4158 3912
* 3914 3675
* 4152 3679
+ 4160 4161
+ 4159 4162
+ 4163 64
= 4157 4164
* 11 3660
+ 4166 3932
+ 3659 4167
+ 4168 9
* 63 3660
+ 4170 3928
+ 3667 4171
+ 4172 6
= 4169 4173
imp 4174 3
imp 184 4175
imp 4176 3
imp 4177 3
imp 4165 4178
imp 4179 3
imp 4180 3
imp 153 4181
imp 4182 3
imp 4183 3
imp 151 4184
imp 4185 3
imp 4186 3
imp 141 4187
imp 4188 3
imp 4189 3
all 4190
imp 4191 3
imp 4192 3
all 4193
imp 4194 3
imp 4195 3
all 4196
imp 4197 3
imp 4198 3
all 4199
imp 4200 3
imp 4201 3
all 4202
imp 4203 3
imp 4204 3
all 4205
imp 4206 3
imp 4207 3
all 4208
imp 4209 3
imp 4210 3
all 4211
imp 4212 3
imp 130 4213
imp 112 4214
imp 486 4215
all 4216
all 4217
all 4218
imp 4219 3
imp 481 4220
imp 4221 3
imp 4222 3
imp 59 4223
imp 4224 3
imp 4225 3
all 4226
imp 4227 3
imp 4228 3
all 4229
imp 4230 3
imp 4231 515
all 4232
all 4233
all 4234
all 4235
imp 465 4236
imp 461 4237
imp 4238 3
imp 4149 4239
imp 4240 3
imp 95 3171
all 4242
all 4243
all 4244
imp 4245 3
imp 88 4246
imp 4247 3
imp 4248 3
imp 59 4249
imp 4250 3
imp 4251 3
all 4252
imp 4253 3
imp 4254 3
all 4255
imp 4256 3
imp 20 4257
imp 286 4215
all 4259
all 4260
all 4261
imp 4262 3
imp 281 4263
imp 4264 3
imp 4265 3
imp 59 4266
imp 4267 3
imp 4268 3
all 4269
imp 4270 3
imp 4271 3
all 4272
imp 4273 3
imp 4274 400
all 4275
all 4276
all 4277
all 4278
imp 265 4279
imp 260 4280
imp 4281 3
imp 4258 4282
imp 4283 3
imp 32 4054
imp 4284 4285
imp 4241 4286
imp 527 4287
imp 529 4288
imp 4132 4289
imp 4091 4290
imp 2995 4291
imp 3547 4292
imp 4076 4293
all 4294
all 4295
all 4296
all 4297
all 4298
all 4299
all 4300
all 4301
all 4302
all 4303
all 4304
* 159 166
= 4306 1
* 160 22
= 4308 1
* 154 154
+ 4310 4077
+ 3824 599
* 166 4312
* 22 160
+ 4314 4308
* 159 4315
+ 4313 4316
+ 4311 4317
+ 4318 1
* 156 154
+ 4320 3822
* 159 4312
* 166 4315
+ 4322 4323
+ 4321 4324
+ 4325 33
= 4319 4326
+ 33 154
s 4328
+ 4329 9
= 4330 166
imp 4331 3
all 4332
imp 4333 3
= 540 156
imp 4335 3
all 4336
imp 4337 3
* 292 554
+ 4108 4339
+ 547 4340
+ 4341 1
* 292 550
+ 4343 4104
+ 560 4344
+ 4345 33
= 4342 4346
+ 297 287
+ 4348 9
= 4349 65
imp 4350 3
all 4351
imp 4352 3
imp 573 4353
imp 4347 4354
imp 184 4355
imp 153 4356
all 4357
all 4358
all 4359
all 4360
imp 4361 3
imp 4338 4362
imp 4363 3
imp 4364 3
imp 4334 4365
imp 4366 3
+ 2845 163
* 3385 4368
+ 2849 168
* 3108 4370
+ 4369 4371
+ 3384 4372
+ 4373 12
* 3108 4368
* 3385 4370
+ 4375 4376
+ 3392 4377
+ 4378 64
= 4374 4379
+ 2829 186
+ 4381 3400
+ 4382 9
+ 2837 194
+ 4384 3404
+ 4385 6
= 4383 4386
imp 4387 3
imp 184 4388
imp 4389 3
imp 4390 3
imp 4380 4391
imp 4392 3
imp 4393 3
imp 153 4394
imp 4395 3
imp 4396 3
imp 151 4397
imp 4398 3
imp 4399 3
imp 141 4400
imp 4401 3
imp 4402 3
all 4403
imp 4404 3
imp 4405 3
all 4406
imp 4407 3
imp 4408 3
all 4409
imp 4410 3
imp 4411 3
all 4412
imp 4413 3
imp 4414 3
all 4415
imp 4416 3
imp 4417 3
all 4418
imp 4419 3
imp 4420 3
all 4421
imp 4422 3
imp 4423 3
all 4424
imp 4425 3
imp 130 4426
imp 112 4427
imp 443 4428
all 4429
all 4430
all 4431
imp 4432 3
imp 438 4433
imp 4434 3
imp 4435 3
imp 59 4436
imp 4437 3
imp 4438 3
all 4439
imp 4440 3
imp 4441 3
all 4442
imp 4443 3
imp 2 4444
* 131 3914
+ 4446 4158
v n47
+ 3928 294
* 4448 4449
+ 3932 299
* 4152 4451
+ 4450 4452
+ 4447 4453
+ 4454 12
* 5 3914
+ 4456 4150
* 4152 4449
* 4448 4451
+ 4458 4459
+ 4457 4460
+ 4461 64
= 4455 4462
+ 3912 315
* 11 3914
+ 4465 4170
+ 4464 4466
+ 4467 9
+ 3920 323
* 63 3914
+ 4470 4166
+ 4469 4471
+ 4472 6
= 4468 4473
imp 4474 3
imp 184 4475
imp 4476 3
imp 4477 3
imp 4463 4478
imp 4479 3
imp 4480 3
imp 153 4481
imp 4482 3
imp 4483 3
imp 151 4484
imp 4485 3
imp 4486 3
imp 141 4487
imp 4488 3
imp 4489 3
all 4490
imp 4491 3
imp 4492 3
all 4493
imp 4494 3
imp 4495 3
all 4496
imp 4497 3
imp 4498 3
all 4499
imp 4500 3
imp 4501 3
all 4502
imp 4503 3
imp 4504 3
all 4505
imp 4506 3
imp 4507 3
all 4508
imp 4509 3
imp 4510 3
all 4511
imp 4512 3
imp 130 4513
imp 112 4514
imp 486 4515
all 4516
all 4517
all 4518
imp 4519 3
imp 481 4520
imp 4521 3
imp 4522 3
imp 59 4523
imp 4524 3
imp 4525 3
all 4526
imp 4527 3
imp 4528 3
all 4529
imp 4530 3
imp 4531 515
all 4532
all 4533
all 4534
all 4535
imp 465 4536
imp 461 4537
imp 4538 3
imp 4445 4539
imp 4540 3
imp 95 4428
all 4542
all 4543
all 4544
imp 4545 3
imp 88 4546
imp 4547 3
imp 4548 3
imp 59 4549
imp 4550 3
imp 4551 3
all 4552
imp 4553 3
imp 4554 3
all 4555
imp 4556 3
imp 20 4557
imp 286 4515
all 4559
all 4560
all 4561
imp 4562 3
imp 281 4563
imp 4564 3
imp 4565 3
imp 59 4566
imp 4567 3
imp 4568 3
all 4569
imp 4570 3
imp 4571 3
all 4572
imp 4573 3
imp 4574 400
all 4575
all 4576
all 4577
all 4578
imp 265 4579
imp 260 4580
imp 4581 3
imp 4558 4582
imp 4583 3
imp 4584 4285
imp 4541 4585
imp 527 4586
imp 529 4587
imp 4367 4588
imp 4327 4589
imp 4309 4590
imp 3823 4591
imp 4307 4592
all 4593
all 4594
all 4595
all 4596
all 4597
all 4598
all 4599
all 4600
all 4601
all 4602
all 4603
all 4604
* 289 159
= 4606 1
* 166 166
+ 4608 4310
* 159 600
* 289 604
+ 4610 4611
+ 4609 4612
+ 4613 1
* 154 166
+ 4615 4075
* 289 600
* 159 604
+ 4617 4618
+ 4616 4619
+ 4620 33
= 4614 4621
+ 33 166
s 4623
+ 4624 9
= 4625 159
imp 4626 3
all 4627
imp 4628 3
* 823 554
+ 4343 4630
+ 547 4631
+ 4632 1
* 823 550
+ 4634 4339
+ 560 4635
+ 4636 33
= 4633 4637
+ 292 297
+ 4639 9
= 4640 65
imp 4641 3
all 4642
imp 4643 3
imp 573 4644
imp 4638 4645
imp 184 4646
imp 153 4647
all 4648
all 4649
all 4650
all 4651
imp 4652 3
imp 544 4653
imp 4654 3
imp 4655 3
imp 4629 4656
imp 4657 3
* 3660 164
* 3385 169
+ 4659 4660
+ 3659 4661
+ 4662 12
* 3385 164
* 3660 169
+ 4664 4665
+ 3667 4666
+ 4667 64
= 4663 4668
+ 187 3675
+ 4670 9
+ 195 3679
+ 4672 6
= 4671 4673
imp 4674 3
imp 184 4675
imp 4676 3
imp 4677 3
imp 4669 4678
imp 4679 3
imp 4680 3
imp 153 4681
imp 4682 3
imp 4683 3
imp 151 4684
imp 4685 3
imp 4686 3
imp 141 4687
imp 4688 3
imp 4689 3
all 4690
imp 4691 3
imp 4692 3
all 4693
imp 4694 3
imp 4695 3
all 4696
imp 4697 3
imp 4698 3
all 4699
imp 4700 3
imp 4701 3
all 4702
imp 4703 3
imp 4704 3
all 4705
imp 4706 3
imp 4707 3
all 4708
imp 4709 3
imp 4710 3
all 4711
imp 4712 3
imp 130 4713
imp 112 4714
imp 443 4715
all 4716
all 4717
all 4718
imp 4719 3
imp 438 4720
imp 4721 3
imp 4722 3
imp 59 4723
imp 4724 3
imp 4725 3
all 4726
imp 4727 3
imp 4728 3
all 4729
imp 4730 3
imp 2 4731
* 131 4152
+ 4733 4456
v n48
* 4735 295
* 4448 300
+ 4736 4737
+ 4734 4738
+ 4739 12
* 5 4152
+ 4741 4446
* 4448 295
* 4735 300
+ 4743 4744
+ 4742 4745
+ 4746 64
= 4740 4747
* 11 4152
+ 4749 4470
+ 316 4750
+ 4751 9
* 63 4152
+ 4753 4465
+ 324 4754
+ 4755 6
= 4752 4756
imp 4757 3
imp 184 4758
imp 4759 3
imp 4760 3
imp 4748 4761
imp 4762 3
imp 4763 3
imp 153 4764
imp 4765 3
imp 4766 3
imp 151 4767
imp 4768 3
imp 4769 3
imp 141 4770
imp 4771 3
imp 4772 3
all 4773
imp 4774 3
imp 4775 3
all 4776
imp 4777 3
imp 4778 3
all 4779
imp 4780 3
imp 4781 3
all 4782
imp 4783 3
imp 4784 3
all 4785
imp 4786 3
imp 4787 3
all 4788
imp 4789 3
imp 4790 3
all 4791
imp 4792 3
imp 4793 3
all 4794
imp 4795 3
imp 130 4796
imp 112 4797
imp 486 4798
all 4799
all 4800
all 4801
imp 4802 3
imp 481 4803
imp 4804 3
imp 4805 3
imp 59 4806
imp 4807 3
imp 4808 3
all 4809
imp 4810 3
imp 4811 3
all 4812
imp 4813 3
imp 4814 515
all 4815
all 4816
all 4817
all 4818
imp 465 4819
imp 461 4820
imp 4821 3
imp 4732 4822
imp 4823 3
imp 95 4715
all 4825
all 4826
all 4827
imp 4828 3
imp 88 4829
imp 4830 3
imp 4831 3
imp 59 4832
imp 4833 3
imp 4834 3
all 4835
imp 4836 3
imp 4837 3
all 4838
imp 4839 3
imp 20 4840
imp 286 4798
all 4842
all 4843
all 4844
imp 4845 3
imp 281 4846
imp 4847 3
imp 4848 3
imp 59 4849
imp 4850 3
imp 4851 3
all 4852
imp 4853 3
imp 4854 3
all 4855
imp 4856 3
imp 4857 400
all 4858
all 4859
all 4860
all 4861
imp 265 4862
imp 260 4863
imp 4864 3
imp 4841 4865
imp 4866 3
imp 4867 4285
imp 4824 4868
imp 527 4869
imp 529 4870
imp 4658 4871
imp 4622 4872
imp 618 4873
imp 4076 4874
imp 4607 4875
all 4876
all 4877
all 4878
all 4879
all 4880
all 4881
all 4882
all 4883
all 4884
all 4885
all 4886
all 4887
all 4888
* 287 289
= 4890 1
* 159 422
= 4892 1
* 159 159
+ 4894 596
* 287 604
+ 4617 4896
+ 4895 4897
+ 4898 1
* 422 159
+ 4900 4892
* 287 600
+ 4902 4611
+ 4901 4903
+ 4904 33
= 4899 4905
= 532 289
imp 4907 3
all 4908
imp 4909 3
* 1244 554
+ 4634 4911
+ 547 4912
+ 4913 1
* 1244 550
+ 4915 4630
+ 560 4916
+ 4917 33
= 4914 4918
+ 823 574
+ 4920 9
= 4921 65
imp 4922 3
all 4923
imp 4924 3
imp 573 4925
imp 4919 4926
imp 184 4927
imp 153 4928
all 4929
all 4930
all 4931
all 4932
imp 4933 3
imp 544 4934
imp 4935 3
imp 4936 3
imp 4910 4937
imp 4938 3
+ 3912 157
* 3914 164
+ 4941 4665
+ 4940 4942
+ 4943 12
+ 3920 175
* 3914 169
+ 4659 4946
+ 4945 4947
+ 4948 64
= 4944 4949
+ 3928 189
+ 187 4951
+ 4952 9
+ 3932 197
+ 195 4954
+ 4955 6
= 4953 4956
imp 4957 3
imp 184 4958
imp 4959 3
imp 4960 3
imp 4950 4961
imp 4962 3
imp 4963 3
imp 153 4964
imp 4965 3
imp 4966 3
imp 151 4967
imp 4968 3
imp 4969 3
imp 141 4970
imp 4971 3
imp 4972 3
all 4973
imp 4974 3
imp 4975 3
all 4976
imp 4977 3
imp 4978 3
all 4979
imp 4980 3
imp 4981 3
all 4982
imp 4983 3
imp 4984 3
all 4985
imp 4986 3
imp 4987 3
all 4988
imp 4989 3
imp 4990 3
all 4991
imp 4992 3
imp 4993 3
all 4994
imp 4995 3
imp 130 4996
imp 112 4997
imp 443 4998
all 4999
all 5000
all 5001
imp 5002 3
imp 438 5003
imp 5004 3
imp 5005 3
imp 59 5006
imp 5007 3
imp 5008 3
all 5009
imp 5010 3
imp 5011 3
all 5012
imp 5013 3
imp 2 5014
* 131 4448
+ 5016 290
v n49
* 5018 295
+ 5019 4744
+ 5017 5020
+ 5021 12
* 5 4448
+ 5023 306
* 5018 300
+ 4736 5025
+ 5024 5026
+ 5027 64
= 5022 5028
* 11 4448
+ 5030 318
+ 316 5031
+ 5032 9
* 63 4448
+ 5034 326
+ 324 5035
+ 5036 6
= 5033 5037
imp 5038 3
imp 184 5039
imp 5040 3
imp 5041 3
imp 5029 5042
imp 5043 3
imp 5044 3
imp 153 5045
imp 5046 3
imp 5047 3
imp 151 5048
imp 5049 3
imp 5050 3
imp 141 5051
imp 5052 3
imp 5053 3
all 5054
imp 5055 3
imp 5056 3
all 5057
imp 5058 3
imp 5059 3
all 5060
imp 5061 3
imp 5062 3
all 5063
imp 5064 3
imp 5065 3
all 5066
imp 5067 3
imp 5068 3
all 5069
imp 5070 3
imp 5071 3
all 5072
imp 5073 3
imp 5074 3
all 5075
imp 5076 3
imp 130 5077
imp 112 5078
imp 486 5079
all 5080
all 5081
all 5082
imp 5083 3
imp 481 5084
imp 5085 3
imp 5086 3
imp 59 5087
imp 5088 3
imp 5089 3
all 5090
imp 5091 3
imp 5092 3
all 5093
imp 5094 3
imp 5095 515
all 5096
all 5097
all 5098
all 5099
imp 465 5100
imp 461 5101
imp 5102 3
imp 5015 5103
imp 5104 3
imp 95 4998
all 5106
all 5107
all 5108
imp 5109 3
imp 88 5110
imp 5111 3
imp 5112 3
imp 59 5113
imp 5114 3
imp 5115 3
all 5116
imp 5117 3
imp 5118 3
all 5119
imp 5120 3
imp 20 5121
imp 286 5079
all 5123
all 5124
all 5125
imp 5126 3
imp 281 5127
imp 5128 3
imp 5129 3
imp 59 5130
imp 5131 3
imp 5132 3
all 5133
imp 5134 3
imp 5135 3
all 5136
imp 5137 3
imp 5138 400
all 5139
all 5140
all 5141
all 5142
imp 265 5143
imp 260 5144
imp 5145 3
imp 5122 5146
imp 5147 3
imp 5148 4285
imp 5105 5149
imp 527 5150
imp 529 5151
imp 4939 5152
imp 4906 5153
imp 618 5154
imp 4893 5155
imp 4891 5156
all 5157
all 5158
all 5159
all 5160
all 5161
all 5162
all 5163
all 5164
all 5165
all 5166
all 5167
all 5168
all 5169
all 5170
* 297 287
= 5172 1
* 297 604
+ 4902 5174
+ 597 5175
+ 5176 1
* 297 600
+ 5178 4896
+ 611 5179
+ 5180 33
= 5177 5181
* 1623 554
+ 4915 5183
+ 547 5184
+ 5185 1
* 1623 550
+ 5187 4911
+ 560 5188
+ 5189 33
= 5186 5190
imp 5191 581
imp 184 5192
imp 153 5193
all 5194
all 5195
all 5196
all 5197
imp 5198 3
imp 544 5199
imp 5200 3
imp 5201 3
imp 537 5202
imp 5203 3
* 4152 164
+ 5205 4946
+ 158 5206
+ 5207 12
* 4152 169
+ 4941 5209
+ 176 5210
+ 5211 64
= 5208 5212
imp 5213 205
imp 5214 3
imp 5215 3
imp 153 5216
imp 5217 3
imp 5218 3
imp 151 5219
imp 5220 3
imp 5221 3
imp 141 5222
imp 5223 3
imp 5224 3
all 5225
imp 5226 3
imp 5227 3
all 5228
imp 5229 3
imp 5230 3
all 5231
imp 5232 3
imp 5233 3
all 5234
imp 5235 3
imp 5236 3
all 5237
imp 5238 3
imp 5239 3
all 5240
imp 5241 3
imp 5242 3
all 5243
imp 5244 3
imp 5245 3
all 5246
imp 5247 3
imp 130 5248
imp 112 5249
imp 443 5250
all 5251
all 5252
all 5253
imp 5254 3
imp 438 5255
imp 5256 3
imp 5257 3
imp 59 5258
imp 5259 3
imp 5260 3
all 5261
imp 5262 3
imp 5263 3
all 5264
imp 5265 3
imp 2 5266
v n50
* 5268 295
+ 5269 5025
+ 291 5270
+ 5271 12
* 5268 300
+ 5019 5273
+ 307 5274
+ 5275 64
= 5272 5276
imp 5277 334
imp 5278 3
imp 5279 3
imp 153 5280
imp 5281 3
imp 5282 3
imp 151 5283
imp 5284 3
imp 5285 3
imp 141 5286
imp 5287 3
imp 5288 3
all 5289
imp 5290 3
imp 5291 3
all 5292
imp 5293 3
imp 5294 3
all 5295
imp 5296 3
imp 5297 3
all 5298
imp 5299 3
imp 5300 3
all 5301
imp 5302 3
imp 5303 3
all 5304
imp 5305 3
imp 5306 3
all 5307
imp 5308 3
imp 5309 3
all 5310
imp 5311 3
imp 130 5312
imp 112 5313
imp 486 5314
all 5315
all 5316
all 5317
imp 5318 3
imp 481 5319
imp 5320 3
imp 5321 3
imp 59 5322
imp 5323 3
imp 5324 3
all 5325
imp 5326 3
imp 5327 3
all 5328
imp 5329 3
imp 5330 515
all 5331
all 5332
all 5333
all 5334
imp 465 5335
imp 461 5336
imp 5337 3
imp 5267 5338
imp 5339 3
imp 95 5250
all 5341
all 5342
all 5343
imp 5344 3
imp 88 5345
imp 5346 3
imp 5347 3
imp 59 5348
imp 5349 3
imp 5350 3
all 5351
imp 5352 3
imp 5353 3
all 5354
imp 5355 3
imp 20 5356
imp 286 5314
all 5358
all 5359
all 5360
imp 5361 3
imp 281 5362
imp 5363 3
imp 5364 3
imp 59 5365
imp 5366 3
imp 5367 3
all 5368
imp 5369 3
imp 5370 3
all 5371
imp 5372 3
imp 5373 400
all 5374
all 5375
all 5376
all 5377
imp 265 5378
imp 260 5379
imp 5380 3
imp 5357 5381
imp 5382 3
imp 5383 4285
imp 5340 5384
imp 527 5385
imp 529 5386
imp 5204 5387
imp 5182 5388
imp 618 5389
imp 619 5390
imp 5173 5391
all 5392
all 5393
all 5394
all 5395
all 5396
all 5397
all 5398
all 5399
all 5400
all 5401
all 5402
all 5403
all 5404
all 5405
all 5406
* 292 533
= 5408 1
* 292 604
+ 601 5410
+ 597 5411
+ 5412 1
* 292 600
+ 5414 613
+ 611 5415
+ 5416 33
= 5413 5417
* 1944 554
+ 551 5419
+ 547 5420
+ 5421 1
* 1944 550
+ 5423 562
+ 560 5424
+ 5425 33
= 5422 5426
imp 5427 581
imp 184 5428
imp 153 5429
all 5430
all 5431
all 5432
all 5433
imp 5434 3
imp 544 5435
imp 5436 3
imp 5437 3
imp 537 5438
imp 5439 3
* 4448 164
+ 5441 170
+ 158 5442
+ 5443 12
* 4448 169
+ 177 5445
+ 176 5446
+ 5447 64
= 5444 5448
imp 5449 205
imp 5450 3
imp 5451 3
imp 153 5452
imp 5453 3
imp 5454 3
imp 151 5455
imp 5456 3
imp 5457 3
imp 141 5458
imp 5459 3
imp 5460 3
all 5461
imp 5462 3
imp 5463 3
all 5464
imp 5465 3
imp 5466 3
all 5467
imp 5468 3
imp 5469 3
all 5470
imp 5471 3
imp 5472 3
all 5473
imp 5474 3
imp 5475 3
all 5476
imp 5477 3
imp 5478 3
all 5479
imp 5480 3
imp 5481 3
all 5482
imp 5483 3
imp 130 5484
imp 112 5485
imp 443 5486
all 5487
all 5488
all 5489
imp 5490 3
imp 438 5491
imp 5492 3
imp 5493 3
imp 59 5494
imp 5495 3
imp 5496 3
all 5497
imp 5498 3
imp 5499 3
all 5500
imp 5501 3
imp 2 5502
v n51
* 5504 295
+ 5505 301
+ 291 5506
+ 5507 12
* 5504 300
+ 308 5509
+ 307 5510
+ 5511 64
= 5508 5512
imp 5513 334
imp 5514 3
imp 5515 3
imp 153 5516
imp 5517 3
imp 5518 3
imp 151 5519
imp 5520 3
imp 5521 3
imp 141 5522
imp 5523 3
imp 5524 3
all 5525
imp 5526 3
imp 5527 3
all 5528
imp 5529 3
imp 5530 3
all 5531
imp 5532 3
imp 5533 3
all 5534
imp 5535 3
imp 5536 3
all 5537
imp 5538 3
imp 5539 3
all 5540
imp 5541 3
imp 5542 3
all 5543
imp 5544 3
imp 5545 3
all 5546
imp 5547 3
imp 130 5548
imp 112 5549
imp 486 5550
all 5551
all 5552
all 5553
imp 5554 3
imp 481 5555
imp 5556 3
imp 5557 3
imp 59 5558
imp 5559 3
imp 5560 3
all 5561
imp 5562 3
imp 5563 3
all 5564
imp 5565 3
imp 5566 515
all 5567
all 5568
all 5569
all 5570
imp 465 5571
imp 461 5572
imp 5573 3
imp 5503 5574
imp 5575 3
imp 95 5486
all 5577
all 5578
all 5579
imp 5580 3
imp 88 5581
imp 5582 3
imp 5583 3
imp 59 5584
imp 5585 3
imp 5586 3
all 5587
imp 5588 3
imp 5589 3
all 5590
imp 5591 3
imp 20 5592
imp 286 5550
all 5594
all 5595
all 5596
imp 5597 3
imp 281 5598
imp 5599 3
imp 5600 3
imp 59 5601
imp 5602 3
imp 5603 3
all 5604
imp 5605 3
imp 5606 3
all 5607
imp 5608 3
imp 5609 400
all 5610
all 5611
all 5612
all 5613
imp 265 5614
imp 260 5615
imp 5616 3
imp 5593 5617
imp 5618 3
imp 5619 4285
imp 5576 5620
imp 527 5621
imp 529 5622
imp 5440 5623
imp 5418 5624
imp 618 5625
imp 619 5626
imp 5409 5627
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
all 5638
all 5639
all 5640
all 5641
all 5642
all 5643
imp 410 4285
imp 525 5645
imp 527 5646
imp 529 5647
imp 594 5648
imp 617 5649
imp 618 5650
imp 619 5651
imp 621 5652
all 5653
all 5654
all 5655
all 5656
all 5657
all 5658
all 5659
all 5660
all 5661
all 5662
all 5663
all 5664
all 5665
all 5666
all 5667
all 5668
all 5669
spec 5670 439 18
spec 5644 533 5671
spec 5407 91 5672
spec 5171 422 5673
spec 4889 538 5674
spec 4605 22 5675
spec 4305 27 5676
spec 4074 0 5677
spec 3821 23 5678
spec 3545 19 5679
spec 3268 131 5680
spec 2993 5 5681
spec 2708 11 5682
spec 2421 63 5683
spec 2121 64 5684
spec 1822 12 5685
spec 1443 6 5686
spec 1064 9 5687
mp 621 5688 18
mp 619 5689 18
mp 618 5690 18
mp 617 5691 18
mp 594 5692 18
mp 529 5693 18
mp 527 5694 18
mp 525 5695 18
mp 410 5696 18
mp 32 5697 18
mp 4 5698 18
mp 21 5699 18
mp 17 18 5700
intro 5701
imp 260 1052
imp 1043 5703
imp 1042 5704
imp 1034 5705
imp 929 5706
imp 691 5707
imp 689 5708
imp 687 5709
imp 645 5710
imp 627 5711
imp 625 5712
imp 623 5713
imp 2 1430
imp 1422 5715
imp 1421 5716
imp 1413 5717
imp 1346 5718
imp 529 5719
imp 618 5720
imp 1123 5721
imp 1081 5722
imp 619 5723
imp 621 5724
imp 1066 5725
all 5726
imp 461 1808
imp 1800 5728
imp 1799 5729
imp 1791 5730
imp 1725 5731
imp 689 5732
imp 627 5733
imp 1502 5734
imp 1460 5735
imp 625 5736
imp 623 5737
imp 1445 5738
all 5739
all 5740
imp 796 2106
imp 2098 5742
imp 2097 5743
imp 2089 5744
imp 2046 5745
imp 618 5746
imp 619 5747
imp 1880 5748
imp 1839 5749
imp 621 5750
imp 1066 5751
imp 1824 5752
all 5753
all 5754
all 5755
imp 1217 2405
imp 2398 5757
imp 2397 5758
imp 2389 5759
imp 2346 5760
imp 627 5761
imp 625 5762
imp 2179 5763
imp 2138 5764
imp 623 5765
imp 1445 5766
imp 2123 5767
all 5768
all 5769
all 5770
all 5771
imp 1596 17
imp 2691 5773
imp 2690 5774
imp 2682 5775
imp 2639 5776
imp 619 5777
imp 621 5778
imp 2479 5779
imp 2438 5780
imp 1066 5781
imp 1824 5782
imp 2423 5783
all 5784
all 5785
all 5786
all 5787
all 5788
imp 1917 17
imp 2975 5790
imp 2974 5791
imp 2966 5792
imp 2923 5793
imp 625 5794
imp 623 5795
imp 2766 5796
imp 2725 5797
imp 1445 5798
imp 2123 5799
imp 2710 5800
all 5801
all 5802
all 5803
all 5804
all 5805
all 5806
imp 2219 17
imp 3249 5808
imp 3248 5809
imp 3240 5810
imp 3197 5811
imp 621 5812
imp 1066 5813
imp 3051 5814
imp 3010 5815
imp 1824 5816
imp 2423 5817
imp 2995 5818
all 5819
all 5820
all 5821
all 5822
all 5823
all 5824
all 5825
imp 20 17
imp 3525 5827
imp 3524 5828
imp 3517 5829
imp 3474 5830
imp 3328 5831
imp 1445 5832
imp 3326 5833
imp 3285 5834
imp 2123 5835
imp 2710 5836
imp 3270 5837
all 5838
all 5839
all 5840
all 5841
all 5842
all 5843
all 5844
all 5845
imp 3801 5827
imp 3800 5847
imp 3792 5848
imp 3749 5849
imp 527 5850
imp 1824 5851
imp 3603 5852
imp 3562 5853
imp 2423 5854
imp 2995 5855
imp 3547 5856
all 5857
all 5858
all 5859
all 5860
all 5861
all 5862
all 5863
all 5864
all 5865
imp 4 5827
imp 4053 5867
imp 4046 5868
imp 4003 5869
imp 527 5870
imp 3881 5871
imp 3879 5872
imp 3838 5873
imp 2710 5874
imp 3270 5875
imp 3823 5876
all 5877
all 5878
all 5879
all 5880
all 5881
all 5882
all 5883
all 5884
all 5885
all 5886
imp 32 5867
imp 4284 5888
imp 4241 5889
imp 527 5890
imp 529 5891
imp 4132 5892
imp 4091 5893
imp 2995 5894
imp 3547 5895
imp 4076 5896
all 5897
all 5898
all 5899
all 5900
all 5901
all 5902
all 5903
all 5904
all 5905
all 5906
all 5907
imp 4584 5888
imp 4541 5909
imp 527 5910
imp 529 5911
imp 4367 5912
imp 4327 5913
imp 4309 5914
imp 3823 5915
imp 4307 5916
all 5917
all 5918
all 5919
all 5920
all 5921
all 5922
all 5923
all 5924
all 5925
all 5926
all 5927
all 5928
imp 4867 5888
imp 4824 5930
imp 527 5931
imp 529 5932
imp 4658 5933
imp 4622 5934
imp 618 5935
imp 4076 5936
imp 4607 5937
all 5938
all 5939
all 5940
all 5941
all 5942
all 5943
all 5944
all 5945
all 5946
all 5947
all 5948
all 5949
all 5950
imp 5148 5888
imp 5105 5952
imp 527 5953
imp 529 5954
imp 4939 5955
imp 4906 5956
imp 618 5957
imp 4893 5958
imp 4891 5959
all 5960
all 5961
all 5962
all 5963
all 5964
all 5965
all 5966
all 5967
all 5968
all 5969
all 5970
all 5971
all 5972
all 5973
imp 5383 5888
imp 5340 5975
imp 527 5976
imp 529 5977
imp 5204 5978
imp 5182 5979
imp 618 5980
imp 619 5981
imp 5173 5982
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
all 5994
all 5995
all 5996
all 5997
imp 5619 5888
imp 5576 5999
imp 527 6000
imp 529 6001
imp 5440 6002
imp 5418 6003
imp 618 6004
imp 619 6005
imp 5409 6006
all 6007
all 6008
all 6009
all 6010
all 6011
all 6012
all 6013
all 6014
all 6015
all 6016
all 6017
all 6018
all 6019
all 6020
all 6021
all 6022
imp 410 5888
imp 525 6024
imp 527 6025
imp 529 6026
imp 594 6027
imp 617 6028
imp 618 6029
imp 619 6030
imp 621 6031
all 6032
all 6033
all 6034
all 6035
all 6036
all 6037
all 6038
all 6039
all 6040
all 6041
all 6042
all 6043
all 6044
all 6045
all 6046
all 6047
all 6048
spec 6049 439 18
spec 6023 533 6050
spec 5998 91 6051
spec 5974 422 6052
spec 5951 538 6053
spec 5929 22 6054
spec 5908 27 6055
spec 5887 0 6056
spec 5866 23 6057
spec 5846 19 6058
spec 5826 131 6059
spec 5807 5 6060
spec 5789 11 6061
spec 5772 63 6062
spec 5756 64 6063
spec 5741 12 6064
spec 5727 6 6065
spec 5714 9 6066
mp 621 6067 18
mp 619 6068 18
mp 618 6069 18
mp 617 6070 18
mp 594 6071 18
mp 529 6072 18
mp 527 6073 18
mp 525 6074 18
mp 410 6075 18
mp 32 6076 18
mp 4 6077 18
mp 20 6078 18
mp 17 18 6079
intro 6080
mp 21 5702 6081
intro 6082
dne 6083
mp 17 18 6084
intro 6085
imp 461 1053
imp 1042 6087
imp 1034 6088
imp 929 6089
imp 691 6090
imp 689 6091
imp 687 6092
imp 645 6093
imp 627 6094
imp 625 6095
imp 623 6096
imp 796 1431
imp 1421 6098
imp 1413 6099
imp 1346 6100
imp 529 6101
imp 618 6102
imp 1123 6103
imp 1081 6104
imp 619 6105
imp 621 6106
imp 1066 6107
all 6108
imp 1217 1809
imp 1799 6110
imp 1791 6111
imp 1725 6112
imp 689 6113
imp 627 6114
imp 1502 6115
imp 1460 6116
imp 625 6117
imp 623 6118
imp 1445 6119
all 6120
all 6121
imp 1596 2107
imp 2097 6123
imp 2089 6124
imp 2046 6125
imp 618 6126
imp 619 6127
imp 1880 6128
imp 1839 6129
imp 621 6130
imp 1066 6131
imp 1824 6132
all 6133
all 6134
all 6135
imp 1917 2406
imp 2397 6137
imp 2389 6138
imp 2346 6139
imp 627 6140
imp 625 6141
imp 2179 6142
imp 2138 6143
imp 623 6144
imp 1445 6145
imp 2123 6146
all 6147
all 6148
all 6149
all 6150
imp 2219 2692
imp 2690 6152
imp 2682 6153
imp 2639 6154
imp 619 6155
imp 621 6156
imp 2479 6157
imp 2438 6158
imp 1066 6159
imp 1824 6160
imp 2423 6161
all 6162
all 6163
all 6164
all 6165
all 6166
imp 2516 2976
imp 2974 6168
imp 2966 6169
imp 2923 6170
imp 625 6171
imp 623 6172
imp 2766 6173
imp 2725 6174
imp 1445 6175
imp 2123 6176
imp 2710 6177
all 6178
all 6179
all 6180
all 6181
all 6182
all 6183
imp 2804 3250
imp 3248 6185
imp 3240 6186
imp 3197 6187
imp 621 6188
imp 1066 6189
imp 3051 6190
imp 3010 6191
imp 1824 6192
imp 2423 6193
imp 2995 6194
all 6195
all 6196
all 6197
all 6198
all 6199
all 6200
all 6201
imp 3081 3526
imp 3524 6203
imp 3517 6204
imp 3474 6205
imp 3328 6206
imp 1445 6207
imp 3326 6208
imp 3285 6209
imp 2123 6210
imp 2710 6211
imp 3270 6212
all 6213
all 6214
all 6215
all 6216
all 6217
all 6218
all 6219
all 6220
imp 3358 3526
imp 3800 6222
imp 3792 6223
imp 3749 6224
imp 527 6225
imp 1824 6226
imp 3603 6227
imp 3562 6228
imp 2423 6229
imp 2995 6230
imp 3547 6231
all 6232
all 6233
all 6234
all 6235
all 6236
all 6237
all 6238
all 6239
all 6240
imp 2 3526
imp 4053 6242
imp 4046 6243
imp 4003 6244
imp 527 6245
imp 3881 6246
imp 3879 6247
imp 3838 6248
imp 2710 6249
imp 3270 6250
imp 3823 6251
all 6252
all 6253
all 6254
all 6255
all 6256
all 6257
all 6258
all 6259
all 6260
all 6261
imp 32 6242
imp 4284 6263
imp 4241 6264
imp 527 6265
imp 529 6266
imp 4132 6267
imp 4091 6268
imp 2995 6269
imp 3547 6270
imp 4076 6271
all 6272
all 6273
all 6274
all 6275
all 6276
all 6277
all 6278
all 6279
all 6280
all 6281
all 6282
imp 4584 6263
imp 4541 6284
imp 527 6285
imp 529 6286
imp 4367 6287
imp 4327 6288
imp 4309 6289
imp 3823 6290
imp 4307 6291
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
all 6302
all 6303
imp 4867 6263
imp 4824 6305
imp 527 6306
imp 529 6307
imp 4658 6308
imp 4622 6309
imp 618 6310
imp 4076 6311
imp 4607 6312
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
imp 5148 6263
imp 5105 6327
imp 527 6328
imp 529 6329
imp 4939 6330
imp 4906 6331
imp 618 6332
imp 4893 6333
imp 4891 6334
all 6335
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
imp 5383 6263
imp 5340 6350
imp 527 6351
imp 529 6352
imp 5204 6353
imp 5182 6354
imp 618 6355
imp 619 6356
imp 5173 6357
all 6358
all 6359
all 6360
all 6361
all 6362
all 6363
all 6364
all 6365
all 6366
all 6367
all 6368
all 6369
all 6370
all 6371
all 6372
imp 5619 6263
imp 5576 6374
imp 527 6375
imp 529 6376
imp 5440 6377
imp 5418 6378
imp 618 6379
imp 619 6380
imp 5409 6381
all 6382
all 6383
all 6384
all 6385
all 6386
all 6387
all 6388
all 6389
all 6390
all 6391
all 6392
all 6393
all 6394
all 6395
all 6396
all 6397
imp 410 6263
imp 525 6399
imp 527 6400
imp 529 6401
imp 594 6402
imp 617 6403
imp 618 6404
imp 619 6405
imp 621 6406
all 6407
all 6408
all 6409
all 6410
all 6411
all 6412
all 6413
all 6414
all 6415
all 6416
all 6417
all 6418
all 6419
all 6420
all 6421
all 6422
all 6423
spec 6424 439 18
spec 6398 533 6425
spec 6373 91 6426
spec 6349 422 6427
spec 6326 538 6428
spec 6304 22 6429
spec 6283 27 6430
spec 6262 0 6431
spec 6241 23 6432
spec 6221 19 6433
spec 6202 131 6434
spec 6184 5 6435
spec 6167 11 6436
spec 6151 63 6437
spec 6136 64 6438
spec 6122 12 6439
spec 6109 6 6440
spec 6097 9 6441
mp 621 6442 18
mp 619 6443 18
mp 618 6444 18
mp 617 6445 18
mp 594 6446 18
mp 529 6447 18
mp 527 6448 18
mp 525 6449 18
mp 410 6450 18
mp 32 6451 18
mp 2 6452 18
mp 21 6453 18
mp 17 18 6454
intro 6455
imp 461 5703
imp 1042 6457
imp 1034 6458
imp 929 6459
imp 691 6460
imp 689 6461
imp 687 6462
imp 645 6463
imp 627 6464
imp 625 6465
imp 623 6466
imp 796 5715
imp 1421 6468
imp 1413 6469
imp 1346 6470
imp 529 6471
imp 618 6472
imp 1123 6473
imp 1081 6474
imp 619 6475
imp 621 6476
imp 1066 6477
all 6478
imp 1217 5728
imp 1799 6480
imp 1791 6481
imp 1725 6482
imp 689 6483
imp 627 6484
imp 1502 6485
imp 1460 6486
imp 625 6487
imp 623 6488
imp 1445 6489
all 6490
all 6491
imp 1596 5742
imp 2097 6493
imp 2089 6494
imp 2046 6495
imp 618 6496
imp 619 6497
imp 1880 6498
imp 1839 6499
imp 621 6500
imp 1066 6501
imp 1824 6502
all 6503
all 6504
all 6505
imp 1917 5757
imp 2397 6507
imp 2389 6508
imp 2346 6509
imp 627 6510
imp 625 6511
imp 2179 6512
imp 2138 6513
imp 623 6514
imp 1445 6515
imp 2123 6516
all 6517
all 6518
all 6519
all 6520
imp 2219 5773
imp 2690 6522
imp 2682 6523
imp 2639 6524
imp 619 6525
imp 621 6526
imp 2479 6527
imp 2438 6528
imp 1066 6529
imp 1824 6530
imp 2423 6531
all 6532
all 6533
all 6534
all 6535
all 6536
imp 2516 5790
imp 2974 6538
imp 2966 6539
imp 2923 6540
imp 625 6541
imp 623 6542
imp 2766 6543
imp 2725 6544
imp 1445 6545
imp 2123 6546
imp 2710 6547
all 6548
all 6549
all 6550
all 6551
all 6552
all 6553
imp 2804 5808
imp 3248 6555
imp 3240 6556
imp 3197 6557
imp 621 6558
imp 1066 6559
imp 3051 6560
imp 3010 6561
imp 1824 6562
imp 2423 6563
imp 2995 6564
all 6565
all 6566
all 6567
all 6568
all 6569
all 6570
all 6571
imp 3081 5827
imp 3524 6573
imp 3517 6574
imp 3474 6575
imp 3328 6576
imp 1445 6577
imp 3326 6578
imp 3285 6579
imp 2123 6580
imp 2710 6581
imp 3270 6582
all 6583
all 6584
all 6585
all 6586
all 6587
all 6588
all 6589
all 6590
imp 3358 5827
imp 3800 6592
imp 3792 6593
imp 3749 6594
imp 527 6595
imp 1824 6596
imp 3603 6597
imp 3562 6598
imp 2423 6599
imp 2995 6600
imp 3547 6601
all 6602
all 6603
all 6604
all 6605
all 6606
all 6607
all 6608
all 6609
all 6610
imp 2 5827
imp 4053 6612
imp 4046 6613
imp 4003 6614
imp 527 6615
imp 3881 6616
imp 3879 6617
imp 3838 6618
imp 2710 6619
imp 3270 6620
imp 3823 6621
all 6622
all 6623
all 6624
all 6625
all 6626
all 6627
all 6628
all 6629
all 6630
all 6631
imp 32 6612
imp 4284 6633
imp 4241 6634
imp 527 6635
imp 529 6636
imp 4132 6637
imp 4091 6638
imp 2995 6639
imp 3547 6640
imp 4076 6641
all 6642
all 6643
all 6644
all 6645
all 6646
all 6647
all 6648
all 6649
all 6650
all 6651
all 6652
imp 4584 6633
imp 4541 6654
imp 527 6655
imp 529 6656
imp 4367 6657
imp 4327 6658
imp 4309 6659
imp 3823 6660
imp 4307 6661
all 6662
all 6663
all 6664
all 6665
all 6666
all 6667
all 6668
all 6669
all 6670
all 6671
all 6672
all 6673
imp 4867 6633
imp 4824 6675
imp 527 6676
imp 529 6677
imp 4658 6678
imp 4622 6679
imp 618 6680
imp 4076 6681
imp 4607 6682
all 6683
all 6684
all 6685
all 6686
all 6687
all 6688
all 6689
all 6690
all 6691
all 6692
all 6693
all 6694
all 6695
imp 5148 6633
imp 5105 6697
imp 527 6698
imp 529 6699
imp 4939 6700
imp 4906 6701
imp 618 6702
imp 4893 6703
imp 4891 6704
all 6705
all 6706
all 6707
all 6708
all 6709
all 6710
all 6711
all 6712
all 6713
all 6714
all 6715
all 6716
all 6717
all 6718
imp 5383 6633
imp 5340 6720
imp 527 6721
imp 529 6722
imp 5204 6723
imp 5182 6724
imp 618 6725
imp 619 6726
imp 5173 6727
all 6728
all 6729
all 6730
all 6731
all 6732
all 6733
all 6734
all 6735
all 6736
all 6737
all 6738
all 6739
all 6740
all 6741
all 6742
imp 5619 6633
imp 5576 6744
imp 527 6745
imp 529 6746
imp 5440 6747
imp 5418 6748
imp 618 6749
imp 619 6750
imp 5409 6751
all 6752
all 6753
all 6754
all 6755
all 6756
all 6757
all 6758
all 6759
all 6760
all 6761
all 6762
all 6763
all 6764
all 6765
all 6766
all 6767
imp 410 6633
imp 525 6769
imp 527 6770
imp 529 6771
imp 594 6772
imp 617 6773
imp 618 6774
imp 619 6775
imp 621 6776
all 6777
all 6778
all 6779
all 6780
all 6781
all 6782
all 6783
all 6784
all 6785
all 6786
all 6787
all 6788
all 6789
all 6790
all 6791
all 6792
all 6793
spec 6794 439 18
spec 6768 533 6795
spec 6743 91 6796
spec 6719 422 6797
spec 6696 538 6798
spec 6674 22 6799
spec 6653 27 6800
spec 6632 0 6801
spec 6611 23 6802
spec 6591 19 6803
spec 6572 131 6804
spec 6554 5 6805
spec 6537 11 6806
spec 6521 63 6807
spec 6506 64 6808
spec 6492 12 6809
spec 6479 6 6810
spec 6467 9 6811
mp 621 6812 18
mp 619 6813 18
mp 618 6814 18
mp 617 6815 18
mp 594 6816 18
mp 529 6817 18
mp 527 6818 18
mp 525 6819 18
mp 410 6820 18
mp 32 6821 18
mp 2 6822 18
mp 20 6823 18
mp 17 18 6824
intro 6825
mp 21 6456 6826
intro 6827
dne 6828
mp 17 18 6829
intro 6830
mp 4 6086 6831
intro 6832
dne 6833
intro 6834
intro 6835
intro 6836
intro 6837
intro 6838
intro 6839
intro 6840
intro 6841
intro 6842
intro 6843
gen 6844
gen 6845
gen 6846
gen 6847
gen 6848
gen 6849
gen 6850
gen 6851
gen 6852
gen 6853
gen 6854
gen 6855
gen 6856
gen 6857
gen 6858
gen 6859
gen 6860
gen 6861
intro 6862
intro 6863
intro 6864
intro 6865"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
