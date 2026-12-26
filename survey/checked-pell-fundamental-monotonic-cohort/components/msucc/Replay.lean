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
* 38 38
* 22 22
+ 821 822
* 14 14
* 12 12
+ 824 825
* 37 826
* 12 14
+ 828 154
* 33 829
+ 827 830
+ 823 831
+ 832 0
* 22 38
+ 834 123
* 33 826
* 37 829
+ 836 837
+ 835 838
+ 839 1
= 833 840
= 60 37
imp 842 18
all 843
imp 844 18
imp 739 845
all 846
all 847
all 848
all 849
all 850
imp 845 851
imp 841 852
imp 155 853
imp 124 854
imp 514 855
all 856
all 857
all 858
all 859
all 860
all 861
= 83 22
imp 863 18
all 864
imp 865 18
imp 362 866
all 867
all 868
all 869
all 870
all 871
imp 866 872
imp 845 873
imp 841 874
imp 155 875
imp 124 876
imp 514 877
all 878
all 879
all 880
all 881
all 882
all 883
* 100 826
* 271 829
+ 885 886
+ 823 887
+ 888 0
* 271 826
* 100 829
+ 890 891
+ 835 892
+ 893 1
= 889 894
imp 895 18
imp 155 896
imp 897 18
imp 898 18
imp 124 899
imp 900 18
imp 739 901
all 902
all 903
all 904
all 905
all 906
imp 841 907
imp 155 908
imp 124 909
imp 514 910
all 911
all 912
all 913
all 914
all 915
all 916
* 271 100
= 918 0
* 112 101
= 920 0
* 32 33
= 922 0
* 112 112
* 101 101
+ 924 925
* 32 32
* 33 33
+ 927 928
* 100 929
* 33 32
+ 931 922
* 271 932
+ 930 933
+ 926 934
+ 935 0
* 101 112
+ 937 920
* 271 929
* 100 932
+ 939 940
+ 938 941
+ 942 1
= 936 943
+ 1 112
s 945
+ 946 12
= 947 100
imp 948 18
all 949
imp 950 18
s 32
+ 952 12
= 953 101
imp 954 18
all 955
imp 956 18
= 116 22
imp 958 18
all 959
imp 960 18
imp 739 961
imp 957 962
imp 951 963
imp 944 964
imp 923 965
imp 921 966
imp 919 967
all 968
all 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
* 380 496
= 980 0
* 488 363
= 982 0
* 488 488
* 363 363
+ 984 985
* 271 271
* 100 100
+ 987 988
* 496 989
* 100 271
+ 991 918
* 380 992
+ 990 993
+ 986 994
+ 995 0
* 363 488
+ 997 982
* 380 989
* 496 992
+ 999 1000
+ 998 1001
+ 1002 1
= 996 1003
+ 1 488
s 1005
+ 1006 12
= 1007 496
imp 1008 18
all 1009
imp 1010 18
+ 272 12
= 1012 363
imp 1013 18
all 1014
imp 1015 18
s 34
+ 1017 12
+ 22 14
= 1018 1019
imp 1020 18
all 1021
imp 1022 18
imp 687 1023
imp 601 1024
imp 1016 1025
imp 1011 1026
imp 1004 1027
imp 919 1028
imp 983 1029
imp 981 1030
all 1031
all 1032
all 1033
all 1034
all 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
imp 979 1046
imp 917 1047
imp 884 1048
imp 862 1049
imp 820 1050"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
= 8 0
imp 201 176
all 202
all 203
* 17 178
* 5 178
= 205 206
imp 207 37
imp 111 208
all 209
all 210
all 211
all 208
all 213
all 214
+ 51 5
s 216
+ 217 1
= 218 17
imp 219 83
all 220
imp 221 83
= 7 17
imp 223 83
all 224
imp 225 83
imp 222 226
all 227
all 228
v n5
* 230 121
= 231 0
* 106 17
= 233 0
= 59 0
* 106 106
* 17 17
+ 236 237
* 5 5
* 1 1
+ 239 240
* 121 241
+ 64 59
* 230 243
+ 242 244
+ 238 245
+ 246 0
* 17 106
+ 248 233
* 230 241
* 121 243
+ 250 251
+ 249 252
+ 253 51
= 247 254
s 106
+ 256 1
= 257 121
imp 258 83
all 259
imp 260 83
+ 51 0
* 262 262
+ 263 51
+ 0 0
* 265 265
+ 266 0
+ 264 267
* 268 268
+ 269 264
s 270
+ 271 1
* 51 5
s 273
= 272 274
imp 275 83
all 276
imp 277 83
* 1 274
+ 279 270
= 17 280
imp 281 83
all 282
imp 283 83
imp 284 83
imp 278 285
imp 286 83
v n6
+ 288 230
* 289 289
+ 290 288
+ 121 106
* 292 292
+ 293 121
+ 291 294
* 295 295
+ 296 291
s 297
+ 298 1
v n7
s 300
* 301 5
s 302
= 299 303
imp 304 83
all 305
imp 306 83
* 1 303
+ 308 297
= 17 309
imp 310 83
all 311
imp 312 83
imp 313 83
imp 307 314
imp 315 83
v n10
= 257 317
imp 318 83
all 319
imp 320 83
* 256 121
s 322
= 154 323
imp 324 83
all 325
imp 326 83
* 1 323
+ 328 17
= 230 329
imp 330 83
all 331
imp 332 83
imp 333 83
imp 327 334
imp 335 83
s 256
* 337 121
s 338
= 7 339
imp 340 83
all 341
imp 342 83
* 1 339
+ 344 5
= 230 345
imp 346 83
all 347
imp 348 83
imp 349 83
imp 343 350
imp 351 83
v n9
+ 300 288
* 354 354
+ 355 300
+ 230 121
* 357 357
+ 358 230
+ 356 359
* 360 360
+ 361 356
= 353 362
v n8
+ 106 17
* 365 365
+ 366 106
* 8 8
+ 368 5
+ 367 369
* 370 370
+ 371 367
= 364 372
v n21
* 300 374
v n20
* 288 376
+ 375 377
v n23
v n19
* 230 380
v n18
* 121 382
+ 381 383
* 379 384
v n22
* 121 380
* 230 382
+ 387 388
* 386 389
+ 385 390
+ 378 391
+ 392 17
* 288 374
* 300 376
+ 394 395
* 386 384
* 379 389
+ 397 398
+ 396 399
+ 400 106
= 393 401
* 300 380
* 288 382
+ 403 404
* 230 374
* 121 376
+ 406 407
+ 405 408
+ 409 1
* 288 380
* 300 382
+ 411 412
* 121 374
* 230 376
+ 414 415
+ 413 416
+ 417 5
= 410 418
imp 419 83
imp 235 420
imp 421 83
imp 422 83
imp 402 423
imp 424 83
imp 425 83
imp 234 426
imp 427 83
imp 428 83
imp 373 429
imp 430 83
imp 431 83
imp 363 432
imp 433 83
imp 434 83
all 435
imp 436 83
imp 437 83
all 438
imp 439 83
imp 440 83
all 441
imp 442 83
imp 443 83
all 444
imp 445 83
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
imp 452 83
all 453
imp 454 83
imp 455 83
all 456
imp 457 83
imp 352 458
imp 336 459
imp 321 460
all 461
all 462
all 463
imp 464 83
imp 316 465
imp 466 83
imp 467 83
imp 287 468
imp 469 83
imp 470 83
all 471
imp 472 83
imp 473 83
all 474
imp 475 83
imp 476 261
all 477
all 478
all 479
all 480
all 481
imp 261 482
imp 255 483
imp 235 484
imp 234 485
imp 232 486
all 487
all 488
all 489
all 490
all 491
all 492
imp 493 493
s 301
* 495 5
s 496
= 299 497
imp 498 83
all 499
imp 500 83
* 1 497
+ 502 297
= 17 503
imp 504 83
all 505
imp 506 83
imp 507 83
imp 501 508
imp 509 83
s 317
= 257 511
imp 512 83
all 513
imp 514 83
imp 515 460
all 516
all 517
all 518
imp 519 83
imp 510 520
imp 521 83
imp 522 83
imp 287 523
imp 524 83
imp 525 83
all 526
imp 527 83
imp 528 83
all 529
imp 530 83
imp 531 226
all 532
all 533
all 534
all 535
all 536
imp 226 537
imp 261 538
imp 255 539
imp 235 540
imp 234 541
imp 232 542
all 543
all 544
all 545
all 546
all 547
all 548
imp 549 549
* 317 353
= 551 0
* 364 300
= 553 0
* 288 230
= 555 0
* 364 364
* 300 300
+ 557 558
* 288 288
* 230 230
+ 560 561
* 353 562
* 230 288
+ 564 555
* 317 565
+ 563 566
+ 559 567
+ 568 0
* 300 364
+ 570 553
* 317 562
* 353 565
+ 572 573
+ 571 574
+ 575 51
= 569 576
+ 51 364
s 578
+ 579 1
= 580 353
imp 581 83
all 582
imp 583 83
s 288
+ 585 1
= 586 300
imp 587 83
all 588
imp 589 83
imp 476 189
imp 590 591
imp 584 592
imp 577 593
imp 556 594
imp 554 595
imp 552 596
all 597
all 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
imp 608 608
* 353 241
* 317 243
+ 610 611
+ 238 612
+ 613 0
* 317 241
* 353 243
+ 615 616
+ 249 617
+ 618 51
= 614 619
imp 620 83
imp 235 621
imp 622 83
imp 623 83
imp 234 624
imp 625 83
imp 476 626
all 627
all 628
all 629
all 630
all 631
imp 255 632
imp 235 633
imp 234 634
imp 232 635
all 636
all 637
all 638
all 639
all 640
all 641
imp 642 642
= 299 274
imp 644 83
all 645
imp 646 83
+ 279 297
= 17 648
imp 649 83
all 650
imp 651 83
imp 652 83
imp 647 653
imp 654 83
= 257 0
imp 656 83
all 657
imp 658 83
+ 395 411
v n17
* 121 661
+ 388 662
* 386 663
* 230 661
+ 383 665
* 374 666
+ 664 667
+ 660 668
+ 669 17
+ 377 403
* 374 663
* 386 666
+ 672 673
+ 671 674
+ 675 106
= 670 676
* 288 661
+ 412 678
+ 415 387
+ 679 680
+ 681 1
* 300 661
+ 404 683
+ 407 381
+ 684 685
+ 686 5
= 682 687
imp 688 83
imp 235 689
imp 690 83
imp 691 83
imp 677 692
imp 693 83
imp 694 83
imp 234 695
imp 696 83
imp 697 83
imp 373 698
imp 699 83
imp 700 83
imp 363 701
imp 702 83
imp 703 83
all 704
imp 705 83
imp 706 83
all 707
imp 708 83
imp 709 83
all 710
imp 711 83
imp 712 83
all 713
imp 714 83
imp 715 83
all 716
imp 717 83
imp 718 83
all 719
imp 720 83
imp 721 83
all 722
imp 723 83
imp 724 83
all 725
imp 726 83
imp 352 727
imp 336 728
imp 659 729
all 730
all 731
all 732
imp 733 83
imp 655 734
imp 735 83
imp 736 83
imp 287 737
imp 738 83
imp 739 83
all 740
imp 741 83
imp 742 83
all 743
imp 744 83
= 51 106
= 0 17
= 0 5
= 0 1
imp 749 83
imp 748 750
imp 751 83
imp 752 83
imp 747 753
imp 754 83
imp 755 83
imp 746 756
imp 757 83
imp 745 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
all 768
v n11
s 770
* 771 5
s 772
= 299 773
imp 774 83
all 775
imp 776 83
* 1 773
+ 778 297
= 17 779
imp 780 83
all 781
imp 782 83
imp 783 83
imp 777 784
imp 785 83
v n14
= 257 787
imp 788 83
all 789
imp 790 83
v n25
* 300 792
v n24
* 288 794
+ 793 795
v n27
* 230 379
* 121 386
+ 798 799
* 797 800
v n26
* 121 379
* 230 386
+ 803 804
* 802 805
+ 801 806
+ 796 807
+ 808 17
* 288 792
* 300 794
+ 810 811
* 802 800
* 797 805
+ 813 814
+ 812 815
+ 816 106
= 809 817
* 300 379
* 288 386
+ 819 820
* 230 792
* 121 794
+ 822 823
+ 821 824
+ 825 1
* 288 379
* 300 386
+ 827 828
* 121 792
* 230 794
+ 830 831
+ 829 832
+ 833 5
= 826 834
imp 835 83
imp 235 836
imp 837 83
imp 838 83
imp 818 839
imp 840 83
imp 841 83
imp 234 842
imp 843 83
imp 844 83
imp 373 845
imp 846 83
imp 847 83
imp 363 848
imp 849 83
imp 850 83
all 851
imp 852 83
imp 853 83
all 854
imp 855 83
imp 856 83
all 857
imp 858 83
imp 859 83
all 860
imp 861 83
imp 862 83
all 863
imp 864 83
imp 865 83
all 866
imp 867 83
imp 868 83
all 869
imp 870 83
imp 871 83
all 872
imp 873 83
imp 352 874
imp 336 875
imp 791 876
all 877
all 878
all 879
imp 880 83
imp 786 881
imp 882 83
imp 883 83
imp 287 884
imp 885 83
imp 886 83
all 887
imp 888 83
imp 889 83
all 890
imp 891 83
* 300 288
= 893 0
v n12
* 106 895
* 17 770
+ 896 897
* 5 317
* 1 353
+ 899 900
* 787 901
v n13
* 1 317
* 5 353
+ 904 905
* 903 906
+ 902 907
+ 898 908
+ 909 288
* 17 895
* 106 770
+ 911 912
* 903 901
* 787 906
+ 914 915
+ 913 916
+ 917 300
= 910 918
* 106 317
* 17 353
+ 920 921
* 5 895
* 1 770
+ 923 924
+ 922 925
+ 926 121
* 17 317
* 106 353
+ 928 929
* 1 895
* 5 770
+ 931 932
+ 930 933
+ 934 230
= 927 935
imp 936 83
imp 232 937
imp 938 83
imp 939 83
imp 919 940
imp 941 83
imp 942 83
imp 894 943
imp 944 83
imp 945 83
imp 892 946
imp 947 83
imp 948 83
all 949
imp 950 83
imp 951 83
all 952
imp 953 83
imp 954 83
all 955
imp 956 83
imp 957 83
all 958
imp 959 83
imp 531 960
all 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
+ 317 353
* 973 973
+ 974 317
+ 364 300
* 976 976
+ 977 364
+ 975 978
* 979 979
+ 980 975
s 981
+ 982 1
= 983 773
imp 984 83
all 985
imp 986 83
+ 778 981
= 17 988
imp 989 83
all 990
imp 991 83
imp 992 83
imp 987 993
imp 994 83
imp 995 881
imp 996 83
imp 997 83
imp 287 998
imp 999 83
imp 1000 83
all 1001
imp 1002 83
imp 1003 83
all 1004
imp 1005 83
* 300 895
* 288 770
+ 1007 1008
* 230 317
* 121 353
+ 1010 1011
* 787 1012
* 121 317
* 230 353
+ 1014 1015
* 903 1016
+ 1013 1017
+ 1009 1018
+ 1019 17
* 288 895
* 300 770
+ 1021 1022
* 903 1012
* 787 1016
+ 1024 1025
+ 1023 1026
+ 1027 106
= 1020 1028
* 300 317
* 288 353
+ 1030 1031
* 230 895
* 121 770
+ 1033 1034
+ 1032 1035
+ 1036 1
* 288 317
* 300 353
+ 1038 1039
* 121 895
* 230 770
+ 1041 1042
+ 1040 1043
+ 1044 5
= 1037 1045
imp 1046 83
imp 235 1047
imp 1048 83
imp 1049 83
imp 1029 1050
imp 1051 83
imp 1052 83
imp 234 1053
imp 1054 83
s 771
* 1056 5
s 1057
= 299 1058
imp 1059 83
all 1060
imp 1061 83
* 1 1058
+ 1063 297
= 17 1064
imp 1065 83
all 1066
imp 1067 83
imp 1068 83
imp 1062 1069
imp 1070 83
s 787
= 257 1072
imp 1073 83
all 1074
imp 1075 83
imp 1076 876
all 1077
all 1078
all 1079
imp 1080 83
imp 1071 1081
imp 1082 83
imp 1083 83
imp 287 1084
imp 1085 83
imp 1086 83
all 1087
imp 1088 83
imp 1089 83
all 1090
imp 1091 83
imp 1055 1092
imp 1006 1093
all 1094
all 1095
all 1096
all 1097
all 1098
all 1099
all 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
imp 476 83
all 1110
imp 1111 83
imp 1112 83
all 1113
imp 1114 83
imp 1115 83
all 1116
imp 1117 83
imp 1118 83
all 1119
imp 1120 83
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
all 1127
= 300 106
= 288 17
= 230 5
= 121 1
imp 1132 83
imp 1131 1133
imp 1134 83
imp 1135 83
imp 1130 1136
imp 1137 83
imp 1138 83
imp 1129 1139
imp 1140 83
imp 892 1141
imp 1006 1142
all 1143
all 1144
all 1145
all 1146
all 1147
all 1148
all 1149
all 1150
all 1151
all 1152
all 1153
all 1154
all 1155
all 1156
all 1157
imp 1092 1055
imp 1006 1159
all 1160
all 1161
all 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
imp 1175 83
imp 1158 1176
imp 1177 83
imp 1178 83
imp 1128 1179
imp 1180 83
imp 1181 83
imp 1109 1182
imp 1183 83
imp 1184 83
imp 972 1185
imp 1186 83
imp 1187 83
imp 769 1188
imp 1189 83
imp 1190 1175
= 5 0
imp 177 1192
imp 235 1193
all 1194
all 1195
imp 226 176
imp 235 1197
all 1198
all 1199
imp 189 176
imp 235 1201
all 1202
all 1203
s 121
+ 1205 1
= 1206 106
imp 1207 83
all 1208
imp 1209 83
s 127
+ 1211 1
= 1212 129
imp 1213 83
all 1214
imp 1215 83
imp 102 1216
imp 1210 1217
all 1218
all 1219
all 1220
all 1221
+ 51 1
= 1223 17
imp 1224 83
all 1225
imp 1226 83
= 1223 5
imp 1228 83
all 1229
imp 1230 83
= 1223 69
imp 1232 83
all 1233
imp 1234 83
imp 1231 1235
imp 1227 1236
all 1237
all 1238
s 895
+ 1240 1
= 1241 903
imp 1242 83
all 1243
imp 1244 83
+ 301 1
= 1246 364
imp 1247 83
all 1248
imp 1249 83
+ 230 1
= 1251 288
imp 1252 83
all 1253
imp 1254 83
+ 558 560
* 121 121
+ 561 1257
* 903 1258
* 121 230
+ 1260 231
* 787 1261
+ 1259 1262
+ 1256 1263
+ 1264 0
* 288 300
+ 1266 893
* 787 1258
* 903 1261
+ 1268 1269
+ 1267 1270
+ 1271 51
= 1265 1272
imp 1273 83
imp 232 1274
imp 1275 83
imp 1276 83
imp 894 1277
imp 1278 83
= 770 0
= 353 0
= 288 0
= 121 0
= 1223 364
imp 1284 83
all 1285
imp 1286 83
= 1223 770
imp 1288 83
all 1289
imp 1290 83
s 51
+ 1292 1
= 1293 903
imp 1294 83
all 1295
imp 1296 83
= 1223 903
imp 1298 83
all 1299
imp 1300 83
* 364 770
* 288 903
+ 1302 1303
= 586 1304
imp 1305 83
all 1306
imp 1307 83
+ 1030 1033
= 1309 5
= 586 18
imp 1311 83
all 1312
imp 1313 83
s 289
+ 1315 1
= 1316 585
imp 1317 83
all 1318
imp 1319 83
s 354
+ 1321 1
= 1322 301
imp 1323 83
all 1324
imp 1325 83
= 1246 5
imp 1327 83
all 1328
imp 1329 83
= 1322 5
imp 1331 83
all 1332
imp 1333 83
imp 1330 1334
imp 1326 1335
s 976
+ 1337 1
= 1338 17
imp 1339 83
all 1340
imp 1341 83
= 1338 5
imp 1343 83
all 1344
imp 1345 83
imp 102 1346
imp 1342 1347
all 1348
s 230
s 357
hyp
spec 119 1351 1352
spec 1349 1350 1353
spec 1336 8 1354
= 1351 1350
= 1315 1
imp 1357 1334
spec 104 1351 1352
spec 1358 1350 1359
+ 288 1
s 1361
= 1362 585
= 1 230
refl 121
law 1365
subst 1364 121 0 1352 1366
+ 288 0
s 1368
= 1369 1
+ 51 230
= 1 585
= 585 1
+ 230 51
+ 1 288
= 1361 1375
spec 15 230 1352
spec 1376 51 1377
+ 288 51
= 1 1379
= 1379 1
+ 230 0
s 1382
= 1369 178
add0 230
law 1385
refl 1383
law 1387
subst 1384 1382 230 1386 1388
addS 230 0
law 1390
subst 1381 1383 1350 1389 1391
refl 1374
law 1393
subst 1380 1374 1350 1392 1394
subst 1373 1374 1371 1378 1395
refl 1350
law 1397
subst 1372 1350 1371 1396 1398
subst 1370 1350 1374 1395 1389
subst 1370 1374 1371 1378 1400
subst 1370 1371 1350 1399 1401
subst 1363 0 121 1367 1402
mp 1356 1360 1403
mp 1320 1355 1404
= 25 18
imp 1406 83
all 1407
imp 1408 83
= 586 17
imp 1410 83
all 1411
imp 1412 83
= 1246 106
imp 1414 83
all 1415
imp 1416 83
imp 115 1330
imp 1417 1418
s 364
+ 1420 1
= 1421 17
imp 1422 83
all 1423
imp 1424 83
= 1421 5
imp 1426 83
all 1427
imp 1428 83
imp 102 1429
imp 1425 1430
all 1431
spec 119 1350 1352
spec 1432 5 1433
spec 1419 8 1434
+ 1304 1
= 1436 17
imp 1437 83
all 1438
imp 1439 83
* 353 895
* 300 787
+ 1441 1442
= 1246 1443
imp 1444 83
all 1445
imp 1446 83
+ 1443 1
= 1448 5
imp 1449 83
all 1450
imp 1451 83
imp 1452 1330
imp 1447 1453
spec 1432 1309 1433
spec 1454 5 1455
mp 1308 1456 1352
= 1304 1
imp 1458 1452
spec 104 1309 1352
spec 1459 5 1460
mp 1310 1461 1352
mp 1440 1457 1462
mp 1413 1435 1463
= 5 8
= 17 1
imp 1466 115
spec 104 5 1352
spec 1467 8 1468
= 17 25
= 1 5
refl 1
law 1472
subst 1471 1 0 1352 1473
+ 17 0
= 1 1475
+ 5 0
add0 5
law 1478
refl 1477
law 1480
subst 1476 1477 5 1479 1481
subst 1470 0 1 1474 1482
mp 1465 1469 1483
mp 1409 1464 1484
mp 1314 1405 1485
intro 1486
+ 1302 1030
+ 1303 1033
+ 1488 1489
= 1490 1
+ 1490 5
= 1492 1
* 364 1
+ 1022 1494
* 230 903
+ 1496 1021
+ 1495 1497
+ 1498 17
= 1499 17
= 1 317
refl 353
law 1502
subst 1501 353 0 1352 1503
* 364 0
+ 924 1505
+ 1506 1497
+ 1507 17
= 1508 17
= 1 300
refl 288
law 1511
subst 1510 288 0 1352 1512
* 0 770
+ 1514 1505
* 288 1
+ 1496 1516
+ 1515 1517
+ 1518 17
= 1519 17
= 1 895
refl 770
law 1522
subst 1521 770 0 1352 1523
* 1 903
* 288 0
+ 1525 1526
+ 1515 1527
+ 1528 17
= 1529 17
* 0 903
+ 1531 1526
+ 1515 1532
+ 1533 17
= 1534 1
+ 0 5
spec 3 5 1352
= 1534 42
* 0 317
* 300 0
+ 1539 1540
* 0 895
* 230 0
+ 1542 1543
+ 1541 1544
= 1533 1
add0 0
law 1547
+ 0 1544
+ 0 1532
= 1550 2
= 1532 1
+ 0 1543
+ 0 1526
= 1554 2
mul0 230
law 1556
refl 1553
law 1558
subst 1555 1543 0 1557 1559
+ 1 1526
= 1532 1561
spec 49 895 1352
refl 1544
law 1564
subst 1562 1542 0 1563 1565
subst 1552 1553 265 1560 1566
subst 1552 265 0 1548 1567
refl 1549
law 1569
subst 1551 1544 0 1568 1570
+ 1 1532
= 1533 1572
= 1515 1
+ 0 1540
+ 0 1505
= 1576 2
mul0 300
law 1578
refl 1575
law 1580
subst 1577 1540 0 1579 1581
+ 1 1505
= 1515 1583
spec 49 317 1352
refl 1541
law 1586
subst 1584 1539 0 1585 1587
subst 1574 1575 265 1582 1588
subst 1574 265 0 1548 1589
refl 1545
law 1591
subst 1573 1541 0 1590 1592
subst 1546 1549 265 1571 1593
subst 1546 265 0 1548 1594
+ 1545 5
refl 1596
law 1597
subst 1538 1545 0 1595 1598
subst 1535 1536 5 1537 1599
subst 1530 0 121 1367 1600
subst 1520 0 770 1524 1601
subst 1509 0 288 1513 1602
subst 1500 0 353 1504 1603
subst 1493 1045 5 1604 1352
+ 1490 1
= 1490 1606
+ 1031 1030
+ 1033 1608
+ 1034 1609
+ 1036 0
+ 1490 0
= 1 1612
= 1612 1
+ 1610 0
add0 1610
law 1616
+ 1 0
= 1612 1618
+ 1034 1033
+ 1608 1620
+ 1030 1302
+ 1033 1303
+ 1622 1623
= 1624 1
+ 1033 1030
+ 1034 1626
+ 1031 1627
+ 1303 1302
+ 1033 1629
+ 1030 1630
= 1631 1
+ 1031 1626
+ 1034 1633
+ 1030 1629
+ 1033 1635
+ 1033 1
= 1636 1637
+ 1303 1
+ 1030 1639
+ 1030 1
+ 1303 1641
= 1640 1642
+ 1302 8
+ 1302 1
+ 5 1645
= 1644 1646
all 1647
spec 34 1031 1352
spec 1648 1033 1649
spec 1643 1030 1650
refl 1634
law 1652
subst 1638 1633 1609 1651 1653
+ 1030 1637
+ 1033 1641
= 1655 1656
spec 1648 1034 1649
spec 1657 1626 1658
subst 1632 1634 1610 1654 1659
+ 1030 1620
+ 1031 1661
+ 1302 1623
+ 1030 1663
= 1664 1641
= 1663 1
+ 1034 1309
+ 1033 1304
= 1668 1637
+ 1 1302
= 1645 1670
spec 15 1030 1352
spec 1671 1033 1672
refl 1667
law 1674
subst 1669 1309 1626 1673 1675
+ 1302 1637
+ 1033 1645
= 1677 1678
+ 1441 8
+ 1441 1
+ 5 1681
= 1680 1682
all 1683
spec 34 1030 1352
spec 1684 1034 1685
spec 1679 1033 1686
subst 1666 1667 1627 1676 1687
refl 1662
law 1689
subst 1665 1661 1627 1688 1690
+ 1622 1
+ 1030 1645
= 1692 1693
+ 1302 5
+ 1695 1
= 1696 1644
all 1697
spec 23 1031 1352
spec 1698 1030 1699
spec 1694 1620 1700
subst 1625 1662 1628 1691 1701
subst 1625 1628 1610 1660 1702
+ 1608 1035
+ 1622 1489
= 1705 1692
+ 1 1303
= 1639 1707
spec 15 1033 1352
spec 1708 1034 1709
refl 1704
law 1711
subst 1706 1035 1620 1710 1712
+ 1 1489
= 1490 1714
spec 1671 1031 1672
refl 1036
law 1717
subst 1715 1032 1608 1716 1718
subst 1491 1704 1621 1713 1719
subst 1491 1621 1610 1703 1720
refl 1611
law 1722
subst 1619 1036 1610 1721 1723
subst 1614 1615 1610 1617 1724
subst 1613 1611 1610 1725 1723
subst 1491 1610 1611 1726 1721
subst 1607 0 1 1474 1727
subst 1491 1037 5 1605 1728
* 300 1
+ 1302 1730
+ 1731 1489
= 1304 1732
* 1 0
+ 1302 1734
+ 1735 1489
= 1304 1736
* 0 0
+ 1302 1738
* 230 1
+ 1303 1740
+ 1739 1741
= 1304 1742
+ 1303 1734
+ 1739 1744
= 1304 1745
+ 1030 1738
+ 1033 1738
+ 1747 1748
+ 1303 1738
+ 1739 1750
= 1 1751
= 1751 1
+ 1030 1748
+ 1302 1750
= 1755 1645
= 1750 1
+ 1033 0
add0 1033
law 1759
= 1750 1639
mul0 0
law 1762
refl 1748
law 1764
subst 1761 1738 0 1763 1765
subst 1757 1758 1033 1760 1766
refl 1754
law 1768
subst 1756 1748 1033 1767 1769
+ 1 1750
= 1751 1771
= 1739 1
+ 1030 0
add0 1030
law 1775
= 1739 1645
refl 1747
law 1778
subst 1777 1738 0 1763 1779
subst 1773 1774 1030 1776 1780
refl 1749
law 1782
subst 1772 1747 1030 1781 1783
subst 1753 1754 1309 1770 1784
subst 1753 1309 1626 1673 1785
subst 1752 1749 1626 1786 1783
subst 1458 1626 1749 1787 1673
subst 1746 0 121 1367 1788
subst 1743 0 770 1524 1789
subst 1737 0 288 1513 1790
subst 1733 0 353 1504 1791
subst 1458 1036 5 1729 1792
mp 1310 1487 1793
intro 1794
s 1303
+ 1796 1
= 1797 1304
imp 1798 83
all 1799
imp 1800 83
= 586 1796
imp 1802 83
all 1803
imp 1804 83
s 1442
= 1246 1806
imp 1807 83
all 1808
imp 1809 83
+ 1806 1
= 1811 5
imp 1812 83
all 1813
imp 1814 83
imp 1815 1330
imp 1810 1816
s 1033
spec 1432 1818 1433
spec 1817 1309 1819
= 1361 1303
imp 1821 83
all 1822
imp 1823 83
+ 300 1
= 1825 5
imp 1826 83
all 1827
imp 1828 83
= 1246 6
imp 1830 83
all 1831
imp 1832 83
imp 1829 1833
spec 160 230 1352
spec 1834 1033 1835
* 288 51
+ 1837 1
= 1838 1303
imp 1839 83
all 1840
imp 1841 83
= 1361 1837
imp 1843 83
all 1844
imp 1845 83
* 300 51
= 1825 1847
imp 1848 83
all 1849
imp 1850 83
+ 1847 1
= 1852 5
imp 1853 83
all 1854
imp 1855 83
imp 1856 1829
imp 1851 1857
+ 364 1
= 1859 17
imp 1860 83
all 1861
imp 1862 83
= 1859 5
imp 1864 83
all 1865
imp 1866 83
imp 102 1867
imp 1863 1868
all 1869
* 230 51
spec 119 230 1352
spec 1870 1871 1872
spec 1858 1033 1873
= 230 1871
= 288 1
imp 1876 1829
spec 104 230 1352
spec 1877 1871 1878
= 1 1837
spec 53 230 1352
refl 1871
law 1882
subst 1880 1871 230 1881 1883
mp 1875 1879 1884
mp 1846 1874 1885
= 1639 1303
imp 1887 83
all 1888
imp 1889 83
= 1852 1442
imp 1891 83
all 1892
imp 1893 83
+ 1442 1
= 1895 5
imp 1896 83
all 1897
imp 1898 83
imp 1899 1856
imp 1894 1900
* 364 51
+ 1902 1
= 1903 17
imp 1904 83
all 1905
imp 1906 83
= 1903 5
imp 1908 83
all 1909
imp 1910 83
imp 102 1911
imp 1907 1912
all 1913
spec 119 1871 1352
spec 1914 1033 1915
spec 1901 1033 1916
= 1361 288
imp 1918 83
all 1919
imp 1920 83
= 1825 300
imp 1922 83
all 1923
imp 1924 83
* 300 5
= 1852 1926
imp 1927 83
all 1928
imp 1929 83
imp 1231 1930
imp 1925 1931
= 1859 364
imp 1933 83
all 1934
imp 1935 83
* 364 17
+ 1937 1
* 364 5
= 1938 1939
imp 1940 83
all 1941
imp 1942 83
imp 102 1943
imp 1936 1944
all 1945
+ 353 1
= 1947 106
imp 1948 83
all 1949
imp 1950 83
* 353 17
+ 1952 1
= 1953 142
imp 1954 83
all 1955
imp 1956 83
imp 102 1957
imp 1951 1958
all 1959
all 1960
spec 151 230 1352
spec 1961 230 1962
spec 1946 51 1963
spec 1932 895 1964
spec 86 230 1352
mp 1921 1965 1966
mp 1301 1967 1352
mp 1842 1917 1968
= 1033 1033
= 1303 1
imp 1971 1899
spec 104 1033 1352
spec 1972 1033 1973
refl 1033
law 1975
mp 1970 1974 1976
mp 1890 1969 1977
mp 1842 1886 1978
mp 1824 1836 1979
mp 1805 1820 1980
+ 0 1303
s 1982
+ 1983 1
= 1984 1304
imp 1985 83
all 1986
imp 1987 83
= 1797 1983
imp 1989 83
all 1990
imp 1991 83
+ 0 1442
s 1993
= 1811 1994
imp 1995 83
all 1996
imp 1997 83
+ 1994 1
= 1999 5
imp 2000 83
all 2001
imp 2002 83
imp 2003 1815
imp 1998 2004
v n15
* 364 2006
s 2007
+ 2008 1
= 2009 17
imp 2010 83
all 2011
imp 2012 83
= 2009 5
imp 2014 83
all 2015
imp 2016 83
imp 102 2017
imp 2013 2018
all 2019
+ 0 1033
s 2021
spec 119 1818 1352
spec 2020 2022 2023
spec 2005 1309 2024
= 1818 2022
= 1796 1
imp 2027 1815
spec 104 1818 1352
spec 2028 2022 2029
+ 51 1033
= 1 1983
= 1983 1
+ 1033 51
spec 1708 51 1709
+ 1303 51
= 1 2036
= 2036 1
s 1758
+ 1303 0
s 2040
= 2041 178
refl 2039
law 2043
subst 2042 1758 1033 1760 2044
addS 1033 0
law 2046
subst 2038 2039 1818 2045 2047
refl 2034
law 2049
subst 2037 2034 1818 2048 2050
= 1983 178
spec 3 1033 1352
refl 2022
law 2054
subst 2052 2021 1033 2053 2055
subst 2033 1818 2034 2051 2056
subst 2033 2034 2031 2035 2057
subst 2032 2022 2031 2058 2055
subst 2027 2034 2031 2035 2051
subst 2027 2031 2022 2059 2060
mp 2026 2030 2061
mp 1992 2025 2062
= 1436 1304
imp 2064 83
all 2065
imp 2066 83
= 1999 1443
imp 2068 83
all 2069
imp 2070 83
imp 1452 2003
imp 2071 2072
+ 0 2007
s 2074
+ 2075 1
= 2076 17
imp 2077 83
all 2078
imp 2079 83
= 2076 5
imp 2081 83
all 2082
imp 2083 83
imp 102 2084
imp 2080 2085
all 2086
spec 119 2022 1352
spec 2087 1309 2088
spec 2073 1309 2089
= 1223 1302
imp 2091 83
all 2092
imp 2093 83
= 1223 1441
imp 2095 83
all 2096
imp 2097 83
+ 1441 5
= 1999 2099
imp 2100 83
all 2101
imp 2102 83
imp 1899 2103
imp 2098 2104
* 317 903
= 1223 2106
imp 2107 83
all 2108
imp 2109 83
+ 0 17
s 2111
+ 2112 1
+ 2106 5
= 2113 2114
imp 2115 83
all 2116
imp 2117 83
imp 102 2118
imp 2110 2119
all 2120
= 1223 106
imp 2122 83
all 2123
imp 2124 83
= 2113 129
imp 2126 83
all 2127
imp 2128 83
imp 102 2129
imp 2125 2130
all 2131
all 2132
spec 1221 0 1352
spec 2133 1030 2134
spec 2121 1033 2135
spec 2105 1033 2136
= 1223 353
imp 2138 83
all 2139
imp 2140 83
* 353 5
= 1223 2142
imp 2143 83
all 2144
imp 2145 83
imp 1231 2146
imp 2141 2147
spec 1238 300 1352
spec 2148 317 2149
mp 1287 2150 1352
mp 1291 2151 1352
mp 2094 2137 2152
spec 86 1033 1352
mp 1890 2153 2154
mp 1988 2090 2155
= 1309 1309
spec 1459 1309 1460
refl 1309
law 2159
mp 2157 2158 2160
mp 2067 2156 2161
mp 1988 2063 2162
mp 1801 1981 2163
mp 1308 1795 2164
intro 2165
= 1223 1292
imp 2167 83
all 2168
imp 2169 83
= 1293 5
imp 2171 83
all 2172
imp 2173 83
imp 2174 1231
imp 2170 2175
imp 102 1231
imp 1227 2177
all 2178
spec 119 51 1352
spec 2179 1292 2180
spec 2176 895 2181
spec 96 51 1352
mp 2170 2182 2183
mp 1297 2184 1352
mp 1301 2166 2185
intro 2186
+ 51 895
s 2188
+ 2189 1
= 2190 903
imp 2191 83
all 2192
imp 2193 83
= 1293 2189
imp 2195 83
all 2196
imp 2197 83
+ 51 903
s 2199
= 1293 2200
imp 2201 83
all 2202
imp 2203 83
+ 2200 1
= 2205 5
imp 2206 83
all 2207
imp 2208 83
imp 2209 2174
imp 2204 2210
= 1293 17
imp 2212 83
all 2213
imp 2214 83
imp 102 2174
imp 2215 2216
all 2217
+ 51 770
s 2219
spec 119 1292 1352
spec 2218 2220 2221
spec 2211 895 2222
= 1292 2220
= 1292 1
imp 2225 2174
spec 104 1292 1352
spec 2226 2220 2227
s 1223
= 1292 2229
+ 51 51
s 262
= 1 2232
= 2232 1
= 1 2231
= 2231 1
= 2232 178
add0 51
law 2238
refl 2232
law 2240
subst 2237 262 51 2239 2241
addS 51 0
law 2243
subst 2236 2232 1292 2242 2244
refl 2231
law 2246
subst 2235 2231 1292 2245 2247
subst 2234 1292 2231 2248 2242
subst 2233 2232 2231 2249 2241
subst 2225 2231 2232 2250 2248
subst 2230 0 770 1524 2251
mp 2224 2228 2252
mp 2198 2223 2253
+ 903 1
= 2255 903
imp 2256 83
all 2257
imp 2258 83
= 2205 787
imp 2260 83
all 2261
imp 2262 83
+ 787 1
= 2264 5
imp 2265 83
all 2266
imp 2267 83
imp 2268 2209
imp 2263 2269
+ 51 787
s 2271
+ 2272 1
= 2273 17
imp 2274 83
all 2275
imp 2276 83
= 2273 5
imp 2278 83
all 2279
imp 2280 83
imp 102 2281
imp 2277 2282
all 2283
spec 119 2220 1352
spec 2284 895 2285
spec 2270 895 2286
mp 2194 2287 1352
= 895 895
= 903 1
imp 2290 2268
spec 104 895 1352
spec 2291 895 2292
refl 895
law 2294
mp 2289 2293 2295
mp 2259 2288 2296
mp 2194 2254 2297
mp 1297 2187 2298
intro 2299
+ 511 1
= 2301 770
imp 2302 83
all 2303
imp 2304 83
= 1223 511
imp 2306 83
all 2307
imp 2308 83
= 1223 771
imp 2310 83
all 2311
imp 2312 83
+ 771 1
= 2314 5
imp 2315 83
all 2316
imp 2317 83
imp 2318 1231
imp 2313 2319
s 353
spec 2179 2321 2180
spec 2320 317 2322
= 2 317
imp 2324 83
all 2325
imp 2326 83
= 1223 6
imp 2328 83
all 2329
imp 2330 83
imp 91 2331
spec 160 0 1352
spec 2332 353 2333
spec 91 353 1352
mp 2327 2334 2335
mp 2309 2323 2336
mp 2305 2337 1352
mp 1291 2300 2338
intro 2339
= 1223 301
imp 2341 83
all 2342
imp 2343 83
= 1223 1420
imp 2345 83
all 2346
imp 2347 83
imp 1429 1231
imp 2348 2349
spec 2179 585 2180
spec 2350 300 2351
= 2 300
imp 2353 83
all 2354
imp 2355 83
spec 2332 288 2333
spec 91 288 1352
mp 2356 2357 2358
mp 2344 2352 2359
mp 1250 2360 1352
mp 1287 2340 2361
intro 2362
= 70 0
= 7 106
imp 2365 83
all 2366
imp 2367 83
imp 2368 176
imp 2364 2369
spec 1199 5 1352
spec 2370 1 2371
mp 235 2372 1352
mp 226 2373 1352
mp 176 2363 2374
intro 2375
= 1516 0
= 8 300
imp 2378 83
all 2379
imp 2380 83
imp 2381 176
imp 2377 2382
spec 1203 230 1352
spec 2383 121 2384
mp 232 2385 1352
mp 1255 2386 1352
mp 1283 2376 2387
intro 2388
= 1494 0
= 7 353
imp 2391 83
all 2392
imp 2393 83
imp 2394 176
imp 2390 2395
spec 1199 300 1352
spec 2396 288 2397
mp 894 2398 1352
mp 1250 2399 1352
mp 1282 2389 2400
intro 2401
* 770 1
= 2403 0
= 7 895
imp 2405 83
all 2406
imp 2407 83
imp 2408 176
imp 2404 2409
spec 1199 317 1352
spec 2410 353 2411
mp 552 2412 1352
mp 2305 2413 1352
mp 1281 2402 2414
intro 2415
* 895 770
= 2417 0
* 903 1
= 2419 0
= 7 787
imp 2421 83
all 2422
imp 2423 83
imp 2424 176
imp 2420 2425
spec 1199 895 1352
spec 2426 770 2427
mp 2418 2428 1352
mp 1245 2429 1352
mp 1280 2416 2430
intro 2431
mp 1046 1352 1352
intro 2433
intro 2434
mp 1048 1352 2435
intro 2436
dne 2437
mp 1046 2432 2438
intro 2439
mp 235 1352 1352
intro 2441
intro 2442
mp 1048 1352 2443
intro 2444
dne 2445
mp 235 2440 2446
intro 2447
mp 1049 1352 1352
intro 2449
intro 2450
mp 1051 1352 2451
intro 2452
dne 2453
mp 1049 2448 2454
intro 2455
mp 1029 1352 1352
intro 2457
intro 2458
mp 1051 1352 2459
intro 2460
dne 2461
mp 1029 2456 2462
intro 2463
mp 1052 1352 1352
intro 2465
intro 2466
mp 1054 1352 2467
intro 2468
dne 2469
mp 1052 2464 2470
intro 2471
mp 234 1352 1352
intro 2473
intro 2474
mp 1054 1352 2475
intro 2476
dne 2477
mp 234 2472 2478
intro 2479
+ 770 317
* 2481 2481
+ 2482 770
+ 353 364
* 2484 2484
+ 2485 353
+ 2483 2486
* 2487 2487
+ 2488 2483
s 2489
+ 2490 1
* 1240 5
s 2492
= 2491 2493
imp 2494 83
all 2495
imp 2496 83
* 1 2493
+ 2498 2489
= 17 2499
imp 2500 83
all 2501
imp 2502 83
imp 2503 83
imp 2497 2504
imp 2505 83
= 257 2006
imp 2507 83
all 2508
imp 2509 83
* 300 802
+ 2511 810
v n28
+ 831 803
* 2513 2514
+ 823 798
* 797 2516
+ 2515 2517
+ 2512 2518
+ 2519 17
* 288 802
+ 2521 793
* 797 2514
* 2513 2516
+ 2523 2524
+ 2522 2525
+ 2526 106
= 2520 2527
+ 811 827
* 230 802
+ 2530 830
+ 2529 2531
+ 2532 1
+ 795 819
* 121 802
+ 2535 822
+ 2534 2536
+ 2537 5
= 2533 2538
imp 2539 83
imp 235 2540
imp 2541 83
imp 2542 83
imp 2528 2543
imp 2544 83
imp 2545 83
imp 234 2546
imp 2547 83
imp 2548 83
imp 373 2549
imp 2550 83
imp 2551 83
imp 363 2552
imp 2553 83
imp 2554 83
all 2555
imp 2556 83
imp 2557 83
all 2558
imp 2559 83
imp 2560 83
all 2561
imp 2562 83
imp 2563 83
all 2564
imp 2565 83
imp 2566 83
all 2567
imp 2568 83
imp 2569 83
all 2570
imp 2571 83
imp 2572 83
all 2573
imp 2574 83
imp 2575 83
all 2576
imp 2577 83
imp 352 2578
imp 336 2579
imp 2510 2580
all 2581
all 2582
all 2583
imp 2584 83
imp 2506 2585
imp 2586 83
imp 2587 83
imp 287 2588
imp 2589 83
imp 2590 83
all 2591
imp 2592 83
imp 2593 83
all 2594
imp 2595 83
+ 230 106
* 2597 2597
+ 2598 230
+ 356 2599
* 2600 2600
+ 2601 356
s 2602
+ 2603 1
s 1240
* 2605 5
s 2606
= 2604 2607
imp 2608 83
all 2609
imp 2610 83
* 1 2607
+ 2612 2602
= 17 2613
imp 2614 83
all 2615
imp 2616 83
imp 2617 83
imp 2611 2618
imp 2619 83
s 2006
= 257 2621
imp 2622 83
all 2623
imp 2624 83
imp 2625 2580
all 2626
all 2627
all 2628
imp 2629 83
imp 2620 2630
imp 2631 83
imp 2632 83
imp 287 2633
imp 2634 83
imp 2635 83
all 2636
imp 2637 83
imp 2638 83
all 2639
imp 2640 83
* 121 106
= 2642 0
* 364 903
+ 2644 1007
+ 1008 1010
* 2006 2646
+ 1042 1038
* 787 2648
+ 2647 2649
+ 2645 2650
+ 2651 106
* 300 903
* 364 895
+ 2653 2654
* 787 2646
* 2006 2648
+ 2656 2657
+ 2655 2658
+ 2659 121
= 2652 2660
* 364 317
+ 1022 2662
+ 2663 1497
+ 2664 17
= 1606 2665
imp 2666 83
imp 2364 2667
imp 2668 83
imp 2669 83
imp 2661 2670
imp 2671 83
imp 2672 83
imp 2643 2673
imp 2674 83
imp 2641 2675
imp 2596 2676
+ 895 770
* 2678 2678
+ 2679 895
+ 2680 975
* 2681 2681
+ 2682 2680
s 2683
+ 2684 1
s 903
* 2686 5
s 2687
= 2685 2688
imp 2689 83
all 2690
imp 2691 83
* 1 2688
+ 2693 2683
= 17 2694
imp 2695 83
all 2696
imp 2697 83
imp 2698 83
imp 2692 2699
imp 2700 83
v n16
= 257 2702
imp 2703 83
all 2704
imp 2705 83
* 300 797
+ 2707 2521
v n29
* 2709 824
* 2513 832
+ 2710 2711
+ 2708 2712
+ 2713 17
* 288 797
+ 2715 2511
* 2513 824
* 2709 832
+ 2717 2718
+ 2716 2719
+ 2720 106
= 2714 2721
* 230 797
+ 2723 2535
+ 796 2724
+ 2725 1
* 121 797
+ 2727 2530
+ 812 2728
+ 2729 5
= 2726 2730
imp 2731 83
imp 235 2732
imp 2733 83
imp 2734 83
imp 2722 2735
imp 2736 83
imp 2737 83
imp 234 2738
imp 2739 83
imp 2740 83
imp 373 2741
imp 2742 83
imp 2743 83
imp 363 2744
imp 2745 83
imp 2746 83
all 2747
imp 2748 83
imp 2749 83
all 2750
imp 2751 83
imp 2752 83
all 2753
imp 2754 83
imp 2755 83
all 2756
imp 2757 83
imp 2758 83
all 2759
imp 2760 83
imp 2761 83
all 2762
imp 2763 83
imp 2764 83
all 2765
imp 2766 83
imp 2767 83
all 2768
imp 2769 83
imp 352 2770
imp 336 2771
imp 2706 2772
all 2773
all 2774
all 2775
imp 2776 83
imp 2701 2777
imp 2778 83
imp 2779 83
imp 287 2780
imp 2781 83
imp 2782 83
all 2783
imp 2784 83
imp 2785 83
all 2786
imp 2787 83
+ 978 294
* 2789 2789
+ 2790 978
s 2791
+ 2792 1
s 2686
* 2794 5
s 2795
= 2793 2796
imp 2797 83
all 2798
imp 2799 83
* 1 2796
+ 2801 2791
= 17 2802
imp 2803 83
all 2804
imp 2805 83
imp 2806 83
imp 2800 2807
imp 2808 83
s 2702
= 257 2810
imp 2811 83
all 2812
imp 2813 83
imp 2814 2772
all 2815
all 2816
all 2817
imp 2818 83
imp 2809 2819
imp 2820 83
imp 2821 83
imp 287 2822
imp 2823 83
imp 2824 83
all 2825
imp 2826 83
imp 2827 83
all 2828
imp 2829 83
* 353 787
+ 2831 2644
* 2702 1009
* 2006 1023
+ 2833 2834
+ 2832 2835
+ 2836 121
* 364 787
* 353 903
+ 2838 2839
* 2006 1009
* 2702 1023
+ 2841 2842
+ 2840 2843
+ 2844 230
= 2837 2845
+ 1441 1302
+ 1442 1303
+ 2847 2848
+ 2849 1
* 353 770
+ 2654 2851
* 288 787
+ 2853 2653
+ 2852 2854
+ 2855 5
= 2850 2856
imp 2857 83
imp 235 2858
imp 2859 83
imp 2860 83
imp 2846 2861
imp 2862 83
imp 2863 83
imp 232 2864
imp 2865 83
imp 2830 2866
imp 2788 2867
all 2868
+ 903 895
* 2870 2870
+ 2871 903
+ 2872 2483
* 2873 2873
+ 2874 2872
s 2875
+ 2876 1
* 1072 5
s 2878
= 2877 2879
imp 2880 83
all 2881
imp 2882 83
* 1 2879
+ 2884 2875
= 17 2885
imp 2886 83
all 2887
imp 2888 83
imp 2889 83
imp 2883 2890
imp 2891 83
= 257 661
imp 2893 83
all 2894
imp 2895 83
* 300 2513
+ 2897 2715
v n30
* 2899 2531
* 2709 2536
+ 2900 2901
+ 2898 2902
+ 2903 17
* 288 2513
+ 2905 2707
* 2709 2531
* 2899 2536
+ 2907 2908
+ 2906 2909
+ 2910 106
= 2904 2911
* 230 2513
+ 2913 2727
+ 2512 2914
+ 2915 1
* 121 2513
+ 2917 2723
+ 2522 2918
+ 2919 5
= 2916 2920
imp 2921 83
imp 235 2922
imp 2923 83
imp 2924 83
imp 2912 2925
imp 2926 83
imp 2927 83
imp 234 2928
imp 2929 83
imp 2930 83
imp 373 2931
imp 2932 83
imp 2933 83
imp 363 2934
imp 2935 83
imp 2936 83
all 2937
imp 2938 83
imp 2939 83
all 2940
imp 2941 83
imp 2942 83
all 2943
imp 2944 83
imp 2945 83
all 2946
imp 2947 83
imp 2948 83
all 2949
imp 2950 83
imp 2951 83
all 2952
imp 2953 83
imp 2954 83
all 2955
imp 2956 83
imp 2957 83
all 2958
imp 2959 83
imp 352 2960
imp 336 2961
imp 2896 2962
all 2963
all 2964
all 2965
imp 2966 83
imp 2892 2967
imp 2968 83
imp 2969 83
imp 287 2970
imp 2971 83
imp 2972 83
all 2973
imp 2974 83
imp 2975 83
all 2976
imp 2977 83
+ 353 230
* 2979 2979
+ 2980 353
+ 2981 294
* 2982 2982
+ 2983 2981
s 2984
+ 2985 1
s 1072
* 2987 5
s 2988
= 2986 2989
imp 2990 83
all 2991
imp 2992 83
* 1 2989
+ 2994 2984
= 17 2995
imp 2996 83
all 2997
imp 2998 83
imp 2999 83
imp 2993 3000
imp 3001 83
s 661
= 257 3003
imp 3004 83
all 3005
imp 3006 83
imp 3007 2962
all 3008
all 3009
all 3010
imp 3011 83
imp 3002 3012
imp 3013 83
imp 3014 83
imp 287 3015
imp 3016 83
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
all 3021
imp 3022 83
* 288 17
= 3024 0
* 317 2006
+ 3026 2831
* 661 2645
* 2702 2655
+ 3028 3029
+ 3027 3030
+ 3031 17
* 353 2006
* 317 787
+ 3033 3034
* 2702 2645
* 661 2655
+ 3036 3037
+ 3035 3038
+ 3039 288
= 3032 3040
+ 2106 1441
+ 2007 1442
+ 3042 3043
+ 3044 1
* 317 895
+ 2839 3046
* 300 2006
+ 3048 2838
+ 3047 3049
+ 3050 5
= 3045 3051
imp 3052 83
imp 235 3053
imp 3054 83
imp 3055 83
imp 3041 3056
imp 3057 83
imp 3058 83
imp 3025 3059
imp 3060 83
imp 3023 3061
imp 2978 3062
all 3063
all 3064
+ 787 903
* 3066 3066
+ 3067 787
+ 3068 2680
* 3069 3069
+ 3070 3068
s 3071
+ 3072 1
* 2621 5
s 3074
= 3073 3075
imp 3076 83
all 3077
imp 3078 83
* 1 3075
+ 3080 3071
= 17 3081
imp 3082 83
all 3083
imp 3084 83
imp 3085 83
imp 3079 3086
imp 3087 83
= 257 382
imp 3089 83
all 3090
imp 3091 83
* 300 2709
+ 3093 2905
v n31
* 3095 2724
* 2899 2728
+ 3096 3097
+ 3094 3098
+ 3099 17
* 288 2709
+ 3101 2897
* 2899 2724
* 3095 2728
+ 3103 3104
+ 3102 3105
+ 3106 106
= 3100 3107
* 230 2709
+ 3109 2917
+ 2708 3110
+ 3111 1
* 121 2709
+ 3113 2913
+ 2716 3114
+ 3115 5
= 3112 3116
imp 3117 83
imp 235 3118
imp 3119 83
imp 3120 83
imp 3108 3121
imp 3122 83
imp 3123 83
imp 234 3124
imp 3125 83
imp 3126 83
imp 373 3127
imp 3128 83
imp 3129 83
imp 363 3130
imp 3131 83
imp 3132 83
all 3133
imp 3134 83
imp 3135 83
all 3136
imp 3137 83
imp 3138 83
all 3139
imp 3140 83
imp 3141 83
all 3142
imp 3143 83
imp 3144 83
all 3145
imp 3146 83
imp 3147 83
all 3148
imp 3149 83
imp 3150 83
all 3151
imp 3152 83
imp 3153 83
all 3154
imp 3155 83
imp 352 3156
imp 336 3157
imp 3092 3158
all 3159
all 3160
all 3161
imp 3162 83
imp 3088 3163
imp 3164 83
imp 3165 83
imp 287 3166
imp 3167 83
imp 3168 83
all 3169
imp 3170 83
imp 3171 83
all 3172
imp 3173 83
s 2621
* 3175 5
s 3176
= 299 3177
imp 3178 83
all 3179
imp 3180 83
* 1 3177
+ 3182 297
= 17 3183
imp 3184 83
all 3185
imp 3186 83
imp 3187 83
imp 3181 3188
imp 3189 83
s 382
= 257 3191
imp 3192 83
all 3193
imp 3194 83
imp 3195 3158
all 3196
all 3197
all 3198
imp 3199 83
imp 3190 3200
imp 3201 83
imp 3202 83
imp 287 3203
imp 3204 83
imp 3205 83
all 3206
imp 3207 83
imp 3208 83
all 3209
imp 3210 83
* 770 2702
+ 3212 3026
* 382 2832
* 661 2840
+ 3214 3215
+ 3213 3216
+ 3217 17
* 317 2702
* 770 2006
+ 3219 3220
* 661 2832
* 382 2840
+ 3222 3223
+ 3221 3224
+ 3225 106
= 3218 3226
* 770 787
+ 3228 2106
* 353 2702
+ 3230 2007
+ 3229 3231
+ 3232 1
* 770 903
+ 3034 3234
* 364 2702
+ 3236 3033
+ 3235 3237
+ 3238 5
= 3233 3239
imp 3240 83
imp 235 3241
imp 3242 83
imp 3243 83
imp 3227 3244
imp 3245 83
imp 3246 83
imp 234 3247
imp 3248 83
imp 3211 3249
imp 3174 3250
all 3251
all 3252
all 3253
+ 2006 787
* 3255 3255
+ 3256 2006
+ 903 300
* 3258 3258
+ 3259 903
+ 3257 3260
* 3261 3261
+ 3262 3257
s 3263
+ 3264 1
* 2810 5
s 3266
= 3265 3267
imp 3268 83
all 3269
imp 3270 83
* 1 3267
+ 3272 3263
= 17 3273
imp 3274 83
all 3275
imp 3276 83
imp 3277 83
imp 3271 3278
imp 3279 83
= 257 380
imp 3281 83
all 3282
imp 3283 83
* 300 2899
+ 3285 3101
v n32
* 3287 2914
* 3095 2918
+ 3288 3289
+ 3286 3290
+ 3291 17
* 288 2899
+ 3293 3093
* 3095 2914
* 3287 2918
+ 3295 3296
+ 3294 3297
+ 3298 106
= 3292 3299
* 230 2899
+ 3301 3113
+ 2898 3302
+ 3303 1
* 121 2899
+ 3305 3109
+ 2906 3306
+ 3307 5
= 3304 3308
imp 3309 83
imp 235 3310
imp 3311 83
imp 3312 83
imp 3300 3313
imp 3314 83
imp 3315 83
imp 234 3316
imp 3317 83
imp 3318 83
imp 373 3319
imp 3320 83
imp 3321 83
imp 363 3322
imp 3323 83
imp 3324 83
all 3325
imp 3326 83
imp 3327 83
all 3328
imp 3329 83
imp 3330 83
all 3331
imp 3332 83
imp 3333 83
all 3334
imp 3335 83
imp 3336 83
all 3337
imp 3338 83
imp 3339 83
all 3340
imp 3341 83
imp 3342 83
all 3343
imp 3344 83
imp 3345 83
all 3346
imp 3347 83
imp 352 3348
imp 336 3349
imp 3284 3350
all 3351
all 3352
all 3353
imp 3354 83
imp 3280 3355
imp 3356 83
imp 3357 83
imp 287 3358
imp 3359 83
imp 3360 83
all 3361
imp 3362 83
imp 3363 83
all 3364
imp 3365 83
s 2810
* 3367 5
s 3368
= 299 3369
imp 3370 83
all 3371
imp 3372 83
* 1 3369
+ 3374 297
= 17 3375
imp 3376 83
all 3377
imp 3378 83
imp 3379 83
imp 3373 3380
imp 3381 83
s 380
= 257 3383
imp 3384 83
all 3385
imp 3386 83
imp 3387 3350
all 3388
all 3389
all 3390
imp 3391 83
imp 3382 3392
imp 3393 83
imp 3394 83
imp 287 3395
imp 3396 83
imp 3397 83
all 3398
imp 3399 83
imp 3400 83
all 3401
imp 3402 83
* 895 661
+ 3404 3212
* 121 787
+ 3026 3406
* 380 3407
* 121 2006
+ 3409 3034
* 382 3410
+ 3408 3411
+ 3405 3412
+ 3413 17
* 770 661
* 895 2702
+ 3415 3416
* 382 3407
* 380 3410
+ 3418 3419
+ 3417 3420
+ 3421 106
= 3414 3422
* 895 2006
+ 3424 3228
* 317 661
* 121 2702
+ 3426 3427
+ 3425 3428
+ 3429 1
* 895 787
+ 3220 3431
+ 662 3219
+ 3432 3433
+ 3434 5
= 3430 3435
imp 3436 83
imp 235 3437
imp 3438 83
imp 3439 83
imp 3423 3440
imp 3441 83
imp 3442 83
imp 234 3443
imp 3444 83
imp 3403 3445
imp 3366 3446
all 3447
all 3448
all 3449
all 3450
+ 2702 2006
* 3452 3452
+ 3453 2702
+ 3454 978
* 3455 3455
+ 3456 3454
s 3457
+ 3458 1
* 3003 5
s 3460
= 3459 3461
imp 3462 83
all 3463
imp 3464 83
* 1 3461
+ 3466 3457
= 17 3467
imp 3468 83
all 3469
imp 3470 83
imp 3471 83
imp 3465 3472
imp 3473 83
= 257 376
imp 3475 83
all 3476
imp 3477 83
* 300 3095
+ 3479 3293
v n33
* 3481 3110
* 3287 3114
+ 3482 3483
+ 3480 3484
+ 3485 17
* 288 3095
+ 3487 3285
* 3287 3110
* 3481 3114
+ 3489 3490
+ 3488 3491
+ 3492 106
= 3486 3493
* 230 3095
+ 3495 3305
+ 3094 3496
+ 3497 1
* 121 3095
+ 3499 3301
+ 3102 3500
+ 3501 5
= 3498 3502
imp 3503 83
imp 235 3504
imp 3505 83
imp 3506 83
imp 3494 3507
imp 3508 83
imp 3509 83
imp 234 3510
imp 3511 83
imp 3512 83
imp 373 3513
imp 3514 83
imp 3515 83
imp 363 3516
imp 3517 83
imp 3518 83
all 3519
imp 3520 83
imp 3521 83
all 3522
imp 3523 83
imp 3524 83
all 3525
imp 3526 83
imp 3527 83
all 3528
imp 3529 83
imp 3530 83
all 3531
imp 3532 83
imp 3533 83
all 3534
imp 3535 83
imp 3536 83
all 3537
imp 3538 83
imp 3539 83
all 3540
imp 3541 83
imp 352 3542
imp 336 3543
imp 3478 3544
all 3545
all 3546
all 3547
imp 3548 83
imp 3474 3549
imp 3550 83
imp 3551 83
imp 287 3552
imp 3553 83
imp 3554 83
all 3555
imp 3556 83
imp 3557 83
all 3558
imp 3559 83
s 3003
* 3561 5
s 3562
= 299 3563
imp 3564 83
all 3565
imp 3566 83
* 1 3563
+ 3568 297
= 17 3569
imp 3570 83
all 3571
imp 3572 83
imp 3573 83
imp 3567 3574
imp 3575 83
s 376
= 257 3577
imp 3578 83
all 3579
imp 3580 83
imp 3581 3544
all 3582
all 3583
all 3584
imp 3585 83
imp 3576 3586
imp 3587 83
imp 3588 83
imp 287 3589
imp 3590 83
imp 3591 83
all 3592
imp 3593 83
imp 3594 83
all 3595
imp 3596 83
* 903 382
+ 3598 3404
* 230 2702
+ 3600 3409
* 376 3601
* 230 2006
+ 3427 3603
* 380 3604
+ 3602 3605
+ 3599 3606
+ 3607 17
* 895 382
* 903 661
+ 3609 3610
* 380 3601
* 376 3604
+ 3612 3613
+ 3611 3614
+ 3615 106
= 3608 3616
* 903 2702
+ 3618 3424
+ 3619 663
+ 3620 1
* 903 2006
+ 3416 3622
+ 3623 666
+ 3624 5
= 3621 3625
imp 3626 83
imp 235 3627
imp 3628 83
imp 3629 83
imp 3617 3630
imp 3631 83
imp 3632 83
imp 234 3633
imp 3634 83
imp 3597 3635
imp 3560 3636
all 3637
all 3638
all 3639
all 3640
all 3641
+ 661 353
* 3643 3643
+ 3644 661
+ 3645 978
* 3646 3646
+ 3647 3645
s 3648
+ 3649 1
* 3191 5
s 3651
= 3650 3652
imp 3653 83
all 3654
imp 3655 83
* 1 3652
+ 3657 3648
= 17 3658
imp 3659 83
all 3660
imp 3661 83
imp 3662 83
imp 3656 3663
imp 3664 83
= 257 374
imp 3666 83
all 3667
imp 3668 83
* 300 3287
+ 3670 3487
v n34
* 3672 3302
* 3481 3306
+ 3673 3674
+ 3671 3675
+ 3676 17
* 288 3287
+ 3678 3479
* 3481 3302
* 3672 3306
+ 3680 3681
+ 3679 3682
+ 3683 106
= 3677 3684
* 230 3287
+ 3686 3499
+ 3286 3687
+ 3688 1
* 121 3287
+ 3690 3495
+ 3294 3691
+ 3692 5
= 3689 3693
imp 3694 83
imp 235 3695
imp 3696 83
imp 3697 83
imp 3685 3698
imp 3699 83
imp 3700 83
imp 234 3701
imp 3702 83
imp 3703 83
imp 373 3704
imp 3705 83
imp 3706 83
imp 363 3707
imp 3708 83
imp 3709 83
all 3710
imp 3711 83
imp 3712 83
all 3713
imp 3714 83
imp 3715 83
all 3716
imp 3717 83
imp 3718 83
all 3719
imp 3720 83
imp 3721 83
all 3722
imp 3723 83
imp 3724 83
all 3725
imp 3726 83
imp 3727 83
all 3728
imp 3729 83
imp 3730 83
all 3731
imp 3732 83
imp 352 3733
imp 336 3734
imp 3669 3735
all 3736
all 3737
all 3738
imp 3739 83
imp 3665 3740
imp 3741 83
imp 3742 83
imp 287 3743
imp 3744 83
imp 3745 83
all 3746
imp 3747 83
imp 3748 83
all 3749
imp 3750 83
s 3191
* 3752 5
s 3753
= 299 3754
imp 3755 83
all 3756
imp 3757 83
* 1 3754
+ 3759 297
= 17 3760
imp 3761 83
all 3762
imp 3763 83
imp 3764 83
imp 3758 3765
imp 3766 83
s 374
= 257 3768
imp 3769 83
all 3770
imp 3771 83
imp 3772 3735
all 3773
all 3774
all 3775
imp 3776 83
imp 3767 3777
imp 3778 83
imp 3779 83
imp 287 3780
imp 3781 83
imp 3782 83
all 3783
imp 3784 83
imp 3785 83
all 3786
imp 3787 83
* 787 380
+ 3789 404
+ 665 3427
* 374 3791
+ 662 3600
* 376 3793
+ 3792 3794
+ 3790 3795
+ 3796 17
* 787 382
+ 411 3798
* 376 3791
* 374 3793
+ 3800 3801
+ 3799 3802
+ 3803 106
= 3797 3804
* 787 661
* 288 2702
+ 3806 3807
+ 3808 384
+ 3809 1
* 787 2702
+ 678 3811
+ 3812 389
+ 3813 5
= 3810 3814
imp 3815 83
imp 235 3816
imp 3817 83
imp 3818 83
imp 3805 3819
imp 3820 83
imp 3821 83
imp 234 3822
imp 3823 83
imp 3788 3824
imp 3751 3825
all 3826
all 3827
all 3828
all 3829
all 3830
all 3831
* 3383 5
s 3833
= 983 3834
imp 3835 83
all 3836
imp 3837 83
* 1 3834
+ 3839 981
= 17 3840
imp 3841 83
all 3842
imp 3843 83
imp 3844 83
imp 3838 3845
imp 3846 83
= 257 386
imp 3848 83
all 3849
imp 3850 83
* 300 3481
+ 3852 3678
v n35
* 3854 3496
* 3672 3500
+ 3855 3856
+ 3853 3857
+ 3858 17
* 288 3481
+ 3860 3670
* 3672 3496
* 3854 3500
+ 3862 3863
+ 3861 3864
+ 3865 106
= 3859 3866
* 230 3481
+ 3868 3690
+ 3480 3869
+ 3870 1
* 121 3481
+ 3872 3686
+ 3488 3873
+ 3874 5
= 3871 3875
imp 3876 83
imp 235 3877
imp 3878 83
imp 3879 83
imp 3867 3880
imp 3881 83
imp 3882 83
imp 234 3883
imp 3884 83
imp 3885 83
imp 373 3886
imp 3887 83
imp 3888 83
imp 363 3889
imp 3890 83
imp 3891 83
all 3892
imp 3893 83
imp 3894 83
all 3895
imp 3896 83
imp 3897 83
all 3898
imp 3899 83
imp 3900 83
all 3901
imp 3902 83
imp 3903 83
all 3904
imp 3905 83
imp 3906 83
all 3907
imp 3908 83
imp 3909 83
all 3910
imp 3911 83
imp 3912 83
all 3913
imp 3914 83
imp 352 3915
imp 336 3916
imp 3851 3917
all 3918
all 3919
all 3920
imp 3921 83
imp 3847 3922
imp 3923 83
imp 3924 83
imp 287 3925
imp 3926 83
imp 3927 83
all 3928
imp 3929 83
imp 3930 83
all 3931
imp 3932 83
s 3383
* 3934 5
s 3935
= 299 3936
imp 3937 83
all 3938
imp 3939 83
* 1 3936
+ 3941 297
= 17 3942
imp 3943 83
all 3944
imp 3945 83
imp 3946 83
imp 3940 3947
imp 3948 83
s 386
= 257 3950
imp 3951 83
all 3952
imp 3953 83
imp 3954 3917
all 3955
all 3956
all 3957
imp 3958 83
imp 3949 3959
imp 3960 83
imp 3961 83
imp 287 3962
imp 3963 83
imp 3964 83
all 3965
imp 3966 83
imp 3967 83
all 3968
imp 3969 83
imp 3970 697
imp 3933 3971
all 3972
all 3973
all 3974
all 3975
all 3976
all 3977
all 3978
* 300 3672
+ 3980 3860
v n36
* 3982 3687
* 3854 3691
+ 3983 3984
+ 3981 3985
+ 3986 17
* 288 3672
+ 3988 3852
* 3854 3687
* 3982 3691
+ 3990 3991
+ 3989 3992
+ 3993 106
= 3987 3994
* 230 3672
+ 3996 3872
+ 3671 3997
+ 3998 1
* 121 3672
+ 4000 3868
+ 3679 4001
+ 4002 5
= 3999 4003
imp 4004 83
imp 235 4005
imp 4006 83
imp 4007 83
imp 3995 4008
imp 4009 83
imp 4010 83
imp 234 4011
imp 4012 83
imp 4013 83
imp 373 4014
imp 4015 83
imp 4016 83
imp 363 4017
imp 4018 83
imp 4019 83
all 4020
imp 4021 83
imp 4022 83
all 4023
imp 4024 83
imp 4025 83
all 4026
imp 4027 83
imp 4028 83
all 4029
imp 4030 83
imp 4031 83
all 4032
imp 4033 83
imp 4034 83
all 4035
imp 4036 83
imp 4037 83
all 4038
imp 4039 83
imp 4040 83
all 4041
imp 4042 83
imp 352 4043
imp 336 4044
imp 791 4045
all 4046
all 4047
all 4048
imp 4049 83
imp 995 4050
imp 4051 83
imp 4052 83
imp 287 4053
imp 4054 83
imp 4055 83
all 4056
imp 4057 83
imp 4058 83
all 4059
imp 4060 83
imp 1076 4045
all 4062
all 4063
all 4064
imp 4065 83
imp 1071 4066
imp 4067 83
imp 4068 83
imp 287 4069
imp 4070 83
imp 4071 83
all 4072
imp 4073 83
imp 4074 83
all 4075
imp 4076 83
imp 4077 428
imp 4061 4078
all 4079
all 4080
all 4081
all 4082
all 4083
all 4084
all 4085
all 4086
* 300 3854
+ 4088 3988
v n37
+ 3868 799
* 4090 4091
+ 3872 804
* 3982 4093
+ 4092 4094
+ 4089 4095
+ 4096 17
* 288 3854
+ 4098 3980
* 3982 4091
* 4090 4093
+ 4100 4101
+ 4099 4102
+ 4103 106
= 4097 4104
+ 3852 820
* 230 3854
+ 4107 4000
+ 4106 4108
+ 4109 1
+ 3860 828
* 121 3854
+ 4112 3996
+ 4111 4113
+ 4114 5
= 4110 4115
imp 4116 83
imp 235 4117
imp 4118 83
imp 4119 83
imp 4105 4120
imp 4121 83
imp 4122 83
imp 234 4123
imp 4124 83
imp 4125 83
imp 373 4126
imp 4127 83
imp 4128 83
imp 363 4129
imp 4130 83
imp 4131 83
all 4132
imp 4133 83
imp 4134 83
all 4135
imp 4136 83
imp 4137 83
all 4138
imp 4139 83
imp 4140 83
all 4141
imp 4142 83
imp 4143 83
all 4144
imp 4145 83
imp 4146 83
all 4147
imp 4148 83
imp 4149 83
all 4150
imp 4151 83
imp 4152 83
all 4153
imp 4154 83
imp 352 4155
imp 336 4156
imp 791 4157
all 4158
all 4159
all 4160
imp 4161 83
imp 995 4162
imp 4163 83
imp 4164 83
imp 287 4165
imp 4166 83
imp 4167 83
all 4168
imp 4169 83
imp 4170 83
all 4171
imp 4172 83
imp 1076 4157
all 4174
all 4175
all 4176
imp 4177 83
imp 1071 4178
imp 4179 83
imp 4180 83
imp 287 4181
imp 4182 83
imp 4183 83
all 4184
imp 4185 83
imp 4186 83
all 4187
imp 4188 83
+ 828 394
+ 415 1011
* 794 4191
+ 407 1015
* 379 4193
+ 4192 4194
+ 4190 4195
+ 4196 17
+ 820 375
* 379 4191
* 794 4193
+ 4199 4200
+ 4198 4201
+ 4202 106
= 4197 4203
+ 395 1031
+ 804 414
+ 4205 4206
+ 4207 1
+ 377 1039
+ 799 406
+ 4209 4210
+ 4211 5
= 4208 4212
imp 4213 83
imp 235 4214
imp 4215 83
imp 4216 83
imp 4204 4217
imp 4218 83
imp 4219 83
imp 234 4220
imp 4221 83
imp 4189 4222
imp 4173 4223
all 4224
all 4225
all 4226
all 4227
all 4228
all 4229
all 4230
all 4231
all 4232
* 300 3982
+ 4234 4098
v n38
* 4236 800
* 4090 805
+ 4237 4238
+ 4235 4239
+ 4240 17
* 288 3982
+ 4242 4088
* 4090 800
* 4236 805
+ 4244 4245
+ 4243 4246
+ 4247 106
= 4241 4248
* 230 3982
+ 4250 4112
+ 821 4251
+ 4252 1
* 121 3982
+ 4254 4107
+ 829 4255
+ 4256 5
= 4253 4257
imp 4258 83
imp 235 4259
imp 4260 83
imp 4261 83
imp 4249 4262
imp 4263 83
imp 4264 83
imp 234 4265
imp 4266 83
imp 4267 83
imp 373 4268
imp 4269 83
imp 4270 83
imp 363 4271
imp 4272 83
imp 4273 83
all 4274
imp 4275 83
imp 4276 83
all 4277
imp 4278 83
imp 4279 83
all 4280
imp 4281 83
imp 4282 83
all 4283
imp 4284 83
imp 4285 83
all 4286
imp 4287 83
imp 4288 83
all 4289
imp 4290 83
imp 4291 83
all 4292
imp 4293 83
imp 4294 83
all 4295
imp 4296 83
imp 352 4297
imp 336 4298
imp 791 4299
all 4300
all 4301
all 4302
imp 4303 83
imp 995 4304
imp 4305 83
imp 4306 83
imp 287 4307
imp 4308 83
imp 4309 83
all 4310
imp 4311 83
imp 4312 83
all 4313
imp 4314 83
imp 1076 4299
all 4316
all 4317
all 4318
imp 4319 83
imp 1071 4320
imp 4321 83
imp 4322 83
imp 287 4323
imp 4324 83
imp 4325 83
all 4326
imp 4327 83
imp 4328 83
all 4329
imp 4330 83
* 792 1012
* 794 1016
+ 4332 4333
+ 821 4334
+ 4335 17
* 794 1012
* 792 1016
+ 4337 4338
+ 829 4339
+ 4340 106
= 4336 4341
+ 1032 800
+ 4343 1
+ 1040 805
+ 4345 5
= 4344 4346
imp 4347 83
imp 235 4348
imp 4349 83
imp 4350 83
imp 4342 4351
imp 4352 83
imp 4353 83
imp 234 4354
imp 4355 83
imp 4331 4356
imp 4315 4357
all 4358
all 4359
all 4360
all 4361
all 4362
all 4363
all 4364
all 4365
all 4366
all 4367
* 300 4090
+ 4369 795
v n39
* 4371 800
+ 4372 4245
+ 4370 4373
+ 4374 17
* 288 4090
+ 4376 811
* 4371 805
+ 4237 4378
+ 4377 4379
+ 4380 106
= 4375 4381
* 230 4090
+ 4383 823
+ 821 4384
+ 4385 1
* 121 4090
+ 4387 831
+ 829 4388
+ 4389 5
= 4386 4390
imp 4391 83
imp 235 4392
imp 4393 83
imp 4394 83
imp 4382 4395
imp 4396 83
imp 4397 83
imp 234 4398
imp 4399 83
imp 4400 83
imp 373 4401
imp 4402 83
imp 4403 83
imp 363 4404
imp 4405 83
imp 4406 83
all 4407
imp 4408 83
imp 4409 83
all 4410
imp 4411 83
imp 4412 83
all 4413
imp 4414 83
imp 4415 83
all 4416
imp 4417 83
imp 4418 83
all 4419
imp 4420 83
imp 4421 83
all 4422
imp 4423 83
imp 4424 83
all 4425
imp 4426 83
imp 4427 83
all 4428
imp 4429 83
imp 352 4430
imp 336 4431
imp 791 4432
all 4433
all 4434
all 4435
imp 4436 83
imp 995 4437
imp 4438 83
imp 4439 83
imp 287 4440
imp 4441 83
imp 4442 83
all 4443
imp 4444 83
imp 4445 83
all 4446
imp 4447 83
imp 1076 4432
all 4449
all 4450
all 4451
imp 4452 83
imp 1071 4453
imp 4454 83
imp 4455 83
imp 287 4456
imp 4457 83
imp 4458 83
all 4459
imp 4460 83
imp 4461 83
all 4462
imp 4463 83
+ 811 1008
* 802 1012
+ 4466 4338
+ 4465 4467
+ 4468 17
+ 795 1022
* 802 1016
+ 4332 4471
+ 4470 4472
+ 4473 106
= 4469 4474
+ 831 1034
+ 1032 4476
+ 4477 1
+ 823 1042
+ 1040 4479
+ 4480 5
= 4478 4481
imp 4482 83
imp 235 4483
imp 4484 83
imp 4485 83
imp 4475 4486
imp 4487 83
imp 4488 83
imp 234 4489
imp 4490 83
imp 4464 4491
imp 4448 4492
all 4493
all 4494
all 4495
all 4496
all 4497
all 4498
all 4499
all 4500
all 4501
all 4502
all 4503
v n40
* 4505 800
+ 4506 4378
+ 796 4507
+ 4508 17
* 4505 805
+ 4372 4510
+ 812 4511
+ 4512 106
= 4509 4513
imp 4514 839
imp 4515 83
imp 4516 83
imp 234 4517
imp 4518 83
imp 4519 83
imp 373 4520
imp 4521 83
imp 4522 83
imp 363 4523
imp 4524 83
imp 4525 83
all 4526
imp 4527 83
imp 4528 83
all 4529
imp 4530 83
imp 4531 83
all 4532
imp 4533 83
imp 4534 83
all 4535
imp 4536 83
imp 4537 83
all 4538
imp 4539 83
imp 4540 83
all 4541
imp 4542 83
imp 4543 83
all 4544
imp 4545 83
imp 4546 83
all 4547
imp 4548 83
imp 352 4549
imp 336 4550
imp 791 4551
all 4552
all 4553
all 4554
imp 4555 83
imp 995 4556
imp 4557 83
imp 4558 83
imp 287 4559
imp 4560 83
imp 4561 83
all 4562
imp 4563 83
imp 4564 83
all 4565
imp 4566 83
imp 1076 4551
all 4568
all 4569
all 4570
imp 4571 83
imp 1071 4572
imp 4573 83
imp 4574 83
imp 287 4575
imp 4576 83
imp 4577 83
all 4578
imp 4579 83
imp 4580 83
all 4581
imp 4582 83
* 797 1012
+ 4584 4471
+ 1009 4585
+ 4586 17
* 797 1016
+ 4466 4588
+ 1023 4589
+ 4590 106
= 4587 4591
imp 4592 1050
imp 4593 83
imp 4594 83
imp 234 4595
imp 4596 83
imp 4583 4597
imp 4567 4598
all 4599
all 4600
all 4601
all 4602
all 4603
all 4604
all 4605
all 4606
all 4607
all 4608
all 4609
all 4610
v n41
* 4612 800
+ 4613 806
+ 796 4614
+ 4615 17
* 4612 805
+ 813 4617
+ 812 4618
+ 4619 106
= 4616 4620
imp 4621 839
imp 4622 83
imp 4623 83
imp 234 4624
imp 4625 83
imp 4626 83
imp 373 4627
imp 4628 83
imp 4629 83
imp 363 4630
imp 4631 83
imp 4632 83
all 4633
imp 4634 83
imp 4635 83
all 4636
imp 4637 83
imp 4638 83
all 4639
imp 4640 83
imp 4641 83
all 4642
imp 4643 83
imp 4644 83
all 4645
imp 4646 83
imp 4647 83
all 4648
imp 4649 83
imp 4650 83
all 4651
imp 4652 83
imp 4653 83
all 4654
imp 4655 83
imp 352 4656
imp 336 4657
imp 791 4658
all 4659
all 4660
all 4661
imp 4662 83
imp 995 4663
imp 4664 83
imp 4665 83
imp 287 4666
imp 4667 83
imp 4668 83
all 4669
imp 4670 83
imp 4671 83
all 4672
imp 4673 83
imp 1076 4658
all 4675
all 4676
all 4677
imp 4678 83
imp 1071 4679
imp 4680 83
imp 4681 83
imp 287 4682
imp 4683 83
imp 4684 83
all 4685
imp 4686 83
imp 4687 83
all 4688
imp 4689 83
* 2513 1012
+ 4691 1017
+ 1009 4692
+ 4693 17
* 2513 1016
+ 1024 4695
+ 1023 4696
+ 4697 106
= 4694 4698
imp 4699 1050
imp 4700 83
imp 4701 83
imp 234 4702
imp 4703 83
imp 4690 4704
imp 4674 4705
all 4706
all 4707
all 4708
all 4709
all 4710
all 4711
all 4712
all 4713
all 4714
all 4715
all 4716
all 4717
all 4718
mp 1190 1352 1352
spec 1174 787 4720
spec 4719 903 4721
spec 4611 895 4722
spec 4504 770 4723
spec 4368 317 4724
spec 4233 353 4725
spec 4087 364 4726
spec 3979 300 4727
spec 3832 288 4728
spec 3642 230 4729
spec 3451 121 4730
spec 3254 106 4731
spec 3065 17 4732
spec 2869 5 4733
spec 2677 1 4734
mp 1006 4735 1352
mp 1092 4736 1352
mp 1055 2480 4737
intro 4738
mp 1273 1352 1352
intro 4740
intro 4741
mp 1275 1352 4742
intro 4743
dne 4744
mp 1273 4739 4745
intro 4746
mp 232 1352 1352
intro 4748
intro 4749
mp 1275 1352 4750
intro 4751
dne 4752
mp 232 4747 4753
intro 4754
mp 1276 1352 1352
intro 4756
intro 4757
mp 1278 1352 4758
intro 4759
dne 4760
mp 1276 4755 4761
intro 4762
mp 894 1352 1352
intro 4764
intro 4765
mp 1278 1352 4766
intro 4767
dne 4768
mp 894 4763 4769
intro 4770
+ 353 106
* 4772 4772
+ 4773 353
+ 2483 4774
* 4775 4775
+ 4776 2483
s 4777
+ 4778 1
= 4779 2493
imp 4780 83
all 4781
imp 4782 83
+ 2498 4777
= 17 4784
imp 4785 83
all 4786
imp 4787 83
imp 4788 83
imp 4783 4789
imp 4790 83
imp 4791 2585
imp 4792 83
imp 4793 83
imp 287 4794
imp 4795 83
imp 4796 83
all 4797
imp 4798 83
imp 4799 83
all 4800
imp 4801 83
+ 560 240
* 787 4803
* 1 288
+ 4805 1516
* 2006 4806
+ 4804 4807
+ 559 4808
+ 4809 0
* 2006 4803
* 787 4806
+ 4811 4812
+ 571 4813
+ 4814 51
= 4810 4815
imp 4816 83
imp 2377 4817
imp 4818 83
imp 4819 83
imp 554 4820
imp 4821 83
imp 4802 4822
+ 2680 294
* 4824 4824
+ 4825 2680
s 4826
+ 4827 1
= 4828 2688
imp 4829 83
all 4830
imp 4831 83
+ 2693 4826
= 17 4833
imp 4834 83
all 4835
imp 4836 83
imp 4837 83
imp 4832 4838
imp 4839 83
imp 4840 2777
imp 4841 83
imp 4842 83
imp 287 4843
imp 4844 83
imp 4845 83
all 4846
imp 4847 83
imp 4848 83
all 4849
imp 4850 83
* 353 364
= 4852 0
* 353 353
+ 4854 557
* 2006 241
* 2702 243
+ 4856 4857
+ 4855 4858
+ 4859 0
* 364 353
+ 4861 4852
* 2702 241
* 2006 243
+ 4863 4864
+ 4862 4865
+ 4866 51
= 4860 4867
imp 4868 83
imp 235 4869
imp 4870 83
imp 4871 83
imp 4853 4872
imp 4873 83
imp 4851 4874
all 4875
+ 903 230
* 4877 4877
+ 4878 903
+ 4879 294
* 4880 4880
+ 4881 4879
s 4882
+ 4883 1
= 4884 2879
imp 4885 83
all 4886
imp 4887 83
+ 2884 4882
= 17 4889
imp 4890 83
all 4891
imp 4892 83
imp 4893 83
imp 4888 4894
imp 4895 83
imp 4896 2967
imp 4897 83
imp 4898 83
imp 287 4899
imp 4900 83
imp 4901 83
all 4902
imp 4903 83
imp 4904 83
all 4905
imp 4906 83
* 317 17
= 4908 0
* 317 317
+ 4910 237
* 661 243
+ 4863 4912
+ 4911 4913
+ 4914 0
+ 928 4908
* 661 241
+ 4917 4857
+ 4916 4918
+ 4919 51
= 4915 4920
imp 4921 83
imp 235 4922
imp 4923 83
imp 4924 83
imp 4909 4925
imp 4926 83
imp 4907 4927
all 4928
all 4929
= 299 3075
imp 4931 83
all 4932
imp 4933 83
+ 3080 297
= 17 4935
imp 4936 83
all 4937
imp 4938 83
imp 4939 83
imp 4934 4940
imp 4941 83
imp 4942 3163
imp 4943 83
imp 4944 83
imp 287 4945
imp 4946 83
imp 4947 83
all 4948
imp 4949 83
imp 4950 83
all 4951
imp 4952 83
* 382 243
+ 4917 4954
+ 238 4955
+ 4956 0
* 382 241
+ 4958 4912
+ 249 4959
+ 4960 51
= 4957 4961
imp 4962 83
imp 235 4963
imp 4964 83
imp 4965 83
imp 234 4966
imp 4967 83
imp 4953 4968
all 4969
all 4970
all 4971
imp 321 3350
all 4973
all 4974
all 4975
imp 4976 83
imp 316 4977
imp 4978 83
imp 4979 83
imp 287 4980
imp 4981 83
imp 4982 83
all 4983
imp 4984 83
imp 4985 83
all 4986
imp 4987 83
* 380 243
+ 4958 4989
+ 238 4990
+ 4991 0
* 380 241
+ 4993 4954
+ 249 4994
+ 4995 51
= 4992 4996
imp 4997 83
imp 235 4998
imp 4999 83
imp 5000 83
imp 234 5001
imp 5002 83
imp 4988 5003
all 5004
all 5005
all 5006
all 5007
* 895 895
* 770 770
+ 5009 5010
+ 4910 4854
* 903 5012
* 353 317
+ 5014 551
* 787 5015
+ 5013 5016
+ 5011 5017
+ 5018 0
* 770 895
+ 5020 2417
* 787 5012
* 903 5015
+ 5022 5023
+ 5021 5024
+ 5025 51
= 5019 5026
* 787 903
= 5028 0
* 2006 787
= 5030 0
* 903 895
= 5032 0
* 903 903
+ 5034 5009
+ 5010 240
* 787 5036
+ 924 2403
* 2006 5038
+ 5037 5039
+ 5035 5040
+ 5041 0
* 895 903
+ 5043 5032
* 2006 5036
* 787 5038
+ 5045 5046
+ 5044 5047
+ 5048 51
= 5042 5049
+ 3109 383
* 3481 5051
+ 3113 388
* 3287 5053
+ 5052 5054
+ 3480 5055
+ 5056 17
* 3287 5051
* 3481 5053
+ 5058 5059
+ 3488 5060
+ 5061 106
= 5057 5062
+ 3093 404
+ 5064 3496
+ 5065 1
+ 3101 412
+ 5067 3500
+ 5068 5
= 5066 5069
imp 5070 83
imp 235 5071
imp 5072 83
imp 5073 83
imp 5063 5074
imp 5075 83
imp 5076 83
imp 234 5077
imp 5078 83
imp 5079 83
imp 373 5080
imp 5081 83
imp 5082 83
imp 363 5083
imp 5084 83
imp 5085 83
all 5086
imp 5087 83
imp 5088 83
all 5089
imp 5090 83
imp 5091 83
all 5092
imp 5093 83
imp 5094 83
all 5095
imp 5096 83
imp 5097 83
all 5098
imp 5099 83
imp 5100 83
all 5101
imp 5102 83
imp 5103 83
all 5104
imp 5105 83
imp 5106 83
all 5107
imp 5108 83
imp 352 5109
imp 336 5110
imp 321 5111
all 5112
all 5113
all 5114
imp 5115 83
imp 316 5116
imp 5117 83
imp 5118 83
imp 287 5119
imp 5120 83
imp 5121 83
all 5122
imp 5123 83
imp 5124 83
all 5125
imp 5126 83
* 376 243
+ 4993 5128
+ 238 5129
+ 5130 0
* 376 241
+ 5132 4989
+ 249 5133
+ 5134 51
= 5131 5135
imp 5136 83
imp 235 5137
imp 5138 83
imp 5139 83
imp 234 5140
imp 5141 83
imp 5127 5142
all 5143
all 5144
all 5145
all 5146
all 5147
imp 5050 5148
imp 2404 5149
imp 5033 5150
imp 5031 5151
* 2702 2006
= 5153 0
* 787 787
+ 5155 5034
+ 5156 4858
+ 5157 0
* 903 787
+ 5159 5028
+ 5160 4865
+ 5161 51
= 5158 5162
* 3672 384
* 3481 389
+ 5164 5165
+ 3671 5166
+ 5167 17
* 3481 384
* 3672 389
+ 5169 5170
+ 3679 5171
+ 5172 106
= 5168 5173
+ 405 3687
+ 5175 1
+ 413 3691
+ 5177 5
= 5176 5178
imp 5179 83
imp 235 5180
imp 5181 83
imp 5182 83
imp 5174 5183
imp 5184 83
imp 5185 83
imp 234 5186
imp 5187 83
imp 5188 83
imp 373 5189
imp 5190 83
imp 5191 83
imp 363 5192
imp 5193 83
imp 5194 83
all 5195
imp 5196 83
imp 5197 83
all 5198
imp 5199 83
imp 5200 83
all 5201
imp 5202 83
imp 5203 83
all 5204
imp 5205 83
imp 5206 83
all 5207
imp 5208 83
imp 5209 83
all 5210
imp 5211 83
imp 5212 83
all 5213
imp 5214 83
imp 5215 83
all 5216
imp 5217 83
imp 352 5218
imp 336 5219
imp 321 5220
all 5221
all 5222
all 5223
imp 5224 83
imp 316 5225
imp 5226 83
imp 5227 83
imp 287 5228
imp 5229 83
imp 5230 83
all 5231
imp 5232 83
imp 5233 83
all 5234
imp 5235 83
* 374 243
+ 5132 5237
+ 238 5238
+ 5239 0
* 374 241
+ 5241 5128
+ 249 5242
+ 5243 51
= 5240 5244
imp 5245 83
imp 235 5246
imp 5247 83
imp 5248 83
imp 234 5249
imp 5250 83
imp 5236 5251
all 5252
all 5253
all 5254
all 5255
all 5256
imp 5163 5257
imp 235 5258
imp 5029 5259
imp 5154 5260
all 5261
* 661 2702
= 5263 0
* 2006 17
= 5265 0
* 2006 2006
+ 5267 237
+ 5268 4913
+ 5269 0
* 17 2006
+ 5271 5265
+ 5272 4918
+ 5273 51
= 5270 5274
+ 3852 377
* 3854 384
+ 5277 5170
+ 5276 5278
+ 5279 17
+ 3860 395
* 3854 389
+ 5164 5282
+ 5281 5283
+ 5284 106
= 5280 5285
+ 3868 407
+ 405 5287
+ 5288 1
+ 3872 415
+ 413 5290
+ 5291 5
= 5289 5292
imp 5293 83
imp 235 5294
imp 5295 83
imp 5296 83
imp 5286 5297
imp 5298 83
imp 5299 83
imp 234 5300
imp 5301 83
imp 5302 83
imp 373 5303
imp 5304 83
imp 5305 83
imp 363 5306
imp 5307 83
imp 5308 83
all 5309
imp 5310 83
imp 5311 83
all 5312
imp 5313 83
imp 5314 83
all 5315
imp 5316 83
imp 5317 83
all 5318
imp 5319 83
imp 5320 83
all 5321
imp 5322 83
imp 5323 83
all 5324
imp 5325 83
imp 5326 83
all 5327
imp 5328 83
imp 5329 83
all 5330
imp 5331 83
imp 352 5332
imp 336 5333
imp 321 5334
all 5335
all 5336
all 5337
imp 5338 83
imp 316 5339
imp 5340 83
imp 5341 83
imp 287 5342
imp 5343 83
imp 5344 83
all 5345
imp 5346 83
imp 5347 83
all 5348
imp 5349 83
* 386 243
+ 5241 5351
+ 238 5352
+ 5353 0
* 386 241
+ 5355 5237
+ 249 5356
+ 5357 51
= 5354 5358
imp 5359 83
imp 235 5360
imp 5361 83
imp 5362 83
imp 234 5363
imp 5364 83
imp 5350 5365
all 5366
all 5367
all 5368
all 5369
all 5370
imp 5275 5371
imp 235 5372
imp 5266 5373
imp 5264 5374
all 5375
all 5376
* 382 661
= 5378 0
* 3982 384
+ 5380 5282
+ 378 5381
+ 5382 17
* 3982 389
+ 5277 5384
+ 396 5385
+ 5386 106
= 5383 5387
imp 5388 423
imp 5389 83
imp 5390 83
imp 234 5391
imp 5392 83
imp 5393 83
imp 373 5394
imp 5395 83
imp 5396 83
imp 363 5397
imp 5398 83
imp 5399 83
all 5400
imp 5401 83
imp 5402 83
all 5403
imp 5404 83
imp 5405 83
all 5406
imp 5407 83
imp 5408 83
all 5409
imp 5410 83
imp 5411 83
all 5412
imp 5413 83
imp 5414 83
all 5415
imp 5416 83
imp 5417 83
all 5418
imp 5419 83
imp 5420 83
all 5421
imp 5422 83
imp 352 5423
imp 336 5424
imp 321 5425
all 5426
all 5427
all 5428
imp 5429 83
imp 316 5430
imp 5431 83
imp 5432 83
imp 287 5433
imp 5434 83
imp 5435 83
all 5436
imp 5437 83
imp 5438 83
all 5439
imp 5440 83
* 379 243
+ 5355 5442
+ 238 5443
+ 5444 0
* 379 241
+ 5446 5351
+ 249 5447
+ 5448 51
= 5445 5449
imp 5450 83
imp 235 5451
imp 5452 83
imp 5453 83
imp 234 5454
imp 5455 83
imp 5441 5456
all 5457
all 5458
all 5459
all 5460
all 5461
imp 4962 5462
imp 235 5463
imp 234 5464
imp 5379 5465
all 5466
all 5467
all 5468
* 380 121
= 5470 0
+ 242 4989
+ 238 5472
+ 5473 0
+ 4993 251
+ 249 5475
+ 5476 51
= 5474 5477
* 4090 384
+ 5479 390
+ 378 5480
+ 5481 17
* 4090 389
+ 397 5483
+ 396 5484
+ 5485 106
= 5482 5486
imp 5487 423
imp 5488 83
imp 5489 83
imp 234 5490
imp 5491 83
imp 5492 83
imp 373 5493
imp 5494 83
imp 5495 83
imp 363 5496
imp 5497 83
imp 5498 83
all 5499
imp 5500 83
imp 5501 83
all 5502
imp 5503 83
imp 5504 83
all 5505
imp 5506 83
imp 5507 83
all 5508
imp 5509 83
imp 5510 83
all 5511
imp 5512 83
imp 5513 83
all 5514
imp 5515 83
imp 5516 83
all 5517
imp 5518 83
imp 5519 83
all 5520
imp 5521 83
imp 352 5522
imp 336 5523
imp 321 5524
all 5525
all 5526
all 5527
imp 5528 83
imp 316 5529
imp 5530 83
imp 5531 83
imp 287 5532
imp 5533 83
imp 5534 83
all 5535
imp 5536 83
imp 5537 83
all 5538
imp 5539 83
* 794 243
+ 610 5541
+ 238 5542
+ 5543 0
* 794 241
+ 5545 616
+ 249 5546
+ 5547 51
= 5544 5548
imp 5549 83
imp 235 5550
imp 5551 83
imp 5552 83
imp 234 5553
imp 5554 83
imp 5540 5555
all 5556
all 5557
all 5558
all 5559
all 5560
imp 5478 5561
imp 235 5562
imp 234 5563
imp 5471 5564
all 5565
all 5566
all 5567
all 5568
mp 642 1352 1352
spec 641 787 5570
spec 5569 903 5571
spec 5469 895 5572
spec 5377 770 5573
spec 5262 317 5574
spec 5152 353 5575
mp 5029 5576 1352
mp 2418 5577 1352
mp 552 5578 1352
mp 5027 5579 1352
spec 5008 364 5580
spec 4972 300 5581
spec 4930 288 5582
spec 4876 230 5583
spec 4823 121 5584
mp 1006 5585 1352
mp 1279 4771 5586
intro 5587
* 770 317
= 5589 0
+ 5010 4910
* 787 5591
* 317 770
+ 5593 5589
* 2006 5594
+ 5592 5595
+ 5035 5596
+ 5597 0
* 2006 5591
* 787 5594
+ 5599 5600
+ 5044 5601
+ 5602 51
= 5598 5603
= 2314 895
imp 5605 83
all 5606
imp 5607 83
imp 4802 2381
imp 5608 5609
imp 2263 5610
imp 5604 5611
imp 5590 5612
imp 5033 5613
imp 5031 5614
* 2006 5011
* 2702 5021
+ 5616 5617
+ 5156 5618
+ 5619 0
* 2702 5011
* 2006 5021
+ 5621 5622
+ 5160 5623
+ 5624 51
= 5620 5625
= 2273 2006
imp 5627 83
all 5628
imp 5629 83
imp 4851 189
imp 1245 5631
imp 5630 5632
imp 5626 5633
imp 2418 5634
imp 5029 5635
imp 5154 5636
all 5637
+ 5267 5155
* 2702 5035
* 661 5044
+ 5640 5641
+ 5639 5642
+ 5643 0
* 787 2006
+ 5645 5030
* 661 5035
* 2702 5044
+ 5647 5648
+ 5646 5649
+ 5650 51
= 5644 5651
+ 51 2006
s 5653
+ 5654 1
= 5655 2702
imp 5656 83
all 5657
imp 5658 83
+ 2686 1
= 5660 787
imp 5661 83
all 5662
imp 5663 83
imp 4907 189
imp 5664 5665
imp 5659 5666
imp 5652 5667
imp 5033 5668
imp 5031 5669
imp 5264 5670
all 5671
all 5672
* 2702 2702
+ 5674 5267
* 661 5156
* 382 5160
+ 5676 5677
+ 5675 5678
+ 5679 0
* 2006 2702
+ 5681 5153
* 382 5156
* 661 5160
+ 5683 5684
+ 5682 5685
+ 5686 51
= 5680 5687
+ 51 2702
s 5689
+ 5690 1
= 5691 661
imp 5692 83
all 5693
imp 5694 83
+ 1072 1
= 5696 2006
imp 5697 83
all 5698
imp 5699 83
imp 4953 189
imp 5700 5701
imp 5695 5702
imp 5688 5703
imp 5029 5704
imp 5154 5705
imp 5379 5706
all 5707
all 5708
all 5709
* 380 382
= 5711 0
* 661 661
+ 5713 5674
* 382 5639
* 380 5646
+ 5715 5716
+ 5714 5717
+ 5718 0
* 2702 661
+ 5720 5263
* 380 5639
* 382 5646
+ 5722 5723
+ 5721 5724
+ 5725 51
= 5719 5726
+ 51 661
s 5728
+ 5729 1
= 5730 382
imp 5731 83
all 5732
imp 5733 83
+ 2621 1
= 5735 2702
imp 5736 83
all 5737
imp 5738 83
imp 4988 189
imp 5739 5740
imp 5734 5741
imp 5727 5742
imp 5031 5743
imp 5264 5744
imp 5712 5745
all 5746
all 5747
all 5748
all 5749
* 376 380
= 5751 0
* 2702 230
= 5753 0
* 382 382
+ 5755 5713
+ 5674 561
* 380 5757
+ 3600 5753
* 376 5759
+ 5758 5760
+ 5756 5761
+ 5762 0
* 661 382
+ 5764 5378
* 376 5757
* 380 5759
+ 5766 5767
+ 5765 5768
+ 5769 51
= 5763 5770
+ 51 382
s 5772
+ 5773 1
= 5774 380
imp 5775 83
all 5776
imp 5777 83
= 586 661
imp 5779 83
all 5780
imp 5781 83
imp 5127 189
imp 5782 5783
imp 5778 5784
imp 5771 5785
imp 5754 5786
imp 5379 5787
imp 5752 5788
all 5789
all 5790
all 5791
all 5792
all 5793
* 374 376
= 5795 0
* 380 380
+ 5797 5755
* 376 562
* 374 565
+ 5799 5800
+ 5798 5801
+ 5802 0
* 382 380
+ 5804 5711
* 374 562
* 376 565
+ 5806 5807
+ 5805 5808
+ 5809 51
= 5803 5810
+ 51 380
s 5812
+ 5813 1
= 5814 376
imp 5815 83
all 5816
imp 5817 83
imp 5236 189
imp 590 5819
imp 5818 5820
imp 5811 5821
imp 556 5822
imp 5712 5823
imp 5796 5824
all 5825
all 5826
all 5827
all 5828
all 5829
all 5830
* 386 374
= 5832 0
* 376 300
= 5834 0
* 376 376
+ 5836 558
* 386 565
+ 5806 5838
+ 5837 5839
+ 5840 0
+ 395 5834
* 386 562
+ 5843 5800
+ 5842 5844
+ 5845 51
= 5841 5846
= 580 374
imp 5848 83
all 5849
imp 5850 83
imp 5350 189
imp 590 5852
imp 5851 5853
imp 5847 5854
imp 556 5855
imp 5835 5856
imp 5833 5857
all 5858
all 5859
all 5860
all 5861
all 5862
all 5863
all 5864
* 379 386
= 5866 0
* 379 565
+ 5843 5868
+ 559 5869
+ 5870 0
* 379 562
+ 5872 5838
+ 571 5873
+ 5874 51
= 5871 5875
imp 5441 189
imp 590 5877
imp 584 5878
imp 5876 5879
imp 556 5880
imp 554 5881
imp 5867 5882
all 5883
all 5884
all 5885
all 5886
all 5887
all 5888
all 5889
all 5890
* 794 353
= 5892 0
* 794 565
+ 563 5894
+ 559 5895
+ 5896 0
* 794 562
+ 5898 573
+ 571 5899
+ 5900 51
= 5897 5901
imp 5540 189
imp 590 5903
imp 584 5904
imp 5902 5905
imp 556 5906
imp 554 5907
imp 5893 5908
all 5909
all 5910
all 5911
all 5912
all 5913
all 5914
all 5915
all 5916
all 5917
mp 608 1352 1352
spec 607 787 5919
spec 5918 903 5920
spec 5891 895 5921
spec 5865 770 5922
spec 5831 317 5923
spec 5794 353 5924
spec 5750 364 5925
spec 5710 300 5926
spec 5673 288 5927
spec 5638 230 5928
spec 5615 121 5929
mp 5029 5930 1352
mp 2418 5931 1352
mp 552 5932 1352
mp 5027 5933 1352
mp 2194 5934 1352
mp 2305 5935 1352
mp 1006 5936 1352
mp 1255 5588 5937
intro 5938
imp 2641 2368
imp 2830 226
all 5941
imp 3023 226
all 5943
all 5944
imp 3211 226
all 5946
all 5947
all 5948
imp 515 3350
all 5950
all 5951
all 5952
imp 5953 83
imp 510 5954
imp 5955 83
imp 5956 83
imp 287 5957
imp 5958 83
imp 5959 83
all 5960
imp 5961 83
imp 5962 83
all 5963
imp 5964 83
imp 5965 226
all 5966
all 5967
all 5968
all 5969
imp 515 5111
all 5971
all 5972
all 5973
imp 5974 83
imp 510 5975
imp 5976 83
imp 5977 83
imp 287 5978
imp 5979 83
imp 5980 83
all 5981
imp 5982 83
imp 5983 83
all 5984
imp 5985 83
imp 5986 226
all 5987
all 5988
all 5989
all 5990
all 5991
imp 2408 5992
imp 5664 5993
imp 5050 5994
imp 2404 5995
imp 5033 5996
imp 5031 5997
imp 515 5220
all 5999
all 6000
all 6001
imp 6002 83
imp 510 6003
imp 6004 83
imp 6005 83
imp 287 6006
imp 6007 83
imp 6008 83
all 6009
imp 6010 83
imp 6011 83
all 6012
imp 6013 83
imp 6014 226
all 6015
all 6016
all 6017
all 6018
all 6019
imp 226 6020
imp 5700 6021
imp 5163 6022
imp 235 6023
imp 5029 6024
imp 5154 6025
all 6026
imp 515 5334
all 6028
all 6029
all 6030
imp 6031 83
imp 510 6032
imp 6033 83
imp 6034 83
imp 287 6035
imp 6036 83
imp 6037 83
all 6038
imp 6039 83
imp 6040 83
all 6041
imp 6042 83
imp 6043 226
all 6044
all 6045
all 6046
all 6047
all 6048
imp 226 6049
imp 2706 6050
imp 5275 6051
imp 235 6052
imp 5266 6053
imp 5264 6054
all 6055
all 6056
imp 515 5425
all 6058
all 6059
all 6060
imp 6061 83
imp 510 6062
imp 6063 83
imp 6064 83
imp 287 6065
imp 6066 83
imp 6067 83
all 6068
imp 6069 83
imp 6070 83
all 6071
imp 6072 83
imp 6073 226
all 6074
all 6075
all 6076
all 6077
all 6078
imp 226 6079
imp 261 6080
imp 4962 6081
imp 235 6082
imp 234 6083
imp 5379 6084
all 6085
all 6086
all 6087
imp 515 5524
all 6089
all 6090
all 6091
imp 6092 83
imp 510 6093
imp 6094 83
imp 6095 83
imp 287 6096
imp 6097 83
imp 6098 83
all 6099
imp 6100 83
imp 6101 83
all 6102
imp 6103 83
imp 6104 226
all 6105
all 6106
all 6107
all 6108
all 6109
imp 226 6110
imp 261 6111
imp 5478 6112
imp 235 6113
imp 234 6114
imp 5471 6115
all 6116
all 6117
all 6118
all 6119
mp 549 1352 1352
spec 548 787 6121
spec 6120 903 6122
spec 6088 895 6123
spec 6057 770 6124
spec 6027 317 6125
spec 5998 353 6126
mp 5029 6127 1352
mp 2418 6128 1352
mp 552 6129 1352
mp 5027 6130 1352
mp 1245 6131 1352
mp 2305 6132 1352
spec 5970 364 6133
spec 5949 106 6134
spec 5945 17 6135
spec 5942 5 6136
spec 5940 1 6137
mp 1092 6138 1352
mp 226 5939 6139
intro 6140
= 1421 353
imp 6142 83
all 6143
imp 6144 83
imp 4802 6145
+ 2321 1
= 6147 317
imp 6148 83
all 6149
imp 6150 83
imp 4851 6151
all 6152
= 257 770
imp 6154 83
all 6155
imp 6156 83
imp 4907 6157
all 6158
all 6159
imp 4953 261
all 6161
all 6162
all 6163
imp 4988 261
all 6165
all 6166
all 6167
all 6168
imp 5127 261
all 6170
all 6171
all 6172
all 6173
all 6174
imp 5664 6175
imp 5050 6176
imp 2404 6177
imp 5033 6178
imp 5031 6179
imp 5236 261
all 6181
all 6182
all 6183
all 6184
all 6185
imp 5700 6186
imp 5163 6187
imp 235 6188
imp 5029 6189
imp 5154 6190
all 6191
imp 5350 261
all 6193
all 6194
all 6195
all 6196
all 6197
imp 2706 6198
imp 5275 6199
imp 235 6200
imp 5266 6201
imp 5264 6202
all 6203
all 6204
imp 5441 261
all 6206
all 6207
all 6208
all 6209
all 6210
imp 261 6211
imp 4962 6212
imp 235 6213
imp 234 6214
imp 5379 6215
all 6216
all 6217
all 6218
imp 5540 261
all 6220
all 6221
all 6222
all 6223
all 6224
imp 261 6225
imp 5478 6226
imp 235 6227
imp 234 6228
imp 5471 6229
all 6230
all 6231
all 6232
all 6233
mp 493 1352 1352
spec 492 787 6235
spec 6234 903 6236
spec 6219 895 6237
spec 6205 770 6238
spec 6192 317 6239
spec 6180 353 6240
mp 5029 6241 1352
mp 2418 6242 1352
mp 552 6243 1352
mp 5027 6244 1352
mp 1245 6245 1352
spec 6169 364 6246
spec 6164 300 6247
spec 6160 288 6248
spec 6153 230 6249
spec 6146 121 6250
mp 1006 6251 1352
mp 1250 6141 6252
intro 6253
= 218 787
imp 6255 83
all 6256
imp 6257 83
imp 6258 2424
spec 228 895 1352
spec 6259 770 6260
mp 2194 6261 1352
mp 1245 6254 6262
intro 6263
intro 6264
intro 6265
intro 6266
intro 6267
intro 6268
intro 6269
intro 6270
gen 6271
gen 6272
gen 6273
gen 6274
gen 6275
gen 6276
gen 6277
gen 6278
gen 6279
gen 6280
gen 6281
gen 6282
gen 6283
gen 6284
gen 6285
intro 6286
intro 6287
intro 6288
intro 6289
intro 6290
intro 6291
* 51 51
+ 6293 1
= 6294 69
imp 6295 83
all 6296
imp 6297 83
= 1223 6293
imp 6299 83
all 6300
imp 6301 83
= 6294 5
imp 6303 83
all 6304
imp 6305 83
imp 6306 1231
imp 6302 6307
spec 2179 6293 2180
spec 6308 59 6309
= 51 6293
= 51 1
imp 6312 1231
spec 104 51 1352
spec 6313 6293 6314
= 1 6293
spec 56 51 1352
refl 6293
law 6318
subst 6316 6293 51 6317 6319
mp 6311 6315 6320
mp 6302 6310 6321
= 6294 142
imp 6323 83
all 6324
imp 6325 83
imp 1231 6326
imp 2125 6327
= 1223 121
imp 6329 83
all 6330
imp 6331 83
* 51 17
+ 6333 1
* 121 5
= 6334 6335
imp 6336 83
all 6337
imp 6338 83
imp 102 6339
imp 6332 6340
all 6341
= 6334 142
imp 6343 83
all 6344
imp 6345 83
imp 102 6346
imp 2125 6347
all 6348
all 6349
spec 151 51 1352
spec 6350 5 6351
spec 6342 51 6352
spec 6328 1 6353
mp 1227 6354 1352
mp 1231 6355 1352
mp 6298 6322 6356
intro 6357
intro 6358
gen 6359
gen 6360
mp 1239 6292 6361
intro 6362
+ 1205 17
+ 6364 1
= 6365 129
imp 6366 83
all 6367
imp 6368 83
= 1212 6364
imp 6370 83
all 6371
imp 6372 83
s 2597
+ 6374 1
+ 1350 106
= 6375 6376
imp 6377 83
all 6378
imp 6379 83
+ 6376 1
= 6381 5
imp 6382 83
all 6383
imp 6384 83
= 6375 5
imp 6386 83
all 6387
imp 6388 83
imp 6385 6389
imp 6380 6390
+ 288 121
s 6392
+ 6393 1
= 6394 17
imp 6395 83
all 6396
imp 6397 83
= 6394 5
imp 6399 83
all 6400
imp 6401 83
imp 102 6402
imp 6398 6403
all 6404
+ 256 5
s 129
spec 119 6407 1352
spec 6405 6406 6408
spec 6391 25 6409
= 6407 6406
= 1211 1
imp 6412 6389
spec 104 6407 1352
spec 6413 6406 6414
= 1 6364
s 122
= 1206 6417
spec 11 106 1352
spec 6418 5 6419
refl 6406
law 6421
subst 6416 6406 6407 6420 6422
mp 6411 6415 6423
mp 6373 6410 6424
+ 1350 1
= 6426 121
imp 6427 83
all 6428
imp 6429 83
+ 121 5
= 6381 6431
imp 6432 83
all 6433
imp 6434 83
imp 115 6435
imp 6430 6436
= 586 230
imp 6438 83
all 6439
imp 6440 83
+ 585 17
+ 6442 1
+ 230 5
= 6443 6444
imp 6445 83
all 6446
imp 6447 83
imp 102 6448
imp 6441 6449
all 6450
+ 301 17
+ 6452 1
= 6453 129
imp 6454 83
all 6455
imp 6456 83
imp 102 6457
imp 1417 6458
all 6459
all 6460
spec 138 256 1352
spec 6461 17 6462
spec 6451 5 6463
spec 6437 1 6464
mp 1210 6465 1352
mp 102 6466 1352
mp 6369 6425 6467
intro 6468
intro 6469
gen 6470
gen 6471
gen 6472
gen 6473
mp 1222 6363 6474
intro 6475
= 1223 0
imp 6477 83
all 6478
imp 6479 83
spec 166 0 1352
imp 201 83
all 6482
imp 6483 83
spec 2179 1 2180
spec 2178 0 6485
imp 750 1231
imp 91 6487
spec 195 0 1352
spec 6488 1 6489
spec 91 1 1352
mp 91 6490 6491
refl 0
law 6493
subst 176 0 1 1352 6494
mp 176 1352 6495
intro 6496
mp 750 6492 6497
mp 1231 6486 6498
spec 104 1 1352
spec 103 0 6500
spec 199 1 1352
spec 198 0 6502
subst 102 5 0 1352 1352
mp 6484 6503 6504
mp 91 6505 6491
mp 176 6501 6506
mp 6484 6499 6507
mp 6480 6481 6508
intro 6509
dne 6510
intro 6511
= 17 0
imp 177 6513
imp 2364 6514
spec 1195 5 1352
spec 6515 1 6516
mp 235 6517 1352
mp 177 6518 1352
mp 1192 6512 6519
mp 176 1352 6520
intro 6521
mp 176 1352 1352
intro 6523
mp 177 6522 6524
intro 6525
dne 6526
intro 6527
intro 6528
gen 6529
gen 6530
mp 1204 6476 6531
intro 6532
imp 1192 83
= 64 0
spec 1195 1 1352
spec 1194 5 6536
* 5 17
= 6538 1
= 1 69
* 1 17
= 70 6541
spec 66 5 1352
spec 6542 1 6543
refl 59
law 6545
subst 6540 59 64 6544 6546
subst 6539 59 0 1352 6547
mp 6535 6537 6548
imp 1231 750
spec 174 0 1352
spec 6550 5 6551
= 1223 153
imp 6553 83
all 6554
imp 6555 83
imp 171 1231
imp 6556 6557
spec 2179 178 2180
spec 6558 5 6559
spec 2332 1 2333
mp 91 6561 6491
mp 2331 6560 6562
mp 226 6563 1352
mp 1227 6552 6564
= 1 17
refl 5
law 6567
subst 6566 5 0 1352 6568
mp 748 6565 6569
intro 6570
mp 6534 6549 6571
intro 6572
intro 6573
gen 6574
gen 6575
mp 1200 6533 6576
intro 6577
spec 183 1 1352
mp 177 6579 1352
* 0 178
= 205 6581
* 106 178
= 6583 6581
= 106 0
imp 6584 6585
* 121 178
= 6587 206
= 121 5
imp 6588 6589
all 6590
spec 214 17 1352
spec 6591 0 6592
spec 6586 1 6593
mp 6582 6594 1352
intro 6595
* 106 6
= 6597 1
= 233 1
* 0 6
= 1 6600
spec 49 178 1352
refl 6581
law 6603
subst 6601 6581 0 6602 6604
subst 6599 0 6581 6605 1352
* 106 1
= 6597 6607
subst 6566 5 178 1352 6568
refl 205
law 6610
subst 6608 178 5 6609 6611
subst 6598 69 6581 6606 6612
mp 6582 6596 6613
mp 6513 1352 6614
intro 6615
gen 6616
mp 181 6580 6617
intro 6618
dne 6619
intro 6620
intro 6621
gen 6622
gen 6623
mp 1196 6578 6624
intro 6625
mp 1187 1352 1352
intro 6627
intro 6628
mp 1189 1352 6629
intro 6630
dne 6631
mp 1184 1352 1352
intro 6633
intro 6634
mp 1186 6632 6635
intro 6636
dne 6637
mp 1181 1352 1352
intro 6639
intro 6640
mp 1183 6638 6641
intro 6642
dne 6643
mp 1178 1352 1352
intro 6645
intro 6646
mp 1180 6644 6647
intro 6648
dne 6649
mp 1175 1352 1352
intro 6651
intro 6652
mp 1177 6650 6653
intro 6654
dne 6655
intro 6656
mp 1191 6626 6657
intro 6658
intro 1352
mp 643 6659 6660
intro 6661
mp 609 6662 6660
intro 6663
mp 550 6664 6660
intro 6665
mp 494 6666 6660
intro 6667
= 7 217
imp 6669 83
all 6670
imp 6671 83
+ 51 17
s 6673
= 154 6674
imp 6675 83
all 6676
imp 6677 83
+ 6674 1
= 6679 5
imp 6680 83
all 6681
imp 6682 83
imp 6683 171
imp 6678 6684
= 257 17
imp 6686 83
all 6687
imp 6688 83
= 257 5
imp 6690 83
all 6691
imp 6692 83
imp 102 6693
imp 6689 6694
all 6695
spec 119 178 1352
spec 6696 2229 6697
spec 6685 5 6698
= 8 216
imp 6700 83
all 6701
imp 6702 83
spec 160 1 1352
spec 159 1223 6704
+ 1 51
= 6706 1223
spec 6701 51 1352
spec 15 1 1352
spec 14 51 6709
mp 6707 6708 6710
intro 6711
mp 6703 6705 6712
mp 6672 6699 6713
mp 222 6714 1352
intro 6715
gen 6716
gen 6717
mp 229 6668 6718
intro 6719
imp 111 83
= 206 205
= 25 106
imp 6723 83
all 6724
imp 6725 83
= 107 121
imp 6727 83
all 6728
imp 6729 83
= 205 6583
= 17 106
imp 6731 6732
imp 6730 6733
= 122 17
imp 6735 83
all 6736
imp 6737 83
= 6583 206
= 106 5
imp 6739 6740
imp 6738 6741
all 6742
spec 211 5 1352
spec 6743 17 6744
spec 6734 1 6745
= 122 5
imp 6747 83
all 6748
imp 6749 83
imp 6750 83
= 8 121
imp 6752 83
all 6753
imp 6754 83
imp 6751 6755
spec 191 17 1352
spec 6756 5 6757
mp 6721 6758 1352
mp 6726 6746 6759
= 1 6597
subst 6761 205 206 1352 6611
mp 6722 6760 6762
subst 6566 5 17 6763 6568
mp 37 1352 6764
intro 6765
= 6583 205
= 106 17
imp 6767 6768
imp 126 6769
= 1251 17
imp 6771 83
all 6772
imp 6773 83
imp 6774 6590
all 6775
spec 211 17 1352
spec 6776 5 6777
spec 6770 1 6778
mp 111 6779 1352
mp 207 6780 1352
mp 37 1352 6781
intro 6782
mp 6721 6766 6783
intro 6784
dne 6785
intro 6786
gen 6787
gen 6788
gen 6789
mp 215 6720 6790
intro 6791
* 1 6
= 6793 0
= 121 122
+ 121 0
= 1 6796
+ 106 0
add0 106
law 6799
refl 6798
law 6801
subst 6797 6798 106 6800 6802
subst 6795 0 1 1474 6803
subst 1132 107 17 1352 6804
intro 6805
+ 64 1
= 6807 0
+ 6538 1
= 6809 0
imp 6810 176
spec 203 64 1352
spec 6811 1 6812
+ 6538 5
= 6814 1
* 5 153
= 1 6816
mulS 1 5
law 6818
refl 6793
law 6820
subst 6817 6793 6807 6819 6821
subst 6815 6793 0 1352 6822
mp 6808 6813 6823
mp 176 6806 6824
intro 6825
+ 6597 6793
+ 6597 0
= 6827 6828
+ 1 6816
= 6830 1618
= 6816 0
imp 6831 6832
* 17 256
+ 1 6834
= 6835 13
= 6834 5
imp 6836 6837
all 6838
spec 46 6793 1352
spec 6839 0 6840
spec 6833 6597 6841
* 121 153
+ 6843 6816
= 6844 1
* 107 6
* 6431 153
= 6847 1
* 17 6
* 106 153
= 6850 1
+ 6843 0
= 1 6852
add0 6597
law 6854
refl 6828
law 6856
subst 6853 6828 6597 6855 6857
= 1 6843
refl 6597
law 6860
subst 6859 6597 6849 1352 6861
subst 6851 6597 6828 6858 6862
* 1 153
= 6847 6864
refl 6846
law 6866
subst 6865 107 17 1352 6867
subst 6848 6849 6828 6863 6868
* 5 106
+ 6870 106
+ 64 6871
+ 1 6872
= 1 6847
+ 1 106
* 6875 216
+ 5 121
* 6877 6673
= 6878 1
+ 1 64
+ 6880 6871
+ 5 6538
+ 6882 1
+ 5 6809
= 6883 6884
spec 23 1 1352
spec 22 64 6886
spec 6885 6871 6887
* 1 216
* 106 216
+ 6889 6890
* 5 6673
* 121 6673
+ 6892 6893
= 6894 1
+ 6880 6890
+ 6882 6893
= 6897 6883
= 6893 1
+ 106 6870
+ 1 121
= 122 6901
spec 15 106 1352
spec 6902 6870 6903
* 106 51
+ 6905 142
* 121 51
+ 6907 140
= 6908 1
+ 106 142
+ 121 140
= 6911 122
* 121 1
* 1 121
= 6913 6914
spec 66 106 1352
spec 6915 5 6916
refl 6910
law 6918
subst 6912 142 6870 6917 6919
+ 1 140
= 6908 6921
spec 53 106 1352
refl 6906
law 6924
subst 6922 6905 106 6923 6925
subst 6909 6910 6900 6920 6926
* 121 1223
+ 6907 6913
= 6928 6929
* 230 8
* 230 5
+ 6932 1740
= 6931 6933
all 6934
spec 74 106 1352
spec 6935 51 6936
spec 6930 5 6937
subst 6899 6906 6900 6927 6938
subst 6899 6900 6871 6904 6939
refl 6896
law 6941
subst 6898 6890 6871 6940 6942
+ 1 6893
= 6894 6944
= 6892 1
+ 52 64
* 5 51
+ 6948 6538
+ 1 6538
= 6949 6950
spec 53 1 1352
refl 6947
law 6953
subst 6951 52 1 6952 6954
* 5 1223
+ 6948 59
= 6956 6957
spec 74 1 1352
spec 73 51 6959
spec 6958 5 6960
subst 6946 6947 6880 6955 6961
refl 6891
law 6963
subst 6945 6889 6880 6962 6964
subst 6895 6896 6881 6943 6965
* 6877 1
+ 59 6913
= 6967 6968
spec 80 1 1352
spec 79 106 6970
spec 6969 216 6971
subst 6879 6891 6881 6966 6972
subst 6879 6881 6873 6888 6973
* 6875 6
* 6877 153
= 6976 6967
= 153 1
+ 5 51
= 25 42
spec 15 5 1352
spec 6980 51 6981
+ 17 51
= 1 6983
= 6983 1
s 1477
s 1475
= 6987 178
refl 6986
law 6989
subst 6988 1477 5 1479 6990
addS 5 0
law 6992
subst 6985 6986 6 6991 6993
refl 6979
law 6995
subst 6984 6979 6 6994 6996
subst 6978 6979 216 6982 6997
refl 6975
law 6999
subst 6977 6 216 6998 7000
spec 6902 1 6903
subst 6865 107 6875 7002 6867
subst 6848 6975 6876 7001 7003
subst 6848 6876 6873 6974 7004
subst 6874 6846 6873 7005 6867
+ 6871 6880
* 17 121
+ 7008 121
+ 7009 6882
= 7010 1
+ 64 106
+ 1 7012
+ 6870 7013
+ 6538 121
+ 5 7015
+ 7008 7016
= 7017 1
+ 6870 7012
+ 1 7019
+ 7008 7015
+ 5 7021
= 7022 8
+ 7008 6809
+ 7008 1
+ 6538 7025
= 7024 7026
* 106 230
+ 7028 8
+ 7028 1
+ 5 7030
= 7029 7031
all 7032
spec 34 6870 1352
spec 7033 64 7034
spec 7027 106 7035
refl 7020
law 7037
subst 7023 7019 6872 7036 7038
+ 7008 8
+ 5 7025
= 7040 7041
spec 7033 1 7034
spec 7042 7012 7043
subst 7018 7020 6873 7039 7044
+ 106 6880
+ 6870 7046
+ 121 6882
+ 7008 7048
= 7049 7025
= 7048 1
+ 106 64
+ 1 7052
+ 121 6538
+ 5 7054
= 7055 8
spec 6902 64 6903
refl 7053
law 7058
subst 7056 7052 7012 7057 7059
+ 121 8
+ 5 122
= 7061 7062
+ 230 8
+ 5 1251
= 7064 7065
all 7066
spec 34 106 1352
spec 7067 1 7068
spec 7063 64 7069
subst 7051 7053 7013 7060 7070
refl 7047
law 7072
subst 7050 7046 7013 7071 7073
+ 7009 1
+ 7008 122
= 7075 7076
+ 7028 5
+ 7078 1
= 7079 7029
all 7080
spec 23 6870 1352
spec 7081 106 7082
spec 7077 6880 7083
subst 7011 7047 7014 7074 7084
subst 7011 7014 6873 7045 7085
+ 6871 6793
+ 7009 6816
= 7088 7075
= 6816 1
= 6816 59
subst 7091 6 216 6998 6821
subst 7090 6889 6880 6962 7092
refl 7087
law 7094
subst 7089 6793 6880 7093 7095
= 6844 6830
= 6843 1
= 6843 6913
subst 7099 6 216 6998 6861
subst 7098 6890 6871 6940 7100
refl 6827
law 7102
subst 7097 6597 6871 7101 7103
subst 6845 7087 7007 7096 7104
subst 6845 7007 6873 7086 7105
subst 6845 6873 6846 7006 7106
subst 6845 6846 6828 6869 7107
mp 6829 6842 7108
mp 6794 6826 7109
mp 6768 1352 7110
intro 7111
gen 7112
mp 110 1352 7113
intro 7114
dne 7115
intro 7116
intro 7117
gen 7118
gen 7119
gen 7120
mp 212 6792 7121
intro 7122
+ 5 178
= 7124 0
= 178 0
imp 7125 7126
imp 202 7127
all 7128
= 1618 0
= 0 0
imp 7130 7131
ind 202
intro 6494
mp 7132 7133 7134
= 9 0
nz 8
law 7137
s 18
= 7139 1
+ 17 6
= 1 7141
addS 5 1
law 7143
refl 7124
law 7145
subst 7142 7124 9 7144 7146
subst 7140 7124 0 1352 7147
mp 7136 7138 7148
intro 7149
dne 7150
intro 7151
intro 7152
gen 7153
mp 7129 7135 7154
gen 7155
mp 204 7123 7156
intro 7157
= 154 17
imp 7159 83
all 7160
imp 7161 83
spec 166 5 1352
= 1206 17
imp 7164 83
all 7165
imp 7166 83
= 1206 5
imp 7168 83
all 7169
imp 7170 83
imp 102 7171
imp 7167 7172
all 7173
spec 119 6 1352
spec 7174 1 7175
spec 6695 5 7176
imp 1466 83
imp 7178 6693
imp 115 7179
spec 195 5 1352
spec 7180 1 7181
mp 102 7182 1352
mp 172 7183 1352
mp 171 7177 7184
mp 189 7185 1352
mp 7162 7163 7186
intro 7187
dne 7188
intro 7189
intro 7190
gen 7191
gen 7192
mp 200 7158 7193
intro 7194
spec 1208 1 1352
+ 1205 5
= 7197 1
= 1 106
= 1 127
refl 129
law 7201
subst 7200 129 17 1352 7202
refl 17
law 7204
subst 7199 17 129 7203 7205
= 7197 122
+ 51 6875
+ 106 178
+ 121 6
= 1 7210
= 7210 1
+ 106 1223
+ 121 216
= 7214 1
+ 51 107
+ 51 6431
= 7217 1223
refl 7216
law 7219
subst 7218 107 6875 7002 7220
+ 121 1223
+ 51 122
= 7222 7223
spec 7067 51 7068
spec 7224 1 7225
subst 7215 7216 7208 7221 7226
= 7210 122
= 6 1
= 1 6979
= 6979 1
s 1618
= 6986 178
add0 1
law 7234
refl 7232
law 7236
subst 7233 1618 1 7235 7237
addS 1 0
law 7239
subst 7231 7232 178 7238 7240
refl 6706
law 7242
subst 7230 6706 178 7241 7243
subst 7229 6706 1223 6710 7244
refl 7209
law 7246
subst 7228 178 1223 7245 7247
subst 7212 7213 7208 7227 7248
subst 7211 7209 7208 7249 7247
+ 51 106
+ 7251 1
+ 51 121
+ 7253 5
= 7254 1
+ 7253 1
= 7256 7223
+ 216 1
+ 51 8
= 7258 7259
all 7260
spec 23 51 1352
spec 7261 106 7262
spec 7257 1 7263
subst 7255 7216 7208 7221 7264
= 7197 13
= 1205 1
+ 106 51
spec 6902 51 6903
+ 121 51
= 1 7270
= 7270 1
s 6798
s 6796
= 7274 178
refl 7273
law 7276
subst 7275 6798 106 6800 7277
addS 106 0
law 7279
subst 7272 7273 256 7278 7280
refl 7268
law 7282
subst 7271 7268 256 7281 7283
subst 7267 7268 7251 7269 7284
refl 257
law 7286
subst 7266 256 7251 7285 7287
subst 7198 7252 7208 7265 7288
subst 7198 7208 7209 7250 7289
subst 7207 178 5 6609 7290
subst 7198 129 17 7206 7291
mp 6686 7196 7292
intro 7293
mp 1210 1352 7294
intro 7295
gen 7296
mp 181 6580 7297
intro 7298
dne 7299
mp 6689 1352 7300
intro 7301
= 106 1
= 106 107
= 1 6798
add0 17
law 7306
refl 1475
law 7308
subst 7305 1475 17 7307 7309
subst 7304 0 1 1474 7310
subst 7303 25 5 1352 7311
mp 37 1352 7312
intro 7313
dne 7314
mp 6689 1352 7315
intro 7316
mp 177 7302 7317
intro 7318
dne 7319
mp 6689 1352 7320
intro 7321
gen 7322
mp 101 1352 7323
intro 7324
dne 7325
intro 7326
intro 7327
gen 7328
gen 7329
mp 196 7195 7330
intro 7331
imp 171 83
= 8 153
imp 7334 83
all 7335
imp 7336 83
imp 7333 7337
all 7338
imp 191 7339
all 7340
imp 91 83
imp 7342 6484
all 7343
ind 191
mp 91 1352 6491
intro 7346
dne 7347
intro 7348
gen 7349
mp 7344 7345 7350
= 25 256
imp 7352 83
all 7353
imp 7354 83
= 8 1205
imp 7356 83
all 7357
imp 7358 83
= 8 106
imp 7360 83
all 7361
imp 7362 83
spec 159 17 6704
imp 115 83
spec 6756 1 1352
= 1206 6
imp 7367 83
all 7368
imp 7369 83
imp 6750 7370
spec 160 17 1352
spec 7371 1 7372
mp 115 7373 1352
subst 7171 178 5 6609 7374
mp 6689 1352 7375
intro 7376
mp 7365 7366 7377
mp 7363 7364 7378
subst 7359 178 5 6609 7379
mp 7355 1352 7380
intro 7381
gen 7382
mp 181 6580 7383
intro 7384
dne 7385
mp 7337 1352 7386
intro 7387
= 8 256
imp 7389 83
all 7390
imp 7391 83
spec 91 6 1352
subst 7392 0 1 1474 7393
mp 7337 1352 7394
intro 7395
mp 177 7388 7396
intro 7397
dne 7398
intro 7399
gen 7400
intro 7401
gen 7402
mp 7341 7351 7403
mp 192 7332 7404
intro 7405
imp 7126 83
= 6 178
imp 7408 83
all 7409
imp 7410 83
imp 7407 7411
imp 183 7412
all 7413
imp 7131 83
= 0 178
imp 7416 83
all 7417
imp 7418 83
imp 7415 7419
ind 183
mp 7131 1352 6494
intro 7422
dne 7423
intro 7424
mp 7420 7421 7425
= 178 178
spec 7409 1 1352
refl 178
law 7429
mp 7427 7428 7430
intro 7431
intro 7432
intro 7433
gen 7434
mp 7414 7426 7435
mp 184 7406 7436
intro 7437
mp 171 7177 1352
spec 103 5 6500
subst 6566 5 1 1352 6568
mp 1471 7440 7441
mp 189 7439 7442
mp 7162 7163 7443
intro 7444
intro 7445
gen 7446
gen 7447
mp 175 7438 7448
intro 7449
nz 1
law 7451
= 7124 1477
+ 1 6
= 7454 1618
= 6 0
imp 7455 7456
+ 1 153
= 7458 13
= 153 5
imp 7459 7460
all 7461
spec 46 178 1352
spec 7462 0 7463
spec 7457 5 7464
= 7141 1
+ 153 5
= 7467 1
subst 7468 5 1477 1482 1352
+ 51 13
= 1 7467
+ 6673 5
= 7472 1
+ 51 18
= 7474 1223
spec 6980 1 6981
refl 7259
law 7477
subst 7475 8 13 7476 7478
+ 6673 1
+ 51 25
= 7480 7481
spec 7261 5 7262
spec 7482 1 7483
subst 7473 7259 7470 7479 7484
= 7467 13
refl 7
law 7487
subst 7486 6 216 6998 7488
subst 7468 7258 7470 7485 7489
subst 7471 7 7470 7490 7488
+ 5 1223
+ 17 216
= 7493 1
+ 17 1223
= 7495 7481
+ 106 8
+ 5 107
= 7497 7498
all 7499
spec 34 5 1352
spec 7500 51 7501
spec 7496 1 7502
subst 7494 7259 7470 7479 7503
= 7141 25
subst 7505 178 1223 7245 7146
subst 7466 7492 7470 7504 7506
subst 7466 7470 7 7491 7507
subst 7466 7 1477 7469 7508
mp 7453 7465 7509
mp 7126 7452 7510
mp 83 1352 7511
intro 7512
gen 7513
mp 164 1352 7514
intro 7515
dne 7516
intro 7517
gen 7518
mp 167 7450 7519
intro 7520
= 257 153
imp 7522 83
all 7523
imp 7524 83
spec 7523 1 1352
= 6406 178
= 1 129
refl 25
law 7529
subst 7528 25 5 1352 7530
subst 6566 5 25 7531 6568
= 6406 1
+ 51 42
s 25
= 1 6407
= 6407 1
+ 42 51
+ 5 106
+ 7539 51
= 7540 1
+ 1 6673
= 7492 7259
spec 34 1 1352
spec 33 51 7544
spec 7543 17 7545
+ 1 6983
+ 5 7268
= 7548 8
= 107 6875
spec 15 17 1352
spec 7550 51 7551
refl 7547
law 7553
subst 7549 6983 6673 7552 7554
+ 7539 1
= 7556 7498
spec 22 17 6886
spec 7557 51 7558
subst 7541 7547 7542 7555 7559
subst 7541 7542 7534 7546 7560
s 42
= 1 7540
+ 42 0
s 7564
+ 7539 0
s 7566
= 7567 178
add0 42
law 7569
refl 7565
law 7571
subst 7568 7564 42 7570 7572
addS 42 0
law 7574
subst 7541 7565 7562 7573 7575
refl 7538
law 7577
subst 7563 7538 7562 7576 7578
= 6407 178
spec 7550 1 7551
refl 7535
law 7582
subst 7580 25 42 7581 7583
subst 7537 7562 7538 7579 7584
subst 7537 7538 7534 7561 7585
subst 7536 7535 7534 7586 7583
+ 7251 5
= 7588 1
+ 51 129
= 7590 1223
refl 7481
law 7592
subst 7591 25 42 7581 7593
= 7252 7216
spec 7261 17 7262
spec 7595 1 7596
subst 7589 7481 7534 7594 7597
= 6406 13
= 256 1
= 1 7268
= 7268 1
= 7273 178
refl 6987
law 7604
subst 7603 1475 17 7307 7605
addS 17 0
law 7607
subst 7602 6987 153 7606 7608
refl 6983
law 7610
subst 7601 6983 153 7609 7611
subst 7600 6983 6673 7552 7612
refl 154
law 7614
subst 7599 153 6673 7613 7615
subst 7533 7480 7534 7598 7616
subst 7533 7534 7535 7587 7617
subst 7527 25 5 7532 7618
mp 155 7526 7619
intro 7620
mp 7525 1352 7621
intro 7622
gen 7623
mp 101 1352 7624
intro 7625
dne 7626
intro 7627
gen 7628
gen 7629
mp 161 7521 7630
intro 7631
* 230 106
+ 7633 1
= 7634 140
imp 7635 83
all 7636
imp 7637 83
* 288 121
+ 7639 1
= 7640 7633
imp 7641 83
all 7642
imp 7643 83
+ 6870 6913
+ 7633 7645
= 7646 140
spec 7642 7645 1352
+ 7008 64
+ 7639 7649
* 1 106
= 7650 7651
+ 288 17
= 1 7653
refl 6444
law 7655
subst 7654 6444 121 1352 7656
subst 1364 121 6444 7657 1366
* 7653 5
+ 7008 7659
+ 7639 7660
* 7653 1
= 7661 7662
= 1 6431
refl 107
law 7665
subst 7664 107 17 1352 7666
subst 7199 17 107 7667 7205
= 7661 1
* 1 230
+ 6870 7028
+ 7670 7671
+ 64 7672
* 6444 107
* 7653 6431
= 1 7675
= 7675 1
+ 5 230
* 7678 6875
+ 17 288
* 7680 6877
= 7681 1
+ 64 6870
+ 7670 7028
+ 7683 7684
+ 6538 7008
* 5 288
* 121 288
+ 7687 7688
+ 7686 7689
= 7690 1
+ 6870 7684
+ 64 7692
+ 7008 7689
+ 6538 7694
= 7695 6809
+ 7687 1
+ 7008 7697
+ 7687 7025
= 7698 7699
spec 7033 7670 7034
spec 7700 7028 7701
refl 7693
law 7703
subst 7696 7692 7672 7702 7704
+ 7686 1
= 7706 7026
+ 248 5
+ 7708 1
+ 248 8
= 7709 7710
all 7711
spec 23 64 1352
spec 7712 6870 7713
spec 7707 7684 7714
subst 7691 7693 7673 7705 7715
* 5 6875
* 230 6875
+ 7717 7718
* 17 6877
* 288 6877
+ 7720 7721
= 7722 1
+ 7683 7718
+ 7686 7721
= 7725 7706
= 7721 1
+ 1740 7633
* 288 5
+ 7729 7639
= 7730 1
+ 7670 7633
+ 7687 7639
= 7733 7697
= 1516 4805
spec 66 230 1352
spec 7735 106 7736
refl 7732
law 7738
subst 7734 7633 7028 7737 7739
+ 1 7639
= 7730 7741
spec 7735 1 7736
refl 7728
law 7744
subst 7742 1740 7670 7743 7745
subst 7731 7732 7684 7740 7746
* 288 8
+ 7729 1516
= 7748 7749
* 300 8
+ 1926 1730
= 7751 7752
all 7753
spec 74 230 1352
spec 7754 1 7755
spec 7750 106 7756
subst 7727 7728 7684 7747 7757
refl 7724
law 7759
subst 7726 7718 7684 7758 7760
+ 1 7721
= 7722 7762
= 7720 1
+ 59 6870
+ 69 7008
+ 1 7008
= 7766 7767
refl 7765
law 7769
subst 7768 59 64 6544 7770
* 106 8
+ 142 6607
= 7772 7773
all 7774
spec 74 5 1352
spec 7775 1 7776
spec 72 106 7777
subst 7764 7765 7683 7771 7778
refl 7719
law 7780
subst 7763 7717 7683 7779 7781
subst 7723 7724 7685 7761 7782
* 7680 1
+ 70 1516
= 7784 7785
* 129 1
+ 6607 59
= 7787 7788
all 7789
spec 80 5 1352
spec 7790 230 7791
spec 7786 6875 7792
subst 7682 7719 7685 7783 7793
subst 7682 7685 7673 7716 7794
* 7678 107
* 7680 6431
= 7797 7784
refl 7796
law 7799
subst 7798 107 6875 7002 7800
* 1 6431
= 7675 7802
spec 1376 5 1377
refl 7674
law 7805
subst 7803 6444 7678 7804 7806
subst 7677 7796 7679 7801 7807
subst 7677 7679 7673 7795 7808
subst 7676 7674 7673 7809 7806
+ 7670 6870
+ 64 7811
+ 7028 7812
+ 7687 7008
+ 6538 7814
+ 7688 7815
= 7816 1
+ 7028 7811
+ 64 7818
+ 7688 7814
+ 6538 7820
= 7821 6809
= 7820 1
+ 7028 6870
+ 7670 7824
+ 7688 7008
+ 7687 7826
= 7827 7697
+ 7688 1
+ 1 7688
= 7829 7830
spec 15 7028 1352
spec 7831 6870 7832
refl 7825
law 7834
subst 7828 7824 7671 7833 7835
+ 7688 7697
+ 7687 7829
= 7837 7838
* 230 300
+ 7840 8
+ 7840 1
+ 5 7842
= 7841 7843
all 7844
spec 34 7028 1352
spec 7845 7670 7846
spec 7839 6870 7847
subst 7823 7825 7672 7836 7848
refl 7819
law 7850
subst 7822 7818 7672 7849 7851
+ 7688 6809
+ 6538 7829
= 7853 7854
spec 7845 64 7846
spec 7855 7811 7856
subst 7817 7819 7673 7852 7857
* 6444 1
+ 6870 7859
+ 7028 7860
+ 7688 7660
= 7862 7829
= 7660 1
+ 64 7670
+ 6870 7865
+ 6538 7687
+ 7008 7867
= 7868 1
+ 6870 7670
+ 64 7870
+ 7008 7687
+ 6538 7872
= 7873 6809
= 7025 7767
spec 15 6870 1352
spec 7875 7670 7876
refl 7871
law 7878
subst 7874 7870 7811 7877 7879
spec 7027 7670 7035
subst 7869 7871 7812 7880 7881
= 7660 7025
= 7659 1
* 7678 1
* 7680 5
= 7886 1
+ 59 1740
+ 69 7729
= 7889 1
+ 64 1740
+ 6538 7729
= 7892 6809
refl 7891
law 7894
subst 7893 1740 7670 7743 7895
+ 1 7729
= 7889 7897
refl 7888
law 7899
subst 7898 59 64 6544 7900
subst 7890 7891 7865 7896 7901
spec 7786 1 7792
subst 7887 7888 7865 7902 7903
= 7659 64
refl 7859
law 7906
subst 7905 6444 7678 7804 7907
subst 7884 7885 7865 7904 7908
refl 7860
law 7910
subst 7883 7859 7865 7909 7911
subst 7864 7866 7812 7882 7912
refl 7861
law 7914
subst 7863 7860 7812 7913 7915
+ 1 7660
= 7661 7917
+ 7633 7860
refl 7919
law 7920
subst 7918 7633 7028 7737 7921
subst 7669 7861 7813 7916 7922
subst 7669 7813 7673 7858 7923
subst 7669 7673 7674 7810 7924
subst 7663 107 17 7668 7925
subst 7652 6444 121 7658 7926
mp 7647 7648 7927
intro 7928
mp 7644 1352 7929
intro 7930
gen 7931
mp 110 1352 7932
intro 7933
dne 7934
mp 7638 1352 7935
intro 7936
gen 7937
mp 125 1352 7938
intro 7939
dne 7940
intro 7941
intro 7942
gen 7943
gen 7944
gen 7945
gen 7946
mp 152 7632 7947
intro 7948
+ 2597 1
= 7950 127
imp 7951 83
all 7952
imp 7953 83
+ 6392 1
= 7955 2597
imp 7956 83
all 7957
imp 7958 83
+ 2597 8
= 7960 127
spec 7957 8 1352
+ 6392 18
= 7963 6875
+ 7653 1
= 7963 7965
= 7963 1
+ 106 230
+ 5 7968
+ 1 7969
+ 6444 107
+ 7653 6431
= 1 7972
= 7972 1
+ 7678 6875
+ 7680 6877
= 7976 1
+ 1 7968
+ 5 7978
spec 7500 1 7501
spec 32 7968 7980
+ 230 6875
+ 5 7982
+ 288 6877
+ 17 7984
= 7985 25
= 7984 1
+ 1 2597
+ 5 6392
= 7989 8
spec 1376 106 1377
refl 7988
law 7992
subst 7990 2597 7968 7991 7993
+ 288 8
+ 5 1361
= 7995 7996
+ 300 8
+ 5 1825
= 7998 7999
all 8000
spec 34 230 1352
spec 8001 1 8002
spec 7997 106 8003
subst 7987 7988 7978 7994 8004
refl 7983
law 8006
subst 7986 7982 7978 8005 8007
+ 7680 1
+ 17 1361
= 8009 8010
+ 129 1
= 8012 7497
all 8013
spec 23 5 1352
spec 8014 230 8015
spec 8011 6875 8016
subst 7977 7983 7979 8008 8017
subst 7977 7979 7970 7981 8018
+ 7678 107
+ 7680 6431
= 8021 8009
refl 8020
law 8023
subst 8022 107 6875 7002 8024
+ 1 6431
= 7972 8026
refl 7971
law 8028
subst 8027 6444 7678 7804 8029
subst 7974 8020 7975 8025 8030
subst 7974 7975 7970 8019 8031
subst 7973 7971 7970 8032 8029
+ 7968 13
+ 121 288
+ 5 17
+ 8035 8036
= 8037 1
+ 1 7678
+ 106 8039
+ 5 7680
+ 121 8041
= 8042 1
+ 106 7678
+ 1 8044
+ 121 7680
+ 5 8046
= 8047 8
+ 121 25
+ 17 122
= 8049 8050
spec 7067 5 7068
spec 8051 230 8052
refl 8045
law 8054
subst 8048 8044 7969 8053 8055
spec 7063 7678 7069
subst 8043 8045 7970 8056 8057
+ 230 13
+ 106 8059
+ 288 8036
+ 121 8061
= 8062 122
= 8061 1
+ 1 6444
+ 5 7653
= 8066 8
refl 8065
law 8068
subst 8067 6444 7678 7804 8069
spec 7997 5 8003
subst 8064 8065 8039 8070 8071
refl 8060
law 8073
subst 8063 8059 8039 8072 8074
+ 8035 1
+ 121 1361
= 8076 8077
+ 6444 1
= 8079 7064
all 8080
spec 23 106 1352
spec 8081 230 8082
spec 8078 13 8083
subst 8038 8060 8040 8075 8084
subst 8038 8040 7970 8058 8085
+ 7968 8
+ 8035 18
= 8088 8076
refl 8087
law 8090
subst 8089 8 13 7476 8091
+ 1 18
= 7963 8093
refl 7960
law 8095
subst 8094 2597 7968 7991 8096
subst 7967 8087 8034 8092 8097
subst 7967 8034 7970 8086 8098
subst 7967 7970 7971 8033 8099
subst 7966 107 17 7668 8100
subst 7964 6444 121 7658 8101
mp 7961 7962 8102
intro 8103
mp 7959 1352 8104
intro 8105
gen 8106
mp 110 1352 8107
intro 8108
dne 8109
mp 7954 1352 8110
intro 8111
gen 8112
mp 125 1352 8113
intro 8114
dne 8115
intro 8116
intro 8117
gen 8118
gen 8119
gen 8120
gen 8121
mp 139 7949 8122
intro 8123
= 1251 106
imp 8125 83
all 8126
imp 8127 83
= 7061 17
spec 8126 8 1352
+ 230 18
= 8131 1
= 8131 13
= 1 121
+ 230 17
= 1 8135
refl 6431
law 8137
subst 8136 6431 106 1352 8138
refl 106
law 8140
subst 8134 106 6431 8139 8141
+ 1 6877
+ 6431 1
+ 8135 5
= 1 8145
= 8145 1
+ 6877 1
+ 17 230
+ 8149 5
= 8150 1
+ 5 6901
spec 32 121 7980
+ 17 6444
= 8154 25
+ 1 230
= 1251 8156
spec 15 121 1352
spec 8157 1 8158
refl 7062
law 8160
subst 8155 122 6901 8159 8161
+ 8149 1
+ 17 1251
= 8163 8164
spec 8014 121 8015
spec 8165 1 8166
subst 8151 7062 8152 8162 8167
subst 8151 8152 8143 8153 8168
= 8145 13
spec 8157 5 8158
refl 8144
law 8172
subst 8170 6431 6877 8171 8173
subst 8147 8148 8143 8169 8174
subst 8146 8144 8143 8175 8173
+ 121 13
+ 230 8036
= 8178 1
+ 5 8135
= 8180 8
refl 8026
law 8182
subst 8181 6431 6877 8171 8183
all 7997
spec 34 121 1352
spec 8185 1 8186
spec 7066 5 8187
subst 8179 8026 8143 8184 8188
= 8131 1251
refl 7061
law 8191
subst 8190 8 13 7476 8192
subst 8132 8177 8143 8189 8193
subst 8132 8143 8144 8176 8194
subst 8133 6431 106 8142 8195
subst 8132 107 17 7668 8196
mp 8129 8130 8197
intro 8198
mp 8128 1352 8199
intro 8200
gen 8201
mp 110 1352 8202
intro 8203
dne 8204
mp 6738 1352 8205
intro 8206
gen 8207
mp 110 1352 8208
intro 8209
dne 8210
intro 8211
intro 8212
gen 8213
gen 8214
gen 8215
mp 120 8124 8216
intro 8217
= 1477 1
spec 100 0 1352
= 1475 1
subst 8221 5 1 1352 1479
mp 8219 8220 8222
intro 8223
intro 8224
gen 8225
gen 8226
mp 105 8218 8227
intro 8228
= 6706 178
spec 94 51 1352
= 1 6
subst 8232 178 1223 7245 7430
subst 7231 1223 178 8233 6710
mp 8230 8231 8234
intro 8235
gen 8236
mp 97 8229 8237
intro 8238
spec 89 1 1352
spec 3 1 1352
mp 3 8240 8241
intro 8242
gen 8243
mp 92 8239 8244
intro 8245
= 1618 1
spec 84 0 1352
mp 8247 8248 7235
intro 8249
gen 8250
mp 87 8246 8251
intro 8252
* 365 5
= 8254 1
* 1 18
* 5 365
= 8257 1
+ 6541 64
+ 6870 6538
= 8260 1
+ 70 64
+ 142 6538
+ 142 1
= 8263 8264
spec 66 1 1352
spec 65 5 8266
refl 8262
law 8268
subst 8265 64 59 8267 8269
= 8260 6950
spec 65 17 8266
refl 8259
law 8273
subst 8271 6541 70 8272 8274
subst 8261 8262 77 8270 8275
* 5 107
+ 6870 59
= 8277 8278
spec 73 17 6959
spec 8279 5 8280
subst 8258 8259 77 8276 8281
* 365 1
* 1 365
= 8283 8284
spec 66 18 1352
spec 8285 1 8286
subst 8255 8256 77 8282 8287
gen 8288
gen 8289
gen 8290
mp 81 8253 8291
intro 8292
* 17 7124
+ 69 205
= 8294 8295
imp 72 8296
all 8297
* 5 1618
* 5 0
+ 59 8300
= 8299 8301
ind 72
* 17 1477
= 8304 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 8308 8309
* 17 0
= 1 8311
mul0 5
law 8313
refl 8300
law 8315
subst 8312 8300 0 8314 8316
refl 8307
law 8318
subst 8310 0 8300 8317 8319
= 1 8308
add0 59
law 8322
subst 8321 8307 59 8323 8319
subst 8306 8307 8301 8320 8324
= 8304 70
refl 8299
law 8327
subst 8326 1618 1 7235 8328
subst 8305 59 8301 8325 8329
mp 8302 8303 8330
* 106 7141
= 8332 1
* 17 9
* 106 7139
= 8335 1
+ 68 17
* 106 18
+ 8338 106
= 8339 1
+ 71 17
+ 233 142
+ 8342 106
= 8343 1
+ 70 17
+ 69 8345
+ 142 106
+ 233 8347
+ 233 1
= 8348 8349
mulS 17 1
law 8351
subst 6761 205 8345 8352 6611
refl 8346
law 8354
subst 8350 8345 205 8353 8355
+ 8342 1
+ 233 8264
= 8357 8358
+ 2642 5
+ 8360 1
+ 2642 8
= 8361 8362
all 8363
spec 23 69 1352
spec 8364 70 8365
spec 8359 17 8366
subst 8344 8346 8295 8356 8367
= 8339 6875
refl 8337
law 8370
subst 8369 68 71 1352 8371
subst 8340 8341 8295 8368 8372
mulS 17 8
law 8374
subst 8336 8337 8295 8373 8375
= 8332 6607
refl 8294
law 8378
subst 8377 7124 9 7144 8379
subst 8333 8334 8295 8376 8380
intro 8381
gen 8382
mp 8298 8331 8383
gen 8384
gen 8385
mp 75 8293 8386
intro 8387
* 178 5
= 206 8389
imp 65 8390
all 8391
= 1734 48
ind 65
= 8300 1
* 0 5
= 1 8396
spec 49 1 1352
refl 48
law 8399
subst 8397 48 0 8398 8400
mul0 1
law 8402
subst 8395 0 48 8401 8403
mp 8393 8394 8404
= 6849 1
+ 59 5
+ 69 17
= 8408 1
+ 64 5
* 6 17
= 1 8411
spec 62 1 1352
spec 61 5 8413
refl 8389
law 8415
subst 8412 8389 8410 8414 8416
= 8408 42
refl 8407
law 8419
subst 8418 59 64 1352 8420
subst 8409 8410 8389 8417 8421
mulS 5 1
law 8423
subst 8406 8407 8389 8422 8424
intro 8425
gen 8426
mp 8392 8405 8427
gen 8428
mp 67 8388 8429
intro 8430
* 6 178
+ 206 178
= 8432 8433
imp 61 8434
all 8435
* 178 0
+ 1734 0
= 8437 8438
ind 61
* 6 0
= 8441 1
+ 8300 0
= 1 8443
add0 1734
law 8445
refl 8438
law 8447
subst 8444 8438 1734 8446 8448
= 1 8300
refl 1734
law 8451
subst 8450 1734 0 8403 8452
subst 749 1734 8438 8449 8453
mul0 178
law 8455
subst 8442 0 8438 8454 8456
mp 8439 8440 8457
* 153 6
= 8459 1
+ 58 6
* 153 5
+ 8462 153
= 8463 1
+ 60 6
+ 69 5
+ 8466 153
= 8467 1
+ 60 5
s 8469
+ 8466 17
s 8471
= 8472 1
+ 8407 1
s 8474
+ 8408 5
s 8476
= 8477 1
+ 8407 178
+ 8408 6
= 8480 7454
= 1 6849
refl 206
law 8483
subst 8482 206 8407 8424 8484
refl 8479
law 8486
subst 8481 8407 206 8485 8487
= 1 8480
addS 8407 1
law 8490
subst 8489 8479 8475 8491 8487
subst 8478 8479 8433 8488 8492
= 8472 178
+ 8466 1
+ 8309 5
= 8495 8496
+ 233 5
+ 8498 1
+ 8349 5
= 8499 8500
all 8501
spec 29 59 1352
spec 8502 1 8503
spec 8497 5 8504
refl 8470
law 8506
subst 8494 8469 8474 8505 8507
subst 8473 8475 8433 8493 8508
addS 60 5
law 8510
subst 8468 8470 8433 8509 8511
= 8463 7458
refl 8461
law 8514
subst 8513 58 60 1352 8515
subst 8464 8465 8433 8512 8516
mulS 6 1
law 8518
subst 8460 8461 8433 8517 8519
intro 8520
gen 8521
mp 8436 8458 8522
gen 8523
mp 63 8431 8524
intro 8525
* 51 178
= 8527 178
imp 56 8528
all 8529
* 51 0
= 8531 0
ind 56
mul0 51
law 8534
mp 8532 8533 8535
* 51 6
= 8537 1
+ 55 51
+ 273 51
= 8540 1
+ 55 0
s 8542
+ 273 0
s 8544
= 8545 1
s 55
= 274 178
refl 8547
law 8549
subst 8548 55 1 1352 8550
= 8545 178
add0 55
law 8553
refl 8543
law 8555
subst 8552 8542 55 8554 8556
subst 8546 8547 178 8551 8557
addS 55 0
law 8559
subst 8541 8543 178 8558 8560
mulS 51 1
law 8562
subst 8538 8539 178 8561 8563
intro 8564
gen 8565
mp 8530 8536 8566
mp 57 8526 8567
intro 8568
= 6948 1
+ 1734 1
+ 8300 5
= 8572 1
= 8572 13
refl 8571
law 8575
subst 8574 1734 0 8403 8576
subst 8573 2 1 8241 8577
mulS 1 0
law 8579
subst 8570 8571 1 8578 8580
gen 8581
mp 54 8569 8582
intro 8583
= 6581 0
imp 49 8585
all 8586
= 1738 0
ind 49
mp 8588 8589 1763
= 6600 1
+ 48 0
+ 8396 0
= 8593 1
add0 48
law 8595
subst 8594 48 0 1352 8596
mulS 0 1
law 8598
subst 8591 8592 0 8597 8599
intro 8600
gen 8601
mp 8587 8590 8602
mp 50 8584 8603
intro 8604
= 107 25
imp 8606 6768
= 122 8
imp 8608 6589
all 8609
spec 40 17 1352
spec 8610 5 8611
spec 8607 1 8612
= 129 1
= 7539 1
spec 14 5 6709
subst 8615 13 8 8616 1352
subst 8614 42 8 8617 7581
mp 36 8613 8618
intro 8619
gen 8620
gen 8621
gen 8622
mp 47 8605 8623
intro 8624
+ 17 178
= 8626 7124
imp 8627 37
imp 38 8628
all 8629
= 1477 1618
imp 8631 98
ind 38
subst 8221 1618 1 7235 1352
subst 1466 1477 1 8634 1482
intro 8635
mp 8632 8633 8636
= 7535 9
inj 25 8
law 8639
+ 106 6
= 8641 1
subst 8642 7124 9 7144 1352
= 1 8641
addS 17 1
law 8645
refl 8626
law 8647
subst 8644 8626 7535 8646 8648
subst 7537 8626 9 8643 8649
mp 8638 8640 8650
mp 36 1352 8651
intro 8652
intro 8653
gen 8654
mp 8630 8637 8655
gen 8656
gen 8657
mp 41 8625 8658
intro 8659
+ 106 18
= 8661 1
+ 365 5
= 8663 1
+ 8036 1
+ 17 106
+ 8666 1
+ 17 107
= 8667 8668
spec 8014 17 8015
spec 8669 1 8670
= 8663 13
spec 7550 5 7551
refl 19
law 8674
subst 8672 18 8036 8673 8675
subst 8664 8665 31 8671 8676
= 1 8663
+ 365 1
+ 106 25
= 8679 8680
= 8144 7061
all 8682
spec 23 17 1352
spec 8683 5 8684
spec 8681 1 8685
subst 8678 19 20 8686 8675
subst 8662 19 31 8677 8687
gen 8688
gen 8689
gen 8690
mp 35 8660 8691
intro 8692
+ 17 13
+ 129 17
= 1 8695
spec 8683 1 8684
spec 8013 5 8697
refl 26
law 8699
subst 8696 26 8694 8698 8700
= 8661 107
refl 20
law 8703
subst 8702 8 13 7476 8704
subst 8662 8694 26 8701 8705
subst 8664 20 26 8706 8686
gen 8707
gen 8708
gen 8709
mp 30 8693 8710
intro 8711
+ 18 178
+ 17 7124
= 8713 8714
imp 21 8715
all 8716
+ 8 0
+ 5 1618
= 8718 8719
ind 21
+ 18 0
= 8722 1
= 18 25
= 1 1477
refl 1618
law 8726
subst 8725 1618 1 7235 8727
refl 8
law 8729
subst 8724 1 1618 8728 8730
add0 8
law 8732
subst 8723 8 8719 8731 8733
mp 8720 8721 8734
+ 365 6
= 8736 1
s 19
s 8663
= 8739 1
s 20
s 8661
= 8742 1
+ 17 9
+ 106 7139
= 8745 107
refl 8744
law 8747
subst 8746 9 7124 7147 8748
= 1 8745
addS 17 8
law 8751
subst 8750 8744 8741 8752 8748
subst 8743 8744 8714 8749 8753
= 8739 178
refl 8738
law 8756
subst 8755 19 20 1352 8757
subst 8740 8741 8714 8754 8758
addS 18 1
law 8760
subst 8737 8738 8714 8759 8761
intro 8762
gen 8763
mp 8717 8735 8764
gen 8765
gen 8766
mp 24 8712 8767
intro 8768
+ 178 5
= 7124 8770
imp 14 8771
all 8772
= 1618 2
ind 14
= 1 1536
refl 2
law 8777
subst 8776 2 1 8241 8778
subst 8219 1 2 8779 7235
mp 8774 8775 8780
s 13
+ 6 17
= 1 8783
spec 11 1 1352
spec 10 5 8785
refl 8770
law 8787
subst 8784 8770 8782 8786 8788
= 7139 178
refl 9
law 8791
subst 8790 8 13 1352 8792
subst 7140 8782 8770 8789 8793
subst 7466 9 8770 8794 7144
intro 8795
gen 8796
mp 8773 8781 8797
gen 8798
mp 16 8769 8799
intro 8800
+ 6 178
s 7124
= 8802 8803
imp 10 8804
all 8805
+ 178 0
= 8807 7232
ind 10
+ 6 0
= 8810 1
subst 7408 1 1618 8728 7430
add0 178
law 8813
subst 8811 178 7232 8812 8814
mp 8808 8809 8815
+ 153 6
= 8817 1
s 7
s 7467
= 8820 1
s 9
s 7139
= 8823 178
refl 8822
law 8825
subst 8824 9 7124 7147 8826
= 8820 178
refl 8819
law 8829
subst 8828 7 9 1352 8830
subst 8821 8822 8803 8827 8831
addS 6 1
law 8833
subst 8818 8819 8803 8832 8834
intro 8835
gen 8836
mp 8806 8816 8837
gen 8838
mp 12 8801 8839
intro 8840
+ 0 178
= 8842 178
imp 3 8843
all 8844
= 265 0
ind 3
mp 8846 8847 1548
+ 0 6
= 8849 1
s 2
s 1536
= 8852 178
refl 8851
law 8854
subst 8853 2 1 1352 8855
addS 0 1
law 8857
subst 8850 8851 178 8856 8858
intro 8859
gen 8860
mp 8845 8848 8861
mp 4 8841 8862"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n9) → False)) → False))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) = 0) → (((((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → False)) → False) → False)) → False))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n4) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n15 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n15) = n2) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n5) + n15) = n4) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, ((((Nat.succ (n9 + n10)) + n15) = (n13 + n14)) → False)) → False))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((Nat.succ n8) + n11) = n7))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (((Nat.succ n10) + n11) = n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (((n7 * n8) = 0) ∧ (((n9 * n10) = 0) ∧ (((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2)) → ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n4)) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n15) = n2)) → ((∃ n15 : Nat, (((Nat.succ n5) + n15) = n4)) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (∃ n15 : Nat, (((Nat.succ (n9 + n10)) + n15) = (n13 + n14))))))))))))))))))))))))))))))) :=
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
