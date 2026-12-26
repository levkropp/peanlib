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
+ 32 5
s 35
+ 36 10
= 37 1
bot
imp 38 39
all 40
imp 41 39
s 9
+ 43 10
= 44 6
imp 45 39
all 46
imp 47 39
v n8
* 49 18
v n9
* 51 21
+ 50 52
+ 15 53
+ 54 3
* 51 18
* 49 21
+ 56 57
+ 27 58
+ 59 32
= 55 60
v n7
+ 49 62
+ 63 10
+ 1 5
= 64 65
imp 66 39
all 67
imp 68 39
imp 42 69
imp 61 70
imp 12 71
imp 8 72
all 73
all 74
all 75
all 76
imp 77 39
imp 48 78
imp 79 39
imp 80 39
imp 42 81
imp 82 39
s 5
+ 84 10
= 85 1
imp 86 39
all 87
imp 88 39
imp 83 89
imp 34 90
imp 12 91
imp 8 92
imp 4 93
all 94
all 95
all 96
all 97
all 98
all 99
s 0
+ 101 10
v n6
= 102 103
imp 104 39
all 105
imp 106 39
imp 83 107
imp 34 108
imp 12 109
imp 8 110
imp 4 111
all 112
all 113
all 114
all 115
all 116
all 117
* 103 0
= 119 3
* 1 5
= 121 3
* 6 9
= 123 3
* 1 1
+ 125 13
+ 14 16
* 0 127
* 9 6
+ 129 123
* 103 130
+ 128 131
+ 126 132
+ 133 3
* 5 1
+ 135 121
* 103 127
* 0 130
+ 137 138
+ 136 139
+ 140 32
= 134 141
+ 32 1
s 143
+ 144 10
= 145 0
imp 146 39
all 147
imp 148 39
s 6
+ 150 10
= 151 5
imp 152 39
all 153
imp 154 39
v n10
* 156 21
+ 56 157
+ 15 158
+ 159 3
* 156 18
+ 161 52
+ 27 162
+ 163 32
= 160 164
+ 51 49
+ 166 10
= 167 65
imp 168 39
all 169
imp 170 39
imp 42 171
imp 165 172
imp 12 173
imp 8 174
all 175
all 176
all 177
all 178
imp 179 39
imp 155 180
imp 181 39
imp 182 39
imp 149 183
imp 184 39
= 103 17
imp 186 39
imp 185 187
imp 142 188
imp 124 189
imp 122 190
imp 120 191
all 192
all 193
all 194
all 195
all 196
all 197
all 198
* 51 49
= 200 3
* 62 103
= 202 3
* 62 62
* 103 103
+ 204 205
* 0 0
+ 207 125
* 49 208
* 1 0
+ 210 2
* 51 211
+ 209 212
+ 206 213
+ 214 3
* 103 62
+ 216 202
* 51 208
* 49 211
+ 218 219
+ 217 220
+ 221 32
= 215 222
+ 32 62
s 224
+ 225 10
= 226 49
imp 227 39
all 228
imp 229 39
v n12
* 231 18
v n13
* 233 21
+ 232 234
+ 15 235
+ 236 3
* 233 18
* 231 21
+ 238 239
+ 27 240
+ 241 32
= 237 242
v n11
+ 231 244
+ 245 10
= 246 65
imp 247 39
all 248
imp 249 39
imp 42 250
imp 243 251
imp 12 252
imp 8 253
all 254
all 255
all 256
all 257
imp 258 39
imp 107 259
imp 260 39
imp 261 39
imp 230 262
imp 263 39
imp 264 73
imp 223 265
imp 4 266
imp 203 267
imp 201 268
all 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
imp 279 39
imp 199 280
imp 281 39
imp 282 39
imp 118 283
imp 284 39
imp 285 39
imp 100 286
imp 287 39"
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
+ 51 5
s 218
+ 219 1
= 220 17
imp 221 89
all 222
imp 223 89
= 7 17
imp 225 89
all 226
imp 227 89
imp 224 228
all 229
all 230
v n5
* 232 127
= 233 0
* 112 17
= 235 0
= 59 0
* 112 112
* 17 17
+ 238 239
* 5 5
* 1 1
+ 241 242
* 127 243
+ 64 59
* 232 245
+ 244 246
+ 240 247
+ 248 0
* 17 112
+ 250 235
* 232 243
* 127 245
+ 252 253
+ 251 254
+ 255 51
= 249 256
+ 51 112
s 258
+ 259 1
= 260 127
imp 261 89
all 262
imp 263 89
v n8
* 265 243
v n9
* 267 245
+ 266 268
+ 240 269
+ 270 0
* 267 243
* 265 245
+ 272 273
+ 251 274
+ 275 51
= 271 276
v n7
+ 265 278
+ 279 1
+ 127 112
= 280 281
imp 282 89
all 283
imp 284 89
imp 264 285
imp 277 286
imp 237 287
imp 236 288
all 289
all 290
all 291
all 292
imp 293 89
imp 228 294
imp 295 89
imp 296 89
imp 264 297
imp 298 89
s 112
+ 300 1
= 301 127
imp 302 89
all 303
imp 304 89
imp 299 305
imp 257 306
imp 237 307
imp 236 308
imp 234 309
all 310
all 311
all 312
all 313
all 314
all 315
+ 232 17
= 317 281
= 113 18
+ 232 1
+ 127 5
= 320 321
imp 319 322
imp 318 323
all 324
all 325
all 326
all 327
all 328
all 329
+ 278 127
v n6
+ 332 232
= 331 333
+ 278 112
+ 335 128
+ 332 17
+ 232 5
+ 337 338
= 336 339
imp 319 340
imp 334 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
+ 5 17
+ 1 112
= 351 352
imp 319 353
all 354
all 355
all 356
all 357
+ 243 0
* 8 8
+ 245 360
= 359 361
imp 237 362
all 363
all 364
= 18 113
imp 319 366
all 367
all 368
all 369
all 370
* 232 5
* 127 1
+ 372 373
* 112 1
+ 69 375
+ 374 376
* 127 5
* 232 1
+ 378 379
+ 148 70
+ 380 381
= 377 382
imp 318 383
all 384
all 385
all 386
all 387
all 388
all 389
* 278 112
* 332 17
+ 391 392
+ 393 380
* 332 112
* 278 17
+ 395 396
+ 397 374
= 394 398
imp 319 399
imp 334 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407
all 408
+ 112 17
* 410 410
* 127 360
+ 411 412
* 232 360
+ 51 414
= 413 415
imp 257 416
imp 237 417
imp 236 418
all 419
all 420
all 421
all 422
all 423
all 424
= 5 0
imp 183 426
imp 237 427
all 428
all 429
imp 228 182
imp 237 431
all 432
all 433
s 51
+ 435 1
= 436 18
imp 437 89
all 438
imp 439 89
imp 224 440
imp 237 441
all 442
all 443
s 127
+ 445 1
= 446 112
imp 447 89
all 448
imp 449 89
+ 51 1
= 451 17
imp 452 89
all 453
imp 454 89
s 146
+ 456 1
= 457 148
imp 458 89
all 459
imp 460 89
imp 108 461
imp 455 462
imp 450 463
all 464
all 465
all 466
all 467
= 451 6
imp 469 89
all 470
imp 471 89
all 472
= 436 5
imp 474 89
all 475
imp 476 89
= 436 241
imp 478 89
all 479
imp 480 89
imp 477 481
all 482
s 232
+ 484 1
= 485 332
imp 486 89
all 487
imp 488 89
imp 264 489
imp 416 490
imp 237 491
imp 236 492
imp 234 493
all 494
all 495
all 496
all 497
all 498
all 499
imp 299 489
imp 257 501
imp 237 502
imp 236 503
imp 234 504
all 505
all 506
all 507
all 508
all 509
all 510
imp 191 228
all 512
all 513
s 133
+ 515 1
= 516 135
imp 517 89
all 518
imp 519 89
imp 108 520
imp 450 521
all 522
all 523
all 524
all 525
= 451 5
imp 527 89
all 528
imp 529 89
= 451 69
imp 531 89
all 532
imp 533 89
imp 530 534
imp 455 535
all 536
all 537
= 436 17
imp 539 89
all 540
imp 541 89
s 242
= 241 543
imp 544 89
imp 542 545
all 546
all 547
* 332 232
= 549 0
* 127 112
= 551 0
= 69 0
* 281 281
* 18 18
* 232 555
+ 554 556
* 332 555
+ 51 558
= 557 559
+ 51 127
s 561
+ 562 1
= 563 232
imp 564 89
all 565
imp 566 89
= 332 242
imp 568 89
imp 567 569
imp 560 570
imp 553 571
imp 552 572
imp 550 573
all 574
all 575
all 576
all 577
all 578
all 579
all 580
* 127 127
+ 582 238
+ 239 241
* 232 584
* 5 17
+ 586 69
* 332 587
+ 585 588
+ 583 589
+ 590 0
* 112 127
+ 592 551
* 332 584
* 232 587
+ 594 595
+ 593 596
+ 597 51
= 591 598
= 160 112
imp 600 89
all 601
imp 602 89
v n10
* 604 245
+ 272 605
+ 240 606
+ 607 0
* 604 243
+ 609 268
+ 251 610
+ 611 51
= 608 612
+ 267 265
+ 614 1
= 615 281
imp 616 89
all 617
imp 618 89
imp 264 619
imp 613 620
imp 237 621
imp 236 622
all 623
all 624
all 625
all 626
imp 627 89
imp 603 628
imp 629 89
imp 630 89
imp 567 631
imp 632 89
imp 633 569
imp 599 634
imp 553 635
imp 552 636
imp 550 637
all 638
all 639
all 640
all 641
all 642
all 643
all 644
* 267 265
= 646 0
* 278 332
= 648 0
* 278 278
* 332 332
+ 650 651
* 232 232
+ 653 582
* 265 654
* 127 232
+ 656 233
* 267 657
+ 655 658
+ 652 659
+ 660 0
* 332 278
+ 662 648
* 267 654
* 265 657
+ 664 665
+ 663 666
+ 667 51
= 661 668
+ 51 278
s 670
+ 671 1
= 672 265
imp 673 89
all 674
imp 675 89
v n12
* 677 243
v n13
* 679 245
+ 678 680
+ 240 681
+ 682 0
* 679 243
* 677 245
+ 684 685
+ 251 686
+ 687 51
= 683 688
v n11
+ 677 690
+ 691 1
= 692 281
imp 693 89
all 694
imp 695 89
imp 264 696
imp 689 697
imp 237 698
imp 236 699
all 700
all 701
all 702
all 703
imp 704 89
imp 489 705
imp 706 89
imp 707 89
imp 676 708
imp 709 89
imp 710 289
imp 669 711
imp 234 712
imp 649 713
imp 647 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
imp 725 89
imp 645 726
imp 727 89
imp 728 89
imp 511 729
imp 730 89
hyp
mp 316 732 732
mp 511 732 732
mp 645 732 732
mp 725 735 732
intro 736
mp 728 734 737
intro 738
mp 731 733 739
intro 740
intro 741
= 70 0
+ 239 242
* 267 744
* 1 17
+ 746 70
* 604 747
+ 745 748
+ 583 749
+ 750 0
* 604 744
* 267 747
+ 752 753
+ 593 754
+ 755 51
= 751 756
+ 232 127
= 615 758
imp 759 89
all 760
imp 761 89
imp 567 762
imp 757 763
imp 743 764
imp 552 765
* 690 245
+ 609 767
+ 654 768
+ 769 0
* 690 243
+ 771 605
+ 657 772
+ 773 51
= 770 774
+ 51 232
s 776
+ 777 1
= 778 332
imp 779 89
all 780
imp 781 89
+ 604 267
+ 783 1
= 784 333
imp 785 89
all 786
imp 787 89
imp 782 788
imp 775 789
imp 237 790
imp 234 791
all 792
= 392 0
+ 651 239
+ 771 685
+ 795 796
+ 797 0
* 17 332
+ 799 392
+ 678 767
+ 800 801
+ 802 51
= 798 803
= 260 278
imp 805 89
all 806
imp 807 89
+ 690 604
+ 809 1
= 810 335
imp 811 89
all 812
imp 813 89
imp 808 814
imp 804 815
imp 237 816
imp 794 817
all 818
all 819
spec 703 112 732
spec 820 17 821
spec 793 5 822
spec 766 1 823
mp 236 824 732
mp 237 825 732
mp 277 826 732
mp 264 827 732
intro 828
mp 704 732 732
intro 830
intro 831
mp 706 732 832
intro 833
dne 834
mp 704 829 835
intro 836
mp 489 732 732
intro 838
intro 839
mp 706 732 840
intro 841
dne 842
mp 489 837 843
intro 844
mp 707 732 732
intro 846
intro 847
mp 709 732 848
intro 849
dne 850
mp 707 845 851
intro 852
mp 676 732 732
intro 854
intro 855
mp 709 732 856
intro 857
dne 858
mp 676 853 859
intro 860
mp 710 861 732
intro 862
intro 863
intro 864
intro 865
intro 866
intro 867
intro 868
intro 869
intro 870
gen 871
gen 872
gen 873
gen 874
gen 875
gen 876
gen 877
gen 878
gen 879
gen 880
mp 725 742 881
intro 882
* 758 758
* 332 411
+ 884 885
* 278 411
+ 51 887
= 886 888
= 278 242
imp 890 89
imp 782 891
imp 889 892
imp 236 893
imp 234 894
imp 649 895
* 265 278
= 897 0
= 378 0
* 333 333
* 321 321
* 278 901
+ 900 902
* 265 901
+ 51 904
= 903 905
+ 51 332
s 907
+ 908 1
= 909 278
imp 910 89
all 911
imp 912 89
= 265 242
imp 914 89
imp 913 915
imp 906 916
imp 899 917
imp 550 918
imp 898 919
all 920
+ 278 332
* 922 922
* 265 555
+ 923 924
* 267 555
+ 51 926
= 925 927
= 267 242
imp 929 89
imp 676 930
imp 928 931
imp 553 932
imp 649 933
imp 647 934
all 935
all 936
* 604 267
= 938 0
* 265 112
= 940 0
+ 265 112
* 942 942
+ 943 926
* 604 555
+ 51 945
= 944 946
= 563 267
imp 948 89
all 949
imp 950 89
= 604 242
imp 952 89
imp 951 953
imp 947 954
imp 553 955
imp 941 956
imp 939 957
all 958
all 959
all 960
* 690 604
= 962 0
+ 554 945
* 690 555
+ 51 965
= 964 966
= 690 242
imp 968 89
imp 567 969
imp 967 970
imp 553 971
imp 552 972
imp 963 973
all 974
all 975
all 976
all 977
* 677 232
= 979 0
* 677 555
+ 51 981
= 557 982
= 677 242
imp 984 89
imp 567 985
imp 983 986
imp 553 987
imp 552 988
imp 980 989
all 990
all 991
all 992
all 993
all 994
spec 580 332 732
spec 995 232 996
spec 978 127 997
spec 961 112 998
spec 937 17 999
spec 921 5 1000
spec 896 1 1001
mp 550 1002 732
mp 552 1003 732
mp 553 1004 732
mp 560 1005 732
mp 567 1006 732
intro 1007
= 375 0
+ 238 242
* 332 1010
* 1 112
+ 1012 375
* 278 1013
+ 1011 1014
+ 654 1015
+ 1016 0
* 278 1010
* 332 1013
+ 1018 1019
+ 657 1020
+ 1021 51
= 1017 1022
* 113 113
* 332 1024
+ 884 1025
* 278 1024
+ 51 1027
= 1026 1028
imp 1023 1029
imp 1009 1030
imp 234 1031
+ 651 653
* 278 243
+ 1034 273
+ 1033 1035
+ 1036 0
* 232 332
+ 1038 549
* 278 245
+ 266 1040
+ 1039 1041
+ 1042 51
= 1037 1043
* 278 360
+ 900 1045
* 265 360
+ 51 1047
= 1046 1048
imp 1044 1049
imp 237 1050
imp 550 1051
all 1052
= 396 0
+ 650 239
+ 1055 269
+ 1056 0
* 17 278
+ 1058 396
+ 1059 274
+ 1060 51
= 1057 1061
+ 278 17
* 1063 1063
+ 1064 1047
* 267 360
+ 51 1066
= 1065 1067
imp 1062 1068
imp 237 1069
imp 1054 1070
all 1071
all 1072
+ 411 1066
* 604 360
+ 51 1075
= 1074 1076
imp 613 1077
imp 237 1078
imp 236 1079
all 1080
all 1081
all 1082
+ 244 767
+ 240 1084
+ 1085 0
+ 771 253
+ 251 1087
+ 1088 51
= 1086 1089
* 690 360
+ 51 1091
= 413 1092
imp 1090 1093
imp 237 1094
imp 236 1095
all 1096
all 1097
all 1098
all 1099
spec 424 332 732
spec 1100 232 1101
spec 1083 127 1102
spec 1073 112 1103
spec 1053 17 1104
spec 1032 5 1105
mp 552 1106 732
mp 553 1107 732
mp 599 1108 732
mp 560 1008 1109
intro 1110
mp 627 732 732
intro 1112
intro 1113
mp 629 732 1114
intro 1115
dne 1116
mp 627 1111 1117
intro 1118
mp 603 732 732
intro 1120
intro 1121
mp 629 732 1122
intro 1123
dne 1124
mp 603 1119 1125
intro 1126
mp 630 732 732
intro 1128
intro 1129
mp 632 732 1130
intro 1131
dne 1132
mp 630 1127 1133
intro 1134
mp 567 732 732
intro 1136
intro 1137
mp 632 732 1138
intro 1139
dne 1140
mp 567 1135 1141
intro 1142
mp 633 1143 732
intro 1144
intro 1145
intro 1146
intro 1147
intro 1148
gen 1149
gen 1150
gen 1151
gen 1152
gen 1153
gen 1154
gen 1155
mp 645 883 1156
intro 1157
= 436 758
imp 1159 89
all 1160
imp 1161 89
s 332
+ 1163 1
= 1164 278
imp 1165 89
all 1166
imp 1167 89
= 232 0
* 1 18
* 1170 1170
s 1171
= 554 1172
= 436 333
imp 1174 89
all 1175
imp 1176 89
= 884 543
imp 1178 89
imp 1177 1179
spec 547 281 732
spec 1180 1170 1181
mp 1162 1182 732
= 884 1
= 886 1
* 1 411
+ 51 1186
* 5 410
* 1188 1188
s 1189
= 1187 1190
= 1 278
refl 332
law 1193
subst 1192 332 242 732 1194
* 241 411
+ 51 1196
= 1197 1
* 1 241
* 1 1199
* 1 586
* 1 1201
* 1 239
* 1 1203
+ 1202 1204
+ 1202 1205
+ 1200 1206
+ 51 1207
= 1 1190
= 1190 1
+ 1207 51
* 5 239
* 5 1212
* 5 250
* 5 1214
* 5 238
* 5 1216
+ 1215 1217
+ 1215 1218
+ 1213 1219
+ 1220 51
= 1221 1
+ 51 1206
+ 1200 1223
+ 1213 451
+ 1213 1
+ 51 1226
= 1225 1227
* 17 238
* 17 1229
+ 1230 8
+ 1230 1
+ 5 1232
= 1231 1233
all 1234
spec 34 1200 732
spec 1235 51 1236
spec 1228 1206 1237
+ 1206 51
+ 1200 1239
+ 1219 51
+ 1213 1241
= 1242 1226
= 1241 1
+ 51 1205
+ 1202 1245
+ 1215 451
+ 1215 1
+ 51 1248
= 1247 1249
* 17 592
* 17 1251
+ 1252 8
+ 1252 1
+ 5 1254
= 1253 1255
all 1256
spec 34 1202 732
spec 1257 51 1258
spec 1250 1205 1259
+ 1205 51
+ 1202 1261
+ 1218 51
+ 1215 1263
= 1264 1248
= 1263 1
+ 51 1204
+ 1202 1267
spec 1250 1204 1259
+ 1204 51
+ 1202 1270
+ 1217 51
+ 1215 1272
= 1273 1248
+ 1217 1
+ 1 1217
= 1275 1276
spec 15 1204 732
spec 1277 51 1278
refl 1271
law 1280
subst 1274 1270 1267 1279 1281
+ 1218 1
+ 1215 1275
= 1283 1284
+ 1252 5
+ 1286 1
= 1287 1253
all 1288
spec 23 1202 732
spec 1289 1204 1290
spec 1285 51 1291
subst 1266 1271 1268 1282 1292
subst 1266 1268 1245 1269 1293
refl 1262
law 1295
subst 1265 1261 1245 1294 1296
+ 1219 1
+ 1215 1283
= 1298 1299
spec 1289 1205 1290
spec 1300 51 1301
subst 1244 1262 1246 1297 1302
subst 1244 1246 1223 1260 1303
refl 1240
law 1305
subst 1243 1239 1223 1304 1306
+ 1220 1
+ 1213 1298
= 1308 1309
+ 1230 5
+ 1311 1
= 1312 1231
all 1313
spec 23 1200 732
spec 1314 1206 1315
spec 1310 51 1316
subst 1222 1240 1224 1307 1317
subst 1222 1224 1208 1238 1318
s 1207
= 1 1221
+ 1207 0
s 1322
+ 1220 0
s 1324
= 1325 184
add0 1207
law 1327
refl 1323
law 1329
subst 1326 1322 1207 1328 1330
addS 1207 0
law 1332
subst 1222 1323 1320 1331 1333
refl 1211
law 1335
subst 1321 1211 1320 1334 1336
= 1190 184
= 1189 1
+ 64 746
* 1340 1340
* 5 112
+ 586 1342
* 1343 1343
= 1344 1
+ 1200 1202
+ 1346 1205
+ 1213 1215
+ 1348 1
+ 1213 1248
= 1349 1350
spec 1314 1202 1315
spec 1351 1205 1352
* 64 1340
* 746 1340
+ 1354 1355
* 586 1343
* 1342 1343
+ 1357 1358
= 1359 1
+ 1346 1355
+ 1348 1358
= 1362 1349
= 1358 1
* 746 64
* 746 746
+ 1365 1366
* 1342 586
* 1342 1342
+ 1368 1369
= 1370 1
+ 1202 1366
+ 1215 1369
= 1373 1248
= 1369 1
* 17 746
* 1 1376
* 112 1342
* 5 1378
= 1379 59
= 1378 1
* 746 17
* 1342 1
* 5 375
= 1383 1384
spec 86 1 732
spec 85 17 1386
spec 1385 17 1387
* 70 17
* 148 112
= 1390 1012
= 375 1012
spec 66 17 732
spec 1392 1 1393
refl 1389
law 1395
subst 1391 70 746 1394 1396
= 1 1390
* 148 1
* 112 59
= 1399 1400
* 378 1
* 127 59
= 1402 1403
all 1404
spec 86 17 732
spec 1405 1 1406
spec 1401 17 1407
subst 1398 1389 1376 1408 1396
subst 1381 1389 1382 1397 1409
subst 1381 1382 1203 1388 1410
refl 1377
law 1412
subst 1380 1376 1203 1411 1413
spec 1385 746 1387
subst 1375 1377 1204 1414 1415
refl 1372
law 1417
subst 1374 1366 1204 1416 1418
+ 1 1369
= 1370 1420
= 1368 1
* 17 64
* 1 1423
* 112 586
* 5 1425
= 1426 59
= 1425 1
* 1 69
* 5 235
= 1430 59
spec 1392 5 1393
refl 1429
law 1433
subst 1431 69 586 1432 1434
* 746 5
spec 1385 5 1387
* 70 5
* 148 17
= 1439 746
refl 1438
law 1441
subst 1440 70 746 1394 1442
= 1 1439
spec 1401 5 1407
subst 1444 1438 1423 1445 1442
subst 1428 1438 1436 1443 1446
subst 1428 1436 1429 1437 1447
subst 1428 1429 1201 1435 1448
refl 1424
law 1450
subst 1427 1423 1201 1449 1451
spec 1385 64 1387
subst 1422 1424 1202 1452 1453
refl 1367
law 1455
subst 1421 1365 1202 1454 1456
subst 1371 1372 1205 1419 1457
+ 586 1
* 1342 1459
+ 1368 1383
= 1460 1461
* 17 127
* 1463 8
* 1463 5
* 1463 1
+ 1465 1466
= 1464 1467
all 1468
spec 74 746 732
spec 1469 64 1470
spec 1462 746 1471
subst 1364 1367 1205 1458 1472
refl 1361
law 1474
subst 1363 1355 1205 1473 1475
+ 1 1358
= 1359 1477
= 1357 1
* 64 64
* 64 746
+ 1480 1481
* 586 586
* 586 1342
+ 1483 1484
= 1485 1
+ 1200 1481
+ 1213 1484
= 1488 1226
= 1484 1
* 5 746
* 1 1491
* 17 1342
* 5 1493
= 1494 59
= 1493 1
* 64 17
* 586 1
* 5 70
= 1498 1499
spec 85 5 1386
spec 1500 17 1501
* 59 17
* 69 112
= 1504 1012
= 70 746
spec 66 5 732
spec 1506 1 1507
refl 1503
law 1509
subst 1505 59 64 1508 1510
= 1 1504
all 1401
spec 86 5 732
spec 1513 1 1514
spec 84 17 1515
subst 1512 1503 1491 1516 1510
subst 1496 1503 1497 1511 1517
subst 1496 1497 1201 1502 1518
refl 1492
law 1520
subst 1495 1491 1201 1519 1521
spec 1500 746 1501
subst 1490 1492 1202 1522 1523
refl 1487
law 1525
subst 1489 1481 1202 1524 1526
+ 1 1484
= 1485 1528
= 1483 1
* 5 64
* 1 1531
* 17 586
* 5 1533
= 1534 59
= 1533 1
* 64 5
spec 1500 5 1501
* 59 5
* 69 17
= 1540 746
refl 1539
law 1542
subst 1541 59 64 1508 1543
= 1 1540
spec 84 5 1515
subst 1545 1539 1531 1546 1543
subst 1536 1539 1537 1544 1547
subst 1536 1537 1199 1538 1548
refl 1532
law 1550
subst 1535 1531 1199 1549 1551
spec 1500 64 1501
subst 1530 1532 1200 1552 1553
refl 1482
law 1555
subst 1529 1480 1200 1554 1556
subst 1486 1487 1346 1527 1557
* 586 1459
+ 1483 1498
= 1559 1560
* 250 8
* 250 5
* 250 1
+ 1563 1564
= 1562 1565
all 1566
spec 74 64 732
spec 1567 64 1568
spec 1561 746 1569
subst 1479 1482 1346 1558 1570
refl 1356
law 1572
subst 1478 1354 1346 1571 1573
subst 1360 1361 1347 1476 1574
* 1343 1
+ 1498 1383
= 1576 1577
+ 250 5
* 1579 1
+ 1564 59
= 1580 1581
all 1582
spec 80 64 732
spec 1583 746 1584
spec 1578 1340 1585
subst 1345 1356 1347 1575 1586
subst 1345 1347 1207 1353 1587
* 1340 1170
* 1343 1188
= 1590 1576
= 1188 1
* 1 351
* 5 25
+ 586 59
= 1594 1595
spec 74 1 732
spec 73 5 1597
spec 1596 17 1598
= 1188 59
= 113 352
spec 15 17 732
spec 1601 5 1602
refl 1170
law 1604
subst 1600 18 351 1603 1605
subst 1592 1593 1340 1599 1606
refl 1589
law 1608
subst 1591 1170 1340 1607 1609
* 1 1188
= 1189 1611
refl 1171
law 1613
subst 1612 1170 1340 1607 1614
subst 1339 1589 1341 1610 1615
subst 1339 1341 1207 1588 1616
refl 1172
law 1618
subst 1338 1171 1207 1617 1619
subst 1210 1320 1211 1337 1620
subst 1210 1211 1208 1319 1621
subst 1209 1172 1208 1622 1619
= 1197 451
* 242 555
= 1196 1
+ 586 239
+ 586 1627
+ 241 1628
* 242 1629
+ 250 238
+ 250 1631
+ 239 1632
* 241 1633
= 1634 1
* 242 241
* 242 1628
+ 1636 1637
* 241 239
* 241 1632
+ 1639 1640
= 1641 1
+ 1200 1637
+ 1213 1640
= 1644 1226
= 1640 1
* 242 586
* 242 1627
+ 1647 1648
* 241 250
* 241 1631
+ 1650 1651
= 1652 1
+ 1202 1648
+ 1215 1651
= 1655 1248
= 1651 1
* 242 239
+ 1647 1658
* 241 238
+ 1650 1660
= 1661 1
+ 1202 1658
+ 1215 1660
= 1664 1248
* 241 1
* 5 59
= 1666 1667
spec 85 1 1386
spec 1668 239 1669
refl 1663
law 1671
subst 1665 1658 1204 1670 1672
+ 1 1660
= 1661 1674
spec 1668 586 1669
refl 1659
law 1677
subst 1675 1647 1202 1676 1678
subst 1662 1663 1205 1673 1679
+ 250 1
* 241 1681
+ 1650 1666
= 1682 1683
* 239 8
* 239 5
* 239 1
+ 1686 1687
= 1685 1688
all 1689
spec 74 242 732
spec 1690 586 1691
spec 1684 239 1692
subst 1657 1659 1205 1680 1693
refl 1654
law 1695
subst 1656 1648 1205 1694 1696
+ 1 1651
= 1652 1698
refl 1649
law 1700
subst 1699 1647 1202 1676 1701
subst 1653 1654 1206 1697 1702
spec 1684 1627 1692
subst 1646 1649 1206 1703 1704
refl 1643
law 1706
subst 1645 1637 1206 1705 1707
+ 1 1640
= 1641 1709
spec 1668 241 1669
refl 1638
law 1712
subst 1710 1636 1200 1711 1713
subst 1642 1643 1207 1708 1714
+ 239 1
* 241 1716
+ 1639 1666
= 1717 1718
spec 1690 241 1691
spec 1719 1628 1720
subst 1635 1638 1207 1715 1721
= 1196 1666
= 411 1
* 351 351
+ 17 112
* 1726 1726
= 1727 1
+ 241 586
+ 1729 1627
+ 239 250
+ 1731 1
+ 239 1681
= 1732 1733
+ 238 5
+ 1735 1
+ 238 8
= 1736 1737
all 1738
spec 23 241 732
spec 1739 586 1740
spec 1734 1627 1741
* 5 351
* 17 351
+ 1743 1744
* 17 1726
* 112 1726
+ 1746 1747
= 1748 1
+ 1729 1744
+ 1731 1747
= 1751 1732
= 1747 1
+ 69 239
+ 235 238
+ 1 238
= 1755 1756
refl 1754
law 1758
subst 1757 69 586 1432 1759
* 112 25
+ 235 375
= 1761 1762
* 127 8
+ 378 373
= 1764 1765
all 1766
spec 74 17 732
spec 1767 5 1768
spec 1763 17 1769
subst 1753 1754 1627 1760 1770
refl 1750
law 1772
subst 1752 1744 1627 1771 1773
+ 1 1747
= 1748 1775
* 17 25
+ 239 70
= 1777 1778
* 112 8
+ 148 375
= 1780 1781
all 1782
spec 74 5 732
spec 1783 5 1784
spec 1779 17 1785
refl 1745
law 1787
subst 1776 1743 1729 1786 1788
subst 1749 1750 1730 1774 1789
* 1726 1
+ 70 375
= 1791 1792
* 135 1
+ 375 59
= 1794 1795
all 1796
spec 80 5 732
spec 1797 17 1798
spec 1793 351 1799
subst 1728 1745 1730 1790 1800
subst 1728 1730 1629 1742 1801
* 351 18
* 1726 410
= 1804 1791
refl 1803
law 1806
subst 1805 18 351 1603 1807
* 1 410
= 411 1809
refl 555
law 1811
subst 1810 18 351 1603 1812
subst 1724 1803 1725 1808 1813
subst 1724 1725 1629 1802 1814
refl 1625
law 1816
subst 1723 555 1629 1815 1817
subst 1626 1630 1207 1722 1818
+ 51 1625
refl 1820
law 1821
subst 1624 1625 1207 1819 1822
subst 1198 1208 1172 1623 1823
subst 1191 242 332 1195 1824
subst 1185 559 1172 1825 732
+ 884 1186
= 884 1827
= 1 332
refl 232
law 1830
subst 1829 232 0 732 1831
+ 592 582
+ 592 1833
+ 238 1834
* 0 555
+ 554 1836
* 0 411
+ 884 1838
= 1 1839
= 1839 1
+ 1835 0
add0 1835
law 1843
+ 1835 1836
+ 656 653
+ 656 1846
+ 582 1847
+ 1848 1838
+ 1848 1
= 1849 1850
= 1838 1
* 0 1629
spec 49 1629 732
= 1838 48
refl 1836
law 1856
subst 1855 555 1629 1815 1857
subst 1852 1853 0 1854 1858
refl 1845
law 1860
subst 1851 1836 0 1859 1861
+ 1 1838
= 1839 1863
+ 112 127
* 1865 1865
+ 127 232
* 1867 1867
= 1868 1
+ 238 592
+ 1870 1833
+ 582 656
+ 1872 1
+ 656 1
+ 582 1874
= 1873 1875
+ 653 5
+ 1877 1
+ 653 8
= 1878 1879
all 1880
spec 23 238 732
spec 1881 592 1882
spec 1876 1833 1883
* 112 1865
* 127 1865
+ 1885 1886
* 127 1867
* 232 1867
+ 1888 1889
= 1890 1
+ 1870 1886
+ 1872 1889
= 1893 1873
= 1889 1
+ 551 582
+ 233 653
+ 1 653
= 1897 1898
* 1 232
= 379 1900
spec 66 127 732
spec 1901 112 1902
refl 1896
law 1904
subst 1899 551 592 1903 1905
* 232 128
+ 233 379
= 1907 1908
* 332 8
* 332 5
* 332 1
+ 1911 1912
= 1910 1913
all 1914
spec 74 127 732
spec 1915 112 1916
spec 1909 127 1917
subst 1895 1896 1833 1906 1918
refl 1892
law 1920
subst 1894 1886 1833 1919 1921
+ 1 1889
= 1890 1923
* 127 128
+ 582 373
= 1925 1926
* 232 8
+ 372 379
= 1928 1929
all 1930
spec 74 112 732
spec 1931 112 1932
spec 1927 127 1933
refl 1887
law 1935
subst 1924 1885 1870 1934 1936
subst 1891 1892 1871 1922 1937
* 1867 1
+ 373 379
= 1939 1940
* 338 1
+ 379 59
= 1942 1943
all 1944
spec 80 112 732
spec 1945 127 1946
spec 1941 1865 1947
subst 1869 1887 1871 1938 1948
subst 1869 1871 1835 1884 1949
* 1865 281
* 1867 758
= 1952 1939
+ 1 232
= 320 1954
spec 15 127 732
spec 1955 112 1956
refl 1951
law 1958
subst 1953 281 1865 1957 1959
* 1 758
= 884 1961
refl 554
law 1963
subst 1962 281 1865 1957 1964
subst 1184 1951 1866 1960 1965
subst 1184 1866 1835 1950 1966
refl 1837
law 1968
subst 1864 554 1835 1967 1969
subst 1841 1845 1842 1862 1970
subst 1841 1842 1835 1844 1971
subst 1840 1837 1835 1972 1969
subst 1184 1835 1837 1973 1967
subst 1828 0 232 1832 1974
subst 1184 557 1172 1826 1975
mp 1173 1183 1976
intro 1977
* 278 1
= 1979 0
= 7 265
imp 1981 89
all 1982
imp 1983 89
imp 1984 182
imp 1980 1985
spec 433 332 732
spec 1986 232 1987
mp 550 1988 732
mp 1168 1989 732
mp 1169 1978 1990
intro 1991
s 278
+ 1993 1
= 1994 265
imp 1995 89
all 1996
imp 1997 89
imp 782 1998
imp 1029 1999
imp 1009 2000
imp 234 2001
imp 649 2002
s 265
+ 2004 1
= 2005 267
imp 2006 89
all 2007
imp 2008 89
imp 913 2009
imp 1049 2010
imp 237 2011
imp 550 2012
imp 898 2013
all 2014
= 260 265
imp 2016 89
all 2017
imp 2018 89
s 267
+ 2020 1
= 2021 604
imp 2022 89
all 2023
imp 2024 89
imp 2019 2025
imp 1068 2026
imp 237 2027
imp 1054 2028
imp 647 2029
all 2030
all 2031
s 604
+ 2033 1
= 2034 690
imp 2035 89
all 2036
imp 2037 89
imp 264 2038
imp 1077 2039
imp 237 2040
imp 236 2041
imp 939 2042
all 2043
all 2044
all 2045
* 690 127
= 2047 0
= 485 677
imp 2049 89
all 2050
imp 2051 89
imp 264 2052
imp 1093 2053
imp 237 2054
imp 236 2055
imp 2048 2056
all 2057
all 2058
all 2059
all 2060
spec 499 332 732
spec 2061 232 2062
spec 2046 127 2063
spec 2032 112 2064
spec 2015 17 2065
spec 2003 5 2066
mp 550 2067 732
mp 552 2068 732
mp 553 2069 732
mp 560 2070 732
mp 567 2071 732
mp 1168 1992 2072
intro 2073
= 379 0
= 220 332
imp 2076 89
all 2077
imp 2078 89
+ 332 5
= 436 2080
imp 2081 89
all 2082
imp 2083 89
imp 2079 2084
imp 2075 2085
spec 443 127 732
spec 2086 112 2087
mp 552 2088 732
mp 567 2089 732
mp 1162 2074 2090
intro 2091
intro 2092
intro 2093
intro 2094
intro 2095
intro 2096
gen 2097
gen 2098
gen 2099
gen 2100
gen 2101
gen 2102
gen 2103
mp 581 1158 2104
intro 2105
s 241
s 2107
+ 2108 1
= 2109 2107
imp 2110 89
all 2111
imp 2112 89
spec 172 543 732
= 1716 2107
imp 2115 89
all 2116
imp 2117 89
= 2109 239
imp 2119 89
all 2120
imp 2121 89
s 239
s 2123
+ 2124 1
= 2125 238
imp 2126 89
all 2127
imp 2128 89
+ 238 1
= 2130 5
imp 2131 89
all 2132
imp 2133 89
= 2125 5
imp 2135 89
all 2136
imp 2137 89
imp 2134 2138
imp 2129 2139
s 238
s 2141
+ 2142 1
= 2143 17
imp 2144 89
all 2145
imp 2146 89
= 2143 5
imp 2148 89
all 2149
imp 2150 89
imp 108 2151
imp 2147 2152
all 2153
s 543
spec 125 2155 732
spec 2154 241 2156
spec 2140 543 2157
* 6 6
+ 2159 1
= 2160 239
imp 2161 89
all 2162
imp 2163 89
= 2109 2159
imp 2165 89
all 2166
imp 2167 89
* 159 159
= 2125 2169
imp 2170 89
all 2171
imp 2172 89
+ 2169 1
= 2174 5
imp 2175 89
all 2176
imp 2177 89
imp 2178 2138
imp 2173 2179
* 184 184
spec 2154 2181 2156
spec 2180 241 2182
+ 0 2107
s 2184
+ 2185 1
= 2186 2159
imp 2187 89
all 2188
imp 2189 89
= 2109 2185
imp 2191 89
all 2192
imp 2193 89
+ 0 2123
s 2195
= 2125 2196
imp 2197 89
all 2198
imp 2199 89
+ 2196 1
= 2201 5
imp 2202 89
all 2203
imp 2204 89
imp 2205 2138
imp 2200 2206
+ 0 543
s 2208
spec 2154 2209 2156
spec 2207 2181 2210
= 2155 2209
= 2108 1
imp 2213 2138
spec 110 2155 732
spec 2214 2209 2215
+ 51 242
+ 51 2217
= 1 2185
= 2185 1
+ 2217 51
+ 51 241
+ 2222 51
= 2223 1
+ 242 51
+ 51 2225
+ 241 51
+ 51 2227
= 2228 451
+ 241 1
+ 1 241
= 2230 2231
spec 15 242 732
spec 2232 51 2233
refl 2226
law 2235
subst 2229 2225 2217 2234 2236
+ 2222 1
+ 51 2230
= 2238 2239
+ 218 1
+ 51 8
= 2241 2242
all 2243
spec 23 51 732
spec 2244 242 2245
spec 2240 51 2246
subst 2224 2226 2218 2237 2247
s 2217
= 1 2223
+ 2217 0
s 2251
+ 2222 0
s 2253
= 2254 184
add0 2217
law 2256
refl 2252
law 2258
subst 2255 2251 2217 2257 2259
addS 2217 0
law 2261
subst 2224 2252 2249 2260 2262
refl 2221
law 2264
subst 2250 2221 2249 2263 2265
= 2185 184
= 2184 1
+ 0 2217
spec 3 2217 732
= 2184 2
= 2107 1
= 1 2227
= 2227 1
+ 242 0
s 2275
+ 241 0
s 2277
= 2278 184
add0 242
law 2280
refl 2276
law 2282
subst 2279 2275 242 2281 2283
addS 242 0
law 2285
subst 2274 2276 543 2284 2286
refl 2225
law 2288
subst 2273 2225 543 2287 2289
subst 2272 2225 2217 2234 2290
refl 2208
law 2292
subst 2271 543 2217 2291 2293
subst 2268 2269 2217 2270 2294
refl 2209
law 2296
subst 2267 2208 2217 2295 2297
subst 2220 2249 2221 2266 2298
subst 2220 2221 2218 2248 2299
subst 2219 2209 2218 2300 2297
= 2108 184
refl 2155
law 2303
subst 2302 543 2217 2291 2304
subst 2213 2249 2221 2266 2305
subst 2213 2221 2218 2248 2306
subst 2213 2218 2209 2301 2307
mp 2212 2216 2308
mp 2194 2211 2309
* 435 5
+ 2311 2107
+ 2312 1
= 2313 2159
imp 2314 89
all 2315
imp 2316 89
= 2186 2312
imp 2318 89
all 2319
imp 2320 89
* 435 17
+ 2322 2123
= 2201 2323
imp 2324 89
all 2325
imp 2326 89
+ 2323 1
= 2328 5
imp 2329 89
all 2330
imp 2331 89
imp 2332 2205
imp 2327 2333
+ 0 2141
s 2335
+ 2336 1
= 2337 17
imp 2338 89
all 2339
imp 2340 89
= 2337 5
imp 2342 89
all 2343
imp 2344 89
imp 108 2345
imp 2341 2346
all 2347
* 435 1
+ 2349 543
spec 125 2209 732
spec 2348 2350 2351
spec 2334 2181 2352
+ 2107 1
= 2354 2107
imp 2355 89
all 2356
imp 2357 89
= 451 2311
imp 2359 89
all 2360
imp 2361 89
= 451 2322
imp 2363 89
all 2364
imp 2365 89
+ 2123 1
= 2367 5
imp 2368 89
all 2369
imp 2370 89
+ 2322 5
= 2201 2372
imp 2373 89
all 2374
imp 2375 89
imp 2371 2376
imp 2366 2377
* 435 112
= 451 2379
imp 2380 89
all 2381
imp 2382 89
+ 0 17
s 2384
+ 2385 1
+ 2379 5
= 2386 2387
imp 2388 89
all 2389
imp 2390 89
imp 108 2391
imp 2383 2392
all 2393
= 451 112
imp 2395 89
all 2396
imp 2397 89
= 2386 135
imp 2399 89
all 2400
imp 2401 89
imp 108 2402
imp 2398 2403
all 2404
all 2405
spec 525 0 732
spec 2406 2349 2407
spec 2394 543 2408
spec 2378 543 2409
= 451 435
imp 2411 89
all 2412
imp 2413 89
imp 530 2362
imp 2414 2415
spec 537 435 732
spec 2416 1 2417
spec 472 51 732
mp 2414 2418 2419
= 0 1
imp 2421 89
imp 2422 530
imp 97 2423
spec 201 0 732
spec 2424 1 2425
spec 97 1 732
mp 97 2426 2427
refl 0
law 2429
subst 182 0 1 732 2430
mp 182 732 2431
intro 2432
mp 2422 2428 2433
mp 530 2420 2434
mp 2362 2410 2435
spec 92 543 732
mp 2358 2436 2437
mp 2321 2353 2438
= 2350 2181
= 2312 1
imp 2441 2332
spec 110 2350 732
spec 2442 2181 2443
+ 1 242
+ 1 2445
+ 51 2446
= 1 2159
= 2159 1
* 451 451
* 218 218
= 2451 1
+ 451 2445
spec 2244 1 2245
spec 2243 2445 2454
* 51 451
* 1 451
+ 2456 2457
* 51 218
* 5 218
+ 2459 2460
= 2461 1
+ 451 2457
+ 218 2460
= 2464 2241
= 2460 1
+ 52 242
* 5 51
+ 2468 241
= 2469 2231
spec 53 1 732
refl 2467
law 2472
subst 2470 52 1 2471 2473
* 5 451
+ 2468 59
= 2475 2476
spec 73 51 1597
spec 2477 1 2478
subst 2466 2467 2445 2474 2479
refl 2463
law 2481
subst 2465 2457 2445 2480 2482
+ 1 2460
= 2461 2484
= 2459 1
* 51 51
+ 2487 55
* 51 5
+ 2487 2489
= 2490 1
+ 51 55
+ 51 2489
= 2493 451
spec 56 1 732
refl 2492
law 2496
subst 2494 55 1 2495 2497
+ 1 2489
= 2490 2499
spec 56 51 732
refl 2488
law 2502
subst 2500 2487 51 2501 2503
subst 2491 2492 451 2498 2504
= 2456 2488
* 51 8
+ 2489 55
= 2507 2508
all 2509
spec 74 51 732
spec 2510 51 2511
spec 2506 1 2512
subst 2486 2488 451 2505 2513
refl 2458
law 2515
subst 2485 2456 451 2514 2516
subst 2462 2463 2453 2483 2517
* 218 1
+ 55 59
= 2519 2520
all 2521
spec 80 51 732
spec 2522 1 2523
spec 2521 451 2524
subst 2452 2458 2453 2518 2525
subst 2452 2453 2447 2455 2526
* 451 184
* 218 6
= 2529 2519
= 6 1
+ 1 51
spec 15 1 732
spec 14 51 2533
+ 5 51
= 1 2535
= 2535 1
+ 1 0
s 2538
+ 5 0
s 2540
= 2541 184
add0 1
law 2543
refl 2539
law 2545
subst 2542 2538 1 2544 2546
addS 1 0
law 2548
subst 2537 2539 184 2547 2549
refl 2532
law 2551
subst 2536 2532 184 2550 2552
subst 2531 2532 451 2534 2553
refl 2528
law 2555
subst 2530 184 451 2554 2556
* 1 6
= 2159 2558
refl 2181
law 2560
subst 2559 184 451 2554 2561
subst 2449 2528 2450 2557 2562
subst 2449 2450 2447 2527 2563
subst 2448 2181 2447 2564 2561
+ 1 1
+ 2566 2217
+ 5 5
+ 2568 2222
= 2569 1
+ 51 2445
+ 1 2571
+ 5 451
= 2573 2242
spec 34 1 732
spec 33 51 2575
spec 2574 2445 2576
+ 1 2217
+ 1 2578
+ 5 2222
+ 5 2580
= 2581 8
spec 2574 242 2576
refl 2579
law 2584
subst 2582 2578 2571 2583 2585
+ 2568 1
+ 5 8
= 2587 2588
spec 23 1 732
spec 22 1 2590
spec 2589 2217 2591
subst 2570 2579 2572 2586 2592
subst 2570 2572 2447 2577 2593
+ 2566 543
+ 2568 2107
= 2596 2587
refl 2595
law 2598
subst 2597 543 2217 2291 2599
+ 1 2107
= 2312 2601
= 2311 1
+ 51 51
* 2604 1
* 2604 5
= 2606 1
+ 55 55
+ 2489 2489
= 2609 1
+ 1 55
+ 5 2489
= 2612 8
refl 2611
law 2614
subst 2613 55 1 2495 2615
= 2609 2499
refl 2608
law 2618
subst 2617 55 1 2495 2619
subst 2610 2611 2566 2616 2620
= 2605 2608
spec 2522 51 2523
spec 2622 1 2623
subst 2607 2608 2566 2621 2624
= 2311 64
= 1 2604
= 2604 1
+ 51 0
s 2629
= 2630 184
add0 51
law 2632
refl 2630
law 2634
subst 2631 2629 51 2633 2635
addS 51 0
law 2637
subst 2628 2630 435 2636 2638
refl 2604
law 2640
subst 2627 2604 435 2639 2641
refl 2349
law 2643
subst 2626 435 2604 2642 2644
subst 2603 2605 2566 2625 2645
refl 2350
law 2647
subst 2602 2349 2566 2646 2648
subst 2441 2595 2567 2600 2649
subst 2441 2567 2447 2594 2650
subst 2441 2447 2181 2565 2651
mp 2440 2444 2652
mp 2317 2439 2653
mp 2190 2310 2654
mp 2168 2183 2655
= 2174 148
imp 2657 89
all 2658
imp 2659 89
imp 177 2660
imp 603 2661
* 300 17
+ 2663 1
= 2664 378
imp 2665 89
all 2666
imp 2667 89
imp 108 2668
imp 305 2669
all 2670
* 445 17
+ 2672 1
= 2673 148
imp 2674 89
all 2675
imp 2676 89
imp 108 2677
imp 450 2678
all 2679
all 2680
spec 157 184 732
spec 2681 5 2682
spec 2671 184 2683
spec 2662 5 2684
mp 228 2685 732
mp 228 2686 732
mp 2164 2656 2687
mp 2122 2158 2688
= 239 1
imp 2690 2134
spec 110 241 732
spec 2691 543 2692
mp 544 2693 732
mp 2118 2689 2694
mp 2113 2114 2695
intro 2696
dne 2697
intro 2698
imp 121 89
= 7 112
imp 2701 89
all 2702
imp 2703 89
imp 2700 2704
spec 513 5 732
spec 2705 1 2706
mp 191 2707 732
mp 228 2699 2708
mp 89 732 2709
intro 2710
= 2354 241
imp 2712 89
all 2713
imp 2714 89
spec 172 242 732
= 1716 241
imp 2717 89
all 2718
imp 2719 89
= 2354 239
imp 2721 89
all 2722
imp 2723 89
= 2367 238
imp 2725 89
all 2726
imp 2727 89
imp 2134 2371
imp 2728 2729
+ 2141 1
= 2731 17
imp 2732 89
all 2733
imp 2734 89
= 2731 5
imp 2736 89
all 2737
imp 2738 89
imp 108 2739
imp 2735 2740
all 2741
spec 125 543 732
spec 2742 241 2743
spec 2730 242 2744
= 543 241
imp 2272 2371
spec 110 543 732
spec 2747 241 2748
= 1 239
refl 241
law 2751
subst 2750 241 543 732 2752
mp 2746 2749 2753
mp 2724 2745 2754
= 2130 69
imp 2756 89
all 2757
imp 2758 89
imp 121 2759
imp 117 2760
= 320 112
imp 2762 89
all 2763
imp 2764 89
* 232 17
+ 2766 1
= 2767 148
imp 2768 89
all 2769
imp 2770 89
imp 108 2771
imp 2765 2772
all 2773
all 2774
spec 157 5 732
spec 2775 1 2776
spec 155 5 2777
spec 2761 1 2778
mp 108 2779 732
mp 108 2780 732
mp 2720 2755 2781
mp 2715 2716 2782
intro 2783
dne 2784
mp 89 732 2785
intro 2786
mp 191 2711 2787
intro 2788
dne 2789
mp 89 732 2790
intro 2791
= 436 51
imp 2793 89
all 2794
imp 2795 89
spec 172 51 732
= 1716 51
imp 2798 89
all 2799
imp 2800 89
= 436 239
imp 2802 89
all 2803
imp 2804 89
= 436 238
imp 2806 89
all 2807
imp 2808 89
imp 2134 477
imp 2809 2810
imp 108 477
imp 542 2812
all 2813
spec 125 435 732
spec 2814 241 2815
spec 2811 51 2816
spec 482 5 732
mp 542 2818 732
mp 2805 2817 2819
= 241 51
spec 2691 51 2692
= 543 51
= 1 5
refl 1
law 2825
subst 2824 1 0 732 2826
* 0 0
s 2828
= 2829 184
mul0 0
law 2831
refl 2829
law 2833
subst 2830 2828 0 2832 2834
subst 2823 0 1 2827 2835
subst 2690 543 51 2836 732
mp 2821 2822 2837
mp 2801 2820 2838
mp 2796 2797 2839
mp 89 732 2840
intro 2841
mp 183 2792 2842
intro 2843
dne 2844
intro 2845
intro 2846
gen 2847
gen 2848
mp 548 2106 2849
intro 2850
+ 2487 1
= 2852 69
imp 2853 89
all 2854
imp 2855 89
= 451 2487
imp 2857 89
all 2858
imp 2859 89
= 2852 5
imp 2861 89
all 2862
imp 2863 89
imp 2864 530
imp 2860 2865
imp 108 530
imp 455 2867
all 2868
spec 125 51 732
spec 2869 2487 2870
spec 2866 59 2871
= 51 2487
= 51 1
imp 2874 530
spec 110 51 732
spec 2875 2487 2876
= 1 2487
refl 2487
law 2879
subst 2878 2487 51 2501 2880
mp 2873 2877 2881
mp 2860 2872 2882
= 2852 148
imp 2884 89
all 2885
imp 2886 89
imp 530 2887
imp 2398 2888
= 451 127
imp 2890 89
all 2891
imp 2892 89
* 51 17
+ 2894 1
= 2895 378
imp 2896 89
all 2897
imp 2898 89
imp 108 2899
imp 2893 2900
all 2901
= 2895 148
imp 2903 89
all 2904
imp 2905 89
imp 108 2906
imp 2398 2907
all 2908
all 2909
spec 157 51 732
spec 2910 5 2911
spec 2902 51 2912
spec 2889 1 2913
mp 455 2914 732
mp 530 2915 732
mp 2856 2883 2916
intro 2917
intro 2918
gen 2919
gen 2920
mp 538 2851 2921
intro 2922
+ 445 17
+ 2924 1
= 2925 135
imp 2926 89
all 2927
imp 2928 89
= 516 2924
imp 2930 89
all 2931
imp 2932 89
+ 232 112
s 2934
+ 2935 1
+ 484 112
= 2936 2937
imp 2938 89
all 2939
imp 2940 89
+ 2937 1
= 2942 5
imp 2943 89
all 2944
imp 2945 89
= 2936 5
imp 2947 89
all 2948
imp 2949 89
imp 2946 2950
imp 2941 2951
+ 332 127
s 2953
+ 2954 1
= 2955 17
imp 2956 89
all 2957
imp 2958 89
= 2955 5
imp 2960 89
all 2961
imp 2962 89
imp 108 2963
imp 2959 2964
all 2965
+ 300 5
s 135
spec 125 2968 732
spec 2966 2967 2969
spec 2952 25 2970
= 2968 2967
= 515 1
imp 2973 2950
spec 110 2968 732
spec 2974 2967 2975
= 1 2924
s 128
= 446 2978
spec 11 112 732
spec 2979 5 2980
refl 2967
law 2982
subst 2977 2967 2968 2981 2983
mp 2972 2976 2984
mp 2933 2971 2985
= 485 127
imp 2987 89
all 2988
imp 2989 89
= 2942 321
imp 2991 89
all 2992
imp 2993 89
imp 121 2994
imp 2990 2995
= 1164 232
imp 2997 89
all 2998
imp 2999 89
+ 1163 17
+ 3001 1
= 3002 338
imp 3003 89
all 3004
imp 3005 89
imp 108 3006
imp 3000 3007
all 3008
= 1994 112
imp 3010 89
all 3011
imp 3012 89
+ 1993 17
+ 3014 1
= 3015 135
imp 3016 89
all 3017
imp 3018 89
imp 108 3019
imp 3013 3020
all 3021
all 3022
spec 144 300 732
spec 3023 17 3024
spec 3009 5 3025
spec 2996 1 3026
mp 450 3027 732
mp 108 3028 732
mp 2929 2986 3029
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
gen 3035
mp 526 2923 3036
intro 3037
imp 2824 89
spec 201 1 732
spec 200 5 3040
= 8 112
imp 3042 89
all 3043
imp 3044 89
imp 2700 3045
spec 197 5 732
spec 3046 1 3047
mp 191 3048 732
mp 195 3041 3049
= 17 1
imp 3051 121
spec 110 5 732
spec 3052 1 3053
subst 2824 1 5 732 2826
mp 104 3054 3055
mp 108 732 3056
intro 3057
mp 3039 3050 3058
intro 3059
gen 3060
gen 3061
mp 514 3038 3062
intro 3063
* 25 25
* 232 3065
+ 554 3066
* 332 3065
+ 51 3068
= 3067 3069
imp 567 1168
imp 3070 3071
imp 743 3072
imp 552 3073
imp 550 3074
* 332 360
+ 884 3076
+ 51 1045
= 3077 3078
imp 3079 1999
imp 237 3080
imp 234 3081
imp 649 3082
all 3083
* 337 337
+ 3085 1045
= 3086 1048
imp 808 2009
imp 3087 3088
imp 237 3089
imp 794 3090
imp 898 3091
all 3092
all 3093
+ 411 1047
= 3095 1067
imp 264 2025
imp 3096 3097
imp 237 3098
imp 236 3099
imp 647 3100
all 3101
all 3102
all 3103
* 604 127
= 3105 0
= 413 1076
= 485 690
imp 3108 89
all 3109
imp 3110 89
imp 264 3111
imp 3107 3112
imp 237 3113
imp 236 3114
imp 3106 3115
all 3116
all 3117
all 3118
all 3119
spec 499 232 732
spec 3120 127 3121
spec 3104 112 3122
spec 3094 17 3123
spec 3084 5 3124
spec 3075 1 3125
mp 234 3126 732
mp 236 3127 732
mp 237 3128 732
mp 416 3129 732
mp 264 3130 732
intro 3131
* 232 744
* 332 747
+ 3133 3134
+ 583 3135
+ 3136 0
* 332 744
* 232 747
+ 3138 3139
+ 593 3140
+ 3141 51
= 3137 3142
imp 3143 3070
imp 743 3144
imp 552 3145
* 332 243
+ 3147 1040
+ 654 3148
+ 3149 0
* 332 245
+ 1034 3151
+ 657 3152
+ 3153 51
= 3150 3154
imp 3155 3079
imp 237 3156
imp 234 3157
all 3158
+ 795 1035
+ 3160 0
+ 800 1041
+ 3162 51
= 3161 3163
imp 3164 3087
imp 237 3165
imp 794 3166
all 3167
all 3168
imp 277 3096
imp 237 3170
imp 236 3171
all 3172
all 3173
all 3174
+ 244 605
+ 240 3176
+ 3177 0
+ 609 253
+ 251 3179
+ 3180 51
= 3178 3181
imp 3182 3107
imp 237 3183
imp 236 3184
all 3185
all 3186
all 3187
all 3188
spec 424 232 732
spec 3189 127 3190
spec 3175 112 3191
spec 3169 17 3192
spec 3159 5 3193
spec 3146 1 3194
mp 236 3195 732
mp 237 3196 732
mp 257 3197 732
mp 416 3132 3198
intro 3199
mp 293 732 732
intro 3201
intro 3202
mp 295 732 3203
intro 3204
dne 3205
mp 293 3200 3206
intro 3207
mp 228 732 732
intro 3209
intro 3210
mp 295 732 3211
intro 3212
dne 3213
mp 228 3208 3214
intro 3215
mp 296 732 732
intro 3217
intro 3218
mp 298 732 3219
intro 3220
dne 3221
mp 296 3216 3222
intro 3223
mp 264 732 732
intro 3225
intro 3226
mp 298 732 3227
intro 3228
dne 3229
mp 264 3224 3230
intro 3231
mp 299 3232 732
intro 3233
intro 3234
intro 3235
intro 3236
intro 3237
gen 3238
gen 3239
gen 3240
gen 3241
gen 3242
gen 3243
mp 511 3064 3244
intro 3245
= 436 281
imp 3247 89
all 3248
imp 3249 89
imp 1169 89
= 127 0
= 7 278
imp 3253 89
all 3254
imp 3255 89
= 1 232
refl 127
law 3258
subst 3257 127 0 732 3259
= 0 232
imp 3261 89
= 2 332
imp 3263 89
all 3264
imp 3265 89
spec 2424 232 2425
spec 97 232 732
mp 3266 3267 3268
subst 182 0 232 732 2430
mp 1169 732 3270
intro 3271
mp 3262 3269 3272
subst 3256 0 127 3260 3273
intro 3274
= 656 0
imp 183 1169
imp 2075 3277
spec 429 127 732
spec 3278 232 3279
= 1038 1
= 1 549
* 1 332
= 1912 3283
spec 66 232 732
spec 3284 127 3285
refl 233
law 3287
subst 3282 233 656 3286 3288
subst 3281 233 0 732 3289
mp 3276 3280 3290
mp 3251 3291 732
mp 3252 3275 3292
intro 3293
= 413 51
+ 554 1
= 3296 51
imp 3297 89
all 3298
imp 3299 89
= 436 554
imp 3301 89
all 3302
imp 3303 89
= 436 884
imp 3305 89
all 3306
imp 3307 89
+ 884 1
= 3309 5
imp 3310 89
all 3311
imp 3312 89
imp 3313 477
imp 3308 3314
spec 2814 411 2815
spec 3315 51 3316
spec 482 410 732
mp 3250 3318 732
mp 3304 3317 3319
= 3296 554
imp 3321 89
all 3322
imp 3323 89
= 3309 884
imp 3325 89
all 3326
imp 3327 89
imp 3313 3313
imp 3328 3329
+ 900 1
= 3331 17
imp 3332 89
all 3333
imp 3334 89
= 3331 5
imp 3336 89
all 3337
imp 3338 89
imp 108 3339
imp 3335 3340
all 3341
spec 125 411 732
spec 3342 411 3343
spec 3330 51 3344
= 411 411
= 554 1
imp 3347 3313
spec 110 411 732
spec 3348 411 3349
refl 411
law 3351
mp 3346 3350 3352
mp 3324 3345 3353
+ 557 1
= 3355 51
imp 3356 89
all 3357
imp 3358 89
= 3296 557
imp 3360 89
all 3361
imp 3362 89
= 3309 886
imp 3364 89
all 3365
imp 3366 89
+ 886 1
= 3368 5
imp 3369 89
all 3370
imp 3371 89
imp 3372 3313
imp 3367 3373
spec 3342 413 3343
spec 3374 51 3375
= 413 413
spec 3361 412 732
refl 413
law 3379
mp 3377 3378 3380
intro 3381
mp 3363 3376 3382
= 557 1
imp 3384 3372
spec 110 413 732
spec 3385 51 3386
mp 3295 3387 732
mp 3359 3383 3388
mp 3300 3354 3389
mp 3300 3320 3390
mp 2796 2797 3391
intro 3392
dne 3393
intro 3394
* 1 555
+ 51 3396
= 3397 51
+ 51 1836
= 3399 1
= 3399 451
* 0 360
= 1836 1
+ 64 241
+ 64 3404
+ 242 3405
* 0 3406
spec 49 3406 732
= 1836 48
= 555 1
* 13 13
= 1725 1
+ 242 64
+ 3413 3404
+ 1729 1
+ 241 1459
= 3415 3416
+ 239 5
+ 3418 1
+ 239 8
= 3419 3420
all 3421
spec 23 242 732
spec 3422 64 3423
spec 3417 3404 3424
* 1 13
* 5 13
+ 3426 3427
= 1745 1
+ 3413 3427
= 1750 3415
= 1744 1
+ 59 241
+ 1 239
= 1754 3434
refl 3433
law 3436
subst 3435 59 64 1508 3437
spec 1783 1 1784
spec 72 5 3439
subst 3432 3433 3404 3438 3440
refl 3430
law 3442
subst 3431 3427 3404 3441 3443
+ 1 1744
= 1745 3445
* 5 8
+ 241 59
= 3447 3448
spec 73 1 1597
spec 3449 5 3450
refl 3428
law 3452
subst 3446 3426 3413 3451 3453
subst 3429 3430 3414 3444 3454
* 351 1
+ 59 70
= 3456 3457
spec 80 1 732
spec 79 5 3459
spec 3458 13 3460
subst 3412 3428 3414 3455 3461
subst 3412 3414 3406 3425 3462
* 13 8
= 1803 3456
= 25 42
spec 15 5 732
spec 3466 1 3467
refl 3464
law 3469
subst 3465 8 13 3468 3470
= 555 1170
refl 360
law 3473
subst 3472 8 13 3468 3474
subst 3410 3464 3411 3471 3475
subst 3410 3411 3406 3463 3476
refl 3402
law 3478
subst 3409 360 3406 3477 3479
subst 3403 3407 0 3408 3480
+ 51 3402
refl 3482
law 3483
subst 3401 3402 0 3481 3484
subst 3400 2629 51 2633 3485
subst 3398 0 232 1832 3486
subst 3384 415 51 3487 732
mp 3295 3395 3488
intro 3489
mp 3251 3294 3490
intro 3491
= 373 0
= 220 232
imp 3494 89
all 3495
imp 3496 89
= 436 338
imp 3498 89
all 3499
imp 3500 89
imp 3497 3501
imp 3493 3502
spec 443 112 732
spec 3503 17 3504
mp 236 3505 732
mp 264 3506 732
mp 3250 3492 3507
intro 3508
intro 3509
intro 3510
intro 3511
intro 3512
gen 3513
gen 3514
gen 3515
gen 3516
gen 3517
gen 3518
mp 500 3246 3519
intro 3520
s 2487
+ 3522 1
= 3523 241
imp 3524 89
all 3525
imp 3526 89
= 436 3522
imp 3528 89
all 3529
imp 3530 89
= 3523 5
imp 3532 89
all 3533
imp 3534 89
imp 3535 477
imp 3531 3536
spec 2814 3522 2815
spec 3537 242 3538
= 435 3522
= 435 1
imp 3541 477
spec 110 435 732
spec 3542 3522 3543
= 1 3522
= 3522 1
= 3522 184
refl 3522
law 3548
subst 3547 2487 51 2501 3549
subst 3546 435 2604 2642 3550
subst 3545 3522 2604 3551 3549
subst 3541 2604 3522 3552 2642
mp 3540 3544 3553
mp 3531 3539 3554
= 2230 241
imp 3556 89
all 3557
imp 3558 89
= 3523 239
imp 3560 89
all 3561
imp 3562 89
= 1716 5
imp 3564 89
all 3565
imp 3566 89
imp 3567 3535
imp 3563 3568
= 3523 17
imp 3570 89
all 3571
imp 3572 89
imp 108 3535
imp 3573 3574
all 3575
spec 125 3522 732
spec 3576 242 3577
spec 3569 242 3578
= 451 51
imp 3580 89
all 3581
imp 3582 89
= 3523 69
imp 3584 89
all 3585
imp 3586 89
imp 530 3587
imp 3583 3588
imp 542 3589
= 436 112
imp 3591 89
all 3592
imp 3593 89
s 2894
+ 3595 1
= 3596 148
imp 3597 89
all 3598
imp 3599 89
imp 108 3600
imp 455 3601
imp 3594 3602
all 3603
all 3604
spec 467 51 732
spec 3605 1 3606
spec 3604 51 3607
spec 3590 1 3608
mp 477 3609 732
spec 472 0 732
mp 3583 3610 3611
imp 477 530
imp 2414 3613
spec 2869 435 2870
spec 3614 1 3615
spec 102 51 732
mp 2414 3616 3617
mp 477 3618 732
mp 530 3612 3619
mp 3527 3579 3620
= 242 242
= 241 1
imp 3623 3567
spec 110 242 732
spec 3624 242 3625
refl 242
law 3627
mp 3622 3626 3628
mp 3559 3621 3629
mp 3527 3555 3630
intro 3631
gen 3632
mp 483 3521 3633
intro 3634
imp 97 472
spec 166 0 732
spec 3636 1 3637
mp 97 3638 2427
gen 3639
mp 473 3635 3640
intro 3641
= 457 2672
imp 3643 89
all 3644
imp 3645 89
* 232 112
s 3647
+ 3648 1
* 484 112
= 3649 3650
imp 3651 89
all 3652
imp 3653 89
+ 3650 1
= 3655 5
imp 3656 89
all 3657
imp 3658 89
= 3649 5
imp 3660 89
all 3661
imp 3662 89
imp 3659 3663
imp 3654 3664
* 332 127
s 3666
+ 3667 1
= 3668 17
imp 3669 89
all 3670
imp 3671 89
= 3668 5
imp 3673 89
all 3674
imp 3675 89
imp 108 3676
imp 3672 3677
all 3678
* 300 5
s 148
spec 125 3681 732
spec 3679 3680 3682
spec 3665 70 3683
+ 146 51
+ 3685 1
= 3686 2672
imp 3687 89
all 3688
imp 3689 89
= 457 3685
imp 3691 89
all 3692
imp 3693 89
+ 3647 51
= 3649 3695
imp 3696 89
all 3697
imp 3698 89
+ 3695 1
= 3700 5
imp 3701 89
all 3702
imp 3703 89
imp 3704 3663
imp 3699 3705
+ 148 51
spec 3679 3707 3682
spec 3706 3680 3708
= 3681 3707
= 456 1
imp 3711 3663
spec 110 3681 732
spec 3712 3707 3713
+ 51 1342
= 1 3685
= 3685 1
+ 1342 51
+ 1463 1
+ 1 1463
= 3719 3720
spec 15 1342 732
spec 3721 51 3722
= 3685 2532
* 1 127
= 373 3725
spec 66 112 732
spec 3726 5 3727
refl 3707
law 3729
subst 3724 148 1342 3728 3730
subst 3717 3718 3715 3723 3731
subst 3716 3707 3715 3732 3730
s 1342
+ 1463 51
= 1 3735
= 3735 1
+ 1342 0
s 3738
+ 1463 0
s 3740
= 3741 184
add0 1342
law 3743
refl 3739
law 3745
subst 3742 3738 1342 3744 3746
addS 1342 0
law 3748
subst 3737 3739 3734 3747 3749
refl 3718
law 3751
subst 3736 3718 3734 3750 3752
= 456 184
refl 3681
law 3755
subst 3754 148 1342 3728 3756
subst 3711 3734 3718 3753 3757
subst 3711 3718 3715 3723 3758
subst 3711 3715 3707 3733 3759
mp 3710 3714 3760
mp 3694 3709 3761
+ 146 17
+ 3763 1
= 3764 2672
imp 3765 89
all 3766
imp 3767 89
= 3686 3763
imp 3769 89
all 3770
imp 3771 89
+ 3647 112
= 3700 3773
imp 3774 89
all 3775
imp 3776 89
+ 3773 1
= 3778 5
imp 3779 89
all 3780
imp 3781 89
imp 3782 3704
imp 3777 3783
+ 3666 51
+ 3785 1
= 3786 17
imp 3787 89
all 3788
imp 3789 89
= 3786 5
imp 3791 89
all 3792
imp 3793 89
imp 108 3794
imp 3790 3795
all 3796
+ 148 5
spec 125 3707 732
spec 3797 3798 3799
spec 3784 3680 3800
= 147 146
imp 3802 89
all 3803
imp 3804 89
+ 3647 1
= 3806 3647
imp 3807 89
all 3808
imp 3809 89
+ 3647 5
= 3700 3811
imp 3812 89
all 3813
imp 3814 89
imp 530 3815
imp 3810 3816
+ 3666 1
= 3818 3666
imp 3819 89
all 3820
imp 3821 89
+ 3666 17
+ 3823 1
+ 3666 5
= 3824 3825
imp 3826 89
all 3827
imp 3828 89
imp 108 3829
imp 3822 3830
all 3831
* 278 232
+ 3833 1
= 3834 112
imp 3835 89
all 3836
imp 3837 89
+ 3833 17
+ 3839 1
= 3840 135
imp 3841 89
all 3842
imp 3843 89
imp 108 3844
imp 3838 3845
all 3846
all 3847
spec 144 148 732
spec 3848 148 3849
spec 3832 51 3850
spec 3817 5 3851
spec 92 148 732
mp 3805 3852 3853
mp 455 3854 732
mp 3772 3801 3855
= 3798 3680
= 3763 1
imp 3858 3782
spec 110 3798 732
spec 3859 3680 3860
+ 5 1342
= 1 2672
= 2672 1
* 258 5
* 561 17
= 3866 1
+ 2489 148
+ 2894 146
= 3869 1
+ 5 148
+ 17 146
= 3872 25
refl 3871
law 3874
subst 3873 148 1342 3728 3875
+ 1 146
= 3869 3877
spec 56 5 732
refl 3868
law 3880
subst 3878 2489 5 3879 3881
subst 3870 3871 3862 3876 3882
* 561 1
+ 55 373
= 3884 3885
spec 2522 112 2523
spec 3886 5 3887
subst 3867 3868 3862 3883 3888
= 2672 746
= 445 1
+ 112 51
+ 1 127
= 128 3893
spec 15 112 732
spec 3894 51 3895
+ 127 51
= 1 3897
= 3897 1
+ 112 0
s 3900
+ 127 0
s 3902
= 3903 184
add0 112
law 3905
refl 3901
law 3907
subst 3904 3900 112 3906 3908
addS 112 0
law 3910
subst 3899 3901 300 3909 3911
refl 3892
law 3913
subst 3898 3892 300 3912 3914
subst 3891 3892 258 3896 3915
refl 3680
law 3917
subst 3890 300 258 3916 3918
subst 3864 3865 3862 3889 3919
subst 3863 3680 3862 3920 3918
+ 1342 5
spec 3721 5 3722
= 3763 42
refl 3798
law 3925
subst 3924 148 1342 3728 3926
subst 3858 3922 3862 3923 3927
subst 3858 3862 3680 3921 3928
mp 3857 3861 3929
mp 3768 3856 3930
mp 3690 3762 3931
mp 3646 3684 3932
= 3655 378
imp 3934 89
all 3935
imp 3936 89
imp 121 3937
imp 2990 3938
* 1163 17
+ 3940 1
= 3941 372
imp 3942 89
all 3943
imp 3944 89
imp 108 3945
imp 3000 3946
all 3947
* 1993 17
+ 3949 1
= 3950 148
imp 3951 89
all 3952
imp 3953 89
imp 108 3954
imp 3013 3955
all 3956
all 3957
spec 157 300 732
spec 3958 17 3959
spec 3948 5 3960
spec 3939 1 3961
mp 450 3962 732
mp 108 3963 732
mp 2677 3933 3964
intro 3965
intro 3966
intro 3967
gen 3968
gen 3969
gen 3970
gen 3971
mp 468 3642 3972
intro 3973
= 220 18
imp 3975 89
all 3976
imp 3977 89
= 436 219
imp 3979 89
all 3980
imp 3981 89
+ 51 17
s 3983
= 436 3984
imp 3985 89
all 3986
imp 3987 89
+ 3984 1
= 3989 5
imp 3990 89
all 3991
imp 3992 89
imp 3993 477
imp 3988 3994
s 451
spec 2814 3996 2815
spec 3995 8 3997
= 435 3996
spec 3542 3996 3543
= 1 2630
= 2630 1
subst 4002 435 2604 2642 2636
subst 4001 2630 2604 4003 2635
subst 3541 2604 2630 4004 2642
subst 3999 0 1 2827 4005
mp 3999 4000 4006
mp 3982 3998 4007
= 25 18
imp 4009 89
all 4010
imp 4011 89
= 3989 112
imp 4013 89
all 4014
imp 4015 89
imp 121 3993
imp 4016 4017
= 260 17
imp 4019 89
all 4020
imp 4021 89
= 260 5
imp 4023 89
all 4024
imp 4025 89
imp 108 4026
imp 4022 4027
all 4028
spec 125 3996 732
spec 4029 5 4030
spec 4018 8 4031
mp 224 4032 732
= 5 8
spec 3052 8 3053
= 17 25
+ 17 0
= 1 4037
add0 5
law 4039
refl 2540
law 4041
subst 4038 2540 5 4040 4042
subst 4036 0 1 2827 4043
mp 4034 4035 4044
mp 4012 4033 4045
mp 3978 4008 4046
intro 4047
imp 2704 182
imp 743 4049
spec 433 5 732
spec 4050 1 4051
mp 237 4052 732
mp 228 4053 732
mp 182 4048 4054
intro 4055
= 220 112
imp 4057 89
all 4058
imp 4059 89
imp 4060 2704
spec 230 5 732
spec 4061 1 4062
mp 224 4063 732
mp 228 4056 4064
intro 4065
intro 4066
gen 4067
gen 4068
mp 444 3974 4069
intro 4070
imp 426 89
= 64 0
spec 429 1 732
spec 428 5 4074
= 586 1
= 1 69
refl 59
law 4078
subst 4077 59 64 1508 4079
subst 4076 59 0 732 4080
mp 4073 4075 4081
= 0 5
imp 530 2422
spec 180 0 732
spec 4084 5 4085
= 451 159
imp 4087 89
all 4088
imp 4089 89
imp 177 530
imp 4090 4091
spec 2869 184 2870
spec 4092 5 4093
mp 472 4094 3639
mp 228 4095 732
mp 455 4086 4096
= 1 17
refl 5
law 4099
subst 4098 5 0 732 4100
mp 4083 4097 4101
intro 4102
mp 4072 4082 4103
intro 4104
intro 4105
gen 4106
gen 4107
mp 434 4071 4108
intro 4109
spec 189 1 732
mp 183 4111 732
= 17 0
* 0 184
= 207 4114
* 112 184
= 4116 4114
= 112 0
imp 4117 4118
* 127 184
= 4120 208
= 127 5
imp 4121 4122
all 4123
spec 216 17 732
spec 4124 0 4125
spec 4119 1 4126
mp 4115 4127 732
intro 4128
* 112 6
= 4130 1
= 235 1
* 0 6
= 1 4133
spec 49 184 732
refl 4114
law 4136
subst 4134 4114 0 4135 4137
subst 4132 0 4114 4138 732
= 4130 375
subst 4098 5 184 732 4100
refl 207
law 4142
subst 4140 184 5 4141 4143
subst 4131 69 4114 4139 4144
mp 4115 4129 4145
mp 4113 732 4146
intro 4147
gen 4148
mp 187 4112 4149
intro 4150
dne 4151
intro 4152
intro 4153
gen 4154
gen 4155
mp 430 4110 4156
intro 4157
* 232 0
+ 412 4159
+ 411 4160
+ 4161 0
* 332 0
+ 556 4163
+ 554 4164
+ 4165 0
= 4166 1
* 127 0
+ 414 4168
+ 0 4169
+ 4170 51
+ 558 4159
+ 0 4172
+ 4173 51
= 4174 1
* 1 1900
* 5 232
* 1 4177
* 5 4177
+ 4178 4179
+ 4178 4180
+ 4176 4181
+ 51 4182
= 1 559
= 559 451
= 558 1
* 232 3406
* 332 1629
= 4188 1
* 232 242
* 232 3405
+ 4190 4191
* 332 241
* 332 1628
+ 4193 4194
= 4195 1
+ 4176 4191
* 5 332
* 5 4198
+ 4199 4194
+ 4199 1
= 4200 4201
= 4194 1
* 232 64
* 232 3404
+ 4204 4205
* 332 586
* 332 1627
+ 4207 4208
= 4209 1
+ 4178 4205
* 5 799
+ 4212 4208
+ 4212 1
= 4213 4214
= 4208 1
* 232 241
+ 4204 4217
* 332 239
+ 4207 4219
= 4220 1
+ 4178 4217
+ 4212 4219
= 4223 4214
= 4219 1
* 5 372
* 17 392
= 4227 70
spec 3284 5 3285
refl 4226
law 4230
subst 4228 372 4177 4229 4231
* 4177 5
* 799 1
* 17 1912
= 4234 4235
spec 1513 232 1514
spec 4236 5 4237
* 372 5
* 392 17
= 4240 746
refl 4239
law 4242
subst 4241 372 4177 4229 4243
= 1 4240
* 392 1
* 332 70
= 4246 4247
* 278 5
* 4249 1
* 278 59
= 4250 4251
all 4252
spec 86 232 732
spec 4253 5 4254
spec 4248 5 4255
subst 4245 4239 4217 4256 4243
subst 4225 4239 4233 4244 4257
subst 4225 4233 4226 4238 4258
subst 4225 4226 4179 4232 4259
refl 4222
law 4261
subst 4224 4217 4179 4260 4262
+ 1 4219
= 4220 4264
= 4207 1
* 1 372
* 5 392
= 4268 59
refl 4267
law 4270
subst 4269 372 4177 4229 4271
* 1900 5
* 4198 1
* 5 1912
= 4274 4275
spec 85 232 1386
spec 4276 5 4277
* 379 5
* 1911 17
= 4280 746
spec 3284 1 3285
refl 4279
law 4283
subst 4281 379 1900 4282 4284
= 1 4280
* 1911 1
* 332 59
= 4287 4288
spec 4253 1 4254
spec 4289 5 4290
subst 4286 4279 4204 4291 4284
subst 4266 4279 4273 4285 4292
subst 4266 4273 4267 4278 4293
subst 4266 4267 4178 4272 4294
refl 4218
law 4296
subst 4265 4204 4178 4295 4297
subst 4221 4222 4180 4263 4298
* 332 1459
+ 4207 1912
= 4300 4301
* 278 8
+ 4249 1979
= 4303 4304
all 4305
spec 74 232 732
spec 4306 64 4307
spec 4302 241 4308
subst 4216 4218 4180 4299 4309
refl 4211
law 4311
subst 4215 4205 4180 4310 4312
+ 1 4208
= 4209 4314
refl 4206
law 4316
subst 4315 4204 4178 4295 4317
subst 4210 4211 4181 4313 4318
spec 4302 3404 4308
subst 4203 4206 4181 4319 4320
refl 4197
law 4322
subst 4202 4191 4181 4321 4323
+ 1 4194
= 4195 4325
= 4193 1
* 1 379
* 5 1911
= 4329 59
refl 4328
law 4331
subst 4330 379 1900 4282 4332
* 1900 1
spec 4276 1 4277
* 379 1
* 1911 5
= 4337 64
refl 4336
law 4339
subst 4338 379 1900 4282 4340
= 1 4337
spec 4289 1 4290
subst 4342 4336 4190 4343 4340
subst 4327 4336 4334 4341 4344
subst 4327 4334 4328 4335 4345
subst 4327 4328 4176 4333 4346
refl 4192
law 4348
subst 4326 4190 4176 4347 4349
subst 4196 4197 4182 4324 4350
* 332 2230
+ 4193 1912
= 4352 4353
spec 4306 242 4307
spec 4354 3405 4355
subst 4189 4192 4182 4351 4356
= 558 1912
refl 414
law 4359
subst 4358 360 3406 3477 4360
subst 4186 4187 4182 4357 4361
refl 415
law 4363
subst 4185 414 4182 4362 4364
subst 4184 415 4183 4365 4364
+ 4182 51
* 17 799
+ 4212 4368
+ 4212 4369
+ 4199 4370
+ 4371 51
= 4372 1
+ 51 4181
+ 4176 4374
+ 4199 451
+ 51 4201
= 4376 4377
* 17 1058
+ 4379 8
+ 4379 1
+ 5 4381
= 4380 4382
all 4383
spec 34 4176 732
spec 4384 51 4385
spec 4378 4181 4386
+ 4181 51
+ 4176 4388
+ 4370 51
+ 4199 4390
= 4391 4201
= 4390 1
+ 51 4180
+ 4178 4394
+ 4212 451
+ 51 4214
= 4396 4397
* 112 278
* 17 4399
+ 4400 8
+ 4400 1
+ 5 4402
= 4401 4403
all 4404
spec 34 4178 732
spec 4405 51 4406
spec 4398 4180 4407
+ 4180 51
+ 4178 4409
+ 4369 51
+ 4212 4411
= 4412 4214
= 4411 1
+ 51 4179
+ 4178 4415
spec 4398 4179 4407
+ 4179 51
+ 4178 4418
+ 4368 51
+ 4212 4420
= 4421 4214
+ 4368 1
+ 1 4368
= 4423 4424
spec 15 4179 732
spec 4425 51 4426
refl 4419
law 4428
subst 4422 4418 4415 4427 4429
+ 4369 1
+ 4212 4423
= 4431 4432
+ 4400 5
+ 4434 1
= 4435 4401
all 4436
spec 23 4178 732
spec 4437 4179 4438
spec 4433 51 4439
subst 4414 4419 4416 4430 4440
subst 4414 4416 4394 4417 4441
refl 4410
law 4443
subst 4413 4409 4394 4442 4444
+ 4370 1
+ 4212 4431
= 4446 4447
spec 4437 4180 4438
spec 4448 51 4449
subst 4393 4410 4395 4445 4450
subst 4393 4395 4374 4408 4451
refl 4389
law 4453
subst 4392 4388 4374 4452 4454
+ 4371 1
+ 4199 4446
= 4456 4457
+ 4379 5
+ 4459 1
= 4460 4380
all 4461
spec 23 4176 732
spec 4462 4181 4463
spec 4458 51 4464
subst 4373 4389 4375 4455 4465
subst 4373 4375 4183 4387 4466
= 4174 2532
= 4173 1
+ 0 4182
spec 3 4182 732
= 4173 2
= 4172 1
+ 4182 0
add0 4182
law 4475
+ 4182 4168
+ 4371 4159
= 4478 4456
mul0 127
law 4480
refl 4477
law 4482
subst 4479 4168 0 4481 4483
+ 1 4159
= 4172 4485
refl 4169
law 4487
subst 4486 414 4182 4362 4488
subst 4473 4477 4474 4484 4489
subst 4473 4474 4182 4476 4490
refl 4170
law 4492
subst 4472 4169 4182 4491 4493
subst 4469 4470 4182 4471 4494
refl 4171
law 4496
subst 4468 4170 4182 4495 4497
subst 4175 4367 4183 4467 4498
subst 4175 4183 415 4366 4499
+ 4161 255
+ 4170 248
= 4501 4502
+ 4165 597
+ 4173 590
= 4504 4505
+ 590 1
= 4507 598
+ 4165 1
= 4509 4174
imp 4508 4510
imp 4506 4511
* 278 0
+ 885 4513
+ 884 4514
* 278 240
* 332 251
+ 4516 4517
+ 657 4518
+ 4515 4519
+ 887 4163
+ 0 4521
* 332 240
* 278 251
+ 4523 4524
+ 654 4525
+ 4522 4526
= 4520 4527
+ 4526 1
+ 4519 5
= 4529 4530
+ 4515 1
+ 4522 5
= 4532 4533
imp 4531 4534
imp 4528 4535
all 4536
* 278 554
* 265 0
+ 4538 4539
+ 900 4540
+ 4541 17
* 265 554
+ 4543 4513
+ 0 4544
* 278 583
* 265 593
+ 4546 4547
+ 1033 4548
+ 4545 4549
= 4542 4550
+ 4549 1
= 4552 18
+ 4541 1
+ 4545 5
= 4554 4555
imp 4553 4556
imp 4551 4557
all 4558
all 4559
* 265 884
* 267 0
+ 4561 4562
+ 923 4563
+ 4564 17
* 267 884
+ 4566 4539
+ 0 4567
+ 4568 112
= 4565 4569
+ 4564 1
+ 4568 5
= 4571 4572
imp 319 4573
imp 4570 4574
all 4575
all 4576
all 4577
* 279 279
* 267 900
* 604 0
+ 4580 4581
+ 4579 4582
+ 4583 17
= 4584 281
+ 4583 1
= 4586 321
imp 319 4587
imp 4585 4588
all 4589
all 4590
all 4591
all 4592
spec 329 4161 732
spec 4593 4170 4594
spec 4578 248 4595
spec 4560 255 4596
spec 4537 51 4597
spec 4512 0 4598
+ 4160 254
+ 4169 247
= 4600 4601
+ 411 251
+ 0 240
= 4603 4604
+ 554 593
+ 0 583
= 4606 4607
+ 4164 1
+ 4172 589
= 4609 4610
+ 593 1
+ 4165 4612
= 4613 4505
imp 4611 4614
imp 4608 4615
+ 884 657
+ 0 654
= 4617 4618
+ 4514 1
+ 4521 5
= 4620 4621
+ 657 1
+ 4515 4623
+ 654 5
+ 4522 4625
= 4624 4626
imp 4622 4627
imp 4619 4628
all 4629
+ 900 1039
+ 0 1033
= 4631 4632
+ 4540 1
= 4634 18
+ 1039 1
+ 4541 4636
+ 1033 5
+ 2384 4638
= 4637 4639
imp 4635 4640
imp 4633 4641
all 4642
all 4643
+ 923 663
+ 0 652
= 4645 4646
+ 923 112
+ 663 1
+ 4648 4649
+ 652 5
+ 2384 4651
= 4650 4652
imp 319 4653
imp 4647 4654
all 4655
all 4656
all 4657
+ 4579 127
* 265 265
+ 4660 650
+ 0 4661
= 4659 4662
+ 4579 112
+ 4664 128
+ 4661 5
+ 2384 4666
= 4665 4667
imp 319 4668
imp 4663 4669
all 4670
all 4671
all 4672
all 4673
* 614 614
+ 4675 127
+ 0 232
= 4676 4677
+ 4675 112
+ 4679 128
+ 2384 338
= 4680 4681
imp 319 4682
imp 4678 4683
all 4684
all 4685
all 4686
all 4687
all 4688
* 783 783
+ 4690 127
= 4691 333
+ 4690 112
+ 4693 128
= 4694 339
imp 319 4695
imp 4692 4696
all 4697
all 4698
all 4699
all 4700
all 4701
all 4702
spec 349 411 732
spec 4703 0 4704
spec 4689 240 4705
spec 4674 251 4706
spec 4658 4160 4707
spec 4644 4169 4708
spec 4630 247 4709
spec 4616 254 4710
+ 240 0
+ 251 411
= 4712 4713
+ 583 1
+ 593 554
= 4715 4716
+ 1 583
= 4606 4718
imp 4717 4719
+ 654 1
+ 657 5
= 4721 4722
+ 5 657
+ 1 654
= 4724 4725
imp 4723 4726
all 4727
+ 1033 1
= 4729 18
+ 1 1033
= 351 4731
imp 4730 4732
all 4733
all 4734
spec 357 240 732
spec 4735 251 4736
spec 4728 411 4737
spec 4720 0 4738
+ 582 242
+ 4740 0
+ 3725 373
* 128 128
+ 4742 4743
= 4741 4744
imp 3493 4745
spec 364 112 732
spec 4746 17 4747
mp 236 4748 732
mp 4714 4739 4749
mp 4605 4711 4750
= 4601 4600
+ 4172 1
+ 4164 596
= 4753 4754
= 4754 4753
imp 4755 4756
+ 4521 1
+ 4514 5
= 4758 4759
= 4759 4758
imp 4760 4761
all 4762
+ 4544 1
= 4764 18
= 18 4764
imp 4765 4766
all 4767
all 4768
spec 370 4169 732
spec 4769 4160 4770
spec 4763 254 4771
spec 4757 247 4772
+ 360 245
+ 0 243
= 4774 4775
= 758 1867
+ 232 332
= 333 4778
+ 555 1
+ 0 584
= 4780 4781
+ 585 1912
+ 4172 4783
+ 594 379
+ 4164 4785
= 4784 4786
imp 4782 4787
imp 4779 4788
+ 332 278
= 922 4790
+ 411 1
+ 0 5
= 4792 4793
+ 1911 1979
+ 4521 4795
+ 4249 1912
+ 4514 4797
= 4796 4798
imp 4794 4799
imp 4791 4800
all 4801
+ 278 265
= 279 4803
= 3296 18
+ 4543 396
* 265 1
+ 4249 4807
+ 4806 4808
* 265 17
+ 4538 4810
* 265 5
+ 4812 1979
+ 4811 4813
= 4809 4814
imp 4805 4815
imp 4804 4816
all 4817
all 4818
+ 265 267
= 614 4820
* 267 112
+ 4822 4810
* 267 1
+ 4812 4824
+ 4823 4825
* 267 17
+ 940 4827
* 267 5
+ 4829 4807
+ 4828 4830
= 4826 4831
imp 319 4832
imp 4821 4833
all 4834
all 4835
all 4836
+ 604 127
+ 267 604
= 4838 4839
* 604 112
+ 4841 4827
* 604 1
+ 378 4843
+ 4842 4844
* 604 17
+ 4822 4846
* 604 5
+ 4848 373
+ 4847 4849
= 4845 4850
imp 319 4851
imp 4840 4852
all 4853
all 4854
all 4855
all 4856
+ 690 127
+ 604 232
= 4858 4859
* 690 112
+ 4861 4846
+ 4862 380
* 690 17
+ 4841 4864
+ 4865 374
= 4863 4866
imp 319 4867
imp 4860 4868
all 4869
all 4870
all 4871
all 4872
all 4873
+ 677 127
= 4875 333
* 677 112
+ 4877 392
+ 4878 380
* 677 17
+ 395 4880
+ 4881 374
= 4879 4882
imp 319 4883
imp 4876 4884
all 4885
all 4886
all 4887
all 4888
all 4889
all 4890
spec 408 232 732
spec 4891 127 4892
spec 4874 232 4893
spec 4857 127 4894
spec 4837 360 4895
spec 4819 0 4896
spec 4802 243 4897
spec 4789 245 4898
+ 332 1
+ 1 332
= 4900 4901
spec 15 232 732
spec 4902 127 4903
mp 4777 4899 4904
+ 584 1
+ 587 555
= 4906 4907
+ 555 587
+ 1 584
= 4909 4910
imp 4908 4911
+ 240 1
+ 251 5
= 4913 4914
+ 5 251
+ 1 240
= 4916 4917
imp 4915 4918
all 4919
= 4715 18
= 351 4718
imp 4921 4922
all 4923
all 4924
spec 357 243 732
spec 4925 245 4926
spec 4920 360 4927
spec 4912 0 4928
+ 744 0
+ 747 3065
= 4930 4931
imp 743 4932
spec 364 5 732
spec 4933 1 4934
mp 237 4935 732
mp 362 4929 4936
mp 4776 4905 4937
mp 4752 4773 4938
mp 4602 4751 4939
mp 4503 4599 4940
mp 257 4941 732
subst 4167 4171 415 4500 4942
* 1 3725
* 5 127
* 1 4945
* 5 4945
+ 4947 1633
+ 4946 4948
+ 4946 4949
+ 4944 4950
= 1 4166
+ 4951 0
add0 4951
law 4954
= 4166 2538
= 4165 1
+ 4946 4947
+ 4946 4958
+ 4944 4959
+ 1633 4960
* 17 232
* 5 4962
* 17 4962
+ 4963 4964
+ 4963 4965
+ 4179 4966
+ 1835 4967
= 4968 1
+ 4947 1632
+ 4946 4970
+ 4946 4971
+ 4944 4972
+ 239 4973
+ 4964 1834
+ 4963 4975
+ 4963 4976
+ 4179 4977
+ 238 4978
= 4979 1
+ 239 4972
+ 4944 4981
+ 238 4977
+ 4179 4983
+ 4179 1
= 4984 4985
= 4983 1
+ 239 4971
+ 4946 4988
+ 238 4976
+ 4963 4990
+ 4963 1
= 4991 4992
= 4990 1
+ 239 4970
+ 4946 4995
+ 238 4975
+ 4963 4997
= 4998 4992
+ 4964 1
+ 238 5000
+ 4964 2130
= 5001 5002
+ 582 8
+ 582 1
+ 5 5005
= 5004 5006
all 5007
spec 34 239 732
spec 5008 4947 5009
spec 5003 1632 5010
refl 4996
law 5012
subst 4999 4995 4948 5011 5013
+ 238 4992
+ 4963 2130
= 5015 5016
spec 5008 4946 5009
spec 5017 4970 5018
subst 4994 4996 4949 5014 5019
refl 4989
law 5021
subst 4993 4988 4949 5020 5022
spec 5017 4971 5018
subst 4987 4989 4950 5023 5024
refl 4982
law 5026
subst 4986 4981 4950 5025 5027
+ 238 4985
+ 4179 2130
= 5029 5030
spec 5008 4944 5009
spec 5031 4972 5032
subst 4980 4982 4951 5028 5033
+ 1632 4960
+ 239 5035
+ 1834 4967
+ 238 5037
= 5038 2130
= 5037 1
+ 4947 1631
+ 4946 5041
+ 4946 5042
+ 4944 5043
+ 250 5044
+ 4964 1833
+ 4963 5046
+ 4963 5047
+ 4179 5048
+ 592 5049
= 5050 1
+ 250 5043
+ 4944 5052
+ 592 5048
+ 4179 5054
= 5055 4985
= 5054 1
+ 250 5042
+ 4946 5058
+ 592 5047
+ 4963 5060
= 5061 4992
= 5060 1
+ 250 5041
+ 4946 5064
+ 592 5046
+ 4963 5066
= 5067 4992
+ 592 5000
+ 592 1
+ 4964 5070
= 5069 5071
+ 656 8
+ 5 1874
= 5073 5074
all 5075
spec 34 250 732
spec 5076 4947 5077
spec 5072 1631 5078
refl 5065
law 5080
subst 5068 5064 4970 5079 5081
+ 592 4992
+ 4963 5070
= 5083 5084
spec 5076 4946 5077
spec 5085 5041 5086
subst 5063 5065 4971 5082 5087
refl 5059
law 5089
subst 5062 5058 4971 5088 5090
spec 5085 5042 5086
subst 5057 5059 4972 5091 5092
refl 5053
law 5094
subst 5056 5052 4972 5093 5095
+ 592 4985
+ 4179 5070
= 5097 5098
spec 5076 4944 5077
spec 5099 5043 5100
subst 5051 5053 4973 5096 5101
+ 1631 4960
+ 250 5103
+ 1833 4967
+ 592 5105
= 5106 5070
= 5105 1
+ 4947 238
+ 4946 5109
+ 4946 5110
+ 4944 5111
+ 250 5112
+ 4964 582
+ 4963 5114
+ 4963 5115
+ 4179 5116
+ 592 5117
= 5118 1
+ 250 5111
+ 4944 5120
+ 592 5116
+ 4179 5122
= 5123 4985
= 5122 1
+ 250 5110
+ 4946 5126
+ 592 5115
+ 4963 5128
= 5129 4992
= 5128 1
+ 250 5109
+ 4946 5132
+ 592 5114
+ 4963 5134
= 5135 4992
spec 5072 238 5078
refl 5133
law 5138
subst 5136 5132 5041 5137 5139
spec 5085 5109 5086
subst 5131 5133 5042 5140 5141
refl 5127
law 5143
subst 5130 5126 5042 5142 5144
spec 5085 5110 5086
subst 5125 5127 5043 5145 5146
refl 5121
law 5148
subst 5124 5120 5043 5147 5149
spec 5099 5111 5100
subst 5119 5121 5044 5150 5151
+ 238 4960
+ 250 5153
+ 582 4967
+ 592 5155
= 5156 5070
= 5155 1
+ 238 4959
+ 4944 5159
+ 582 4966
+ 4179 5161
= 5162 4985
= 5161 1
+ 238 4958
+ 4946 5165
+ 582 4965
+ 4963 5167
= 5168 4992
= 5167 1
+ 238 4947
+ 4946 5171
+ 582 4964
+ 4963 5173
= 5174 4992
+ 1 582
= 5005 5176
spec 15 238 732
spec 5177 4947 5178
refl 5172
law 5180
subst 5175 5171 5109 5179 5181
+ 582 4992
+ 4963 5005
= 5183 5184
+ 653 1
+ 5 5186
= 1879 5187
all 5188
spec 34 238 732
spec 5189 4946 5190
spec 5185 4947 5191
subst 5170 5172 5110 5182 5192
refl 5166
law 5194
subst 5169 5165 5110 5193 5195
spec 5185 4958 5191
subst 5164 5166 5111 5196 5197
refl 5160
law 5199
subst 5163 5159 5111 5198 5200
+ 582 4985
+ 4179 5005
= 5202 5203
spec 5189 4944 5190
spec 5204 4959 5205
subst 5158 5160 5112 5201 5206
refl 5154
law 5208
subst 5157 5153 5112 5207 5209
+ 1833 1
+ 592 5005
= 5211 5212
+ 656 5
+ 5214 1
= 5215 5073
all 5216
spec 23 250 732
spec 5217 238 5218
spec 5213 4960 5219
subst 5108 5154 5113 5210 5220
subst 5108 5113 5044 5152 5221
refl 5104
law 5223
subst 5107 5103 5044 5222 5224
+ 1834 1
+ 592 5211
= 5226 5227
spec 5217 1631 5218
spec 5228 4960 5229
subst 5040 5104 5045 5225 5230
subst 5040 5045 4973 5102 5231
refl 5036
law 5233
subst 5039 5035 4973 5232 5234
+ 1835 1
+ 238 5226
= 5236 5237
+ 582 5
+ 5239 1
= 5240 5004
all 5241
spec 23 239 732
spec 5242 1632 5243
spec 5238 4960 5244
subst 4969 5036 4974 5235 5245
subst 4969 4974 4951 5034 5246
+ 1633 4160
+ 1835 4164
= 5249 5236
= 4164 1
+ 4960 0
add0 4960
law 5253
+ 4960 4159
+ 4967 4163
+ 4967 1
= 5256 5257
mul0 232
law 5259
refl 5255
law 5261
subst 5258 4159 0 5260 5262
+ 1 4163
= 4164 5264
= 556 1
* 127 3406
* 232 1629
= 5268 1
* 127 242
* 127 3405
+ 5270 5271
* 232 1628
+ 4217 5273
= 5274 1
+ 4944 5271
+ 4179 5273
= 5277 4985
= 5273 1
* 127 64
* 127 3404
+ 5280 5281
* 232 586
* 232 1627
+ 5283 5284
= 5285 1
+ 4946 5281
+ 4963 5284
= 5288 4992
= 5284 1
* 127 241
+ 5280 5291
* 232 239
+ 5283 5293
= 5294 1
+ 4946 5291
+ 4963 5293
= 5297 4992
= 5293 1
* 5 378
* 17 2766
= 5301 70
spec 1901 5 1902
refl 5300
law 5304
subst 5302 378 4945 5303 5305
* 4945 5
* 4962 1
* 17 379
= 5308 5309
spec 1513 127 1514
spec 5310 5 5311
* 378 5
* 2766 17
= 5314 746
refl 5313
law 5316
subst 5315 378 4945 5303 5317
= 1 5314
* 2766 1
* 232 70
= 5320 5321
all 4289
spec 86 127 732
spec 5323 5 5324
spec 5322 5 5325
subst 5319 5313 5291 5326 5317
subst 5299 5313 5307 5318 5327
subst 5299 5307 5300 5312 5328
subst 5299 5300 4947 5306 5329
refl 5296
law 5331
subst 5298 5291 4947 5330 5332
+ 1 5293
= 5294 5334
= 5283 1
* 1 378
* 5 2766
= 5338 59
refl 5337
law 5340
subst 5339 378 4945 5303 5341
* 3725 5
* 4177 1
* 5 379
= 5344 5345
spec 85 127 1386
spec 5346 5 5347
* 373 5
* 372 17
= 5350 746
spec 1901 1 1902
refl 5349
law 5353
subst 5351 373 3725 5352 5354
= 1 5350
* 372 1
* 232 59
= 5357 5358
spec 5323 1 5324
spec 5359 5 5360
subst 5356 5349 5280 5361 5354
subst 5336 5349 5343 5355 5362
subst 5336 5343 5337 5348 5363
subst 5336 5337 4946 5342 5364
refl 5292
law 5366
subst 5335 5280 4946 5365 5367
subst 5295 5296 4958 5333 5368
* 232 1459
+ 5283 379
= 5370 5371
spec 1915 64 1916
spec 5372 241 5373
subst 5290 5292 4958 5369 5374
refl 5287
law 5376
subst 5289 5281 4958 5375 5377
+ 1 5284
= 5285 5379
refl 5282
law 5381
subst 5380 5280 4946 5365 5382
subst 5286 5287 4959 5378 5383
spec 5372 3404 5373
subst 5279 5282 4959 5384 5385
refl 5276
law 5387
subst 5278 5271 4959 5386 5388
+ 1 5273
= 5274 5390
= 4217 1
* 1 373
= 4226 59
refl 5393
law 5395
subst 5394 373 3725 5352 5396
* 3725 1
spec 5346 1 5347
* 373 1
= 4239 64
refl 5400
law 5402
subst 5401 373 3725 5352 5403
= 1 4239
spec 5359 1 5360
subst 5405 5400 5270 5406 5403
subst 5392 5400 5398 5404 5407
subst 5392 5398 5393 5399 5408
subst 5392 5393 4944 5397 5409
refl 5272
law 5411
subst 5391 5270 4944 5410 5412
subst 5275 5276 4960 5389 5413
* 232 2230
+ 4217 379
= 5415 5416
spec 1915 242 1916
spec 5417 3405 5418
subst 5269 5272 4960 5414 5419
= 556 379
refl 412
law 5422
subst 5421 360 3406 3477 5423
subst 5266 5267 4960 5420 5424
refl 4160
law 5426
subst 5265 412 4960 5425 5427
subst 5251 5255 5252 5263 5428
subst 5251 5252 4960 5254 5429
refl 5248
law 5431
subst 5250 4160 4960 5430 5432
+ 1 4164
= 4165 5434
= 1866 1
+ 1731 1631
+ 1870 1
+ 238 5070
= 5438 5439
spec 5242 250 5243
spec 5440 1631 5441
= 1887 1
= 1892 5438
= 1886 1
= 1896 5176
spec 3726 17 3727
refl 1755
law 5448
subst 5446 235 250 5447 5449
* 127 113
+ 551 373
= 5451 5452
spec 1931 17 1932
spec 5453 112 5454
subst 5445 1755 1631 5450 5455
refl 1751
law 5457
subst 5444 1747 1631 5456 5458
+ 1 1886
= 1887 5460
* 112 113
+ 238 375
= 5462 5463
spec 1767 17 1768
spec 5464 112 5465
refl 1748
law 5467
subst 5461 1746 1731 5466 5468
subst 5443 1751 5437 5459 5469
* 1865 1
+ 375 373
= 5471 5472
* 321 1
+ 373 59
= 5474 5475
all 5476
spec 80 17 732
spec 5477 112 5478
spec 5473 1726 5479
subst 5436 1748 5437 5470 5480
subst 5436 5437 1633 5442 5481
= 1951 5471
spec 3894 17 3895
refl 1804
law 5485
subst 5483 410 1726 5484 5486
* 1 281
= 554 5488
subst 5489 410 1726 5484 3352
subst 3347 1804 1727 5487 5490
subst 3347 1727 1633 5482 5491
refl 4161
law 5493
subst 5435 411 1633 5492 5494
subst 4957 5248 4961 5433 5495
subst 4957 4961 4951 5247 5496
refl 4162
law 5498
subst 4956 4161 4951 5497 5499
subst 4167 4953 4951 4955 5500
subst 4952 4162 4951 5501 5499
+ 1633 412
+ 1835 556
= 5504 5236
refl 5503
law 5506
subst 5505 412 4960 5425 5507
+ 1 556
= 557 5509
subst 5510 411 1633 5492 3380
subst 3384 5503 4961 5508 5511
subst 3384 4961 4951 5247 5512
subst 3384 4951 4162 5502 5513
subst 3384 4162 415 4943 5514
intro 5515
intro 5516
intro 5517
gen 5518
gen 5519
gen 5520
gen 5521
gen 5522
gen 5523
mp 425 4158 5524
intro 5525
+ 3647 146
+ 5527 380
+ 551 2766
+ 5529 374
= 5528 5530
+ 393 5529
+ 397 5527
= 5532 5533
* 265 127
+ 5535 391
+ 233 395
+ 5536 5537
* 278 127
+ 5539 940
+ 3666 3647
+ 5540 5541
= 5538 5542
+ 5541 1
+ 392 372
+ 5537 5545
= 5544 5546
+ 5536 1
+ 5540 5545
= 5548 5549
imp 5547 5550
imp 5543 5551
* 267 232
+ 5553 5535
+ 549 5539
+ 5554 5555
* 265 232
* 267 127
+ 5557 5558
+ 3833 3666
+ 5559 5560
= 5556 5561
+ 5560 1
+ 5555 5
= 5563 5564
+ 5554 1
+ 5559 5
= 5566 5567
imp 5565 5568
imp 5562 5569
all 5570
* 604 332
+ 5572 5553
+ 5573 17
* 267 332
* 604 232
+ 5575 5576
* 265 332
+ 5578 3833
+ 5577 5579
= 5574 5580
+ 5579 1
= 5582 18
+ 5573 1
+ 5577 5
= 5584 5585
imp 5583 5586
imp 5581 5587
all 5588
all 5589
* 690 278
+ 5591 5572
+ 5592 17
* 604 278
* 690 332
+ 5594 5595
+ 5596 112
= 5593 5597
+ 5592 1
+ 5596 5
= 5599 5600
imp 319 5601
imp 5598 5602
all 5603
all 5604
all 5605
* 677 265
+ 5607 5591
+ 5608 17
= 5609 281
+ 5608 1
= 5611 321
imp 319 5612
imp 5610 5613
all 5614
all 5615
all 5616
all 5617
spec 329 393 732
spec 5618 397 5619
spec 5606 5527 5620
spec 5590 5529 5621
spec 5571 374 5622
spec 5552 380 5623
+ 265 232
= 5625 922
+ 5535 1979
+ 233 1912
+ 5627 5628
+ 5539 4807
+ 3666 379
+ 5630 5631
= 5629 5632
imp 5626 5633
+ 267 332
= 5635 279
+ 4830 4795
+ 4825 4797
= 5637 5638
imp 5636 5639
all 5640
+ 604 17
= 5642 614
+ 4848 4824
+ 69 4807
+ 5644 5645
+ 4829 4843
+ 4812 70
+ 5647 5648
= 5646 5649
imp 5643 5650
all 5651
all 5652
+ 690 17
+ 604 112
= 5654 5655
* 690 5
+ 5657 4843
+ 5658 376
* 690 1
+ 4848 5660
+ 5661 381
= 5659 5662
imp 5656 5663
all 5664
all 5665
all 5666
+ 677 17
= 5668 281
* 677 5
+ 5670 373
+ 5671 376
* 677 1
+ 378 5673
+ 5674 381
= 5672 5675
imp 5669 5676
all 5677
all 5678
all 5679
all 5680
spec 389 278 732
spec 5681 332 5682
spec 5667 232 5683
spec 5653 127 5684
spec 5641 112 5685
spec 5634 17 5686
mp 334 5687 732
mp 5534 5624 5688
* 112 232
+ 5690 1463
+ 5691 380
+ 4962 592
+ 5693 374
= 5692 5694
+ 5527 5693
+ 5529 5691
= 5696 5697
* 112 332
+ 5699 656
+ 5541 5700
* 127 332
+ 5702 5690
+ 5537 5703
= 5701 5704
+ 5703 1
+ 5700 5545
= 5706 5707
imp 5708 5547
imp 5705 5709
* 127 278
+ 5711 1038
+ 5560 5712
* 232 278
+ 5714 5702
+ 5555 5715
= 5713 5716
+ 5715 1
+ 5712 5
= 5718 5719
imp 5720 5565
imp 5717 5721
all 5722
+ 5579 17
+ 648 5557
* 332 265
+ 5726 5714
+ 5725 5727
= 5724 5728
+ 5727 1
= 5730 18
+ 5725 5
= 5582 5732
imp 5731 5733
imp 5729 5734
all 5735
all 5736
* 267 278
+ 5738 5578
+ 5739 17
+ 897 5575
+ 5741 112
= 5740 5742
+ 5739 1
+ 5741 5
= 5744 5745
imp 319 5746
imp 5743 5747
all 5748
all 5749
all 5750
* 604 265
+ 5752 5738
+ 5753 17
= 5754 281
+ 5753 1
= 5756 321
imp 319 5757
imp 5755 5758
all 5759
all 5760
all 5761
all 5762
spec 329 5527 732
spec 5763 5529 5764
spec 5751 5691 5765
spec 5737 5693 5766
spec 5723 374 5767
spec 5710 380 5768
= 5701 1
+ 592 5690
+ 4962 5771
+ 1463 5772
= 1 5704
= 5704 1
+ 1463 5690
+ 5693 5776
+ 5690 5702
+ 5700 5778
= 5779 1
+ 1463 5771
+ 4962 5781
+ 5690 1
+ 5699 5783
+ 5699 1
+ 5690 5785
= 5784 5786
+ 5711 8
+ 5711 1
+ 5 5789
= 5788 5790
all 5791
spec 34 4962 732
spec 5792 1463 5793
spec 5787 5771 5794
+ 592 5776
+ 4962 5796
+ 656 5778
+ 5699 5798
= 5799 5785
+ 656 5783
+ 5690 1874
= 5801 5802
+ 1038 8
+ 1038 1
+ 5 5805
= 5804 5806
all 5807
spec 34 592 732
spec 5808 1463 5809
spec 5803 5690 5810
refl 5797
law 5812
subst 5800 5796 5781 5811 5813
+ 5700 1
+ 5699 1874
= 5815 5816
+ 5711 5
+ 5818 1
= 5819 5788
all 5820
spec 23 4962 732
spec 5821 592 5822
spec 5817 5776 5823
subst 5780 5797 5782 5814 5824
subst 5780 5782 5773 5795 5825
+ 5693 5691
+ 5700 5703
= 5828 5815
+ 5702 1
+ 1 5702
= 5830 5831
spec 15 5690 732
spec 5832 1463 5833
refl 5827
law 5835
subst 5829 5691 5776 5834 5836
+ 1 5703
= 5704 5838
= 5537 1
+ 592 4962
+ 1 656
= 1874 5842
spec 15 592 732
spec 5843 4962 5844
+ 592 2766
+ 656 395
= 5847 1874
spec 3284 17 3285
refl 5846
law 5850
subst 5848 2766 4962 5849 5851
+ 1 395
= 5537 5853
refl 5529
law 5855
subst 5854 551 592 1903 5856
subst 5840 5846 5841 5852 5857
subst 5840 5841 5693 5845 5858
refl 5697
law 5860
subst 5839 5529 5693 5859 5861
subst 5775 5827 5777 5837 5862
subst 5775 5777 5773 5826 5863
subst 5774 5697 5773 5864 5861
+ 5776 5693
+ 5778 5700
= 5867 1
+ 5690 5693
+ 1463 5869
+ 5702 5700
+ 5690 5871
= 5872 5783
= 5871 1
+ 5690 592
+ 4962 5875
+ 5702 656
+ 5699 5877
= 5878 5785
spec 5832 592 5833
refl 5876
law 5881
subst 5879 5875 5771 5880 5882
+ 5702 5785
+ 5699 5830
= 5884 5885
+ 5714 8
+ 5714 1
+ 5 5888
= 5887 5889
all 5890
spec 34 5690 732
spec 5891 4962 5892
spec 5886 592 5893
subst 5874 5876 5772 5883 5894
refl 5870
law 5896
subst 5873 5869 5772 5895 5897
+ 5778 1
+ 5690 5830
= 5899 5900
+ 5702 5
+ 5902 1
+ 5702 8
= 5903 5904
all 5905
spec 23 1463 732
spec 5906 5690 5907
spec 5901 5693 5908
subst 5868 5870 5773 5898 5909
+ 1 5700
= 5701 5911
= 5541 1
+ 5690 146
+ 5702 3647
= 5915 5830
spec 1901 17 1902
refl 5914
law 5918
subst 5916 146 1463 5917 5919
+ 1 3647
= 5541 5921
spec 3284 112 3285
refl 5527
law 5924
subst 5922 3647 5690 5923 5925
subst 5913 5914 5691 5920 5926
subst 5913 5691 5776 5834 5927
refl 5696
law 5929
subst 5912 5527 5776 5928 5930
subst 5770 5866 5773 5910 5931
subst 5770 5773 5697 5865 5932
mp 5698 5769 5933
+ 4177 3725
+ 5935 380
+ 1900 4945
+ 5937 374
= 5936 5938
+ 5691 5937
+ 5693 5935
= 5940 5941
+ 4198 4962
+ 5703 5943
+ 799 4177
+ 5700 5945
= 5944 5946
+ 5945 1
+ 5943 5545
= 5948 5949
imp 5950 5708
imp 5947 5951
+ 1058 5699
+ 5715 5953
+ 4399 799
+ 5712 5955
= 5954 5956
+ 5955 1
+ 5953 5
= 5958 5959
imp 5960 5720
imp 5957 5961
all 5962
+ 5727 17
* 232 265
+ 5965 662
* 127 265
+ 5967 4399
+ 5966 5968
= 5964 5969
+ 5968 1
= 5971 18
+ 5966 5
= 5730 5973
imp 5972 5974
imp 5970 5975
all 5976
all 5977
* 278 267
+ 5979 5726
+ 5980 17
* 332 267
* 278 265
+ 5982 5983
+ 5984 112
= 5981 5985
+ 5980 1
+ 5984 5
= 5987 5988
imp 319 5989
imp 5986 5990
all 5991
all 5992
all 5993
* 265 604
+ 5995 5979
+ 5996 17
= 5997 281
+ 5996 1
= 5999 321
imp 319 6000
imp 5998 6001
all 6002
all 6003
all 6004
all 6005
spec 329 5691 732
spec 6006 5693 6007
spec 5994 5935 6008
spec 5978 5937 6009
spec 5963 374 6010
spec 5952 380 6011
= 321 410
+ 5702 375
+ 4198 70
+ 6014 6015
+ 5699 373
+ 799 59
+ 6017 6018
= 6016 6019
imp 6013 6020
= 337 758
+ 1911 379
+ 69 373
+ 6023 6024
+ 372 1912
+ 378 70
+ 6026 6027
= 6025 6028
imp 6022 6029
all 6030
all 6031
+ 332 112
= 1063 6033
+ 4797 376
+ 4795 381
= 6035 6036
imp 6034 6037
all 6038
all 6039
all 6040
+ 265 17
= 6042 281
+ 4812 373
+ 6044 376
+ 378 4807
+ 6046 381
= 6045 6047
imp 6043 6048
all 6049
all 6050
all 6051
all 6052
spec 389 112 732
spec 6053 17 6054
spec 6041 5 6055
spec 6032 1 6056
spec 385 232 6057
spec 6021 127 6058
mp 319 6059 732
mp 5942 6012 6060
+ 2766 1911
+ 5945 6062
= 6063 1
+ 4945 4177
+ 1900 6065
+ 3725 6066
= 1 5949
= 5949 1
+ 3725 4177
+ 5937 6070
+ 4177 799
+ 5943 6072
= 6073 1
+ 3725 6065
+ 1900 6075
+ 4177 1
+ 4198 6077
+ 4198 1
+ 4177 6079
= 6078 6080
+ 1058 8
+ 1058 1
+ 5 6083
= 6082 6084
all 6085
spec 34 1900 732
spec 6086 3725 6087
spec 6081 6065 6088
+ 4945 6070
+ 1900 6090
+ 4962 6072
+ 4198 6092
= 6093 6079
+ 4962 6077
+ 4962 1
+ 4177 6096
= 6095 6097
+ 5699 8
+ 5 5785
= 6099 6100
all 6101
spec 34 4945 732
spec 6102 3725 6103
spec 6098 4177 6104
refl 6091
law 6106
subst 6094 6090 6075 6105 6107
+ 5943 1
+ 4198 6096
= 6109 6110
+ 1058 5
+ 6112 1
= 6113 6082
all 6114
spec 23 1900 732
spec 6115 4945 6116
spec 6111 6070 6117
subst 6074 6091 6076 6108 6118
subst 6074 6076 6067 6089 6119
= 5949 6109
= 5545 1
+ 799 1
+ 1 799
= 6123 6124
spec 15 4177 732
spec 6125 3725 6126
+ 4177 373
+ 799 372
= 6129 6123
refl 6128
law 6131
subst 6130 373 3725 5352 6132
+ 1 372
= 5545 6134
refl 374
law 6136
subst 6135 372 4177 4229 6137
subst 6122 6128 5935 6133 6138
subst 6122 5935 6070 6127 6139
refl 5938
law 6141
subst 6121 374 6070 6140 6142
subst 6069 6071 6067 6120 6143
subst 6068 5938 6067 6144 6142
+ 6070 5937
+ 6072 5943
= 6147 1
+ 4177 5937
+ 3725 6149
+ 799 5943
+ 4177 6151
= 6152 6077
= 6151 1
+ 4177 4945
+ 1900 6155
+ 799 4962
+ 4198 6157
= 6158 6079
spec 6125 4945 6126
refl 6156
law 6161
subst 6159 6155 6065 6160 6162
+ 799 6079
+ 4198 6123
= 6164 6165
+ 4399 8
+ 4399 1
+ 5 6168
= 6167 6169
all 6170
spec 34 4177 732
spec 6171 1900 6172
spec 6166 4945 6173
subst 6154 6156 6066 6163 6174
refl 6150
law 6176
subst 6153 6149 6066 6175 6177
+ 6072 1
+ 4177 6123
= 6179 6180
+ 799 5
+ 6182 1
+ 799 8
= 6183 6184
all 6185
spec 23 3725 732
spec 6186 4177 6187
spec 6181 5937 6188
subst 6148 6150 6067 6178 6189
+ 6070 380
+ 6072 6062
= 6192 6179
= 6062 1
+ 4945 1900
+ 1 4962
= 6096 6196
spec 15 4945 732
spec 6197 1900 6198
+ 4945 379
+ 4962 1911
= 6201 6096
refl 6200
law 6203
subst 6202 379 1900 4282 6204
+ 1 1911
= 6062 6206
refl 380
law 6208
subst 6207 378 4945 5303 6209
subst 6194 6200 6195 6205 6210
subst 6194 6195 5937 6199 6211
refl 6191
law 6213
subst 6193 380 5937 6212 6214
+ 1 6062
= 6063 6216
refl 5936
law 6218
subst 6217 5935 6070 6127 6219
subst 6064 6191 6146 6215 6220
subst 6064 6146 6067 6190 6221
subst 6064 6067 5938 6145 6222
mp 5939 6061 6223
mp 5695 5934 6224
mp 5531 5689 6225
intro 6226
intro 6227
gen 6228
gen 6229
gen 6230
gen 6231
gen 6232
gen 6233
gen 6234
gen 6235
mp 409 5526 6236
intro 6237
+ 235 378
+ 5545 6239
= 6240 1
* 317 5
* 281 1
+ 6242 6243
* 6033 17
* 758 5
+ 6245 6246
= 6247 1
* 281 5
+ 6249 6243
* 758 17
+ 6251 6246
= 6252 1
* 317 1
+ 6249 6254
* 6033 5
+ 6251 6256
= 6257 1
+ 1342 4945
+ 1900 6259
+ 746 6260
+ 146 148
+ 6062 6262
= 1 6263
= 6263 1
+ 746 1342
+ 5937 6266
+ 1342 1463
+ 5943 6268
= 6269 1
+ 746 6259
+ 1900 6271
+ 1342 1
+ 4198 6273
+ 1342 6079
= 6274 6275
spec 6086 746 6087
spec 6276 6259 6277
+ 4945 6266
+ 1900 6279
+ 4962 6268
+ 4198 6281
= 6282 6079
= 6281 1
+ 4945 1342
+ 746 6285
+ 4962 1463
+ 1342 6287
= 6288 6273
spec 6197 1342 6198
refl 6286
law 6291
subst 6289 6285 6259 6290 6292
+ 4962 6273
+ 1342 6096
= 6294 6295
spec 6102 746 6103
spec 6296 1342 6297
subst 6284 6286 6271 6293 6298
refl 6280
law 6300
subst 6283 6279 6271 6299 6301
spec 6111 6266 6117
subst 6270 6280 6272 6302 6303
subst 6270 6272 6261 6278 6304
+ 5937 381
+ 5943 6262
= 6307 6109
= 6262 1
+ 1342 746
spec 3721 746 3722
+ 1342 70
+ 1463 148
= 6313 3719
refl 6312
law 6315
subst 6314 70 746 1394 6316
+ 1 148
= 6262 6318
refl 381
law 6320
subst 6319 148 1342 3728 6321
subst 6309 6312 6310 6317 6322
subst 6309 6310 6266 6311 6323
refl 6306
law 6325
subst 6308 381 6266 6324 6326
+ 1 6262
= 6263 6328
refl 382
law 6330
subst 6329 380 5937 6212 6331
subst 6265 6306 6267 6327 6332
subst 6265 6267 6261 6305 6333
subst 6264 382 6261 6334 6331
+ 746 1900
+ 6259 6336
+ 1463 4962
+ 1342 4198
+ 6338 6339
= 6340 1
+ 746 5937
+ 1342 6342
+ 1342 5943
+ 1463 6344
= 6345 1
+ 1342 5937
+ 746 6347
+ 1463 5943
+ 1342 6349
= 6350 6273
+ 1463 6079
+ 4198 3719
= 6352 6353
+ 5690 8
+ 5 5783
= 6355 6356
all 6357
spec 34 1342 732
spec 6358 1900 6359
spec 6354 4945 6360
refl 6348
law 6362
subst 6351 6347 6260 6361 6363
+ 1463 6273
+ 1342 3719
= 6365 6366
spec 6358 746 6359
spec 6367 5937 6368
subst 6346 6348 6261 6364 6369
+ 4945 6336
+ 1342 6371
+ 4962 6339
+ 1463 6373
= 6374 3719
= 6373 1
+ 746 6195
+ 4962 4198
+ 1342 6378
= 6379 6273
refl 6377
law 6381
subst 6380 6195 5937 6199 6382
spec 6296 1900 6297
subst 6376 6377 6342 6383 6384
refl 6372
law 6386
subst 6375 6371 6342 6385 6387
+ 6338 1
+ 1463 6096
= 6389 6390
+ 5690 5
+ 6392 1
= 6393 6355
all 6394
spec 23 1342 732
spec 6395 4945 6396
spec 6391 6336 6397
subst 6341 6372 6343 6388 6398
subst 6341 6343 6261 6370 6399
+ 6259 6254
+ 6338 6256
= 6402 6389
= 6256 1
+ 17 232
* 6405 1
+ 112 332
* 6407 5
= 6408 1
+ 70 379
+ 148 1911
= 6411 1
+ 746 379
+ 1342 1911
= 6414 6273
refl 6413
law 6416
subst 6415 379 1900 4282 6417
= 6411 6206
refl 6410
law 6420
subst 6419 70 746 1394 6421
subst 6412 6413 6336 6418 6422
* 6407 1
+ 375 1912
= 6424 6425
spec 5477 232 5478
spec 6426 1 6427
subst 6409 6410 6336 6423 6428
= 6256 64
spec 4902 17 4903
refl 6254
law 6432
subst 6430 317 6405 6431 6433
subst 6404 6406 6336 6429 6434
refl 6401
law 6436
subst 6403 6254 6336 6435 6437
+ 1 6256
= 6257 6439
= 6251 1
* 1865 5
* 1867 17
= 6443 1
+ 148 378
+ 146 2766
= 6446 1
+ 1342 378
+ 1463 2766
= 6449 3719
refl 6448
law 6451
subst 6450 378 4945 5303 6452
+ 1 2766
= 6446 6454
refl 6445
law 6456
subst 6455 148 1342 3728 6457
subst 6447 6448 6259 6453 6458
spec 1941 5 1947
subst 6444 6445 6259 6459 6460
= 6251 746
refl 6249
law 6463
subst 6462 281 1865 1957 6464
subst 6441 6442 6259 6461 6465
refl 6255
law 6467
subst 6440 6249 6259 6466 6468
subst 6258 6401 6337 6438 6469
subst 6258 6337 6261 6400 6470
subst 6258 6261 382 6335 6471
+ 6251 64
= 6252 6473
= 1 6033
refl 317
law 6476
subst 6475 317 281 732 6477
refl 6250
law 6479
subst 6474 281 317 6478 6480
subst 6253 6255 382 6472 6481
+ 746 6246
= 6247 6483
refl 6244
law 6485
subst 6484 317 281 732 6486
subst 6248 6250 382 6482 6487
+ 586 4177
+ 3725 6489
+ 1012 6490
= 1 6247
+ 1012 3725
+ 6489 6493
+ 250 799
+ 6495 6065
= 6496 1
+ 1012 6070
+ 586 6498
+ 4945 6072
+ 250 6500
= 6501 1
+ 586 6070
+ 1012 6503
+ 250 6072
+ 4945 6505
+ 4945 1
= 6506 6507
+ 250 6077
+ 4177 1681
= 6509 6510
+ 592 8
+ 5 5070
= 6512 6513
all 6514
spec 34 586 732
spec 6515 3725 6516
spec 6511 4177 6517
refl 6504
law 6519
subst 6508 6503 6490 6518 6520
+ 250 6507
+ 4945 1681
= 6522 6523
spec 6515 1012 6516
spec 6524 6070 6525
subst 6502 6504 6491 6521 6526
+ 4177 6493
+ 586 6528
+ 799 6065
+ 250 6530
= 6531 1681
= 6530 1
+ 1012 5935
+ 4945 5945
= 6535 6507
refl 6534
law 6537
subst 6536 5935 6070 6127 6538
+ 799 6507
+ 4945 6123
= 6540 6541
spec 6171 1012 6172
spec 6542 3725 6543
subst 6533 6534 6498 6539 6544
refl 6529
law 6546
subst 6532 6528 6498 6545 6547
+ 6495 1
+ 250 6123
= 6549 6550
+ 592 5
+ 6552 1
= 6553 6512
all 6554
spec 23 586 732
spec 6555 4177 6556
spec 6551 6493 6557
subst 6497 6529 6499 6548 6558
subst 6497 6499 6491 6527 6559
+ 6489 6243
+ 6495 6246
= 6562 6549
= 6246 1
* 1867 5
= 6565 1
+ 378 372
= 6567 1
+ 1012 373
+ 4945 372
= 6570 6507
refl 6569
law 6572
subst 6571 373 3725 5352 6573
= 6567 6134
spec 3726 1 3727
refl 5472
law 6577
subst 6575 375 1012 6576 6578
subst 6568 6569 6493 6574 6579
spec 1941 1 1947
subst 6566 5472 6493 6580 6581
= 6246 64
refl 6243
law 6584
subst 6583 281 1865 1957 6585
subst 6564 5471 6493 6582 6586
refl 6561
law 6588
subst 6563 6243 6493 6587 6589
+ 1 6246
= 6247 6591
= 6245 1
* 6405 5
* 6407 17
= 6595 1
+ 69 372
+ 235 392
= 6598 1
+ 586 372
+ 250 392
= 6601 1681
refl 6600
law 6603
subst 6602 372 4177 4229 6604
+ 1 392
= 6598 6606
refl 6597
law 6608
subst 6607 69 586 1432 6609
subst 6599 6600 6489 6605 6610
spec 6426 5 6427
subst 6596 6597 6489 6611 6612
= 6245 746
refl 6242
law 6615
subst 6614 317 6405 6431 6616
subst 6593 6594 6489 6613 6617
subst 6592 6242 6489 6618 6486
subst 6248 6561 6494 6590 6619
subst 6248 6494 6491 6560 6620
subst 6492 6244 6491 6621 6486
+ 1012 586
+ 6070 6623
+ 4945 250
+ 6072 6625
= 6626 1
+ 1012 6489
+ 3725 6628
+ 4177 6507
+ 4945 6077
= 6630 6631
+ 5 6123
= 6184 6633
all 6634
spec 34 3725 732
spec 6635 1012 6636
spec 6632 6489 6637
+ 4177 6623
+ 3725 6639
+ 799 6625
+ 4177 6641
= 6642 6077
= 6641 1
+ 4177 586
+ 1012 6645
+ 799 250
+ 4945 6647
= 6648 6507
spec 6125 586 6126
refl 6646
law 6651
subst 6649 6645 6489 6650 6652
spec 6542 586 6543
subst 6644 6646 6628 6653 6654
refl 6640
law 6656
subst 6643 6639 6628 6655 6657
spec 6181 6623 6188
subst 6627 6640 6629 6658 6659
subst 6627 6629 6491 6638 6660
+ 6070 376
+ 6072 6239
= 6663 6179
= 6239 1
+ 586 1012
+ 1 250
= 1681 6667
spec 15 586 732
spec 6668 1012 6669
+ 586 375
+ 250 378
= 6672 1681
refl 6671
law 6674
subst 6673 375 1012 6576 6675
+ 1 378
= 6239 6677
refl 376
law 6679
subst 6678 69 586 1432 6680
subst 6665 6671 6666 6676 6681
subst 6665 6666 6623 6670 6682
refl 6662
law 6684
subst 6664 376 6623 6683 6685
+ 1 6239
= 6240 6687
refl 377
law 6689
subst 6688 374 6070 6140 6690
subst 6241 6662 6624 6686 6691
subst 6241 6624 6491 6661 6692
subst 6241 6491 6244 6622 6693
subst 6241 6244 382 6488 6694
intro 6695
gen 6696
gen 6697
gen 6698
gen 6699
gen 6700
gen 6701
mp 390 6238 6702
intro 6703
= 410 1
refl 113
law 6706
= 1 321
subst 6708 113 18 732 6707
subst 6705 113 113 6707 6709
refl 18
law 6711
subst 6705 18 113 6710 6712
intro 6713
gen 6714
gen 6715
gen 6716
gen 6717
mp 371 6704 6718
intro 6719
+ 584 0
= 6721 1
= 584 1
s 435
s 6724
* 6725 59
+ 243 6726
* 6725 69
+ 584 6728
= 6729 1
+ 64 3405
+ 64 6731
+ 242 6732
= 1 4907
= 4907 1
+ 64 64
+ 6736 3406
+ 586 586
+ 6738 1629
= 6739 1
+ 242 6731
+ 64 6741
+ 586 2230
= 6743 3416
+ 250 8
+ 5 1681
= 6745 6746
all 6747
spec 34 64 732
spec 6748 242 6749
spec 6744 6731 6750
+ 64 3406
+ 64 6752
+ 586 1629
+ 586 6754
= 6755 1459
spec 6744 3405 6750
refl 6753
law 6758
subst 6756 6752 6741 6757 6759
+ 6738 1
+ 586 1459
= 6761 6762
+ 1579 1
= 6764 6745
all 6765
spec 23 64 732
spec 6766 64 6767
spec 6763 3406 6768
subst 6740 6753 6742 6760 6769
subst 6740 6742 6733 6751 6770
+ 6736 360
+ 6738 555
= 6773 6761
refl 6772
law 6775
subst 6774 360 3406 3477 6776
+ 1 555
= 4907 6778
= 587 1459
refl 245
law 6781
subst 6780 59 64 1508 6782
refl 361
law 6784
subst 6779 245 6736 6783 6785
subst 6735 6772 6737 6777 6786
subst 6735 6737 6733 6771 6787
subst 6734 361 6733 6788 6785
+ 242 241
+ 64 6736
+ 64 6791
+ 6790 6792
+ 241 239
+ 586 6738
+ 586 6795
+ 6794 6796
= 6797 1
+ 241 6792
+ 242 6799
+ 239 6796
+ 241 6801
= 6802 2230
= 6801 1
+ 241 6791
+ 64 6805
+ 239 6795
+ 586 6807
= 6808 1459
= 6807 1
+ 241 6736
+ 64 6811
+ 239 6738
+ 586 6813
= 6814 1459
= 6813 1
+ 241 64
+ 64 6817
+ 239 586
+ 586 6819
= 6820 1459
= 1716 3434
spec 15 241 732
spec 6822 64 6823
refl 6818
law 6825
subst 6821 6817 3404 6824 6826
+ 239 1459
+ 586 1716
= 6828 6829
+ 5 2130
= 1737 6831
all 6832
spec 34 241 732
spec 6833 64 6834
spec 6830 64 6835
subst 6816 6818 3405 6827 6836
refl 6812
law 6838
subst 6815 6811 3405 6837 6839
spec 6830 6736 6835
subst 6810 6812 6731 6840 6841
refl 6806
law 6843
subst 6809 6805 6731 6842 6844
spec 6830 6791 6835
subst 6804 6806 6732 6845 6846
refl 6800
law 6848
subst 6803 6799 6732 6847 6849
+ 6794 1
+ 241 1716
= 6851 6852
spec 3422 241 3423
spec 6853 6792 6854
subst 6798 6800 6733 6850 6855
+ 6790 6726
+ 6794 6728
= 6858 6851
= 6728 1
+ 51 2604
+ 51 6861
* 6862 64
* 6862 586
= 6864 1
* 51 64
* 6861 64
+ 6866 6867
* 51 586
* 6861 586
+ 6869 6870
= 6871 1
+ 64 6867
+ 586 6870
= 6874 1459
= 6870 1
* 2604 64
+ 6866 6877
* 2604 586
+ 6869 6879
= 6880 1
+ 64 6877
+ 586 6879
= 6883 1459
= 6879 1
+ 6866 6866
+ 6869 6869
= 6887 1
+ 64 6866
+ 586 6869
= 6890 1459
spec 56 64 732
refl 6889
law 6893
subst 6891 6866 64 6892 6894
+ 1 6869
= 6887 6896
refl 6886
law 6898
subst 6897 6866 64 6892 6899
subst 6888 6889 6736 6895 6900
spec 2622 64 2623
subst 6885 6886 6736 6901 6902
refl 6882
law 6904
subst 6884 6877 6736 6903 6905
+ 1 6879
= 6880 6907
refl 6878
law 6909
subst 6908 6866 64 6892 6910
subst 6881 6882 6791 6906 6911
* 6861 1
+ 55 2605
= 6913 6914
spec 2522 2604 2523
spec 6915 64 6916
subst 6876 6878 6791 6912 6917
refl 6873
law 6919
subst 6875 6867 6791 6918 6920
+ 1 6870
= 6871 6922
refl 6868
law 6924
subst 6923 6866 64 6892 6925
subst 6872 6873 6792 6921 6926
* 6862 1
+ 55 6913
= 6928 6929
spec 2522 6861 2523
spec 6930 64 6931
subst 6865 6868 6792 6927 6932
* 6862 59
* 6862 69
= 6935 6928
refl 6934
law 6937
subst 6936 59 64 1508 6938
= 6728 1429
= 6725 1
+ 6861 51
= 6942 1
+ 2604 51
+ 51 6944
= 6945 451
+ 2604 1
+ 51 451
= 6947 6948
spec 2244 51 2245
spec 6949 51 6950
refl 6945
law 6952
subst 6946 6944 6861 6951 6953
+ 6861 1
+ 51 6947
= 6955 6956
spec 2244 2604 2245
spec 6957 51 6958
subst 6943 6945 6862 6954 6959
s 6861
= 1 6942
+ 6861 0
s 6963
= 6964 184
add0 6861
law 6966
refl 6964
law 6968
subst 6965 6963 6861 6967 6969
addS 6861 0
law 6971
subst 6943 6964 6961 6970 6972
refl 6942
law 6974
subst 6962 6942 6961 6973 6975
= 6725 184
= 6724 1
s 2604
= 1 6944
= 6944 1
+ 2604 0
s 6982
= 6983 184
add0 2604
law 6985
refl 6983
law 6987
subst 6984 6982 2604 6986 6988
addS 2604 0
law 6990
subst 6981 6983 6979 6989 6991
refl 6944
law 6993
subst 6980 6944 6979 6992 6994
= 6724 184
refl 6724
law 6997
subst 6996 435 2604 2642 6998
subst 6978 6979 6944 6995 6999
subst 6978 6944 6861 6951 7000
refl 6725
law 7002
subst 6977 6724 6861 7001 7003
subst 6941 6961 6942 6976 7004
subst 6941 6942 6862 6960 7005
refl 6726
law 7007
subst 6940 6725 6862 7006 7008
subst 6860 6934 6863 6939 7009
subst 6860 6863 6792 6933 7010
refl 6857
law 7012
subst 6859 6726 6792 7011 7013
+ 1 6728
= 6729 7015
spec 6822 242 6823
refl 6727
law 7018
subst 7016 243 6790 7017 7019
subst 6730 6857 6793 7014 7020
subst 6730 6793 6733 6856 7021
subst 6730 6733 361 6789 7022
* 6725 1
+ 584 7024
= 584 7025
subst 4077 59 0 732 4079
* 6725 0
+ 243 7028
+ 584 7028
= 1 7030
= 7030 1
+ 6790 0
add0 6790
law 7034
+ 6790 7028
+ 6794 7028
= 7037 6851
= 7028 1
* 6862 0
mul0 6862
law 7041
* 1 0
= 7028 7043
refl 7028
law 7045
subst 7044 6725 6862 7006 7046
subst 7039 7040 0 7042 7047
refl 7036
law 7049
subst 7038 7028 0 7048 7050
+ 1 7028
= 7030 7052
refl 7029
law 7054
subst 7053 243 6790 7017 7055
subst 7032 7036 7033 7051 7056
subst 7032 7033 6790 7035 7057
subst 7031 7029 6790 7058 7055
subst 6723 6790 7029 7059 7017
subst 7026 0 59 7027 7060
subst 6723 6727 361 7023 7061
= 1 584
refl 243
law 7064
subst 7063 243 6790 7017 7065
= 6721 2538
refl 359
law 7068
subst 7067 243 6790 7017 7069
subst 6722 7033 6790 7035 7070
subst 6722 6790 243 7066 7071
subst 6722 243 361 7062 7072
intro 7073
gen 7074
gen 7075
mp 365 6720 7076
intro 7077
= 1726 1
spec 3894 1 3895
subst 6705 113 352 7080 6709
= 1 410
subst 7082 18 351 1603 6712
subst 7079 18 352 7081 7083
intro 7084
gen 7085
gen 7086
gen 7087
gen 7088
mp 358 7078 7089
intro 7090
+ 265 127
+ 7092 338
= 7093 1
+ 331 113
+ 5625 321
= 7096 1
+ 333 113
+ 922 321
= 7099 1
+ 333 18
+ 922 410
= 7102 1
+ 17 4778
+ 5 7104
+ 335 337
= 1 7106
= 7106 1
+ 17 332
+ 5 232
+ 7109 7110
+ 112 278
+ 7112 7109
= 7113 1
+ 5 4778
+ 17 7115
+ 112 25
+ 17 113
= 7117 7118
+ 127 8
+ 5 128
= 7120 7121
all 7122
spec 34 17 732
spec 7123 5 7124
spec 7119 4778 7125
+ 332 7110
+ 17 7127
+ 278 7109
+ 112 7129
= 7130 113
= 7129 1
+ 5 333
+ 17 922
= 7134 25
+ 278 1
+ 1 278
= 7136 7137
spec 15 332 732
spec 7138 232 7139
refl 7133
law 7141
subst 7135 333 4778 7140 7142
+ 278 25
+ 17 7136
= 7144 7145
+ 265 8
+ 265 1
+ 5 7148
= 7147 7149
all 7150
spec 34 332 732
spec 7151 5 7152
spec 7146 232 7153
subst 7132 7133 7115 7143 7154
refl 7128
law 7156
subst 7131 7127 7115 7155 7157
+ 7112 1
+ 112 7136
= 7159 7160
+ 321 1
= 7162 7120
all 7163
spec 23 17 732
spec 7164 332 7165
spec 7161 7110 7166
subst 7114 7128 7116 7158 7167
subst 7114 7116 7105 7126 7168
+ 7109 338
+ 7112 337
= 7171 7159
spec 4902 5 4903
refl 7170
law 7174
subst 7172 338 7110 7173 7175
+ 1 337
= 7106 7177
spec 7138 17 7139
refl 339
law 7180
subst 7178 337 7109 7179 7181
subst 7108 7170 7111 7176 7182
subst 7108 7111 7105 7169 7183
subst 7107 339 7105 7184 7181
+ 4778 351
+ 4790 1726
= 7187 1
+ 5 7109
+ 232 7189
+ 17 7112
+ 332 7191
= 7192 1
+ 232 7109
+ 5 7194
+ 332 7112
+ 17 7196
= 7197 25
+ 332 113
+ 112 4900
= 7199 7200
+ 278 8
+ 5 7136
= 7202 7203
all 7204
spec 34 232 732
spec 7205 17 7206
spec 7201 332 7207
refl 7195
law 7209
subst 7198 7194 7104 7208 7210
+ 332 25
+ 17 4900
= 7212 7213
spec 7205 5 7206
spec 7214 7109 7215
subst 7193 7195 7105 7211 7216
+ 332 351
+ 232 7218
+ 278 1726
+ 332 7220
= 7221 4900
= 7220 1
+ 5 337
+ 17 335
= 7225 25
refl 7224
law 7227
subst 7226 337 7109 7179 7228
spec 7146 17 7153
subst 7223 7224 7189 7229 7230
refl 7219
law 7232
subst 7222 7218 7189 7231 7233
+ 4790 1
+ 332 7136
= 7235 7236
+ 278 5
+ 7238 1
= 7239 7202
all 7240
spec 23 232 732
spec 7241 332 7242
spec 7237 351 7243
subst 7188 7219 7190 7234 7244
subst 7188 7190 7105 7217 7245
+ 4778 18
+ 4790 410
= 7248 7235
refl 7247
law 7250
subst 7249 18 351 1603 7251
+ 1 410
= 7102 7253
refl 7101
law 7255
subst 7254 333 4778 7140 7256
subst 7103 7247 7186 7252 7257
subst 7103 7186 7105 7246 7258
subst 7103 7105 339 7185 7259
+ 922 1
= 7261 7102
subst 7262 18 113 6709 7256
subst 7100 7101 339 7260 7263
+ 1 321
= 7265 7099
= 1 5625
refl 331
law 7268
subst 7267 331 333 732 7269
refl 7098
law 7271
subst 7266 333 331 7270 7272
subst 7097 7098 339 7264 7273
+ 127 278
+ 112 7275
+ 1 7276
= 1 7096
+ 7275 352
+ 232 265
+ 5 127
+ 7280 7281
= 7282 1
+ 1 7112
+ 127 7284
+ 127 265
+ 5 7286
+ 232 7287
= 7288 1
+ 127 7112
+ 1 7290
+ 232 7286
+ 5 7292
= 7293 8
+ 232 128
+ 127 320
= 7295 7296
+ 332 8
+ 5 4900
= 7298 7299
all 7300
spec 34 127 732
spec 7301 112 7302
spec 7297 278 7303
refl 7291
law 7305
subst 7294 7290 7276 7304 7306
+ 232 8
+ 5 320
= 7308 7309
spec 7301 1 7302
spec 7310 7112 7311
subst 7289 7291 7277 7307 7312
+ 278 352
+ 127 7314
+ 265 7281
+ 232 7316
= 7317 320
= 7316 1
+ 1 335
+ 5 7092
= 7321 8
+ 1 265
= 7148 7323
spec 15 278 732
spec 7324 112 7325
refl 7320
law 7327
subst 7322 335 7112 7326 7328
+ 267 8
+ 267 1
+ 5 7331
= 7330 7332
all 7333
spec 34 278 732
spec 7334 1 7335
spec 7150 112 7336
subst 7319 7320 7284 7329 7337
refl 7315
law 7339
subst 7318 7314 7284 7338 7340
+ 7280 1
+ 232 7148
= 7342 7343
+ 2080 1
= 7345 7298
all 7346
spec 23 127 732
spec 7347 278 7348
spec 7344 352 7349
subst 7283 7315 7285 7341 7350
subst 7283 7285 7277 7313 7351
+ 7275 113
+ 7280 321
= 7354 7342
refl 7353
law 7356
subst 7355 113 352 7080 7357
= 7096 7265
spec 7324 127 7325
refl 7095
law 7361
subst 7359 331 7275 7360 7362
subst 7097 7353 7279 7358 7363
subst 7097 7279 7277 7352 7364
subst 7278 7095 7277 7365 7362
+ 7112 3893
+ 7286 7110
= 7368 1
+ 1 7275
+ 112 7370
all 7310
spec 34 112 732
spec 7372 1 7373
spec 7122 7275 7374
+ 278 3893
+ 112 7376
+ 265 7110
+ 127 7378
= 7379 128
= 7378 1
+ 1 331
+ 5 5625
= 7383 8
refl 7382
law 7385
subst 7384 331 7275 7360 7386
spec 7150 127 7336
subst 7381 7382 7370 7387 7388
refl 7377
law 7390
subst 7380 7376 7370 7389 7391
+ 7286 1
+ 127 7148
= 7393 7394
+ 338 1
= 7396 7308
all 7397
spec 23 112 732
spec 7398 278 7399
spec 7395 3893 7400
subst 7369 7377 7371 7392 7401
subst 7369 7371 7277 7375 7402
+ 7112 128
+ 7286 338
= 7405 7393
spec 1955 1 1956
refl 7404
law 7408
subst 7406 128 3893 7407 7409
+ 1 338
= 7093 7411
refl 336
law 7413
subst 7412 335 7112 7326 7414
subst 7094 7404 7367 7410 7415
subst 7094 7367 7277 7403 7416
subst 7094 7277 7095 7366 7417
subst 7094 7095 339 7274 7418
intro 7419
intro 7420
gen 7421
gen 7422
gen 7423
gen 7424
gen 7425
gen 7426
gen 7427
gen 7428
mp 350 7091 7429
intro 7430
+ 320 410
+ 321 410
= 7432 7433
+ 317 1
= 7345 7435
= 2080 317
imp 7436 7437
+ 1063 1
= 7439 8
= 1063 5
imp 7440 7441
all 7442
spec 40 320 732
spec 7443 321 7444
spec 7438 410 7445
mp 7434 7446 732
intro 7447
+ 2080 281
= 7449 1
+ 317 113
+ 6033 321
= 7452 1
+ 281 18
+ 758 410
= 7455 1
+ 17 1865
+ 5 7457
+ 317 281
= 1 7459
= 7459 1
+ 7281 1726
+ 6405 1865
= 7463 1
+ 127 1726
+ 5 7465
+ 232 1865
+ 17 7467
= 7468 25
= 7467 1
+ 17 281
+ 112 758
= 7472 113
refl 7471
law 7474
subst 7473 281 1865 1957 7475
+ 232 113
+ 112 320
= 7477 7478
spec 7301 17 7302
spec 7479 112 7480
subst 7470 7471 7457 7476 7481
refl 7466
law 7483
subst 7469 7465 7457 7482 7484
+ 6405 1
+ 17 320
= 7486 7487
+ 135 1
+ 112 8
= 7489 7490
all 7491
spec 23 5 732
spec 7492 127 7493
spec 7488 1726 7494
subst 7464 7466 7458 7485 7495
+ 7281 410
+ 6405 281
= 7498 7486
refl 7497
law 7500
subst 7499 410 1726 5484 7501
+ 1 281
= 7459 7503
spec 1955 5 1956
refl 7433
law 7506
subst 7504 321 7281 7505 7507
subst 7461 7497 7462 7502 7508
subst 7461 7462 7458 7496 7509
subst 7460 7433 7458 7510 7507
+ 1865 351
+ 1867 1726
= 7513 1
+ 17 127
+ 5 7515
+ 112 7516
+ 112 232
+ 17 7518
+ 127 7519
= 7520 1
+ 112 7515
+ 5 7522
+ 127 7518
+ 17 7524
= 7525 25
+ 127 113
+ 112 128
= 7527 7528
spec 7372 17 7373
spec 7529 127 7530
refl 7523
law 7532
subst 7526 7522 7457 7531 7533
+ 127 25
+ 17 128
= 7535 7536
spec 7372 5 7373
spec 7537 7515 7538
subst 7521 7523 7458 7534 7539
+ 127 351
+ 112 7541
+ 232 1726
+ 127 7543
= 7544 128
= 7543 1
+ 5 133
+ 17 2934
= 7548 25
spec 1955 17 1956
refl 7547
law 7551
subst 7549 133 7515 7550 7552
+ 232 25
= 7554 7487
spec 7301 5 7302
spec 7555 17 7556
subst 7546 7547 7516 7553 7557
refl 7542
law 7559
subst 7545 7541 7516 7558 7560
+ 1867 1
= 7562 7296
spec 7398 127 7399
spec 7563 351 7564
subst 7514 7542 7517 7561 7565
subst 7514 7517 7458 7540 7566
+ 1865 18
+ 1867 410
= 7569 7562
refl 7568
law 7571
subst 7570 18 351 1603 7572
= 7455 7253
refl 7454
law 7575
subst 7574 281 1865 1957 7576
subst 7456 7568 7512 7573 7577
subst 7456 7512 7458 7567 7578
subst 7456 7458 7433 7511 7579
= 7265 7455
+ 758 1
= 7582 7455
subst 7583 18 113 6709 7576
subst 7581 281 317 6478 7584
subst 7453 7454 7433 7580 7585
+ 1 7519
= 1 7452
+ 6405 352
+ 6407 7281
= 7590 1
+ 1 7518
+ 17 7592
+ 5 113
= 7490 7594
spec 7123 1 7124
spec 7595 7518 7596
+ 232 352
+ 17 7598
+ 332 7281
+ 112 7600
= 7601 113
= 7600 1
+ 1 2934
+ 5 2953
= 7605 8
spec 4902 112 4903
refl 7604
law 7608
subst 7606 2934 7518 7607 7609
spec 7205 1 7206
spec 7300 112 7611
subst 7603 7604 7592 7610 7612
refl 7599
law 7614
subst 7602 7598 7592 7613 7615
+ 6407 1
= 7617 7200
spec 7164 232 7165
spec 7618 352 7619
subst 7591 7599 7593 7616 7620
subst 7591 7593 7587 7597 7621
+ 6405 113
+ 6407 321
= 7624 7617
refl 7623
law 7626
subst 7625 113 352 7080 7627
= 7452 7265
refl 7451
law 7630
subst 7629 317 6405 6431 7631
subst 7453 7623 7589 7628 7632
subst 7453 7589 7587 7622 7633
subst 7588 7451 7587 7634 7631
+ 1954 1726
+ 5 332
+ 7637 1865
= 7638 1
+ 1 7543
+ 332 1865
+ 5 7641
= 7642 8
= 7641 1
+ 112 2953
= 7645 113
refl 7548
law 7647
subst 7646 2934 7518 7607 7648
spec 7201 112 7207
subst 7644 7548 7519 7649 7650
refl 7640
law 7652
subst 7643 7543 7519 7651 7653
+ 7637 1
= 7655 7299
spec 22 232 2590
spec 7656 1726 7657
subst 7639 7640 7587 7654 7658
+ 1954 410
+ 7637 281
= 7661 7655
refl 7660
law 7663
subst 7662 410 1726 5484 7664
= 7449 7503
spec 4902 1 4903
refl 7432
law 7668
subst 7666 320 1954 7667 7669
subst 7450 7660 7636 7665 7670
subst 7450 7636 7587 7659 7671
subst 7450 7587 7451 7635 7672
subst 7450 7451 7433 7586 7673
mp 7434 7448 7674
intro 7675
intro 7676
gen 7677
gen 7678
gen 7679
gen 7680
gen 7681
gen 7682
mp 330 7431 7683
intro 7684
= 7 232
imp 7686 89
all 7687
imp 7688 89
imp 3497 7689
spec 230 112 732
spec 7690 17 7691
mp 264 7692 732
intro 7693
mp 293 7694 3206
intro 7695
mp 228 7696 3214
intro 7697
mp 296 7698 3222
intro 7699
mp 264 7700 3230
intro 7701
mp 299 7702 732
intro 7703
intro 7704
intro 7705
intro 7706
intro 7707
gen 7708
gen 7709
gen 7710
gen 7711
gen 7712
gen 7713
mp 316 7685 7714
intro 7715
= 7 219
imp 7717 89
all 7718
imp 7719 89
= 160 3984
imp 7721 89
all 7722
imp 7723 89
imp 3993 177
imp 7724 7725
= 301 17
imp 7727 89
all 7728
imp 7729 89
= 301 5
imp 7731 89
all 7732
imp 7733 89
imp 108 7734
imp 7730 7735
all 7736
spec 125 184 732
spec 7737 3996 7738
spec 7726 5 7739
= 8 218
imp 7741 89
all 7742
imp 7743 89
spec 166 1 732
spec 165 451 7745
= 2532 451
spec 7742 51 732
mp 7747 7748 2534
intro 7749
mp 7744 7746 7750
mp 7720 7740 7751
mp 224 7752 732
intro 7753
gen 7754
gen 7755
mp 231 7716 7756
intro 7757
imp 117 89
= 208 207
= 25 112
imp 7761 89
all 7762
imp 7763 89
= 113 127
imp 7765 89
all 7766
imp 7767 89
= 207 4116
= 17 112
imp 7769 7770
imp 7768 7771
= 128 17
imp 7773 89
all 7774
imp 7775 89
= 4116 208
= 112 5
imp 7777 7778
imp 7776 7779
all 7780
spec 213 5 732
spec 7781 17 7782
spec 7772 1 7783
= 128 5
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
= 8 127
imp 7790 89
all 7791
imp 7792 89
imp 7789 7793
spec 197 17 732
spec 7794 5 7795
mp 7759 7796 732
mp 7764 7784 7797
= 1 4130
subst 7799 207 208 732 4143
mp 7760 7798 7800
subst 4098 5 17 7801 4100
mp 37 732 7802
intro 7803
= 4116 207
= 112 17
imp 7805 7806
imp 132 7807
= 320 17
imp 7809 89
all 7810
imp 7811 89
imp 7812 4123
all 7813
spec 213 17 732
spec 7814 5 7815
spec 7808 1 7816
mp 117 7817 732
mp 209 7818 732
mp 37 732 7819
intro 7820
mp 7759 7804 7821
intro 7822
dne 7823
intro 7824
gen 7825
gen 7826
gen 7827
mp 217 7758 7828
intro 7829
= 2558 0
= 127 1
= 127 128
= 1 3902
refl 3900
law 7835
subst 7834 3900 112 3906 7836
subst 7833 0 1 2827 7837
subst 7832 113 17 732 7838
intro 7839
+ 64 1
= 7841 0
= 1459 0
imp 7843 182
spec 205 64 732
spec 7844 1 7845
+ 586 5
= 7847 1
* 5 159
= 1 7849
mulS 1 5
law 7851
refl 2558
law 7853
subst 7850 2558 7841 7852 7854
subst 7848 2558 0 732 7855
mp 7842 7846 7856
mp 182 7840 7857
intro 7858
+ 4130 2558
+ 4130 0
= 7860 7861
+ 1 7849
= 7863 2538
= 7849 0
imp 7864 7865
* 17 300
+ 1 7867
= 7868 13
= 7867 5
imp 7869 7870
all 7871
spec 46 2558 732
spec 7872 0 7873
spec 7866 4130 7874
* 127 159
+ 7876 7849
= 7877 1
* 113 6
* 321 159
= 7880 1
* 17 6
* 112 159
= 7883 1
+ 7876 0
= 1 7885
add0 4130
law 7887
refl 7861
law 7889
subst 7886 7861 4130 7888 7890
= 1 7876
refl 4130
law 7893
subst 7892 4130 7882 732 7894
subst 7884 4130 7861 7891 7895
* 1 159
= 7880 7897
refl 7879
law 7899
subst 7898 113 17 732 7900
subst 7881 7882 7861 7896 7901
+ 1342 112
+ 64 7903
+ 1 7904
= 1 7880
* 352 218
* 7281 3983
= 7908 1
+ 1 64
+ 7910 7903
+ 5 586
+ 7912 1
+ 5 1459
= 7913 7914
spec 22 64 2590
spec 7915 7903 7916
* 1 218
* 112 218
+ 7918 7919
* 5 3983
* 127 3983
+ 7921 7922
= 7923 1
+ 7910 7919
+ 7912 7922
= 7926 7913
= 7922 1
+ 112 1342
spec 3894 1342 3895
* 112 51
+ 7931 148
* 127 51
+ 7933 146
= 7934 1
+ 112 148
+ 127 146
= 7937 128
refl 7936
law 7939
subst 7938 148 1342 3728 7940
= 7934 3877
spec 53 112 732
refl 7932
law 7944
subst 7942 7931 112 7943 7945
subst 7935 7936 7929 7941 7946
* 127 451
+ 7933 373
= 7948 7949
spec 1931 51 1932
spec 7950 5 7951
subst 7928 7932 7929 7947 7952
subst 7928 7929 7903 7930 7953
refl 7925
law 7955
subst 7927 7919 7903 7954 7956
+ 1 7922
= 7923 7958
= 7921 1
+ 52 64
+ 2468 586
+ 1 586
= 7962 7963
refl 7961
law 7965
subst 7964 52 1 2471 7966
spec 2477 5 2478
subst 7960 7961 7910 7967 7968
refl 7920
law 7970
subst 7959 7918 7910 7969 7971
subst 7924 7925 7911 7957 7972
* 7281 1
+ 59 373
= 7974 7975
spec 79 112 3459
spec 7976 218 7977
subst 7909 7920 7911 7973 7978
subst 7909 7911 7905 7917 7979
* 352 6
* 7281 159
= 7982 7974
= 159 1
spec 3466 51 3467
+ 17 51
= 1 7986
= 7986 1
s 4037
= 7989 184
refl 2541
law 7991
subst 7990 2540 5 4040 7992
addS 5 0
law 7994
subst 7988 2541 6 7993 7995
refl 2535
law 7997
subst 7987 2535 6 7996 7998
subst 7984 2535 218 7985 7999
refl 7981
law 8001
subst 7983 6 218 8000 8002
subst 7898 113 352 7080 7900
subst 7881 7981 7907 8003 8004
subst 7881 7907 7905 7980 8005
subst 7906 7879 7905 8006 7900
+ 7903 7910
+ 1463 127
+ 8009 7912
= 8010 1
+ 64 112
+ 1 8012
+ 1342 8013
+ 586 127
+ 5 8015
+ 1463 8016
= 8017 1
+ 1342 8012
+ 1 8019
+ 1463 8015
+ 5 8021
= 8022 8
+ 1463 1459
+ 586 3719
= 8024 8025
spec 6358 64 6359
spec 8026 112 8027
refl 8020
law 8029
subst 8023 8019 7904 8028 8030
+ 1463 8
+ 5 3719
= 8032 8033
spec 6358 1 6359
spec 8034 8012 8035
subst 8018 8020 7905 8031 8036
+ 112 7910
+ 1342 8038
+ 127 7912
+ 1463 8040
= 8041 3719
= 8040 1
+ 112 64
+ 1 8044
+ 127 586
+ 5 8046
= 8047 8
spec 3894 64 3895
refl 8045
law 8050
subst 8048 8044 8012 8049 8051
spec 7122 64 7374
subst 8043 8045 8013 8052 8053
refl 8039
law 8055
subst 8042 8038 8013 8054 8056
+ 8009 1
+ 1463 128
= 8058 8059
spec 6395 112 6396
spec 8060 7910 8061
subst 8011 8039 8014 8057 8062
subst 8011 8014 7905 8037 8063
+ 7903 2558
+ 8009 7849
= 8066 8058
= 7849 1
= 7849 59
subst 8069 6 218 8000 7854
subst 8068 7918 7910 7969 8070
refl 8065
law 8072
subst 8067 2558 7910 8071 8073
= 7877 7863
= 7876 1
= 7876 373
subst 8077 6 218 8000 7894
subst 8076 7919 7903 7954 8078
refl 7860
law 8080
subst 8075 4130 7903 8079 8081
subst 7878 8065 8008 8074 8082
subst 7878 8008 7905 8064 8083
subst 7878 7905 7879 8007 8084
subst 7878 7879 7861 7902 8085
mp 7862 7875 8086
mp 7831 7859 8087
mp 7806 732 8088
intro 8089
gen 8090
mp 116 732 8091
intro 8092
dne 8093
intro 8094
intro 8095
gen 8096
gen 8097
gen 8098
mp 214 7830 8099
intro 8100
+ 5 184
= 8102 0
= 184 0
imp 8103 8104
imp 204 8105
all 8106
= 2538 0
= 0 0
imp 8108 8109
ind 204
intro 2430
mp 8110 8111 8112
= 9 0
nz 8
law 8115
s 18
= 8117 1
+ 17 6
= 1 8119
addS 5 1
law 8121
refl 8102
law 8123
subst 8120 8102 9 8122 8124
subst 8118 8102 0 732 8125
mp 8114 8116 8126
intro 8127
dne 8128
intro 8129
intro 8130
gen 8131
mp 8107 8113 8132
gen 8133
mp 206 8101 8134
intro 8135
spec 448 1 732
+ 445 5
= 8138 1
= 1 112
= 1 133
refl 135
law 8142
subst 8141 135 17 732 8143
refl 17
law 8145
subst 8140 17 135 8144 8146
= 8138 128
+ 51 352
+ 112 184
+ 127 6
= 1 8151
= 8151 1
+ 112 451
+ 127 218
= 8155 1
+ 51 113
+ 51 321
= 8158 451
refl 8157
law 8160
subst 8159 113 352 7080 8161
+ 127 451
+ 51 128
= 8163 8164
spec 7372 51 7373
spec 8165 1 8166
subst 8156 8157 8149 8162 8167
= 8151 128
refl 8150
law 8170
subst 8169 184 451 2554 8171
subst 8153 8154 8149 8168 8172
subst 8152 8150 8149 8173 8171
+ 258 1
+ 561 5
= 8176 1
+ 561 1
= 8178 8164
spec 2244 112 2245
spec 8179 1 8180
subst 8177 8157 8149 8162 8181
= 8138 13
refl 301
law 8184
subst 8183 300 258 3916 8185
subst 8139 8175 8149 8182 8186
subst 8139 8149 8150 8174 8187
subst 8148 184 5 4141 8188
subst 8139 135 17 8147 8189
mp 7727 8137 8190
intro 8191
mp 450 732 8192
intro 8193
gen 8194
mp 187 4112 8195
intro 8196
dne 8197
mp 7730 732 8198
intro 8199
= 112 1
= 112 113
= 1 3900
add0 17
law 8204
refl 4037
law 8206
subst 8203 4037 17 8205 8207
subst 8202 0 1 2827 8208
subst 8201 25 5 732 8209
mp 37 732 8210
intro 8211
dne 8212
mp 7730 732 8213
intro 8214
mp 183 8200 8215
intro 8216
dne 8217
mp 7730 732 8218
intro 8219
gen 8220
mp 107 732 8221
intro 8222
dne 8223
intro 8224
intro 8225
gen 8226
gen 8227
mp 202 8136 8228
intro 8229
imp 177 89
= 8 159
imp 8232 89
all 8233
imp 8234 89
imp 8231 8235
all 8236
imp 197 8237
all 8238
imp 97 89
imp 203 89
all 8241
imp 8242 89
imp 8240 8243
all 8244
ind 197
mp 97 732 2427
intro 8247
dne 8248
intro 8249
gen 8250
mp 8245 8246 8251
= 25 300
imp 8253 89
all 8254
imp 8255 89
= 8 445
imp 8257 89
all 8258
imp 8259 89
spec 165 17 7745
spec 7794 1 732
= 446 5
imp 8263 89
all 8264
imp 8265 89
= 446 6
imp 8267 89
all 8268
imp 8269 89
imp 7788 8270
spec 166 17 732
spec 8271 1 8272
mp 121 8273 732
subst 8266 184 5 4141 8274
mp 7730 732 8275
intro 8276
mp 2700 8262 8277
mp 3045 8261 8278
subst 8260 184 5 4141 8279
mp 8256 732 8280
intro 8281
gen 8282
mp 187 4112 8283
intro 8284
dne 8285
mp 8235 732 8286
intro 8287
= 8 300
imp 8289 89
all 8290
imp 8291 89
spec 97 6 732
subst 8292 0 1 2827 8293
mp 8235 732 8294
intro 8295
mp 183 8288 8296
intro 8297
dne 8298
intro 8299
gen 8300
intro 8301
gen 8302
mp 8239 8252 8303
mp 198 8230 8304
intro 8305
imp 8104 89
= 6 184
imp 8308 89
all 8309
imp 8310 89
imp 8307 8311
imp 189 8312
all 8313
imp 8109 89
= 0 184
imp 8316 89
all 8317
imp 8318 89
imp 8315 8319
ind 189
mp 8109 732 2430
intro 8322
dne 8323
intro 8324
mp 8320 8321 8325
= 184 184
spec 8309 1 732
refl 184
law 8329
mp 8327 8328 8330
intro 8331
intro 8332
intro 8333
gen 8334
mp 8314 8326 8335
mp 190 8306 8336
intro 8337
= 160 17
imp 8339 89
all 8340
imp 8341 89
spec 172 5 732
= 446 17
imp 8344 89
all 8345
imp 8346 89
imp 108 8266
imp 8347 8348
all 8349
spec 125 6 732
spec 8350 1 8351
spec 7736 5 8352
mp 177 8353 732
spec 110 1 732
spec 109 5 8355
subst 4098 5 1 732 4100
mp 2824 8356 8357
mp 195 8354 8358
mp 8342 8343 8359
intro 8360
intro 8361
gen 8362
gen 8363
mp 181 8338 8364
intro 8365
nz 1
law 8367
= 8102 2540
+ 1 6
= 8370 2538
= 6 0
imp 8371 8372
+ 1 159
= 8374 13
= 159 5
imp 8375 8376
all 8377
spec 46 184 732
spec 8378 0 8379
spec 8373 5 8380
= 8119 1
+ 159 5
= 8383 1
subst 8384 5 2540 4043 732
+ 51 13
= 1 8383
+ 3983 5
= 8388 1
+ 51 18
= 8390 451
refl 2242
law 8392
subst 8391 8 13 3468 8393
+ 3983 1
+ 51 25
= 8395 8396
spec 2244 5 2245
spec 8397 1 8398
subst 8389 2242 8386 8394 8399
= 8383 13
refl 7
law 8402
subst 8401 6 218 8000 8403
subst 8384 2241 8386 8400 8404
subst 8387 7 8386 8405 8403
+ 17 218
= 8407 1
+ 17 451
= 8409 8396
all 7595
spec 34 5 732
spec 8411 51 8412
spec 8410 1 8413
subst 8408 2242 8386 8394 8414
= 8119 25
subst 8416 184 451 2554 8124
subst 8382 2573 8386 8415 8417
subst 8382 8386 7 8406 8418
subst 8382 7 2540 8385 8419
mp 8369 8381 8420
mp 8104 8368 8421
mp 89 732 8422
intro 8423
gen 8424
mp 170 732 8425
intro 8426
dne 8427
intro 8428
gen 8429
mp 173 8366 8430
intro 8431
= 301 159
imp 8433 89
all 8434
imp 8435 89
spec 8434 1 732
= 2967 184
= 1 135
refl 25
law 8440
subst 8439 25 5 732 8441
subst 4098 5 25 8442 4100
= 2967 1
+ 51 42
s 25
= 1 2968
= 2968 1
+ 42 51
+ 5 112
+ 8450 51
= 8451 1
+ 1 3983
spec 2574 17 2576
+ 1 7986
+ 5 3892
= 8456 8
spec 1601 51 1602
refl 8455
law 8459
subst 8457 7986 3983 8458 8460
+ 8450 1
= 8462 7594
spec 22 17 2590
spec 8463 51 8464
subst 8452 8455 8453 8461 8465
subst 8452 8453 8445 8454 8466
s 42
= 1 8451
+ 42 0
s 8470
+ 8450 0
s 8472
= 8473 184
add0 42
law 8475
refl 8471
law 8477
subst 8474 8470 42 8476 8478
addS 42 0
law 8480
subst 8452 8471 8468 8479 8481
refl 8449
law 8483
subst 8469 8449 8468 8482 8484
= 2968 184
spec 1601 1 1602
refl 8446
law 8488
subst 8486 25 42 8487 8489
subst 8448 8468 8449 8485 8490
subst 8448 8449 8445 8467 8491
subst 8447 8446 8445 8492 8489
+ 258 5
= 8494 1
+ 51 135
= 8496 451
refl 8396
law 8498
subst 8497 25 42 8487 8499
= 8175 8157
spec 2244 17 2245
spec 8501 1 8502
subst 8495 8396 8445 8500 8503
= 2967 13
= 300 1
= 1 3892
= 3892 1
= 3901 184
refl 7989
law 8510
subst 8509 4037 17 8205 8511
addS 17 0
law 8513
subst 8508 7989 159 8512 8514
refl 7986
law 8516
subst 8507 7986 159 8515 8517
subst 8506 7986 3983 8458 8518
refl 160
law 8520
subst 8505 159 3983 8519 8521
subst 8444 8395 8445 8504 8522
subst 8444 8445 8446 8493 8523
subst 8438 25 5 8443 8524
mp 161 8437 8525
intro 8526
mp 8436 732 8527
intro 8528
gen 8529
mp 107 732 8530
intro 8531
dne 8532
intro 8533
gen 8534
gen 8535
mp 167 8432 8536
intro 8537
= 3806 146
imp 8539 89
all 8540
imp 8541 89
= 3818 3647
imp 8543 89
all 8544
imp 8545 89
+ 1342 373
+ 3647 8547
= 8548 146
spec 8544 8547 732
+ 1463 64
+ 3666 8551
= 8552 1012
= 1 337
refl 338
law 8555
subst 8554 338 127 732 8556
subst 3257 127 338 8557 3259
* 337 5
+ 1463 8559
+ 3666 8560
* 337 1
= 8561 8562
subst 6708 113 17 732 6707
subst 8140 17 113 8564 8146
= 8561 1
+ 1342 5690
+ 1900 8567
+ 64 8568
* 338 113
* 337 321
= 1 8571
= 8571 1
* 7110 352
* 7109 7281
= 8575 1
+ 64 1342
+ 1900 5690
+ 8577 8578
+ 586 1463
+ 4198 5702
+ 8580 8581
= 8582 1
+ 1342 8578
+ 64 8584
+ 1463 8581
+ 586 8586
= 8587 1459
spec 6354 5690 6360
refl 8585
law 8590
subst 8588 8584 8568 8589 8591
+ 8580 1
= 8593 8025
spec 6766 1342 6767
spec 8594 8578 8595
subst 8583 8585 8569 8592 8596
* 5 352
* 232 352
+ 8598 8599
* 17 7281
* 332 7281
+ 8601 8602
= 8603 1
+ 8577 8599
+ 8580 8602
= 8606 8593
= 8602 1
+ 379 3647
+ 1911 3666
= 8610 1
+ 1900 3647
+ 4198 3666
= 8613 6079
refl 8612
law 8615
subst 8614 3647 5690 5923 8616
+ 1 3666
= 8610 8618
refl 8609
law 8620
subst 8619 379 1900 4282 8621
subst 8611 8612 8578 8617 8622
spec 4306 1 4307
spec 1914 112 8624
subst 8608 8609 8578 8623 8625
refl 8605
law 8627
subst 8607 8599 8578 8626 8628
+ 1 8602
= 8603 8630
= 8601 1
+ 59 1342
+ 69 1463
= 8634 3720
refl 8633
law 8636
subst 8635 59 64 1508 8637
spec 72 112 3439
subst 8632 8633 8577 8638 8639
refl 8600
law 8641
subst 8631 8598 8577 8640 8642
subst 8604 8605 8579 8629 8643
* 7109 1
+ 70 1912
= 8645 8646
spec 1797 232 1798
spec 8647 352 8648
subst 8576 8600 8579 8644 8649
subst 8576 8579 8569 8597 8650
* 7110 113
* 7109 321
= 8653 8645
refl 8652
law 8655
subst 8654 113 352 7080 8656
* 1 321
= 8571 8658
refl 8570
law 8660
subst 8659 338 7110 7173 8661
subst 8573 8652 8574 8657 8662
subst 8573 8574 8569 8651 8663
subst 8572 8570 8569 8664 8661
+ 1900 1342
+ 64 8666
+ 5690 8667
+ 4198 1463
+ 586 8669
+ 5702 8670
= 8671 1
+ 5690 8666
+ 64 8673
+ 5702 8669
+ 586 8675
= 8676 1459
= 8675 1
+ 5690 1342
+ 1900 8679
+ 5702 1463
+ 4198 8681
= 8682 6079
spec 5832 1342 5833
refl 8680
law 8685
subst 8683 8679 8567 8684 8686
+ 5702 6079
+ 4198 5830
= 8688 8689
spec 5891 1900 5892
spec 8690 1342 8691
subst 8678 8680 8568 8687 8692
refl 8674
law 8694
subst 8677 8673 8568 8693 8695
+ 5702 1459
+ 586 5830
= 8697 8698
spec 5891 64 5892
spec 8699 8666 8700
subst 8672 8674 8569 8696 8701
+ 1342 1942
+ 5690 8703
+ 5702 8560
= 8705 5830
= 8560 1
+ 64 1900
+ 1342 8708
+ 586 4198
+ 1463 8710
= 8711 1
+ 1342 1900
+ 64 8713
+ 1463 4198
+ 586 8715
= 8716 1459
spec 3721 1900 3722
refl 8714
law 8719
subst 8717 8713 8666 8718 8720
spec 8026 1900 8027
subst 8712 8714 8667 8721 8722
= 8560 3719
= 8559 1
* 7110 1
* 7109 5
= 8727 1
+ 59 379
+ 69 1911
= 8730 1
+ 64 379
+ 586 1911
= 8733 1459
refl 8732
law 8735
subst 8734 379 1900 4282 8736
= 8730 6206
refl 8729
law 8739
subst 8738 59 64 1508 8740
subst 8731 8732 8708 8737 8741
spec 8647 1 8648
subst 8728 8729 8708 8742 8743
= 8559 64
refl 1942
law 8746
subst 8745 338 7110 7173 8747
subst 8725 8726 8708 8744 8748
refl 8703
law 8750
subst 8724 1942 8708 8749 8751
subst 8707 8709 8667 8723 8752
refl 8704
law 8754
subst 8706 8703 8667 8753 8755
+ 1 8560
= 8561 8757
+ 3647 8703
refl 8759
law 8760
subst 8758 3647 5690 5923 8761
subst 8566 8704 8668 8756 8762
subst 8566 8668 8569 8702 8763
subst 8566 8569 8570 8665 8764
subst 8563 113 17 8565 8765
subst 8553 338 127 8558 8766
mp 8549 8550 8767
intro 8768
mp 8546 732 8769
intro 8770
gen 8771
mp 116 732 8772
intro 8773
dne 8774
mp 8542 732 8775
intro 8776
gen 8777
mp 131 732 8778
intro 8779
dne 8780
intro 8781
intro 8782
gen 8783
gen 8784
gen 8785
gen 8786
mp 158 8538 8787
intro 8788
+ 2934 1
= 8790 133
imp 8791 89
all 8792
imp 8793 89
+ 2953 1
= 8795 2934
imp 8796 89
all 8797
imp 8798 89
+ 2934 8
= 8800 133
spec 8797 8 732
+ 2953 18
= 8803 352
+ 337 1
= 8803 8805
= 8803 1
+ 5 7518
+ 1 8808
+ 338 113
+ 337 321
= 1 8811
= 8811 1
+ 7110 352
+ 7109 7281
= 8815 1
+ 5 7592
spec 8411 1 8412
spec 32 7518 8818
+ 5 7598
+ 17 7600
= 8821 25
refl 8820
law 8823
subst 8822 7598 7592 7613 8824
+ 7109 1
= 8826 7213
spec 7492 232 7493
spec 8827 352 8828
subst 8816 8820 8817 8825 8829
subst 8816 8817 8809 8819 8830
+ 7110 113
+ 7109 321
= 8833 8826
refl 8832
law 8835
subst 8834 113 352 7080 8836
= 8811 7265
refl 8810
law 8839
subst 8838 338 7110 7173 8840
subst 8813 8832 8814 8837 8841
subst 8813 8814 8809 8831 8842
subst 8812 8810 8809 8843 8840
+ 7518 13
+ 127 332
+ 8846 351
= 8847 1
+ 1 7110
+ 112 8849
+ 127 7189
= 8851 1
+ 112 7110
+ 1 8853
+ 127 7109
+ 5 8855
= 8856 8
spec 7537 232 7538
refl 8854
law 8859
subst 8857 8853 8808 8858 8860
spec 7122 7110 7374
subst 8852 8854 8809 8861 8862
+ 232 13
+ 112 8864
+ 127 7218
= 8866 128
= 7218 1
= 7224 8
refl 7411
law 8870
subst 8869 338 7110 7173 8871
spec 7300 5 7611
subst 8868 7411 8849 8872 8873
refl 8865
law 8875
subst 8867 8864 8849 8874 8876
+ 8846 1
+ 127 4900
= 8878 8879
spec 7398 232 7399
spec 8880 13 8881
subst 8848 8865 8850 8877 8882
subst 8848 8850 8809 8863 8883
+ 7518 8
+ 8846 18
= 8886 8878
refl 8885
law 8888
subst 8887 8 13 3468 8889
+ 1 18
= 8803 8891
refl 8800
law 8893
subst 8892 2934 7518 7607 8894
subst 8807 8885 8845 8890 8895
subst 8807 8845 8809 8884 8896
subst 8807 8809 8810 8844 8897
subst 8806 113 17 8565 8898
subst 8804 338 127 8558 8899
mp 8801 8802 8900
intro 8901
mp 8799 732 8902
intro 8903
gen 8904
mp 116 732 8905
intro 8906
dne 8907
mp 8794 732 8908
intro 8909
gen 8910
mp 131 732 8911
intro 8912
dne 8913
intro 8914
intro 8915
gen 8916
gen 8917
gen 8918
gen 8919
mp 145 8789 8920
intro 8921
= 7120 17
spec 2763 8 732
+ 232 18
= 8925 1
= 8925 13
= 1 127
= 1 317
refl 321
law 8930
subst 8929 321 112 732 8931
refl 112
law 8933
subst 8928 112 321 8932 8934
+ 1 7281
+ 317 5
= 1 8937
= 8937 1
+ 7281 1
+ 6405 5
= 8941 1
+ 5 3893
spec 32 127 8818
+ 17 338
= 8945 25
refl 7121
law 8947
subst 8946 128 3893 7407 8948
spec 7488 1 7494
subst 8942 7121 8943 8949 8950
subst 8942 8943 8936 8944 8951
= 8937 13
refl 7162
law 8954
subst 8953 321 7281 7505 8955
subst 8939 8940 8936 8952 8956
subst 8938 7162 8936 8957 8955
+ 127 13
+ 232 351
= 8960 1
+ 5 317
= 8962 8
refl 7265
law 8964
subst 8963 321 7281 7505 8965
spec 7310 5 7311
subst 8961 7265 8936 8966 8967
= 8925 320
refl 7120
law 8970
subst 8969 8 13 3468 8971
subst 8926 8959 8936 8968 8972
subst 8926 8936 7162 8958 8973
subst 8927 321 112 8935 8974
subst 8926 113 17 8565 8975
mp 8923 8924 8976
intro 8977
mp 2765 732 8978
intro 8979
gen 8980
mp 116 732 8981
intro 8982
dne 8983
mp 7776 732 8984
intro 8985
gen 8986
mp 116 732 8987
intro 8988
dne 8989
intro 8990
intro 8991
gen 8992
gen 8993
gen 8994
mp 126 8922 8995
intro 8996
= 2540 1
spec 106 0 732
= 4037 1
subst 9000 5 1 732 4040
mp 8998 8999 9001
intro 9002
intro 9003
gen 9004
gen 9005
mp 111 8997 9006
intro 9007
= 2532 184
spec 100 51 732
= 1 6
subst 9011 184 451 2554 8330
subst 2537 451 184 9012 2534
mp 9009 9010 9013
intro 9014
gen 9015
mp 103 9008 9016
intro 9017
spec 95 1 732
spec 3 1 732
mp 3 9019 9020
intro 9021
gen 9022
mp 98 9018 9023
intro 9024
= 2538 1
spec 90 0 732
mp 9026 9027 2544
intro 9028
gen 9029
mp 93 9025 9030
intro 9031
* 69 184
* 17 208
= 9033 9034
imp 84 9035
all 9036
* 59 0
* 5 7043
= 9038 9039
ind 84
* 69 0
= 9042 1
* 5 0
* 17 0
= 9045 70
= 1 9044
mul0 1
law 9048
refl 7043
law 9050
subst 9047 7043 0 9049 9051
refl 9044
law 9053
subst 9046 0 7043 9052 9054
= 1 9045
mul0 5
law 9057
subst 9056 9044 0 9058 9054
subst 2421 9044 9039 9055 9059
mul0 59
law 9061
subst 9043 0 9039 9060 9062
mp 9040 9041 9063
* 235 6
= 9065 1
+ 82 69
* 235 5
+ 9068 235
= 9069 1
+ 83 69
* 112 69
+ 9072 235
= 9073 1
+ 59 5
* 17 9075
+ 69 17
* 112 9077
= 9078 375
= 1 7882
mulS 5 1
law 9081
refl 208
law 9083
subst 9080 208 9075 9082 9084
refl 9076
law 9086
subst 9079 9075 208 9085 9087
= 1 9078
+ 69 1
* 112 9090
+ 9072 375
= 9091 9092
spec 1767 59 1768
spec 9093 5 9094
subst 9089 9076 9071 9095 9087
subst 9074 9076 9034 9088 9096
+ 1 235
= 9069 9098
refl 9067
law 9100
subst 9099 82 83 732 9101
subst 9070 9071 9034 9097 9102
mulS 69 1
law 9104
subst 9066 9067 9034 9103 9105
intro 9106
gen 9107
mp 9037 9064 9108
gen 9109
gen 9110
mp 87 9032 9111
intro 9112
* 410 5
= 9114 1
+ 746 64
+ 1342 586
= 9117 1
+ 70 64
+ 148 586
+ 148 1
= 9120 9121
spec 66 1 732
spec 65 5 9123
refl 9119
law 9125
subst 9122 64 59 9124 9126
= 9117 7963
spec 65 17 9123
refl 9116
law 9130
subst 9128 746 70 9129 9131
subst 9118 9119 77 9127 9132
* 5 113
+ 1342 59
= 9134 9135
spec 73 17 1597
spec 9136 5 9137
subst 1592 9116 77 9133 9138
* 410 1
= 9140 1809
spec 66 18 732
spec 9141 1 9142
subst 9115 1170 77 9139 9143
gen 9144
gen 9145
gen 9146
mp 81 9113 9147
intro 9148
* 17 8102
+ 69 207
= 9150 9151
imp 72 9152
all 9153
* 5 2538
+ 59 9044
= 9155 9156
ind 72
* 17 2540
= 9159 1
= 69 1
+ 59 0
+ 69 0
= 9163 9090
refl 9162
law 9165
subst 9164 0 9044 9059 9166
= 1 9163
add0 59
law 9169
subst 9168 9162 59 9170 9166
subst 9161 9162 9156 9167 9171
= 9159 70
refl 9155
law 9174
subst 9173 2538 1 2544 9175
subst 9160 59 9156 9172 9176
mp 9157 9158 9177
* 112 8119
= 9179 1
* 17 9
* 112 8117
= 9182 1
+ 68 17
* 112 18
+ 9185 112
= 9186 1
+ 71 17
+ 235 148
+ 9189 112
= 9190 1
+ 70 17
+ 69 9192
+ 148 112
+ 235 9194
+ 235 1
= 9195 9196
mulS 17 1
law 9198
subst 7799 207 9192 9199 4143
refl 9193
law 9201
subst 9197 9192 207 9200 9202
+ 9189 1
+ 235 9121
= 9204 9205
+ 551 5
+ 9207 1
+ 551 8
= 9208 9209
all 9210
spec 23 69 732
spec 9211 70 9212
spec 9206 17 9213
subst 9191 9193 9151 9203 9214
= 9186 352
refl 9184
law 9217
subst 9216 68 71 732 9218
subst 9187 9188 9151 9215 9219
mulS 17 8
law 9221
subst 9183 9184 9151 9220 9222
= 9179 375
refl 9150
law 9225
subst 9224 8102 9 8122 9226
subst 9180 9181 9151 9223 9227
intro 9228
gen 9229
mp 9154 9178 9230
gen 9231
gen 9232
mp 75 9149 9233
intro 9234
* 184 5
= 208 9236
imp 65 9237
all 9238
= 7043 48
ind 65
= 9044 1
* 0 5
= 1 9243
spec 49 1 732
refl 48
law 9246
subst 9244 48 0 9245 9247
subst 9242 0 48 9248 9049
mp 9240 9241 9249
= 7882 1
= 9077 1
+ 64 5
* 6 17
= 1 9254
spec 62 1 732
spec 61 5 9256
refl 9236
law 9258
subst 9255 9236 9253 9257 9259
= 9077 42
refl 9075
law 9262
subst 9261 59 64 732 9263
subst 9252 9253 9236 9260 9264
subst 9251 9075 9236 9265 9082
intro 9266
gen 9267
mp 9239 9250 9268
gen 9269
mp 67 9235 9270
intro 9271
* 6 184
+ 208 184
= 9273 9274
imp 61 9275
all 9276
* 184 0
+ 7043 0
= 9278 9279
ind 61
* 6 0
= 9282 1
+ 9044 0
= 1 9284
add0 7043
law 9286
refl 9279
law 9288
subst 9285 9279 7043 9287 9289
subst 2421 7043 9279 9290 9052
mul0 184
law 9292
subst 9283 0 9279 9291 9293
mp 9280 9281 9294
* 159 6
= 9296 1
+ 58 6
* 159 5
+ 9299 159
= 9300 1
+ 60 6
+ 69 5
+ 9303 159
= 9304 1
+ 60 5
s 9306
+ 9303 17
s 9308
= 9309 1
+ 9075 1
s 9311
+ 9077 5
s 9313
= 9314 1
+ 9075 184
+ 9077 6
= 9317 8370
refl 9316
law 9319
subst 9318 9075 208 9085 9320
= 1 9317
addS 9075 1
law 9323
subst 9322 9316 9312 9324 9320
subst 9315 9316 9274 9321 9325
= 9309 184
+ 9303 1
+ 9090 5
= 9328 9329
+ 235 5
+ 9331 1
+ 9196 5
= 9332 9333
all 9334
spec 29 59 732
spec 9335 1 9336
spec 9330 5 9337
refl 9307
law 9339
subst 9327 9306 9311 9338 9340
subst 9310 9312 9274 9326 9341
addS 60 5
law 9343
subst 9305 9307 9274 9342 9344
= 9300 8374
refl 9298
law 9347
subst 9346 58 60 732 9348
subst 9301 9302 9274 9345 9349
mulS 6 1
law 9351
subst 9297 9298 9274 9350 9352
intro 9353
gen 9354
mp 9277 9295 9355
gen 9356
mp 63 9272 9357
intro 9358
* 51 184
= 9360 184
imp 56 9361
all 9362
* 51 0
= 9364 0
ind 56
mul0 51
law 9367
mp 9365 9366 9368
* 51 6
= 9370 1
+ 55 51
+ 2489 51
= 9373 1
+ 55 0
s 9375
+ 2489 0
s 9377
= 9378 1
s 55
s 2489
= 9381 184
refl 9380
law 9383
subst 9382 55 1 732 9384
= 9378 184
add0 55
law 9387
refl 9376
law 9389
subst 9386 9375 55 9388 9390
subst 9379 9380 184 9385 9391
addS 55 0
law 9393
subst 9374 9376 184 9392 9394
mulS 51 1
law 9396
subst 9371 9372 184 9395 9397
intro 9398
gen 9399
mp 9363 9369 9400
mp 57 9359 9401
intro 9402
= 2468 1
+ 7043 1
+ 9044 5
= 9406 1
= 9406 13
refl 9405
law 9409
subst 9408 7043 0 9049 9410
subst 9407 2 1 9020 9411
mulS 1 0
law 9413
subst 9404 9405 1 9412 9414
gen 9415
mp 54 9403 9416
intro 9417
= 4114 0
imp 49 9419
all 9420
= 2828 0
ind 49
mp 9422 9423 2832
= 4133 1
+ 48 0
+ 9243 0
= 9427 1
add0 48
law 9429
subst 9428 48 0 732 9430
mulS 0 1
law 9432
subst 9425 9426 0 9431 9433
intro 9434
gen 9435
mp 9421 9424 9436
mp 50 9418 9437
intro 9438
= 113 25
imp 9440 7806
= 128 8
imp 9442 4122
all 9443
spec 40 17 732
spec 9444 5 9445
spec 9441 1 9446
= 135 1
= 8450 1
spec 14 5 2533
subst 9449 13 8 9450 732
subst 9448 42 8 9451 8487
mp 36 9447 9452
intro 9453
gen 9454
gen 9455
gen 9456
mp 47 9439 9457
intro 9458
+ 17 184
= 9460 8102
imp 9461 37
imp 38 9462
all 9463
= 2540 2538
imp 9465 104
ind 38
subst 9000 2538 1 2544 732
subst 3051 2540 1 9468 4043
intro 9469
mp 9466 9467 9470
= 8446 9
inj 25 8
law 9473
+ 112 6
= 9475 1
subst 9476 8102 9 8122 732
= 1 9475
addS 17 1
law 9479
refl 9460
law 9481
subst 9478 9460 8446 9480 9482
subst 8448 9460 9 9477 9483
mp 9472 9474 9484
mp 36 732 9485
intro 9486
intro 9487
gen 9488
mp 9464 9471 9489
gen 9490
gen 9491
mp 41 9459 9492
intro 9493
+ 112 18
= 9495 1
+ 410 5
= 9497 1
+ 351 1
+ 1726 1
= 9500 7118
spec 7492 17 7493
spec 9501 1 9502
= 9497 13
refl 19
law 9505
subst 9504 18 351 1603 9506
subst 9498 9499 31 9503 9507
= 1 9497
+ 410 1
= 9510 7117
spec 7164 5 7165
spec 9511 1 9512
subst 9509 19 20 9513 9506
subst 9496 19 31 9508 9514
gen 9515
gen 9516
gen 9517
mp 35 9494 9518
intro 9519
+ 17 13
+ 135 17
= 1 9522
spec 7164 1 7165
spec 7491 5 9524
refl 26
law 9526
subst 9523 26 9521 9525 9527
= 9495 113
refl 20
law 9530
subst 9529 8 13 3468 9531
subst 9496 9521 26 9528 9532
subst 9498 20 26 9533 9513
gen 9534
gen 9535
gen 9536
mp 30 9520 9537
intro 9538
+ 18 184
+ 17 8102
= 9540 9541
imp 21 9542
all 9543
+ 8 0
+ 5 2538
= 9545 9546
ind 21
+ 18 0
= 9549 1
= 18 25
= 1 2540
refl 2538
law 9553
subst 9552 2538 1 2544 9554
refl 8
law 9556
subst 9551 1 2538 9555 9557
add0 8
law 9559
subst 9550 8 9546 9558 9560
mp 9547 9548 9561
+ 410 6
= 9563 1
s 19
s 9497
= 9566 1
s 20
s 9495
= 9569 1
+ 17 9
+ 112 8117
= 9572 113
refl 9571
law 9574
subst 9573 9 8102 8125 9575
= 1 9572
addS 17 8
law 9578
subst 9577 9571 9568 9579 9575
subst 9570 9571 9541 9576 9580
= 9566 184
refl 9565
law 9583
subst 9582 19 20 732 9584
subst 9567 9568 9541 9581 9585
addS 18 1
law 9587
subst 9564 9565 9541 9586 9588
intro 9589
gen 9590
mp 9544 9562 9591
gen 9592
gen 9593
mp 24 9539 9594
intro 9595
+ 184 5
= 8102 9597
imp 14 9598
all 9599
= 2538 2
ind 14
= 1 4793
refl 2
law 9604
subst 9603 2 1 9020 9605
subst 8998 1 2 9606 2544
mp 9601 9602 9607
s 13
+ 6 17
= 1 9610
spec 11 1 732
spec 10 5 9612
refl 9597
law 9614
subst 9611 9597 9609 9613 9615
= 8117 184
refl 9
law 9618
subst 9617 8 13 732 9619
subst 8118 9609 9597 9616 9620
subst 8382 9 9597 9621 8122
intro 9622
gen 9623
mp 9600 9608 9624
gen 9625
mp 16 9596 9626
intro 9627
+ 6 184
s 8102
= 9629 9630
imp 10 9631
all 9632
+ 184 0
= 9634 2539
ind 10
+ 6 0
= 9637 1
subst 8308 1 2538 9555 8330
add0 184
law 9640
subst 9638 184 2539 9639 9641
mp 9635 9636 9642
+ 159 6
= 9644 1
s 7
s 8383
= 9647 1
s 9
s 8117
= 9650 184
refl 9649
law 9652
subst 9651 9 8102 8125 9653
= 9647 184
refl 9646
law 9656
subst 9655 7 9 732 9657
subst 9648 9649 9630 9654 9658
addS 6 1
law 9660
subst 9645 9646 9630 9659 9661
intro 9662
gen 9663
mp 9633 9643 9664
gen 9665
mp 12 9628 9666
intro 9667
+ 0 184
= 9669 184
imp 3 9670
all 9671
+ 0 0
= 9673 0
ind 3
add0 0
law 9676
mp 9674 9675 9677
+ 0 6
= 9679 1
s 2
s 4793
= 9682 184
refl 9681
law 9684
subst 9683 2 1 732 9685
addS 0 1
law 9687
subst 9680 9681 184 9686 9688
intro 9689
gen 9690
mp 9672 9678 9691
mp 4 9668 9692"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n8)) + n11) = n7) → False)) → False) → ((∀ n11 : Nat, ((((n2 + n3) + n11) = (n7 + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((n0 = (n6 * n6)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, ((((n2 + n3) + n10) = (n6 + n7)) → False)) → False)))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7))))))))))))) → (∃ n6 : Nat, (((Nat.succ n3) + n6) = n2))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7))))))))))))) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n0))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n7 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n7) = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n8)) + n11) = n7)) → (∃ n11 : Nat, (((n2 + n3) + n11) = (n7 + n8))))))))))))) → ((n0 = (n6 * n6)) → False))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → (∃ n10 : Nat, (((n2 + n3) + n10) = (n6 + n7))))))))))))))))))))))))) :=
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
