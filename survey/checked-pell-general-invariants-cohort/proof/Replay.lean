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
  peanis_table% "v n3
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
* 0 0
* 1 1
+ 9 10
v n4
* 5 5
* 6 6
+ 13 14
* 12 15
v n5
* 6 5
+ 18 7
* 17 19
+ 16 20
+ 11 21
+ 22 3
* 1 0
+ 24 2
* 17 15
* 12 19
+ 26 27
+ 25 28
s 3
+ 29 30
= 23 31
+ 0 1
* 33 33
+ 5 6
* 35 35
* 12 36
+ 34 37
* 17 36
+ 30 39
= 38 40
imp 32 41
imp 8 42
imp 4 43
all 44
all 45
all 46
all 47
all 48
all 49
* 17 12
= 51 3
v n6
s 53
+ 54 6
= 55 17
bot
imp 56 57
all 58
imp 59 57
= 33 3
imp 61 57
= 35 3
imp 62 63
imp 60 64
imp 41 65
imp 8 66
imp 4 67
imp 52 68
all 69
all 70
all 71
all 72
all 73
all 74
+ 17 6
= 76 53
imp 77 57
all 78
imp 79 57
imp 80 62
imp 41 81
imp 8 82
imp 4 83
imp 52 84
all 85
all 86
all 87
all 88
all 89
all 90
+ 30 0
s 92
+ 93 6
= 94 12
imp 95 57
all 96
imp 97 57
imp 63 57
imp 98 99
imp 41 100
imp 8 101
imp 4 102
imp 52 103
all 104
all 105
all 106
all 107
all 108
all 109
s 17
+ 111 6
= 112 53
imp 113 57
all 114
imp 115 57
imp 98 116
imp 41 117
imp 8 118
imp 4 119
imp 52 120
all 121
all 122
all 123
all 124
all 125
all 126
* 53 17
= 128 3
* 12 0
= 130 3
* 1 5
= 132 3
+ 12 0
* 134 134
+ 1 5
* 136 136
* 17 137
+ 135 138
* 53 137
+ 30 140
= 139 141
+ 30 12
s 143
+ 144 6
= 145 17
imp 146 57
all 147
imp 148 57
= 53 14
imp 150 57
imp 149 151
imp 142 152
imp 133 153
imp 131 154
imp 129 155
all 156
all 157
all 158
all 159
all 160
all 161
all 162
+ 17 12
= 164 3
imp 165 57
= 33 30
imp 167 63
imp 166 168
imp 41 169
imp 8 170
imp 4 171
imp 52 172
all 173
all 174
all 175
all 176
all 177
all 178
imp 63 167
imp 41 180
imp 8 181
imp 4 182
imp 52 183
all 184
all 185
all 186
all 187
all 188
all 189
imp 190 57
imp 179 191
imp 192 57
imp 193 57
imp 163 194
imp 195 57
imp 196 57
imp 127 197
imp 198 57
imp 199 57
imp 110 200
imp 201 57
imp 202 57
imp 91 203
imp 204 57
imp 205 57
imp 75 206
imp 207 57
imp 208 57
imp 50 209
imp 210 57"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
v n5
+ 231 17
+ 127 112
= 232 233
= 113 18
+ 231 1
+ 127 5
= 236 237
imp 235 238
imp 234 239
all 240
all 241
all 242
all 243
all 244
all 245
v n7
+ 247 127
v n6
+ 249 231
= 248 250
+ 247 112
+ 252 128
+ 249 17
+ 231 5
+ 254 255
= 253 256
imp 235 257
imp 251 258
all 259
all 260
all 261
all 262
all 263
all 264
all 265
all 266
+ 5 17
+ 1 112
= 268 269
imp 235 270
all 271
all 272
all 273
all 274
= 59 0
* 5 5
* 1 1
+ 277 278
+ 279 0
+ 64 59
* 8 8
+ 281 282
= 280 283
imp 276 284
all 285
all 286
= 18 113
imp 235 288
all 289
all 290
all 291
all 292
* 231 5
* 127 1
+ 294 295
* 112 1
+ 69 297
+ 296 298
* 127 5
* 231 1
+ 300 301
+ 148 70
+ 302 303
= 299 304
imp 234 305
all 306
all 307
all 308
all 309
all 310
all 311
* 247 112
* 249 17
+ 313 314
+ 315 302
* 249 112
* 247 17
+ 317 318
+ 319 296
= 316 320
imp 235 321
imp 251 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
* 112 17
= 332 0
* 112 112
* 17 17
+ 334 335
* 127 279
* 231 281
+ 337 338
+ 336 339
+ 340 0
* 17 112
+ 342 332
* 231 279
* 127 281
+ 344 345
+ 343 346
+ 347 51
= 341 348
+ 112 17
* 350 350
* 127 282
+ 351 352
* 231 282
+ 51 354
= 353 355
imp 349 356
imp 276 357
imp 333 358
all 359
all 360
all 361
all 362
all 363
all 364
= 5 0
imp 192 366
imp 276 367
all 368
all 369
imp 186 366
imp 276 371
all 372
all 373
+ 51 1
= 375 17
imp 376 89
all 377
imp 378 89
= 375 5
imp 380 89
all 381
imp 382 89
= 375 69
imp 384 89
all 385
imp 386 89
imp 383 387
imp 379 388
all 389
all 390
= 375 277
imp 392 89
all 393
imp 394 89
imp 192 395
all 396
* 231 127
= 398 0
s 249
+ 400 1
= 401 231
imp 402 89
all 403
imp 404 89
= 350 0
imp 406 89
imp 407 216
imp 405 408
imp 356 409
imp 276 410
imp 333 411
imp 399 412
all 413
all 414
all 415
all 416
all 417
all 418
imp 204 191
imp 276 420
all 421
all 422
= 375 6
imp 424 89
all 425
imp 426 89
all 427
= 236 249
imp 429 89
all 430
imp 431 89
imp 432 407
imp 356 433
imp 276 434
imp 333 435
imp 399 436
all 437
all 438
all 439
all 440
all 441
all 442
+ 51 5
s 444
+ 445 1
= 446 17
imp 447 89
all 448
imp 449 89
= 7 17
imp 451 89
all 452
imp 453 89
imp 450 454
all 455
all 456
imp 454 191
imp 276 458
all 459
all 460
s 51
+ 462 1
= 463 18
imp 464 89
all 465
imp 466 89
imp 450 467
imp 276 468
all 469
all 470
s 127
+ 472 1
= 473 112
imp 474 89
all 475
imp 476 89
s 146
+ 478 1
= 479 148
imp 480 89
all 481
imp 482 89
imp 108 483
imp 379 484
imp 477 485
all 486
all 487
all 488
all 489
= 463 5
imp 491 89
all 492
imp 493 89
= 463 277
imp 495 89
all 496
imp 497 89
imp 494 498
all 499
+ 51 112
s 501
+ 502 1
= 503 127
imp 504 89
all 505
imp 506 89
imp 216 89
imp 507 508
imp 356 509
imp 276 510
imp 333 511
imp 399 512
all 513
all 514
all 515
all 516
all 517
all 518
s 231
+ 520 1
= 521 249
imp 522 89
all 523
imp 524 89
imp 507 525
imp 356 526
imp 276 527
imp 333 528
imp 399 529
all 530
all 531
all 532
all 533
all 534
all 535
imp 200 454
all 537
all 538
s 133
+ 540 1
= 541 135
imp 542 89
all 543
imp 544 89
imp 108 545
imp 477 546
all 547
all 548
all 549
all 550
= 463 17
imp 552 89
all 553
imp 554 89
s 278
= 277 556
imp 557 89
imp 555 558
all 559
all 560
* 249 231
= 562 0
* 127 112
= 564 0
= 69 0
* 233 233
* 18 18
* 231 568
+ 567 569
* 249 568
+ 51 571
= 570 572
+ 51 127
s 574
+ 575 1
= 576 231
imp 577 89
all 578
imp 579 89
= 249 278
imp 581 89
imp 580 582
imp 573 583
imp 566 584
imp 565 585
imp 563 586
all 587
all 588
all 589
all 590
all 591
all 592
all 593
+ 231 127
= 595 0
imp 596 89
= 350 51
imp 598 216
imp 597 599
imp 356 600
imp 276 601
imp 333 602
imp 399 603
all 604
all 605
all 606
all 607
all 608
all 609
imp 173 108
all 611
all 612
= 278 51
= 1 51
imp 614 615
all 616
imp 216 598
imp 356 618
imp 276 619
imp 333 620
imp 399 621
all 622
all 623
all 624
all 625
all 626
all 627
imp 628 89
imp 610 629
imp 630 89
imp 631 89
imp 594 632
imp 633 89
imp 634 89
imp 536 635
imp 636 89
imp 637 89
imp 519 638
imp 639 89
imp 640 89
imp 443 641
imp 642 89
imp 643 89
imp 419 644
imp 645 89
hyp
mp 365 647 647
mp 419 647 647
mp 443 647 647
mp 519 647 647
mp 536 647 647
mp 594 647 647
mp 610 647 647
mp 628 654 647
intro 655
mp 631 653 656
intro 657
mp 634 652 658
intro 659
mp 637 651 660
intro 661
mp 640 650 662
intro 663
mp 643 649 664
intro 665
mp 646 648 666
intro 667
intro 668
= 351 51
spec 616 350 647
= 567 1
= 570 1
* 249 278
+ 51 674
= 675 51
= 1 18
refl 8
law 678
subst 677 8 0 647 679
* 0 0
* 249 681
+ 51 682
= 683 1
+ 51 0
add0 51
law 686
= 683 375
* 231 681
= 682 1
* 231 0
mul0 231
law 692
* 249 1
= 682 694
mul0 0
law 696
refl 689
law 698
subst 695 681 0 697 699
subst 690 691 0 693 700
+ 51 689
refl 702
law 703
subst 688 689 0 701 704
subst 684 685 51 687 705
subst 676 0 8 680 706
subst 673 355 51 707 647
* 231 278
+ 567 709
= 567 710
+ 342 334
+ 342 712
+ 335 713
* 127 681
+ 351 715
+ 567 689
= 1 717
= 717 1
+ 714 0
add0 714
law 721
+ 714 715
* 112 127
* 127 127
+ 724 725
+ 724 726
+ 334 727
+ 728 689
+ 728 1
= 729 730
= 689 1
* 127 0
mul0 127
law 734
= 689 301
refl 715
law 737
subst 736 681 0 697 738
subst 732 733 0 735 739
refl 723
law 741
subst 731 715 0 740 742
+ 1 689
= 717 744
+ 17 112
* 746 746
+ 112 127
* 748 748
= 749 1
+ 335 342
+ 751 712
+ 334 724
+ 753 1
+ 724 1
+ 334 755
= 754 756
+ 725 5
+ 758 1
+ 725 8
= 759 760
all 761
spec 23 335 647
spec 762 342 763
spec 757 712 764
* 17 746
* 112 746
+ 766 767
* 112 748
* 127 748
+ 769 770
= 771 1
+ 751 767
+ 753 770
= 774 754
= 770 1
+ 332 334
+ 564 725
+ 1 725
= 778 779
* 1 127
= 295 781
spec 66 112 647
spec 782 17 783
refl 777
law 785
subst 780 332 342 784 786
* 127 113
+ 564 295
= 788 789
* 231 8
+ 294 301
= 791 792
all 793
spec 74 112 647
spec 794 17 795
spec 790 112 796
subst 776 777 712 787 797
refl 773
law 799
subst 775 767 712 798 800
+ 1 770
= 771 802
* 112 113
+ 334 297
= 804 805
* 127 8
+ 300 295
= 807 808
all 809
spec 74 17 647
spec 810 17 811
spec 806 112 812
refl 768
law 814
subst 803 766 751 813 815
subst 772 773 752 801 816
* 748 1
+ 297 295
= 818 819
* 237 1
+ 295 59
= 821 822
all 823
spec 80 17 647
spec 824 112 825
spec 820 746 826
subst 750 768 752 817 827
subst 750 752 714 765 828
* 746 350
* 748 233
= 831 818
+ 1 127
= 128 833
spec 15 112 647
spec 834 17 835
refl 830
law 837
subst 832 350 746 836 838
* 1 233
= 567 840
refl 351
law 842
subst 841 350 746 836 843
subst 672 830 747 839 844
subst 672 747 714 829 845
refl 716
law 847
subst 745 351 714 846 848
subst 719 723 720 743 849
subst 719 720 714 722 850
subst 718 716 714 851 848
subst 672 714 716 852 846
subst 711 0 8 680 853
subst 672 353 51 708 854
mp 670 671 855
intro 856
intro 857
intro 858
intro 859
intro 860
gen 861
gen 862
gen 863
gen 864
gen 865
gen 866
mp 628 669 867
intro 868
imp 615 89
= 8 51
imp 871 89
all 872
imp 873 89
imp 874 89
= 463 51
imp 876 89
all 877
imp 878 89
spec 181 51 647
+ 277 1
= 881 51
imp 882 89
all 883
imp 884 89
= 463 335
imp 886 89
all 887
imp 888 89
+ 335 1
= 890 5
imp 891 89
all 892
imp 893 89
imp 894 494
imp 889 895
imp 108 494
imp 555 897
all 898
spec 125 462 647
spec 899 278 900
spec 896 51 901
spec 499 1 647
mp 494 903 647
mp 498 902 904
= 277 1
imp 906 894
spec 110 278 647
spec 907 51 908
mp 614 909 647
mp 885 905 910
mp 879 880 911
intro 912
dne 913
intro 914
spec 538 1 647
spec 537 51 916
mp 875 917 647
mp 494 915 918
mp 615 647 919
intro 920
= 51 0
nz 0
law 923
= 51 1
= 278 0
= 1 5
all 508
imp 928 89
spec 214 1 647
spec 213 0 930
= 7 51
imp 932 89
all 933
imp 934 89
spec 612 1 647
spec 611 0 936
spec 210 1 647
spec 209 51 938
mp 874 939 647
mp 870 940 647
mp 935 937 941
mp 929 931 942
spec 97 1 647
mp 97 943 944
refl 1
law 946
subst 927 1 0 945 947
subst 926 0 1 948 697
= 1 277
refl 278
law 951
subst 950 278 51 647 952
subst 925 278 0 949 953
mp 922 924 954
intro 955
dne 956
mp 615 647 957
intro 958
mp 875 921 959
intro 960
dne 961
mp 615 647 962
intro 963
mp 615 647 647
intro 965
mp 870 964 966
intro 967
dne 968
intro 969
gen 970
mp 617 869 971
intro 972
+ 17 51
+ 974 1
+ 5 51
= 975 976
imp 977 89
all 978
imp 979 89
+ 237 1
= 981 18
imp 982 89
all 983
imp 984 89
= 128 17
imp 986 89
all 987
imp 988 89
imp 985 989
all 990
spec 166 5 647
spec 991 1 992
spec 164 51 993
= 169 976
imp 995 89
all 996
imp 997 89
= 975 168
imp 999 89
all 1000
imp 1001 89
+ 112 51
+ 1003 1
s 112
= 1004 1005
imp 1006 89
all 1007
imp 1008 89
+ 1005 1
= 1010 5
imp 1011 89
all 1012
imp 1013 89
= 1004 5
imp 1015 89
all 1016
imp 1017 89
imp 1014 1018
imp 1009 1019
+ 1 51
+ 127 51
+ 1022 1
= 1023 17
imp 1024 89
all 1025
imp 1026 89
= 1023 5
imp 1028 89
all 1029
imp 1030 89
imp 108 1031
imp 1027 1032
all 1033
spec 125 976 647
spec 1034 6 1035
spec 1020 1021 1036
= 976 6
= 974 1
imp 1039 1018
spec 110 976 647
spec 1040 6 1041
= 1 168
= 168 1
= 25 42
spec 15 5 647
spec 1045 51 1046
= 1 974
+ 5 0
s 1049
+ 17 0
s 1051
= 1052 193
add0 5
law 1054
refl 1050
law 1056
subst 1053 1049 5 1055 1057
addS 5 0
law 1059
subst 1039 1050 6 1058 1060
refl 976
law 1062
subst 1048 976 6 1061 1063
subst 1044 976 444 1047 1064
refl 6
law 1066
subst 1043 6 444 1065 1067
subst 1039 444 6 1068 1047
mp 1038 1042 1069
mp 1002 1037 1070
= 7 976
imp 1072 89
all 1073
imp 1074 89
= 1010 168
imp 1076 89
all 1077
imp 1078 89
imp 186 1014
imp 1079 1080
= 473 17
imp 1082 89
all 1083
imp 1084 89
= 473 5
imp 1086 89
all 1087
imp 1088 89
imp 108 1089
imp 1085 1090
all 1091
spec 125 6 647
spec 1092 193 1093
spec 1081 1021 1094
mp 173 1095 647
= 193 1021
= 6 1
imp 1098 186
spec 110 193 647
spec 1099 1021 1100
= 1 976
spec 15 1 647
spec 14 51 1103
refl 1021
law 1105
subst 1102 1021 375 1104 1106
= 976 1
+ 1 0
s 1109
= 1050 193
add0 1
law 1112
refl 1110
law 1114
subst 1111 1109 1 1113 1115
addS 1 0
law 1117
subst 1108 1110 193 1116 1118
subst 1102 1021 193 1119 1106
subst 1098 1021 375 1104 1120
subst 1098 375 1021 1107 1121
mp 1097 1101 1122
mp 1075 1096 1123
mp 998 1071 1124
mp 980 994 1125
intro 1126
gen 1127
gen 1128
mp 613 973 1129
intro 1130
= 127 231
= 231 0
imp 1133 89
= 249 1
* 127 231
= 1136 0
= 301 0
imp 192 1133
imp 1138 1139
spec 369 127 647
spec 1140 231 1141
* 231 249
= 1143 1
= 1 562
* 1 249
= 694 1146
spec 66 231 647
spec 1147 127 1148
refl 398
law 1150
subst 1145 398 1136 1149 1151
subst 1144 398 0 647 1152
mp 1137 1142 1153
mp 1134 1154 647
= 1 231
= 568 193
imp 1157 89
all 1158
= 282 0
imp 1160 89
spec 198 282 647
= 0 282
= 375 568
imp 1164 89
all 1165
imp 1166 89
= 0 1
imp 1168 89
imp 383 1169
spec 189 0 647
spec 1170 282 1171
spec 396 8 647
mp 508 1173 647
mp 1167 1172 1174
= 1 568
refl 282
law 1177
subst 1176 282 0 647 1178
mp 1163 1175 1179
intro 1180
mp 1161 1162 1181
= 231 249
* 231 193
* 249 193
= 1184 1185
* 247 193
= 1185 1187
= 249 247
imp 1188 1189
= 1187 221
= 247 5
imp 1191 1192
all 1193
spec 229 231 647
spec 1194 249 1195
spec 1190 1 1196
* 247 1
= 694 1198
+ 51 569
= 1200 572
* 249 351
+ 1 1202
* 247 351
+ 1 1204
= 1203 1205
= 1202 1204
imp 1206 1207
* 247 567
+ 1 1209
= 1210 13
= 1209 5
imp 1211 1212
all 1213
spec 46 569 647
spec 1214 571 1215
spec 1208 51 1216
+ 51 1202
= 1218 1
* 595 595
+ 1220 1202
= 1221 1
refl 572
law 1223
subst 1222 572 572 1224 647
+ 278 1202
= 1218 1226
= 1 595
refl 233
law 1229
subst 1228 233 51 647 1230
* 5 231
* 5 1232
* 17 231
* 5 1234
* 17 1234
+ 1235 1236
+ 1235 1237
+ 1233 1238
+ 51 1239
* 51 51
+ 1241 569
+ 1241 1202
= 1 1243
= 1243 1
= 1218 375
= 1202 1
* 5 17
+ 1248 335
+ 1248 1249
+ 277 1250
* 231 1251
* 249 714
= 1253 1
* 231 277
* 231 1250
+ 1255 1256
* 249 335
* 249 713
+ 1258 1259
= 1260 1
+ 1233 1256
* 17 249
* 17 1263
+ 1264 1259
+ 1264 1
= 1265 1266
= 1259 1
* 231 1248
* 231 1249
+ 1269 1270
* 249 342
* 249 712
+ 1272 1273
= 1274 1
+ 1235 1270
* 112 249
* 17 1277
+ 1278 1273
+ 1278 1
= 1279 1280
= 1273 1
* 231 335
+ 1269 1283
* 249 334
+ 1272 1285
= 1286 1
+ 1235 1283
+ 1278 1285
= 1289 1280
= 1285 1
* 231 17
* 17 1292
* 112 317
= 1294 297
spec 1147 17 1148
refl 1293
law 1297
subst 1295 1292 1234 1296 1298
* 1234 17
* 1277 1
* 112 694
= 1301 1302
* 300 1
* 127 59
= 1304 1305
all 1306
spec 86 17 647
spec 1307 231 1308
spec 1303 17 1309
* 1292 17
* 317 112
* 1 112
= 1312 1313
refl 1311
law 1315
subst 1314 1292 1234 1296 1316
= 1 1312
* 317 1
* 249 297
= 1319 1320
* 247 5
* 1322 1
* 247 59
= 1323 1324
all 1325
spec 86 231 647
spec 1326 17 1327
spec 1321 17 1328
subst 1318 1311 1283 1329 1316
subst 1291 1311 1300 1317 1330
subst 1291 1300 1293 1310 1331
subst 1291 1293 1236 1299 1332
refl 1288
law 1334
subst 1290 1283 1236 1333 1335
+ 1 1285
= 1286 1337
= 1272 1
* 5 1292
* 17 317
= 1341 70
refl 1340
law 1343
subst 1342 1292 1234 1296 1344
* 1232 17
* 1263 1
* 17 694
= 1347 1348
* 148 1
* 112 59
= 1350 1351
all 1352
spec 86 5 647
spec 1353 231 1354
spec 1349 17 1355
* 294 17
* 314 112
= 1358 1313
spec 1147 5 1148
refl 1357
law 1361
subst 1359 294 1232 1360 1362
= 1 1358
* 314 1
* 249 70
= 1365 1366
spec 1326 5 1327
spec 1367 17 1368
subst 1364 1357 1269 1369 1362
subst 1339 1357 1346 1363 1370
subst 1339 1346 1340 1356 1371
subst 1339 1340 1235 1345 1372
refl 1284
law 1374
subst 1338 1269 1235 1373 1375
subst 1287 1288 1237 1336 1376
+ 342 1
* 249 1378
+ 1272 694
= 1379 1380
* 247 8
+ 1322 1198
= 1382 1383
all 1384
spec 74 231 647
spec 1385 1248 1386
spec 1381 335 1387
subst 1282 1284 1237 1377 1388
refl 1276
law 1390
subst 1281 1270 1237 1389 1391
+ 1 1273
= 1274 1393
refl 1271
law 1395
subst 1394 1269 1235 1373 1396
subst 1275 1276 1238 1392 1397
spec 1381 1249 1387
subst 1268 1271 1238 1398 1399
refl 1262
law 1401
subst 1267 1256 1238 1400 1402
+ 1 1259
= 1260 1404
= 1258 1
* 5 294
* 17 314
= 1408 70
refl 1407
law 1410
subst 1409 294 1232 1360 1411
* 1232 5
spec 1349 5 1355
* 294 5
* 314 17
* 1 17
= 1416 1417
refl 1415
law 1419
subst 1418 294 1232 1360 1420
= 1 1416
spec 1367 5 1368
subst 1422 1415 1255 1423 1420
subst 1406 1415 1413 1421 1424
subst 1406 1413 1407 1414 1425
subst 1406 1407 1233 1412 1426
refl 1257
law 1428
subst 1405 1255 1233 1427 1429
subst 1261 1262 1239 1403 1430
* 249 890
+ 1258 694
= 1432 1433
spec 1385 277 1386
spec 1434 1250 1435
subst 1254 1257 1239 1431 1436
= 1202 694
= 351 1
* 268 268
= 747 1
+ 277 1248
+ 1442 1249
+ 751 1
+ 335 1378
= 1444 1445
+ 334 5
+ 1447 1
+ 334 8
= 1448 1449
all 1450
spec 23 277 647
spec 1451 1248 1452
spec 1446 1249 1453
* 5 268
* 17 268
+ 1455 1456
= 768 1
+ 1442 1456
= 773 1444
= 767 1
+ 69 335
+ 1 334
= 777 1463
= 297 1313
spec 66 17 647
spec 1465 5 1466
refl 1462
law 1468
subst 1464 69 1248 1467 1469
* 112 25
+ 332 297
= 1471 1472
spec 810 5 811
spec 1473 17 1474
subst 1461 1462 1249 1470 1475
refl 1459
law 1477
subst 1460 1456 1249 1476 1478
+ 1 767
= 768 1480
* 17 25
+ 335 70
= 1482 1483
* 112 8
+ 148 297
= 1485 1486
all 1487
spec 74 5 647
spec 1488 5 1489
spec 1484 17 1490
refl 1457
law 1492
subst 1481 1455 1442 1491 1493
subst 1458 1459 1443 1479 1494
* 746 1
+ 70 297
= 1496 1497
* 135 1
+ 297 59
= 1499 1500
all 1501
spec 80 5 647
spec 1502 17 1503
spec 1498 268 1504
subst 1441 1457 1443 1495 1505
subst 1441 1443 1251 1454 1506
* 268 18
= 830 1496
= 113 269
spec 15 17 647
spec 1510 5 1511
refl 1508
law 1513
subst 1509 18 268 1512 1514
* 1 350
= 351 1516
refl 568
law 1518
subst 1517 18 268 1512 1519
subst 1439 1508 1440 1515 1520
subst 1439 1440 1251 1507 1521
refl 569
law 1523
subst 1438 568 1251 1522 1524
subst 1247 1252 1239 1437 1525
refl 1200
law 1527
subst 1246 569 1239 1526 1528
= 1243 1203
spec 56 51 647
refl 1242
law 1532
subst 1530 1241 51 1531 1533
subst 1245 1200 1240 1529 1534
subst 1244 1242 1240 1535 1533
subst 1219 1240 1242 1536 1529
subst 1227 51 233 1231 1537
subst 1219 570 572 1225 1538
mp 1201 1217 1539
subst 1199 568 193 647 1540
mp 1186 1197 1541
mp 1183 647 1542
intro 1543
gen 1544
mp 1159 1182 1545
intro 1546
dne 1547
refl 127
law 1549
subst 1156 127 231 1548 1550
subst 1135 127 0 1155 1551
mp 1133 647 1552
intro 1553
dne 1554
mp 596 647 1555
intro 1556
+ 1 231
= 1558 0
= 1 249
refl 231
law 1561
subst 1560 231 0 647 1562
= 2 0
= 231 1
subst 1565 231 0 647 647
subst 1156 127 0 1566 1550
add0 0
law 1568
subst 1564 0 127 1567 1569
subst 1559 0 231 1563 1570
mp 596 647 1571
intro 1572
mp 1134 1557 1573
intro 1574
dne 1575
intro 1576
mp 1132 1577 1548
mp 596 647 1578
intro 1579
dne 1580
intro 1581
intro 1582
intro 1583
intro 1584
intro 1585
intro 1586
gen 1587
gen 1588
gen 1589
gen 1590
gen 1591
gen 1592
mp 610 1131 1593
intro 1594
= 463 595
imp 1596 89
all 1597
imp 1598 89
= 401 247
imp 1600 89
all 1601
imp 1602 89
* 1 18
* 1604 1604
s 1605
= 567 1606
= 463 250
imp 1608 89
all 1609
imp 1610 89
= 1220 556
imp 1612 89
imp 1611 1613
spec 560 233 647
spec 1614 1604 1615
mp 1599 1616 647
= 1220 1
* 1 351
+ 51 1619
* 5 350
* 1621 1621
s 1622
= 1620 1623
= 1 247
refl 249
law 1626
subst 1625 249 278 647 1627
* 277 351
+ 51 1629
= 1630 1
* 1 277
* 1 1632
* 1 1248
* 1 1634
* 1 335
* 1 1636
+ 1635 1637
+ 1635 1638
+ 1633 1639
+ 51 1640
= 1 1623
= 1623 1
+ 1640 51
* 5 335
* 5 1645
* 5 342
* 5 1647
* 5 334
* 5 1649
+ 1648 1650
+ 1648 1651
+ 1646 1652
+ 1653 51
= 1654 1
+ 51 1639
+ 1633 1656
+ 1646 375
+ 1646 1
+ 51 1659
= 1658 1660
* 17 334
* 17 1662
+ 1663 8
+ 1663 1
+ 5 1665
= 1664 1666
all 1667
spec 34 1633 647
spec 1668 51 1669
spec 1661 1639 1670
+ 1639 51
+ 1633 1672
+ 1652 51
+ 1646 1674
= 1675 1659
= 1674 1
+ 51 1638
+ 1635 1678
+ 1648 375
+ 1648 1
+ 51 1681
= 1680 1682
* 17 724
* 17 1684
+ 1685 8
+ 1685 1
+ 5 1687
= 1686 1688
all 1689
spec 34 1635 647
spec 1690 51 1691
spec 1683 1638 1692
+ 1638 51
+ 1635 1694
+ 1651 51
+ 1648 1696
= 1697 1681
= 1696 1
+ 51 1637
+ 1635 1700
spec 1683 1637 1692
+ 1637 51
+ 1635 1703
+ 1650 51
+ 1648 1705
= 1706 1681
+ 1650 1
+ 1 1650
= 1708 1709
spec 15 1637 647
spec 1710 51 1711
refl 1704
law 1713
subst 1707 1703 1700 1712 1714
+ 1651 1
+ 1648 1708
= 1716 1717
+ 1685 5
+ 1719 1
= 1720 1686
all 1721
spec 23 1635 647
spec 1722 1637 1723
spec 1718 51 1724
subst 1699 1704 1701 1715 1725
subst 1699 1701 1678 1702 1726
refl 1695
law 1728
subst 1698 1694 1678 1727 1729
+ 1652 1
+ 1648 1716
= 1731 1732
spec 1722 1638 1723
spec 1733 51 1734
subst 1677 1695 1679 1730 1735
subst 1677 1679 1656 1693 1736
refl 1673
law 1738
subst 1676 1672 1656 1737 1739
+ 1653 1
+ 1646 1731
= 1741 1742
+ 1663 5
+ 1744 1
= 1745 1664
all 1746
spec 23 1633 647
spec 1747 1639 1748
spec 1743 51 1749
subst 1655 1673 1657 1740 1750
subst 1655 1657 1641 1671 1751
s 1640
= 1 1654
+ 1640 0
s 1755
+ 1653 0
s 1757
= 1758 193
add0 1640
law 1760
refl 1756
law 1762
subst 1759 1755 1640 1761 1763
addS 1640 0
law 1765
subst 1655 1756 1753 1764 1766
refl 1644
law 1768
subst 1754 1644 1753 1767 1769
= 1623 193
= 1622 1
+ 64 1417
* 1773 1773
* 5 112
+ 1248 1775
* 1776 1776
= 1777 1
+ 1633 1635
+ 1779 1638
+ 1646 1648
+ 1781 1
+ 1646 1681
= 1782 1783
spec 1747 1635 1748
spec 1784 1638 1785
* 64 1773
* 1417 1773
+ 1787 1788
* 1248 1776
* 1775 1776
+ 1790 1791
= 1792 1
+ 1779 1788
+ 1781 1791
= 1795 1782
= 1791 1
* 1417 64
* 1417 1417
+ 1798 1799
* 1775 1248
* 1775 1775
+ 1801 1802
= 1803 1
+ 1635 1799
+ 1648 1802
= 1806 1681
= 1802 1
* 17 1417
* 1 1809
* 112 1775
* 5 1811
= 1812 59
= 1811 1
* 1417 17
* 1775 1
* 5 297
= 1816 1817
spec 86 1 647
spec 85 17 1819
spec 1818 17 1820
* 70 17
* 148 112
= 1823 1313
spec 1465 1 1466
refl 1822
law 1826
subst 1824 70 1417 1825 1827
= 1 1823
spec 1307 1 1308
spec 1352 17 1830
subst 1829 1822 1809 1831 1827
subst 1814 1822 1815 1828 1832
subst 1814 1815 1636 1821 1833
refl 1810
law 1835
subst 1813 1809 1636 1834 1836
spec 1818 1417 1820
subst 1808 1810 1637 1837 1838
refl 1805
law 1840
subst 1807 1799 1637 1839 1841
+ 1 1802
= 1803 1843
= 1801 1
* 17 64
* 1 1846
* 112 1248
* 5 1848
= 1849 59
= 1848 1
* 1 69
* 5 332
= 1853 59
refl 1852
law 1855
subst 1854 69 1248 1467 1856
* 1417 5
spec 1818 5 1820
* 70 5
* 148 17
= 1861 1417
refl 1860
law 1863
subst 1862 70 1417 1825 1864
= 1 1861
spec 1352 5 1830
subst 1866 1860 1846 1867 1864
subst 1851 1860 1858 1865 1868
subst 1851 1858 1852 1859 1869
subst 1851 1852 1634 1857 1870
refl 1847
law 1872
subst 1850 1846 1634 1871 1873
spec 1818 64 1820
subst 1845 1847 1635 1874 1875
refl 1800
law 1877
subst 1844 1798 1635 1876 1878
subst 1804 1805 1638 1842 1879
+ 1248 1
* 1775 1881
+ 1801 1816
= 1882 1883
* 17 127
* 1885 8
* 1885 5
* 1885 1
+ 1887 1888
= 1886 1889
all 1890
spec 74 1417 647
spec 1891 64 1892
spec 1884 1417 1893
subst 1797 1800 1638 1880 1894
refl 1794
law 1896
subst 1796 1788 1638 1895 1897
+ 1 1791
= 1792 1899
= 1790 1
* 64 64
* 64 1417
+ 1902 1903
* 1248 1248
* 1248 1775
+ 1905 1906
= 1907 1
+ 1633 1903
+ 1646 1906
= 1910 1659
= 1906 1
* 5 1417
* 1 1913
* 17 1775
* 5 1915
= 1916 59
= 1915 1
* 64 17
* 1248 1
* 5 70
= 1920 1921
spec 85 5 1819
spec 1922 17 1923
* 59 17
* 69 112
= 1926 1313
= 70 1417
spec 66 5 647
spec 1928 1 1929
refl 1925
law 1931
subst 1927 59 64 1930 1932
= 1 1926
spec 1353 1 1354
spec 84 17 1935
subst 1934 1925 1913 1936 1932
subst 1918 1925 1919 1933 1937
subst 1918 1919 1634 1924 1938
refl 1914
law 1940
subst 1917 1913 1634 1939 1941
spec 1922 1417 1923
subst 1912 1914 1635 1942 1943
refl 1909
law 1945
subst 1911 1903 1635 1944 1946
+ 1 1906
= 1907 1948
= 1905 1
* 5 64
* 1 1951
* 17 1248
* 5 1953
= 1954 59
= 1953 1
* 64 5
spec 1922 5 1923
* 59 5
* 69 17
= 1960 1417
refl 1959
law 1962
subst 1961 59 64 1930 1963
= 1 1960
spec 84 5 1935
subst 1965 1959 1951 1966 1963
subst 1956 1959 1957 1964 1967
subst 1956 1957 1632 1958 1968
refl 1952
law 1970
subst 1955 1951 1632 1969 1971
spec 1922 64 1923
subst 1950 1952 1633 1972 1973
refl 1904
law 1975
subst 1949 1902 1633 1974 1976
subst 1908 1909 1779 1947 1977
* 1248 1881
+ 1905 1920
= 1979 1980
* 342 8
* 342 5
* 342 1
+ 1983 1984
= 1982 1985
all 1986
spec 74 64 647
spec 1987 64 1988
spec 1981 1417 1989
subst 1901 1904 1779 1978 1990
refl 1789
law 1992
subst 1900 1787 1779 1991 1993
subst 1793 1794 1780 1898 1994
* 1776 1
+ 1920 1816
= 1996 1997
+ 342 5
* 1999 1
+ 1984 59
= 2000 2001
all 2002
spec 80 64 647
spec 2003 1417 2004
spec 1998 1773 2005
subst 1778 1789 1780 1995 2006
subst 1778 1780 1640 1786 2007
* 1773 1604
* 1776 1621
= 2010 1996
= 1621 1
* 1 268
* 5 25
+ 1248 59
= 2014 2015
spec 74 1 647
spec 73 5 2017
spec 2016 17 2018
= 1621 59
refl 1604
law 2021
subst 2020 18 268 1512 2022
subst 2012 2013 1773 2019 2023
refl 2009
law 2025
subst 2011 1604 1773 2024 2026
* 1 1621
= 1622 2028
refl 1605
law 2030
subst 2029 1604 1773 2024 2031
subst 1772 2009 1774 2027 2032
subst 1772 1774 1640 2008 2033
refl 1606
law 2035
subst 1771 1605 1640 2034 2036
subst 1643 1753 1644 1770 2037
subst 1643 1644 1641 1752 2038
subst 1642 1606 1641 2039 2036
= 1630 375
* 278 568
= 1629 1
* 278 1251
* 277 714
= 2045 1
* 278 277
* 278 1250
+ 2047 2048
* 277 335
* 277 713
+ 2050 2051
= 2052 1
+ 1633 2048
+ 1646 2051
= 2055 1659
= 2051 1
* 278 1248
* 278 1249
+ 2058 2059
* 277 342
* 277 712
+ 2061 2062
= 2063 1
+ 1635 2059
+ 1648 2062
= 2066 1681
= 2062 1
* 278 335
+ 2058 2069
* 277 334
+ 2061 2071
= 2072 1
+ 1635 2069
+ 1648 2071
= 2075 1681
* 277 1
* 5 59
= 2077 2078
spec 85 1 1819
spec 2079 335 2080
refl 2074
law 2082
subst 2076 2069 1637 2081 2083
+ 1 2071
= 2072 2085
spec 2079 1248 2080
refl 2070
law 2088
subst 2086 2058 1635 2087 2089
subst 2073 2074 1638 2084 2090
* 277 1378
+ 2061 2077
= 2092 2093
* 335 8
* 335 5
* 335 1
+ 2096 2097
= 2095 2098
all 2099
spec 74 278 647
spec 2100 1248 2101
spec 2094 335 2102
subst 2068 2070 1638 2091 2103
refl 2065
law 2105
subst 2067 2059 1638 2104 2106
+ 1 2062
= 2063 2108
refl 2060
law 2110
subst 2109 2058 1635 2087 2111
subst 2064 2065 1639 2107 2112
spec 2094 1249 2102
subst 2057 2060 1639 2113 2114
refl 2054
law 2116
subst 2056 2048 1639 2115 2117
+ 1 2051
= 2052 2119
spec 2079 277 2080
refl 2049
law 2122
subst 2120 2047 1633 2121 2123
subst 2053 2054 1640 2118 2124
* 277 890
+ 2050 2077
= 2126 2127
spec 2100 277 2101
spec 2128 1250 2129
subst 2046 2049 1640 2125 2130
= 1629 2077
refl 2042
law 2133
subst 2132 568 1251 1522 2134
subst 2043 2044 1640 2131 2135
+ 51 2042
refl 2137
law 2138
subst 2041 2042 1640 2136 2139
subst 1631 1641 1606 2040 2140
subst 1624 278 249 1628 2141
subst 1222 572 1606 2142 647
+ 1220 1619
= 1220 2144
* 0 568
+ 567 2146
* 0 351
+ 1220 2148
= 1 2149
= 2149 1
+ 728 0
add0 728
law 2153
+ 728 2146
* 231 231
+ 1136 2156
+ 1136 2157
+ 725 2158
+ 2159 2148
+ 2159 1
= 2160 2161
= 2148 1
* 0 1251
spec 49 1251 647
= 2148 48
refl 2146
law 2167
subst 2166 568 1251 1522 2168
subst 2163 2164 0 2165 2169
refl 2155
law 2171
subst 2162 2146 0 2170 2172
+ 1 2148
= 2149 2174
+ 127 231
* 2176 2176
= 2177 1
+ 753 726
+ 725 1136
+ 2180 1
+ 1136 1
+ 725 2182
= 2181 2183
+ 2156 5
+ 2185 1
+ 2156 8
= 2186 2187
all 2188
spec 23 334 647
spec 2189 724 2190
spec 2184 726 2191
* 127 2176
* 231 2176
+ 2193 2194
= 2195 1
+ 2180 2194
= 2197 2181
= 2194 1
+ 398 2156
+ 1 2156
= 2200 2201
* 1 231
= 301 2203
spec 66 127 647
spec 2204 112 2205
refl 778
law 2207
subst 2202 564 724 2206 2208
* 231 128
+ 398 301
= 2210 2211
* 249 8
* 249 5
+ 2214 694
= 2213 2215
all 2216
spec 74 127 647
spec 2217 112 2218
spec 2212 127 2219
subst 2199 778 726 2209 2220
refl 774
law 2222
subst 2198 770 726 2221 2223
+ 1 2194
= 2195 2225
* 127 128
+ 725 295
= 2227 2228
spec 794 112 795
spec 2229 127 2230
refl 771
law 2232
subst 2226 769 753 2231 2233
subst 2196 774 2179 2224 2234
* 2176 1
+ 295 301
= 2236 2237
* 255 1
+ 301 59
= 2239 2240
all 2241
spec 80 112 647
spec 2242 127 2243
spec 2238 748 2244
subst 2178 771 2179 2235 2245
subst 2178 2179 728 2192 2246
* 2176 595
= 2248 2236
= 236 1558
spec 15 127 647
spec 2250 112 2251
refl 831
law 2253
subst 2249 233 748 2252 2254
* 1 595
= 1220 2256
refl 567
law 2258
subst 2257 233 748 2252 2259
subst 1618 831 749 2255 2260
subst 1618 749 728 2247 2261
refl 2147
law 2263
subst 2175 567 728 2262 2264
subst 2151 2155 2152 2173 2265
subst 2151 2152 728 2154 2266
subst 2150 2147 728 2267 2264
subst 1618 728 2147 2268 2262
subst 2145 0 231 1563 2269
subst 1618 570 1606 2143 2270
mp 1607 1617 2271
intro 2272
= 1198 0
v n8
= 7 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 191
imp 2274 2280
spec 460 249 647
spec 2281 231 2282
mp 563 2283 647
mp 1603 2284 647
mp 1133 2273 2285
intro 2286
* 247 249
= 2288 0
= 297 0
* 113 113
* 249 2291
+ 1220 2292
* 247 2291
+ 51 2294
= 2293 2295
+ 51 231
s 2297
+ 2298 1
= 2299 249
imp 2300 89
all 2301
imp 2302 89
s 247
+ 2304 1
= 2305 2275
imp 2306 89
all 2307
imp 2308 89
imp 2303 2309
imp 2296 2310
imp 2290 2311
imp 399 2312
imp 2289 2313
* 2275 247
= 2315 0
* 250 250
* 247 282
+ 2317 2318
* 2275 282
+ 51 2320
= 2319 2321
+ 51 249
s 2323
+ 2324 1
= 2325 247
imp 2326 89
all 2327
imp 2328 89
s 2275
+ 2330 1
v n9
= 2331 2332
imp 2333 89
all 2334
imp 2335 89
imp 2329 2336
imp 2322 2337
imp 276 2338
imp 563 2339
imp 2316 2340
all 2341
* 2332 2275
= 2343 0
= 318 0
+ 247 17
* 2346 2346
+ 2347 2320
* 2332 282
+ 51 2349
= 2348 2350
= 503 2275
imp 2352 89
all 2353
imp 2354 89
s 2332
+ 2356 1
v n10
= 2357 2358
imp 2359 89
all 2360
imp 2361 89
imp 2355 2362
imp 2351 2363
imp 276 2364
imp 2345 2365
imp 2344 2366
all 2367
all 2368
* 2358 2332
= 2370 0
+ 351 2349
* 2358 282
+ 51 2373
= 2372 2374
s 2358
+ 2376 1
v n11
= 2377 2378
imp 2379 89
all 2380
imp 2381 89
imp 507 2382
imp 2375 2383
imp 276 2384
imp 333 2385
imp 2371 2386
all 2387
all 2388
all 2389
* 2378 127
= 2391 0
* 2378 282
+ 51 2393
= 353 2394
v n12
= 521 2396
imp 2397 89
all 2398
imp 2399 89
imp 507 2400
imp 2395 2401
imp 276 2402
imp 333 2403
imp 2392 2404
all 2405
all 2406
all 2407
all 2408
spec 535 249 647
spec 2409 231 2410
spec 2390 127 2411
spec 2369 112 2412
spec 2342 17 2413
spec 2314 5 2414
mp 563 2415 647
mp 565 2416 647
mp 566 2417 647
mp 573 2418 647
mp 580 2419 647
mp 1603 2287 2420
intro 2421
= 446 249
imp 2423 89
all 2424
imp 2425 89
+ 249 5
= 463 2427
imp 2428 89
all 2429
imp 2430 89
imp 2426 2431
imp 1138 2432
spec 470 127 647
spec 2433 112 2434
mp 565 2435 647
mp 580 2436 647
mp 1599 2422 2437
intro 2438
intro 2439
intro 2440
intro 2441
intro 2442
intro 2443
gen 2444
gen 2445
gen 2446
gen 2447
gen 2448
gen 2449
gen 2450
mp 594 1595 2451
intro 2452
s 277
s 2454
+ 2455 1
= 2456 2454
imp 2457 89
all 2458
imp 2459 89
spec 181 556 647
= 890 2454
imp 2462 89
all 2463
imp 2464 89
= 2456 335
imp 2466 89
all 2467
imp 2468 89
s 335
s 2470
+ 2471 1
= 2472 334
imp 2473 89
all 2474
imp 2475 89
+ 334 1
= 2477 5
imp 2478 89
all 2479
imp 2480 89
= 2472 5
imp 2482 89
all 2483
imp 2484 89
imp 2481 2485
imp 2476 2486
s 334
s 2488
+ 2489 1
= 2490 17
imp 2491 89
all 2492
imp 2493 89
= 2490 5
imp 2495 89
all 2496
imp 2497 89
imp 108 2498
imp 2494 2499
all 2500
s 556
spec 125 2502 647
spec 2501 277 2503
spec 2487 556 2504
* 6 6
+ 2506 1
= 2507 335
imp 2508 89
all 2509
imp 2510 89
= 2456 2506
imp 2512 89
all 2513
imp 2514 89
* 168 168
= 2472 2516
imp 2517 89
all 2518
imp 2519 89
+ 2516 1
= 2521 5
imp 2522 89
all 2523
imp 2524 89
imp 2525 2485
imp 2520 2526
* 193 193
spec 2501 2528 2503
spec 2527 277 2529
+ 0 2454
s 2531
+ 2532 1
= 2533 2506
imp 2534 89
all 2535
imp 2536 89
= 2456 2532
imp 2538 89
all 2539
imp 2540 89
+ 0 2470
s 2542
= 2472 2543
imp 2544 89
all 2545
imp 2546 89
+ 2543 1
= 2548 5
imp 2549 89
all 2550
imp 2551 89
imp 2552 2485
imp 2547 2553
+ 0 556
s 2555
spec 2501 2556 2503
spec 2554 2528 2557
= 2502 2556
= 2455 1
imp 2560 2485
spec 110 2502 647
spec 2561 2556 2562
+ 51 278
+ 51 2564
= 1 2532
= 2532 1
+ 2564 51
+ 51 277
+ 2569 51
= 2570 1
+ 278 51
+ 51 2572
+ 277 51
+ 51 2574
= 2575 375
+ 1 277
= 881 2577
spec 15 278 647
spec 2578 51 2579
refl 2573
law 2581
subst 2576 2572 2564 2580 2582
+ 2569 1
+ 51 881
= 2584 2585
+ 444 1
+ 51 8
= 2587 2588
all 2589
spec 23 51 647
spec 2590 278 2591
spec 2586 51 2592
subst 2571 2573 2565 2583 2593
s 2564
= 1 2570
+ 2564 0
s 2597
+ 2569 0
s 2599
= 2600 193
add0 2564
law 2602
refl 2598
law 2604
subst 2601 2597 2564 2603 2605
addS 2564 0
law 2607
subst 2571 2598 2595 2606 2608
refl 2568
law 2610
subst 2596 2568 2595 2609 2611
= 2532 193
= 2531 1
+ 0 2564
spec 3 2564 647
= 2531 2
= 2454 1
= 1 2574
= 2574 1
+ 278 0
s 2621
+ 277 0
s 2623
= 2624 193
add0 278
law 2626
refl 2622
law 2628
subst 2625 2621 278 2627 2629
addS 278 0
law 2631
subst 2620 2622 556 2630 2632
refl 2572
law 2634
subst 2619 2572 556 2633 2635
subst 2618 2572 2564 2580 2636
refl 2555
law 2638
subst 2617 556 2564 2637 2639
subst 2614 2615 2564 2616 2640
refl 2556
law 2642
subst 2613 2555 2564 2641 2643
subst 2567 2595 2568 2612 2644
subst 2567 2568 2565 2594 2645
subst 2566 2556 2565 2646 2643
= 2455 193
refl 2502
law 2649
subst 2648 556 2564 2637 2650
subst 2560 2595 2568 2612 2651
subst 2560 2568 2565 2594 2652
subst 2560 2565 2556 2647 2653
mp 2559 2563 2654
mp 2541 2558 2655
* 462 5
+ 2657 2454
+ 2658 1
= 2659 2506
imp 2660 89
all 2661
imp 2662 89
= 2533 2658
imp 2664 89
all 2665
imp 2666 89
* 462 17
+ 2668 2470
= 2548 2669
imp 2670 89
all 2671
imp 2672 89
+ 2669 1
= 2674 5
imp 2675 89
all 2676
imp 2677 89
imp 2678 2552
imp 2673 2679
+ 0 2488
s 2681
+ 2682 1
= 2683 17
imp 2684 89
all 2685
imp 2686 89
= 2683 5
imp 2688 89
all 2689
imp 2690 89
imp 108 2691
imp 2687 2692
all 2693
* 462 1
+ 2695 556
spec 125 2556 647
spec 2694 2696 2697
spec 2680 2528 2698
+ 2454 1
= 2700 2454
imp 2701 89
all 2702
imp 2703 89
= 375 2657
imp 2705 89
all 2706
imp 2707 89
= 375 2668
imp 2709 89
all 2710
imp 2711 89
+ 2470 1
= 2713 5
imp 2714 89
all 2715
imp 2716 89
+ 2668 5
= 2548 2718
imp 2719 89
all 2720
imp 2721 89
imp 2717 2722
imp 2712 2723
* 462 112
= 375 2725
imp 2726 89
all 2727
imp 2728 89
+ 0 17
s 2730
+ 2731 1
+ 2725 5
= 2732 2733
imp 2734 89
all 2735
imp 2736 89
imp 108 2737
imp 2729 2738
all 2739
= 375 112
imp 2741 89
all 2742
imp 2743 89
= 2732 135
imp 2745 89
all 2746
imp 2747 89
imp 108 2748
imp 2744 2749
all 2750
all 2751
spec 550 0 647
spec 2752 2695 2753
spec 2740 556 2754
spec 2724 556 2755
= 375 462
imp 2757 89
all 2758
imp 2759 89
imp 383 2708
imp 2760 2761
spec 390 462 647
spec 2762 1 2763
spec 427 51 647
mp 2760 2764 2765
imp 1169 383
imp 97 2767
spec 210 0 647
spec 2768 1 2769
mp 97 2770 944
refl 0
law 2772
subst 191 0 1 647 2773
mp 191 647 2774
intro 2775
mp 1169 2771 2776
mp 383 2766 2777
mp 2708 2756 2778
spec 92 556 647
mp 2704 2779 2780
mp 2667 2699 2781
= 2696 2528
= 2658 1
imp 2784 2678
spec 110 2696 647
spec 2785 2528 2786
+ 1 278
+ 1 2788
+ 51 2789
= 1 2506
= 2506 1
* 375 375
* 444 444
= 2794 1
+ 375 2788
spec 2590 1 2591
spec 2589 2788 2797
* 51 375
* 1 375
+ 2799 2800
* 51 444
* 5 444
+ 2802 2803
= 2804 1
+ 375 2800
+ 444 2803
= 2807 2587
= 2803 1
+ 52 278
* 5 51
+ 2811 277
= 2812 2577
spec 53 1 647
refl 2810
law 2815
subst 2813 52 1 2814 2816
* 5 375
+ 2811 59
= 2818 2819
spec 73 51 2017
spec 2820 1 2821
subst 2809 2810 2788 2817 2822
refl 2806
law 2824
subst 2808 2800 2788 2823 2825
+ 1 2803
= 2804 2827
= 2802 1
+ 1241 55
* 51 5
+ 1241 2831
= 2832 1
+ 51 55
+ 51 2831
= 2835 375
spec 56 1 647
refl 2834
law 2838
subst 2836 55 1 2837 2839
+ 1 2831
= 2832 2841
refl 2830
law 2843
subst 2842 1241 51 1531 2844
subst 2833 2834 375 2840 2845
= 2799 2830
* 51 8
+ 2831 55
= 2848 2849
all 2850
spec 74 51 647
spec 2851 51 2852
spec 2847 1 2853
subst 2829 2830 375 2846 2854
refl 2801
law 2856
subst 2828 2799 375 2855 2857
subst 2805 2806 2796 2826 2858
* 444 1
+ 55 59
= 2860 2861
all 2862
spec 80 51 647
spec 2863 1 2864
spec 2862 375 2865
subst 2795 2801 2796 2859 2866
subst 2795 2796 2790 2798 2867
* 375 193
* 444 6
= 2870 2860
refl 2869
law 2872
subst 2871 193 375 1121 2873
* 1 6
= 2506 2875
refl 2528
law 2877
subst 2876 193 375 1121 2878
subst 2792 2869 2793 2874 2879
subst 2792 2793 2790 2868 2880
subst 2791 2528 2790 2881 2878
+ 1 1
+ 2883 2564
+ 5 5
+ 2885 2569
= 2886 1
+ 51 2788
+ 1 2888
+ 5 375
= 2890 2588
spec 34 1 647
spec 33 51 2892
spec 2891 2788 2893
+ 1 2564
+ 1 2895
+ 5 2569
+ 5 2897
= 2898 8
spec 2891 278 2893
refl 2896
law 2901
subst 2899 2895 2888 2900 2902
+ 2885 1
+ 5 8
= 2904 2905
spec 23 1 647
spec 22 1 2907
spec 2906 2564 2908
subst 2887 2896 2889 2903 2909
subst 2887 2889 2790 2894 2910
+ 2883 556
+ 2885 2454
= 2913 2904
refl 2912
law 2915
subst 2914 556 2564 2637 2916
+ 1 2454
= 2658 2918
= 2657 1
+ 51 51
* 2921 1
* 2921 5
= 2923 1
+ 55 55
+ 2831 2831
= 2926 1
+ 1 55
+ 5 2831
= 2929 8
refl 2928
law 2931
subst 2930 55 1 2837 2932
= 2926 2841
refl 2925
law 2935
subst 2934 55 1 2837 2936
subst 2927 2928 2883 2933 2937
= 2922 2925
spec 2863 51 2864
spec 2939 1 2940
subst 2924 2925 2883 2938 2941
= 2657 64
= 1 2921
= 2921 1
s 685
= 2946 193
refl 2946
law 2948
subst 2947 685 51 687 2949
addS 51 0
law 2951
subst 2945 2946 462 2950 2952
refl 2921
law 2954
subst 2944 2921 462 2953 2955
refl 2695
law 2957
subst 2943 462 2921 2956 2958
subst 2920 2922 2883 2942 2959
refl 2696
law 2961
subst 2919 2695 2883 2960 2962
subst 2784 2912 2884 2917 2963
subst 2784 2884 2790 2911 2964
subst 2784 2790 2528 2882 2965
mp 2783 2787 2966
mp 2663 2782 2967
mp 2537 2656 2968
mp 2515 2530 2969
= 169 112
imp 2971 89
all 2972
imp 2973 89
= 2521 148
imp 2975 89
all 2976
imp 2977 89
imp 186 2978
imp 2974 2979
= 1010 127
imp 2981 89
all 2982
imp 2983 89
* 1005 17
+ 2985 1
= 2986 300
imp 2987 89
all 2988
imp 2989 89
imp 108 2990
imp 2984 2991
all 2992
* 472 17
+ 2994 1
= 2995 148
imp 2996 89
all 2997
imp 2998 89
imp 108 2999
imp 477 3000
all 3001
all 3002
spec 157 193 647
spec 3003 5 3004
spec 2993 193 3005
spec 2980 5 3006
mp 454 3007 647
mp 454 3008 647
mp 2511 2970 3009
mp 2469 2505 3010
= 335 1
imp 3012 2481
spec 110 277 647
spec 3013 556 3014
mp 557 3015 647
mp 2465 3011 3016
mp 2460 2461 3017
intro 3018
dne 3019
intro 3020
imp 121 89
= 7 112
imp 3023 89
all 3024
imp 3025 89
imp 3022 3026
spec 538 5 647
spec 3027 1 3028
mp 200 3029 647
mp 454 3021 3030
mp 89 647 3031
intro 3032
= 2700 277
imp 3034 89
all 3035
imp 3036 89
spec 181 278 647
= 890 277
imp 3039 89
all 3040
imp 3041 89
= 2700 335
imp 3043 89
all 3044
imp 3045 89
= 2713 334
imp 3047 89
all 3048
imp 3049 89
imp 2481 2717
imp 3050 3051
+ 2488 1
= 3053 17
imp 3054 89
all 3055
imp 3056 89
= 3053 5
imp 3058 89
all 3059
imp 3060 89
imp 108 3061
imp 3057 3062
all 3063
spec 125 556 647
spec 3064 277 3065
spec 3052 278 3066
= 556 277
imp 2618 2717
spec 110 556 647
spec 3069 277 3070
= 1 335
refl 277
law 3073
subst 3072 277 556 647 3074
mp 3068 3071 3075
mp 3046 3067 3076
= 2477 69
imp 3078 89
all 3079
imp 3080 89
imp 121 3081
imp 117 3082
= 236 112
imp 3084 89
all 3085
imp 3086 89
+ 1292 1
= 3088 148
imp 3089 89
all 3090
imp 3091 89
imp 108 3092
imp 3087 3093
all 3094
all 3095
spec 157 5 647
spec 3096 1 3097
spec 155 5 3098
spec 3083 1 3099
mp 108 3100 647
mp 108 3101 647
mp 3042 3077 3102
mp 3037 3038 3103
intro 3104
dne 3105
mp 89 647 3106
intro 3107
mp 200 3033 3108
intro 3109
dne 3110
mp 89 647 3111
intro 3112
= 890 51
imp 3114 89
all 3115
imp 3116 89
= 463 334
imp 3118 89
all 3119
imp 3120 89
imp 2481 494
imp 3121 3122
spec 899 277 900
spec 3123 51 3124
spec 499 5 647
mp 555 3126 647
mp 889 3125 3127
= 277 51
spec 3013 51 3014
= 556 51
subst 927 1 0 647 947
s 681
= 3133 193
refl 3133
law 3135
subst 3134 681 0 697 3136
subst 3131 0 1 3132 3137
subst 3012 556 51 3138 647
mp 3129 3130 3139
mp 3117 3128 3140
mp 879 880 3141
mp 89 647 3142
intro 3143
mp 192 3113 3144
intro 3145
dne 3146
intro 3147
intro 3148
gen 3149
gen 3150
mp 561 2453 3151
intro 3152
+ 472 17
+ 3154 1
= 3155 135
imp 3156 89
all 3157
imp 3158 89
= 541 3154
imp 3160 89
all 3161
imp 3162 89
+ 231 112
s 3164
+ 3165 1
+ 520 112
= 3166 3167
imp 3168 89
all 3169
imp 3170 89
+ 3167 1
= 3172 5
imp 3173 89
all 3174
imp 3175 89
= 3166 5
imp 3177 89
all 3178
imp 3179 89
imp 3176 3180
imp 3171 3181
+ 249 127
s 3183
+ 3184 1
= 3185 17
imp 3186 89
all 3187
imp 3188 89
= 3185 5
imp 3190 89
all 3191
imp 3192 89
imp 108 3193
imp 3189 3194
all 3195
+ 1005 5
s 135
spec 125 3198 647
spec 3196 3197 3199
spec 3182 25 3200
= 3198 3197
= 540 1
imp 3203 3180
spec 110 3198 647
spec 3204 3197 3205
= 1 3154
s 128
= 473 3208
spec 11 112 647
spec 3209 5 3210
refl 3197
law 3212
subst 3207 3197 3198 3211 3213
mp 3202 3206 3214
mp 3163 3201 3215
= 521 127
imp 3217 89
all 3218
imp 3219 89
= 3172 237
imp 3221 89
all 3222
imp 3223 89
imp 121 3224
imp 3220 3225
+ 400 17
+ 3227 1
= 3228 255
imp 3229 89
all 3230
imp 3231 89
imp 108 3232
imp 405 3233
all 3234
= 2305 112
imp 3236 89
all 3237
imp 3238 89
+ 2304 17
+ 3240 1
= 3241 135
imp 3242 89
all 3243
imp 3244 89
imp 108 3245
imp 3239 3246
all 3247
all 3248
spec 144 1005 647
spec 3249 17 3250
spec 3235 5 3251
spec 3226 1 3252
mp 477 3253 647
mp 108 3254 647
mp 3159 3216 3255
intro 3256
intro 3257
gen 3258
gen 3259
gen 3260
gen 3261
mp 551 3153 3262
intro 3263
imp 927 89
spec 209 5 938
= 8 112
imp 3267 89
all 3268
imp 3269 89
imp 3022 3270
spec 206 5 647
spec 3271 1 3272
mp 200 3273 647
mp 204 3266 3274
= 17 1
imp 3276 121
spec 110 5 647
spec 3277 1 3278
subst 927 1 5 647 947
mp 104 3279 3280
mp 108 647 3281
intro 3282
mp 3265 3275 3283
intro 3284
gen 3285
gen 3286
mp 539 3264 3287
intro 3288
= 463 233
imp 3290 89
all 3291
imp 3292 89
= 127 0
= 7 247
imp 3295 89
all 3296
imp 3297 89
subst 1156 127 0 647 1550
= 0 231
imp 3300 89
= 2 249
imp 3302 89
all 3303
imp 3304 89
spec 2768 231 2769
spec 97 231 647
mp 3305 3306 3307
subst 191 0 231 647 2773
mp 1133 647 3309
intro 3310
mp 3301 3308 3311
subst 3298 0 127 3299 3312
intro 3313
mp 3294 3314 1155
intro 3315
= 353 51
+ 567 1
= 3318 51
imp 3319 89
all 3320
imp 3321 89
= 463 567
imp 3323 89
all 3324
imp 3325 89
= 463 1220
imp 3327 89
all 3328
imp 3329 89
+ 1220 1
= 3331 5
imp 3332 89
all 3333
imp 3334 89
imp 3335 494
imp 3330 3336
spec 899 351 900
spec 3337 51 3338
spec 499 350 647
mp 3293 3340 647
mp 3326 3339 3341
= 3318 567
imp 3343 89
all 3344
imp 3345 89
= 3331 1220
imp 3347 89
all 3348
imp 3349 89
imp 3335 3335
imp 3350 3351
+ 2317 1
= 3353 17
imp 3354 89
all 3355
imp 3356 89
= 3353 5
imp 3358 89
all 3359
imp 3360 89
imp 108 3361
imp 3357 3362
all 3363
spec 125 351 647
spec 3364 351 3365
spec 3352 51 3366
= 351 351
imp 672 3335
spec 110 351 647
spec 3369 351 3370
mp 3368 3371 843
mp 3346 3367 3372
+ 570 1
= 3374 51
imp 3375 89
all 3376
imp 3377 89
= 3318 570
imp 3379 89
all 3380
imp 3381 89
= 3331 1221
imp 3383 89
all 3384
imp 3385 89
+ 1221 1
= 3387 5
imp 3388 89
all 3389
imp 3390 89
imp 3391 3335
imp 3386 3392
spec 3364 353 3365
spec 3393 51 3394
= 353 353
spec 3380 352 647
refl 353
law 3398
mp 3396 3397 3399
intro 3400
mp 3382 3395 3401
imp 673 3391
spec 110 353 647
spec 3403 51 3404
mp 3317 3405 647
mp 3378 3402 3406
mp 3322 3373 3407
mp 3322 3342 3408
mp 879 880 3409
intro 3410
dne 3411
intro 3412
* 1 568
+ 51 3414
= 3415 51
+ 51 2146
= 3417 1
= 3417 375
* 0 282
= 2146 1
+ 64 277
+ 64 3422
+ 278 3423
* 0 3424
spec 49 3424 647
= 2146 48
= 568 1
* 13 13
= 1440 1
+ 278 64
+ 3431 3422
+ 1442 1
+ 277 1881
= 3433 3434
+ 335 5
+ 3436 1
+ 335 8
= 3437 3438
all 3439
spec 23 278 647
spec 3440 64 3441
spec 3435 3422 3442
* 1 13
* 5 13
+ 3444 3445
= 1457 1
+ 3431 3445
= 1459 3433
= 1456 1
+ 59 277
+ 1 335
= 1462 3452
refl 3451
law 3454
subst 3453 59 64 1930 3455
spec 1488 1 1489
spec 72 5 3457
subst 3450 3451 3422 3456 3458
refl 3448
law 3460
subst 3449 3445 3422 3459 3461
+ 1 1456
= 1457 3463
* 5 8
+ 277 59
= 3465 3466
spec 73 1 2017
spec 3467 5 3468
refl 3446
law 3470
subst 3464 3444 3431 3469 3471
subst 3447 3448 3432 3462 3472
* 268 1
+ 59 70
= 3474 3475
spec 80 1 647
spec 79 5 3477
spec 3476 13 3478
subst 3430 3446 3432 3473 3479
subst 3430 3432 3424 3443 3480
* 13 8
= 1508 3474
spec 1045 1 1046
refl 3482
law 3485
subst 3483 8 13 3484 3486
= 568 1604
subst 3488 8 13 3484 1178
subst 3428 3482 3429 3487 3489
subst 3428 3429 3424 3481 3490
refl 3420
law 3492
subst 3427 282 3424 3491 3493
subst 3421 3425 0 3426 3494
+ 51 3420
refl 3496
law 3497
subst 3419 3420 0 3495 3498
subst 3418 685 51 687 3499
subst 3416 0 231 1563 3500
subst 673 355 51 3501 647
mp 3317 3413 3502
intro 3503
mp 1134 3316 3504
intro 3505
= 295 0
= 446 231
imp 3508 89
all 3509
imp 3510 89
= 463 255
imp 3512 89
all 3513
imp 3514 89
imp 3511 3515
imp 3507 3516
spec 470 112 647
spec 3517 17 3518
mp 333 3519 647
mp 507 3520 647
mp 3293 3506 3521
intro 3522
intro 3523
intro 3524
intro 3525
intro 3526
gen 3527
gen 3528
gen 3529
gen 3530
gen 3531
gen 3532
mp 536 3289 3533
intro 3534
spec 3369 51 3370
mp 670 3536 647
mp 3322 3342 3537
mp 879 880 3538
intro 3539
dne 3540
intro 3541
mp 670 3542 855
intro 3543
mp 3293 3544 3521
intro 3545
intro 3546
intro 3547
intro 3548
intro 3549
intro 3550
gen 3551
gen 3552
gen 3553
gen 3554
gen 3555
gen 3556
mp 519 3535 3557
intro 3558
s 1241
+ 3560 1
= 3561 277
imp 3562 89
all 3563
imp 3564 89
= 463 3560
imp 3566 89
all 3567
imp 3568 89
= 3561 5
imp 3570 89
all 3571
imp 3572 89
imp 3573 494
imp 3569 3574
spec 899 3560 900
spec 3575 278 3576
= 462 3560
= 462 1
imp 3579 494
spec 110 462 647
spec 3580 3560 3581
= 1 3560
= 3560 1
= 3560 193
refl 3560
law 3586
subst 3585 1241 51 1531 3587
subst 3584 462 2921 2956 3588
subst 3583 3560 2921 3589 3587
subst 3579 2921 3560 3590 2956
mp 3578 3582 3591
mp 3569 3577 3592
= 881 277
imp 3594 89
all 3595
imp 3596 89
= 3561 335
imp 3598 89
all 3599
imp 3600 89
imp 894 3573
imp 3601 3602
= 3561 17
imp 3604 89
all 3605
imp 3606 89
imp 108 3573
imp 3607 3608
all 3609
spec 125 3560 647
spec 3610 278 3611
spec 3603 278 3612
= 375 51
imp 3614 89
all 3615
imp 3616 89
= 3561 69
imp 3618 89
all 3619
imp 3620 89
imp 383 3621
imp 3617 3622
imp 555 3623
= 463 112
imp 3625 89
all 3626
imp 3627 89
* 51 17
s 3629
+ 3630 1
= 3631 148
imp 3632 89
all 3633
imp 3634 89
imp 108 3635
imp 379 3636
imp 3628 3637
all 3638
all 3639
spec 489 51 647
spec 3640 1 3641
spec 3639 51 3642
spec 3624 1 3643
mp 494 3644 647
spec 427 0 647
mp 3617 3645 3646
imp 494 383
imp 2760 3648
imp 108 383
imp 379 3650
all 3651
spec 125 51 647
spec 3652 462 3653
spec 3649 1 3654
spec 102 51 647
mp 2760 3655 3656
mp 494 3657 647
mp 383 3647 3658
mp 3565 3613 3659
= 278 278
spec 907 278 908
mp 3661 3662 952
mp 3597 3660 3663
mp 3565 3593 3664
intro 3665
gen 3666
mp 500 3559 3667
intro 3668
= 479 2994
imp 3670 89
all 3671
imp 3672 89
* 231 112
s 3674
+ 3675 1
* 520 112
= 3676 3677
imp 3678 89
all 3679
imp 3680 89
+ 3677 1
= 3682 5
imp 3683 89
all 3684
imp 3685 89
= 3676 5
imp 3687 89
all 3688
imp 3689 89
imp 3686 3690
imp 3681 3691
* 249 127
s 3693
+ 3694 1
= 3695 17
imp 3696 89
all 3697
imp 3698 89
= 3695 5
imp 3700 89
all 3701
imp 3702 89
imp 108 3703
imp 3699 3704
all 3705
* 1005 5
s 148
spec 125 3708 647
spec 3706 3707 3709
spec 3692 70 3710
+ 146 51
+ 3712 1
= 3713 2994
imp 3714 89
all 3715
imp 3716 89
= 479 3712
imp 3718 89
all 3719
imp 3720 89
+ 3674 51
= 3676 3722
imp 3723 89
all 3724
imp 3725 89
+ 3722 1
= 3727 5
imp 3728 89
all 3729
imp 3730 89
imp 3731 3690
imp 3726 3732
+ 148 51
spec 3706 3734 3709
spec 3733 3707 3735
= 3708 3734
= 478 1
imp 3738 3690
spec 110 3708 647
spec 3739 3734 3740
+ 51 1775
= 1 3712
= 3712 1
+ 1775 51
+ 1885 1
+ 1 1885
= 3746 3747
spec 15 1775 647
spec 3748 51 3749
= 3712 1021
spec 782 5 783
refl 3734
law 3753
subst 3751 148 1775 3752 3754
subst 3744 3745 3742 3750 3755
subst 3743 3734 3742 3756 3754
s 1775
+ 1885 51
= 1 3759
= 3759 1
+ 1775 0
s 3762
+ 1885 0
s 3764
= 3765 193
add0 1775
law 3767
refl 3763
law 3769
subst 3766 3762 1775 3768 3770
addS 1775 0
law 3772
subst 3761 3763 3758 3771 3773
refl 3745
law 3775
subst 3760 3745 3758 3774 3776
= 478 193
refl 3708
law 3779
subst 3778 148 1775 3752 3780
subst 3738 3758 3745 3777 3781
subst 3738 3745 3742 3750 3782
subst 3738 3742 3734 3757 3783
mp 3737 3741 3784
mp 3721 3736 3785
+ 146 17
+ 3787 1
= 3788 2994
imp 3789 89
all 3790
imp 3791 89
= 3713 3787
imp 3793 89
all 3794
imp 3795 89
+ 3674 112
= 3727 3797
imp 3798 89
all 3799
imp 3800 89
+ 3797 1
= 3802 5
imp 3803 89
all 3804
imp 3805 89
imp 3806 3731
imp 3801 3807
+ 3693 51
+ 3809 1
= 3810 17
imp 3811 89
all 3812
imp 3813 89
= 3810 5
imp 3815 89
all 3816
imp 3817 89
imp 108 3818
imp 3814 3819
all 3820
+ 148 5
spec 125 3734 647
spec 3821 3822 3823
spec 3808 3707 3824
= 147 146
imp 3826 89
all 3827
imp 3828 89
+ 3674 1
= 3830 3674
imp 3831 89
all 3832
imp 3833 89
+ 3674 5
= 3727 3835
imp 3836 89
all 3837
imp 3838 89
imp 383 3839
imp 3834 3840
+ 3693 1
= 3842 3693
imp 3843 89
all 3844
imp 3845 89
+ 3693 17
+ 3847 1
+ 3693 5
= 3848 3849
imp 3850 89
all 3851
imp 3852 89
imp 108 3853
imp 3846 3854
all 3855
* 247 231
+ 3857 1
= 3858 112
imp 3859 89
all 3860
imp 3861 89
+ 3857 17
+ 3863 1
= 3864 135
imp 3865 89
all 3866
imp 3867 89
imp 108 3868
imp 3862 3869
all 3870
all 3871
spec 144 148 647
spec 3872 148 3873
spec 3856 51 3874
spec 3841 5 3875
spec 92 148 647
mp 3829 3876 3877
mp 379 3878 647
mp 3796 3825 3879
= 3822 3707
= 3787 1
imp 3882 3806
spec 110 3822 647
spec 3883 3707 3884
+ 5 1775
= 1 2994
= 2994 1
* 501 5
* 574 17
= 3890 1
+ 2831 148
+ 3629 146
= 3893 1
+ 5 148
+ 17 146
= 3896 25
refl 3895
law 3898
subst 3897 148 1775 3752 3899
+ 1 146
= 3893 3901
spec 56 5 647
refl 3892
law 3904
subst 3902 2831 5 3903 3905
subst 3894 3895 3886 3900 3906
* 574 1
+ 55 295
= 3908 3909
spec 2863 112 2864
spec 3910 5 3911
subst 3891 3892 3886 3907 3912
= 2994 1417
= 472 1
spec 834 51 835
= 1 1022
= 1022 1
+ 112 0
s 3919
+ 127 0
s 3921
= 3922 193
add0 112
law 3924
refl 3920
law 3926
subst 3923 3919 112 3925 3927
addS 112 0
law 3929
subst 3918 3920 1005 3928 3930
refl 1003
law 3932
subst 3917 1003 1005 3931 3933
subst 3915 1003 501 3916 3934
refl 3707
law 3936
subst 3914 1005 501 3935 3937
subst 3888 3889 3886 3913 3938
subst 3887 3707 3886 3939 3937
+ 1775 5
spec 3748 5 3749
= 3787 42
refl 3822
law 3944
subst 3943 148 1775 3752 3945
subst 3882 3941 3886 3942 3946
subst 3882 3886 3707 3940 3947
mp 3881 3885 3948
mp 3792 3880 3949
mp 3717 3786 3950
mp 3673 3711 3951
= 3682 300
imp 3953 89
all 3954
imp 3955 89
imp 121 3956
imp 3220 3957
* 400 17
+ 3959 1
= 3960 294
imp 3961 89
all 3962
imp 3963 89
imp 108 3964
imp 405 3965
all 3966
* 2304 17
+ 3968 1
= 3969 148
imp 3970 89
all 3971
imp 3972 89
imp 108 3973
imp 3239 3974
all 3975
all 3976
spec 157 1005 647
spec 3977 17 3978
spec 3967 5 3979
spec 3958 1 3980
mp 477 3981 647
mp 108 3982 647
mp 2999 3952 3983
intro 3984
intro 3985
intro 3986
gen 3987
gen 3988
gen 3989
gen 3990
mp 490 3669 3991
intro 3992
= 446 18
imp 3994 89
all 3995
imp 3996 89
= 463 445
imp 3998 89
all 3999
imp 4000 89
+ 51 17
s 4002
= 463 4003
imp 4004 89
all 4005
imp 4006 89
+ 4003 1
= 4008 5
imp 4009 89
all 4010
imp 4011 89
imp 4012 494
imp 4007 4013
s 375
spec 899 4015 900
spec 4014 8 4016
= 462 4015
spec 3580 4015 3581
= 1 2946
= 2946 1
subst 4021 462 2921 2956 2950
subst 4020 2946 2921 4022 2949
subst 3579 2921 2946 4023 2956
subst 4018 0 1 3132 4024
mp 4018 4019 4025
mp 4001 4017 4026
= 25 18
imp 4028 89
all 4029
imp 4030 89
= 4008 112
imp 4032 89
all 4033
imp 4034 89
imp 121 4012
imp 4035 4036
= 503 17
imp 4038 89
all 4039
imp 4040 89
= 503 5
imp 4042 89
all 4043
imp 4044 89
imp 108 4045
imp 4041 4046
all 4047
spec 125 4015 647
spec 4048 5 4049
spec 4037 8 4050
mp 450 4051 647
= 5 8
spec 3277 8 3278
= 17 25
= 1 1051
refl 1049
law 4057
subst 4056 1049 5 1055 4058
subst 4055 0 1 3132 4059
mp 4053 4054 4060
mp 4031 4052 4061
mp 3997 4027 4062
intro 4063
= 70 0
imp 3026 191
imp 4065 4066
spec 460 5 647
spec 4067 1 4068
mp 276 4069 647
mp 454 4070 647
mp 191 4064 4071
intro 4072
= 446 112
imp 4074 89
all 4075
imp 4076 89
imp 4077 3026
spec 456 5 647
spec 4078 1 4079
mp 450 4080 647
mp 454 4073 4081
intro 4082
intro 4083
gen 4084
gen 4085
mp 471 3993 4086
intro 4087
imp 366 89
= 64 0
spec 369 1 647
spec 368 5 4091
= 1248 1
= 1 69
refl 59
law 4095
subst 4094 59 64 1930 4096
subst 4093 59 0 647 4097
mp 4090 4092 4098
= 0 5
spec 1170 5 1171
= 375 168
imp 4102 89
all 4103
imp 4104 89
imp 186 383
imp 4105 4106
spec 3652 193 3653
spec 4107 5 4108
imp 97 427
spec 175 0 647
spec 4110 1 4111
mp 97 4112 944
mp 427 4109 4113
mp 454 4114 647
mp 379 4101 4115
= 1 17
refl 5
law 4118
subst 4117 5 0 647 4119
mp 4100 4116 4120
intro 4121
mp 4089 4099 4122
intro 4123
intro 4124
gen 4125
gen 4126
mp 461 4088 4127
intro 4128
= 7 445
imp 4130 89
all 4131
imp 4132 89
= 169 4003
imp 4134 89
all 4135
imp 4136 89
imp 4012 186
imp 4137 4138
= 1010 17
imp 4140 89
all 4141
imp 4142 89
imp 108 1014
imp 4143 4144
all 4145
spec 125 193 647
spec 4146 4015 4147
spec 4139 5 4148
= 8 444
imp 4150 89
all 4151
imp 4152 89
spec 175 1 647
spec 174 375 4154
= 1021 375
spec 4151 51 647
mp 4156 4157 1104
intro 4158
mp 4153 4155 4159
mp 4133 4149 4160
mp 450 4161 647
intro 4162
gen 4163
gen 4164
mp 457 4129 4165
intro 4166
= 351 355
= 0 355
= 375 572
imp 4170 89
all 4171
imp 4172 89
spec 1170 355 1171
imp 383 383
imp 3617 4175
spec 3652 51 3653
spec 4176 355 4177
= 51 51
imp 925 383
spec 110 51 647
spec 4180 51 4181
refl 51
law 4183
mp 4179 4182 4184
mp 3617 4178 4185
s 571
+ 4187 1
= 4188 572
imp 4189 89
all 4190
imp 4191 89
= 375 4187
imp 4193 89
all 4194
imp 4195 89
s 1204
= 375 4197
imp 4198 89
all 4199
imp 4200 89
+ 4197 1
= 4202 5
imp 4203 89
all 4204
imp 4205 89
imp 4206 383
imp 4201 4207
s 354
spec 3652 4209 3653
spec 4208 355 4210
spec 427 354 647
mp 4196 4211 4212
= 4209 355
= 4187 1
imp 4215 4206
spec 110 4209 647
spec 4216 355 4217
* 1 2203
* 1 1232
+ 4220 1233
+ 4220 4221
+ 4219 4222
+ 51 4223
= 1 572
= 572 375
= 571 1
* 231 3424
* 249 1251
= 4229 1
* 231 3423
+ 709 4231
* 249 277
* 249 1250
+ 4233 4234
= 4235 1
+ 4219 4231
* 5 249
* 5 4238
+ 4239 4234
+ 4239 1
= 4240 4241
= 4234 1
* 231 64
* 231 3422
+ 4244 4245
* 249 1248
* 249 1249
+ 4247 4248
= 4249 1
+ 4220 4245
* 5 1263
+ 4252 4248
+ 4252 1
= 4253 4254
= 4248 1
+ 4244 1255
+ 4247 1258
= 4258 1
+ 4220 1255
+ 4252 1258
= 4261 4254
refl 4260
law 4263
subst 4262 1255 1233 1427 4264
+ 1 1258
= 4258 4266
= 4247 1
* 1 294
* 5 314
= 4270 59
refl 4269
law 4272
subst 4271 294 1232 1360 4273
* 2203 5
* 4238 1
* 5 694
= 4276 4277
spec 85 231 1819
spec 4278 5 4279
* 301 5
* 2214 17
= 4282 1417
spec 1147 1 1148
refl 4281
law 4285
subst 4283 301 2203 4284 4286
= 1 4282
* 2214 1
* 249 59
= 4289 4290
spec 1326 1 1327
spec 4291 5 4292
subst 4288 4281 4244 4293 4286
subst 4268 4281 4275 4287 4294
subst 4268 4275 4269 4280 4295
subst 4268 4269 4220 4274 4296
refl 4257
law 4298
subst 4267 4244 4220 4297 4299
subst 4259 4260 4221 4265 4300
* 249 1881
+ 4247 694
= 4302 4303
spec 1385 64 1386
spec 4304 277 4305
subst 4256 4257 4221 4301 4306
refl 4251
law 4308
subst 4255 4245 4221 4307 4309
+ 1 4248
= 4249 4311
refl 4246
law 4313
subst 4312 4244 4220 4297 4314
subst 4250 4251 4222 4310 4315
spec 4304 3422 4305
subst 4243 4246 4222 4316 4317
refl 4237
law 4319
subst 4242 4231 4222 4318 4320
+ 1 4234
= 4235 4322
= 4233 1
* 1 301
* 5 2214
= 4326 59
refl 4325
law 4328
subst 4327 301 2203 4284 4329
* 2203 1
spec 4278 1 4279
* 301 1
* 2214 5
= 4334 64
refl 4333
law 4336
subst 4335 301 2203 4284 4337
= 1 4334
spec 4291 1 4292
subst 4339 4333 709 4340 4337
subst 4324 4333 4331 4338 4341
subst 4324 4331 4325 4332 4342
subst 4324 4325 4219 4330 4343
refl 4232
law 4345
subst 4323 709 4219 4344 4346
subst 4236 4237 4223 4321 4347
* 249 881
+ 4233 694
= 4349 4350
spec 1385 278 1386
spec 4351 3423 4352
subst 4230 4232 4223 4348 4353
= 571 694
refl 354
law 4356
subst 4355 282 3424 3491 4357
subst 4227 4228 4223 4354 4358
refl 355
law 4360
subst 4226 354 4223 4359 4361
subst 4225 355 4224 4362 4361
+ 4223 51
+ 4252 1264
+ 4252 4365
+ 4239 4366
+ 4367 51
= 4368 1
+ 51 4222
+ 4219 4370
+ 4239 375
+ 51 4241
= 4372 4373
* 17 247
* 17 4375
+ 4376 8
+ 4376 1
+ 5 4378
= 4377 4379
all 4380
spec 34 4219 647
spec 4381 51 4382
spec 4374 4222 4383
+ 4222 51
+ 4219 4385
+ 4366 51
+ 4239 4387
= 4388 4241
= 4387 1
+ 51 4221
+ 4220 4391
+ 4252 375
+ 51 4254
= 4393 4394
* 112 247
* 17 4396
+ 4397 8
+ 4397 1
+ 5 4399
= 4398 4400
all 4401
spec 34 4220 647
spec 4402 51 4403
spec 4395 4221 4404
+ 4221 51
+ 4220 4406
+ 4365 51
+ 4252 4408
= 4409 4254
= 4408 1
+ 51 1233
+ 4220 4412
spec 4395 1233 4404
+ 1233 51
+ 4220 4415
+ 1264 51
+ 4252 4417
= 4418 4254
+ 1 1264
= 1266 4420
spec 15 1233 647
spec 4421 51 4422
refl 4416
law 4424
subst 4419 4415 4412 4423 4425
+ 4365 1
+ 4252 1266
= 4427 4428
+ 4397 5
+ 4430 1
= 4431 4398
all 4432
spec 23 4220 647
spec 4433 1233 4434
spec 4429 51 4435
subst 4411 4416 4413 4426 4436
subst 4411 4413 4391 4414 4437
refl 4407
law 4439
subst 4410 4406 4391 4438 4440
+ 4366 1
+ 4252 4427
= 4442 4443
spec 4433 4221 4434
spec 4444 51 4445
subst 4390 4407 4392 4441 4446
subst 4390 4392 4370 4405 4447
refl 4386
law 4449
subst 4389 4385 4370 4448 4450
+ 4367 1
+ 4239 4442
= 4452 4453
+ 4376 5
+ 4455 1
= 4456 4377
all 4457
spec 23 4219 647
spec 4458 4222 4459
spec 4454 51 4460
subst 4369 4386 4371 4451 4461
subst 4369 4371 4224 4384 4462
s 4223
= 1 4368
+ 4223 0
s 4466
+ 4367 0
s 4468
= 4469 193
add0 4223
law 4471
refl 4467
law 4473
subst 4470 4466 4223 4472 4474
addS 4223 0
law 4476
subst 4369 4467 4464 4475 4477
refl 4364
law 4479
subst 4465 4364 4464 4478 4480
= 4187 193
refl 4209
law 4483
subst 4482 354 4223 4359 4484
subst 4215 4464 4364 4481 4485
subst 4215 4364 4224 4463 4486
subst 4215 4224 355 4363 4487
mp 4214 4218 4488
mp 4192 4213 4489
mp 4173 4186 4490
mp 4173 4174 4491
= 278 572
subst 4493 350 0 647 647
= 1 681
refl 681
law 4496
subst 4495 681 0 697 4497
subst 1168 681 355 4494 4498
mp 4169 4492 4499
intro 4500
dne 4501
intro 4502
+ 567 3414
= 567 4504
+ 351 3420
= 1 2147
= 2147 1
+ 714 3420
= 2155 730
refl 4509
law 4511
subst 4510 3420 0 3495 4512
+ 1 2146
= 2147 4514
refl 4506
law 4516
subst 4515 351 714 846 4517
subst 4508 4509 720 4513 4518
subst 4508 720 714 722 4519
subst 4507 4506 714 4520 4517
subst 672 714 4506 4521 846
subst 4505 0 127 3299 4522
subst 672 353 355 647 4523
mp 4168 4503 4524
intro 4525
= 694 0
= 8 247
imp 4528 89
all 4529
imp 4530 89
imp 4531 191
imp 4527 4532
spec 422 231 647
spec 4533 127 4534
mp 399 4535 647
mp 432 4536 647
mp 3294 4526 4537
intro 4538
intro 4539
intro 4540
intro 4541
intro 4542
intro 4543
gen 4544
gen 4545
gen 4546
gen 4547
gen 4548
gen 4549
mp 443 4167 4550
intro 4551
gen 4113
mp 428 4552 4553
intro 4554
= 375 0
imp 4556 89
all 4557
imp 4558 89
spec 181 0 647
spec 3652 1 3653
spec 3651 0 4561
mp 383 4562 2777
spec 110 1 647
spec 109 0 4564
subst 108 5 0 647 647
mp 929 931 4566
mp 97 4567 944
mp 191 4565 4568
mp 929 4563 4569
mp 4559 4560 4570
intro 4571
dne 4572
intro 4573
= 17 0
imp 192 4575
imp 4065 4576
spec 369 5 647
spec 4577 1 4578
mp 276 4579 647
mp 192 4580 647
mp 366 4574 4581
mp 191 647 4582
intro 4583
mp 191 647 647
intro 4585
mp 192 4584 4586
intro 4587
dne 4588
intro 4589
intro 4590
gen 4591
gen 4592
mp 423 4555 4593
intro 4594
= 375 567
imp 4596 89
all 4597
imp 4598 89
= 375 231
imp 4600 89
all 4601
imp 4602 89
= 375 569
imp 4604 89
all 4605
imp 4606 89
= 463 462
imp 4608 89
all 4609
imp 4610 89
imp 494 494
imp 4611 4612
spec 899 462 900
spec 4613 51 4614
spec 92 462 647
mp 4611 4615 4616
+ 2921 1
= 4618 51
imp 4619 89
all 4620
imp 4621 89
= 463 2921
imp 4623 89
all 4624
imp 4625 89
= 4618 5
imp 4627 89
all 4628
imp 4629 89
imp 4630 494
imp 4626 4631
spec 899 2921 900
spec 4632 51 4633
= 462 2921
spec 3580 2921 3581
mp 4635 4636 2956
mp 4626 4634 4637
= 4618 570
imp 4639 89
all 4640
imp 4641 89
= 4618 1221
imp 4643 89
all 4644
imp 4645 89
imp 3391 4630
imp 4646 4647
= 4618 17
imp 4649 89
all 4650
imp 4651 89
imp 108 4630
imp 4652 4653
all 4654
spec 125 2921 647
spec 4655 353 4656
spec 4648 51 4657
= 375 1220
imp 4659 89
all 4660
imp 4661 89
+ 1220 5
= 4618 4663
imp 4664 89
all 4665
imp 4666 89
imp 383 4667
imp 4662 4668
= 375 2317
imp 4670 89
all 4671
imp 4672 89
+ 4002 1
+ 2317 5
= 4674 4675
imp 4676 89
all 4677
imp 4678 89
imp 108 4679
imp 4673 4680
all 4681
= 4674 135
imp 4683 89
all 4684
imp 4685 89
imp 108 4686
imp 2744 4687
all 4688
all 4689
spec 144 51 647
spec 4690 351 4691
spec 4682 51 4692
spec 4669 352 4693
mp 4599 4694 647
mp 4607 4695 647
mp 4642 4658 4696
mp 3378 4697 3406
mp 4622 4638 4698
mp 879 4617 4699
mp 879 880 4700
intro 4701
dne 4702
intro 4703
= 375 249
imp 4705 89
all 4706
imp 4707 89
= 375 2214
imp 4709 89
all 4710
imp 4711 89
imp 383 4712
imp 4708 4713
spec 390 127 647
spec 4714 282 4715
mp 4603 4716 647
mp 1167 4717 647
mp 4607 4704 4718
intro 4719
= 375 400
imp 4721 89
all 4722
imp 4723 89
= 375 2304
imp 4725 89
all 4726
imp 4727 89
= 2305 5
imp 4729 89
all 4730
imp 4731 89
imp 4732 383
imp 4728 4733
spec 3652 520 3653
spec 4734 127 4735
spec 4110 231 4111
mp 3305 4737 3307
mp 4724 4736 4738
mp 405 4739 647
mp 4603 4720 4740
intro 4741
mp 1167 4742 1174
intro 4743
spec 396 350 647
mp 407 4745 647
mp 4599 4744 4746
intro 4747
dne 4748
intro 4749
mp 3317 4750 3502
intro 4751
= 249 0
imp 4732 4753
imp 4527 4754
spec 373 231 647
spec 4755 127 4756
mp 399 4757 647
mp 405 4758 647
mp 1133 4752 4759
intro 4760
intro 4761
intro 4762
intro 4763
intro 4764
intro 4765
gen 4766
gen 4767
gen 4768
gen 4769
gen 4770
gen 4771
mp 419 4595 4772
intro 4773
spec 390 1 647
spec 389 1 4775
mp 383 4776 2777
mp 383 4777 2777
intro 4778
gen 4779
mp 397 4774 4780
intro 4781
+ 1241 1
= 4783 69
imp 4784 89
all 4785
imp 4786 89
= 375 1241
imp 4788 89
all 4789
imp 4790 89
= 4783 5
imp 4792 89
all 4793
imp 4794 89
imp 4795 383
imp 4791 4796
spec 3652 1241 3653
spec 4797 59 4798
= 51 1241
spec 4180 1241 4181
= 1 1241
refl 1241
law 4803
subst 4802 1241 51 1531 4804
mp 4800 4801 4805
mp 4791 4799 4806
= 4783 148
imp 4808 89
all 4809
imp 4810 89
imp 383 4811
imp 2744 4812
= 375 127
imp 4814 89
all 4815
imp 4816 89
+ 3629 1
= 4818 300
imp 4819 89
all 4820
imp 4821 89
imp 108 4822
imp 4817 4823
all 4824
= 4818 148
imp 4826 89
all 4827
imp 4828 89
imp 108 4829
imp 2744 4830
all 4831
all 4832
spec 157 51 647
spec 4833 5 4834
spec 4825 51 4835
spec 4813 1 4836
mp 379 4837 647
mp 383 4838 647
mp 4787 4807 4839
intro 4840
intro 4841
gen 4842
gen 4843
mp 391 4782 4844
intro 4845
spec 1170 1 1171
= 375 1005
imp 4848 89
all 4849
imp 4850 89
imp 1014 383
imp 4851 4852
spec 3652 6 3653
spec 4853 1 4854
= 2 17
imp 4856 89
all 4857
imp 4858 89
spec 4110 5 4111
spec 97 5 647
mp 4859 4860 4861
mp 4105 4855 4862
mp 186 4863 647
mp 383 4847 4864
mp 1168 4865 3132
intro 4866
mp 192 4580 4867
intro 4868
intro 4869
gen 4870
gen 4871
mp 374 4846 4872
intro 4873
spec 198 1 647
mp 192 4875 647
* 0 193
= 220 4877
* 112 193
= 4879 4877
= 112 0
imp 4880 4881
* 127 193
= 4883 221
= 127 5
imp 4884 4885
all 4886
spec 229 17 647
spec 4887 0 4888
spec 4882 1 4889
mp 4878 4890 647
intro 4891
* 112 6
= 4893 1
= 332 1
* 0 6
= 1 4896
spec 49 193 647
refl 4877
law 4899
subst 4897 4877 0 4898 4900
subst 4895 0 4877 4901 647
= 4893 297
subst 4117 5 193 647 4119
refl 220
law 4905
subst 4903 193 5 4904 4906
subst 4894 69 4877 4902 4907
mp 4878 4892 4908
mp 4575 647 4909
intro 4910
gen 4911
mp 196 4876 4912
intro 4913
dne 4914
intro 4915
intro 4916
gen 4917
gen 4918
mp 370 4874 4919
intro 4920
+ 352 691
+ 351 4922
+ 4923 0
* 249 0
+ 569 4925
+ 567 4926
+ 4927 0
= 4928 1
+ 354 733
+ 0 4930
+ 4931 51
+ 571 691
+ 0 4933
+ 4934 51
= 4935 1
= 4935 1021
= 4934 1
+ 0 4223
spec 3 4223 647
= 4934 2
= 4933 1
+ 4223 733
+ 4367 691
= 4944 4452
refl 4943
law 4946
subst 4945 733 0 735 4947
+ 1 691
= 4933 4949
refl 4930
law 4951
subst 4950 354 4223 4359 4952
subst 4942 4943 4466 4948 4953
subst 4942 4466 4223 4472 4954
refl 4931
law 4956
subst 4941 4930 4223 4955 4957
subst 4938 4939 4223 4940 4958
refl 4932
law 4960
subst 4937 4931 4223 4959 4961
subst 4936 4364 4224 4463 4962
subst 4936 4224 355 4363 4963
+ 4923 347
+ 4931 340
= 4965 4966
+ 724 564
+ 335 277
* 249 4969
+ 1248 69
* 231 4971
+ 4970 4972
+ 4968 4973
+ 4927 4974
+ 725 334
* 231 4969
* 249 4971
+ 4977 4978
+ 4976 4979
+ 4934 4980
= 4975 4981
+ 4980 1
+ 4974 51
= 4983 4984
+ 4927 1
= 4986 4935
imp 4985 4987
imp 4982 4988
* 247 0
+ 1202 4990
+ 1220 4991
+ 1136 398
* 247 336
* 249 343
+ 4994 4995
+ 4993 4996
+ 4992 4997
+ 1204 4925
+ 0 4999
+ 2156 725
* 249 336
* 247 343
+ 5002 5003
+ 5001 5004
+ 5000 5005
= 4998 5006
+ 5005 1
+ 4997 5
= 5008 5009
+ 4992 1
+ 5000 5
= 5011 5012
imp 5010 5013
imp 5007 5014
all 5015
* 2275 0
+ 1209 5017
+ 2317 5018
+ 5019 17
* 2275 567
+ 5021 4990
+ 0 5022
* 249 249
+ 5024 2156
* 247 4976
* 2275 4968
+ 5026 5027
+ 5025 5028
+ 5023 5029
= 5020 5030
+ 5029 1
= 5032 18
+ 5019 1
+ 5023 5
= 5034 5035
imp 5033 5036
imp 5031 5037
all 5038
all 5039
+ 247 249
* 5041 5041
* 2275 1220
* 2332 0
+ 5043 5044
+ 5042 5045
+ 5046 17
* 2332 1220
+ 5048 5017
+ 0 5049
+ 5050 112
= 5047 5051
+ 5046 1
+ 5050 5
= 5053 5054
imp 235 5055
imp 5052 5056
all 5057
all 5058
all 5059
+ 2275 247
* 5061 5061
* 2332 2317
* 2358 0
+ 5063 5064
+ 5062 5065
+ 5066 17
= 5067 233
+ 5066 1
= 5069 237
imp 235 5070
imp 5068 5071
all 5072
all 5073
all 5074
all 5075
spec 245 4923 647
spec 5076 4931 5077
spec 5060 340 5078
spec 5040 347 5079
spec 5016 51 5080
spec 4989 0 5081
+ 4922 346
+ 4930 339
= 5083 5084
+ 351 343
+ 0 336
= 5086 5087
+ 567 4968
+ 0 4976
= 5089 5090
+ 4926 1
+ 4933 4979
= 5092 5093
+ 4968 1
+ 4927 5095
= 5096 4981
imp 5094 5097
imp 5091 5098
+ 1220 4993
+ 0 5001
= 5100 5101
+ 4991 1
+ 4999 5
= 5103 5104
+ 4993 1
+ 4992 5106
+ 5001 5
+ 5000 5108
= 5107 5109
imp 5105 5110
imp 5102 5111
all 5112
+ 1143 562
+ 2317 5114
+ 0 5025
= 5115 5116
+ 5018 1
= 5118 18
+ 5114 1
+ 5019 5120
+ 5025 5
+ 2730 5122
= 5121 5123
imp 5119 5124
imp 5117 5125
all 5126
all 5127
* 249 247
+ 5129 2288
+ 5042 5130
* 247 247
+ 5132 5024
+ 0 5133
= 5131 5134
+ 5042 112
+ 5130 1
+ 5136 5137
+ 5133 5
+ 2730 5139
= 5138 5140
imp 235 5141
imp 5135 5142
all 5143
all 5144
all 5145
+ 5062 127
* 2275 2275
+ 5148 5132
+ 0 5149
= 5147 5150
+ 5062 112
+ 5152 128
+ 5149 5
+ 2730 5154
= 5153 5155
imp 235 5156
imp 5151 5157
all 5158
all 5159
all 5160
all 5161
+ 2332 2275
* 5163 5163
+ 5164 127
+ 0 231
= 5165 5166
+ 5164 112
+ 5168 128
+ 2730 255
= 5169 5170
imp 235 5171
imp 5167 5172
all 5173
all 5174
all 5175
all 5176
all 5177
+ 2358 2332
* 5179 5179
+ 5180 127
= 5181 250
+ 5180 112
+ 5183 128
= 5184 256
imp 235 5185
imp 5182 5186
all 5187
all 5188
all 5189
all 5190
all 5191
all 5192
spec 266 351 647
spec 5193 0 5194
spec 5178 336 5195
spec 5162 343 5196
spec 5146 4922 5197
spec 5128 4930 5198
spec 5113 339 5199
spec 5099 346 5200
+ 336 0
+ 343 351
= 5202 5203
+ 4976 1
+ 4968 567
= 5205 5206
+ 1 4976
= 5089 5208
imp 5207 5209
+ 5001 1
+ 4993 5
= 5211 5212
+ 5 4993
+ 1 5001
= 5214 5215
imp 5213 5216
all 5217
+ 5025 1
= 5219 18
+ 1 5025
= 268 5221
imp 5220 5222
all 5223
all 5224
spec 274 336 647
spec 5225 343 5226
spec 5218 351 5227
spec 5210 0 5228
+ 725 278
+ 5230 0
+ 781 295
* 128 128
+ 5232 5233
= 5231 5234
imp 3507 5235
spec 286 112 647
spec 5236 17 5237
mp 333 5238 647
mp 5204 5229 5239
mp 5088 5201 5240
= 5084 5083
+ 4933 1
+ 4926 4973
= 5243 5244
= 5244 5243
imp 5245 5246
+ 4999 1
+ 4991 5
= 5248 5249
= 5249 5248
imp 5250 5251
all 5252
+ 5022 1
= 5254 18
= 18 5254
imp 5255 5256
all 5257
all 5258
spec 292 4930 647
spec 5259 4922 5260
spec 5253 346 5261
spec 5247 339 5262
+ 282 281
+ 0 279
= 5264 5265
= 595 2176
+ 231 249
= 250 5268
+ 568 1
+ 0 4969
= 5270 5271
+ 4977 694
+ 4933 5273
+ 4970 301
+ 4926 5275
= 5274 5276
imp 5272 5277
imp 5269 5278
+ 249 247
= 5041 5280
+ 351 1
+ 0 5
= 5282 5283
+ 2214 1198
+ 4999 5285
+ 1322 694
+ 4991 5287
= 5286 5288
imp 5284 5289
imp 5281 5290
all 5291
+ 247 2275
= 5061 5293
= 3318 18
+ 5021 318
* 2275 1
+ 1322 5297
+ 5296 5298
* 2275 17
+ 1209 5300
* 2275 5
+ 5302 1198
+ 5301 5303
= 5299 5304
imp 5295 5305
imp 5294 5306
all 5307
all 5308
+ 2275 2332
= 5163 5310
* 2332 112
+ 5312 5300
* 2332 1
+ 5302 5314
+ 5313 5315
* 2275 112
* 2332 17
+ 5317 5318
* 2332 5
+ 5320 5297
+ 5319 5321
= 5316 5322
imp 235 5323
imp 5311 5324
all 5325
all 5326
all 5327
+ 2358 127
+ 2332 2358
= 5329 5330
* 2358 112
+ 5332 5318
* 2358 1
+ 300 5334
+ 5333 5335
* 2358 17
+ 5312 5337
* 2358 5
+ 5339 295
+ 5338 5340
= 5336 5341
imp 235 5342
imp 5331 5343
all 5344
all 5345
all 5346
all 5347
+ 2378 127
+ 2358 231
= 5349 5350
* 2378 112
+ 5352 5337
+ 5353 302
* 2378 17
+ 5332 5355
+ 5356 296
= 5354 5357
imp 235 5358
imp 5351 5359
all 5360
all 5361
all 5362
all 5363
all 5364
+ 2396 127
= 5366 250
* 2396 112
+ 5368 314
+ 5369 302
* 2396 17
+ 317 5371
+ 5372 296
= 5370 5373
imp 235 5374
imp 5367 5375
all 5376
all 5377
all 5378
all 5379
all 5380
all 5381
spec 330 231 647
spec 5382 127 5383
spec 5365 231 5384
spec 5348 127 5385
spec 5328 282 5386
spec 5309 0 5387
spec 5292 279 5388
spec 5279 281 5389
+ 249 1
+ 1 249
= 5391 5392
spec 15 231 647
spec 5393 127 5394
mp 5267 5390 5395
+ 4969 1
+ 4971 568
= 5397 5398
+ 568 4971
+ 1 4969
= 5400 5401
imp 5399 5402
+ 336 1
+ 343 5
= 5404 5405
+ 5 343
+ 1 336
= 5407 5408
imp 5406 5409
all 5410
= 5205 18
= 268 5208
imp 5412 5413
all 5414
all 5415
spec 274 279 647
spec 5416 281 5417
spec 5411 282 5418
spec 5403 0 5419
+ 335 278
+ 5421 0
+ 1417 70
* 25 25
+ 5423 5424
= 5422 5425
imp 4065 5426
spec 286 5 647
spec 5427 1 5428
mp 276 5429 647
mp 284 5420 5430
mp 5266 5396 5431
mp 5242 5263 5432
mp 5085 5241 5433
mp 4967 5082 5434
mp 349 5435 647
subst 4929 4932 355 4964 5436
* 1 781
* 5 127
* 1 5439
* 5 5439
+ 5441 714
+ 5440 5442
+ 5440 5443
+ 5438 5444
= 1 4928
+ 5445 0
add0 5445
law 5448
= 4928 1109
= 4927 1
+ 5440 5441
+ 5440 5452
+ 5438 5453
+ 714 5454
+ 728 1239
= 5456 1
+ 5441 713
+ 5440 5458
+ 5440 5459
+ 5438 5460
+ 335 5461
+ 1236 727
+ 1235 5463
+ 1235 5464
+ 1233 5465
+ 334 5466
= 5467 1
+ 335 5460
+ 5438 5469
+ 334 5465
+ 1233 5471
+ 1233 1
= 5472 5473
= 5471 1
+ 335 5459
+ 5440 5476
+ 334 5464
+ 1235 5478
+ 1235 1
= 5479 5480
= 5478 1
+ 335 5458
+ 5440 5483
+ 334 5463
+ 1235 5485
= 5486 5480
+ 1236 1
+ 334 5488
+ 1236 2477
= 5489 5490
+ 725 1
+ 5 5492
= 760 5493
all 5494
spec 34 335 647
spec 5495 5441 5496
spec 5491 713 5497
refl 5484
law 5499
subst 5487 5483 5442 5498 5500
+ 334 5480
+ 1235 2477
= 5502 5503
spec 5495 5440 5496
spec 5504 5458 5505
subst 5482 5484 5443 5501 5506
refl 5477
law 5508
subst 5481 5476 5443 5507 5509
spec 5504 5459 5505
subst 5475 5477 5444 5510 5511
refl 5470
law 5513
subst 5474 5469 5444 5512 5514
+ 334 5473
+ 1233 2477
= 5516 5517
spec 5495 5438 5496
spec 5518 5460 5519
subst 5468 5470 5445 5515 5520
+ 713 5454
+ 335 5522
+ 727 1239
+ 334 5524
= 5525 2477
= 5524 1
+ 5441 712
+ 5440 5528
+ 5440 5529
+ 5438 5530
+ 342 5531
+ 1236 726
+ 1235 5533
+ 1235 5534
+ 1233 5535
+ 724 5536
= 5537 1
+ 342 5530
+ 5438 5539
+ 724 5535
+ 1233 5541
= 5542 5473
= 5541 1
+ 342 5529
+ 5440 5545
+ 724 5534
+ 1235 5547
= 5548 5480
= 5547 1
+ 342 5528
+ 5440 5551
+ 724 5533
+ 1235 5553
= 5554 5480
+ 724 5488
+ 1236 755
= 5556 5557
+ 1136 8
+ 5 2182
= 5559 5560
all 5561
spec 34 342 647
spec 5562 5441 5563
spec 5558 712 5564
refl 5552
law 5566
subst 5555 5551 5458 5565 5567
+ 724 5480
+ 1235 755
= 5569 5570
spec 5562 5440 5563
spec 5571 5528 5572
subst 5550 5552 5459 5568 5573
refl 5546
law 5575
subst 5549 5545 5459 5574 5576
spec 5571 5529 5572
subst 5544 5546 5460 5577 5578
refl 5540
law 5580
subst 5543 5539 5460 5579 5581
+ 724 5473
+ 1233 755
= 5583 5584
spec 5562 5438 5563
spec 5585 5530 5586
subst 5538 5540 5461 5582 5587
+ 712 5454
+ 342 5589
+ 726 1239
+ 724 5591
= 5592 755
= 5591 1
+ 5441 334
+ 5440 5595
+ 5440 5596
+ 5438 5597
+ 342 5598
+ 1236 725
+ 1235 5600
+ 1235 5601
+ 1233 5602
+ 724 5603
= 5604 1
+ 342 5597
+ 5438 5606
+ 724 5602
+ 1233 5608
= 5609 5473
= 5608 1
+ 342 5596
+ 5440 5612
+ 724 5601
+ 1235 5614
= 5615 5480
= 5614 1
+ 342 5595
+ 5440 5618
+ 724 5600
+ 1235 5620
= 5621 5480
spec 5558 334 5564
refl 5619
law 5624
subst 5622 5618 5528 5623 5625
spec 5571 5595 5572
subst 5617 5619 5529 5626 5627
refl 5613
law 5629
subst 5616 5612 5529 5628 5630
spec 5571 5596 5572
subst 5611 5613 5530 5631 5632
refl 5607
law 5634
subst 5610 5606 5530 5633 5635
spec 5585 5597 5586
subst 5605 5607 5531 5636 5637
+ 334 5454
+ 342 5639
+ 725 1239
+ 724 5641
= 5642 755
= 5641 1
+ 334 5453
+ 5438 5645
+ 725 1238
+ 1233 5647
= 5648 5473
= 5647 1
+ 334 5452
+ 5440 5651
+ 725 1237
+ 1235 5653
= 5654 5480
= 5653 1
+ 334 5441
+ 5440 5657
+ 725 1236
+ 1235 5659
= 5660 5480
= 5492 779
spec 15 334 647
spec 5662 5441 5663
refl 5658
law 5665
subst 5661 5657 5595 5664 5666
+ 725 5480
+ 1235 5492
= 5668 5669
+ 2156 1
+ 5 5671
= 2187 5672
all 5673
spec 34 334 647
spec 5674 5440 5675
spec 5670 5441 5676
subst 5656 5658 5596 5667 5677
refl 5652
law 5679
subst 5655 5651 5596 5678 5680
spec 5670 5452 5676
subst 5650 5652 5597 5681 5682
refl 5646
law 5684
subst 5649 5645 5597 5683 5685
+ 725 5473
+ 1233 5492
= 5687 5688
spec 5674 5438 5675
spec 5689 5453 5690
subst 5644 5646 5598 5686 5691
refl 5640
law 5693
subst 5643 5639 5598 5692 5694
+ 726 1
+ 724 5492
= 5696 5697
+ 1136 5
+ 5699 1
= 5700 5559
all 5701
spec 23 342 647
spec 5702 334 5703
spec 5698 5454 5704
subst 5594 5640 5599 5695 5705
subst 5594 5599 5531 5638 5706
refl 5590
law 5708
subst 5593 5589 5531 5707 5709
+ 727 1
+ 724 5696
= 5711 5712
spec 5702 712 5703
spec 5713 5454 5714
subst 5527 5590 5532 5710 5715
subst 5527 5532 5461 5588 5716
refl 5523
law 5718
subst 5526 5522 5461 5717 5719
+ 334 5711
= 730 5721
spec 762 713 763
spec 5722 5454 5723
subst 5457 5523 5462 5720 5724
subst 5457 5462 5445 5521 5725
+ 714 4922
+ 728 4926
= 5728 730
= 4926 1
+ 5454 0
add0 5454
law 5732
+ 5454 691
+ 1239 4925
+ 1239 1
= 5735 5736
refl 5734
law 5738
subst 5737 691 0 693 5739
+ 1 4925
= 4926 5741
= 569 1
* 127 3424
= 1252 1
* 127 278
* 127 3423
+ 5746 5747
= 1257 1
+ 5438 5747
= 1262 5473
= 1256 1
* 127 64
* 127 3422
+ 5753 5754
= 1271 1
+ 5440 5754
= 1276 5480
= 1270 1
* 127 277
+ 5753 5760
= 1284 1
+ 5440 5760
= 1288 5480
= 1283 1
* 5 300
= 1293 70
spec 2204 5 2205
refl 5766
law 5769
subst 5767 300 5439 5768 5770
* 5439 5
* 1234 1
* 17 301
= 5773 5774
spec 1353 127 1354
spec 5775 5 5776
* 300 5
= 1311 1417
refl 5778
law 5780
subst 5779 300 5439 5768 5781
= 1 1311
* 1292 1
* 231 70
= 5784 5785
all 4291
spec 86 127 647
spec 5787 5 5788
spec 5786 5 5789
subst 5783 5778 5760 5790 5781
subst 5765 5778 5772 5782 5791
subst 5765 5772 5766 5777 5792
subst 5765 5766 5441 5771 5793
refl 5763
law 5795
subst 5764 5760 5441 5794 5796
+ 1 1283
= 1284 5798
= 1269 1
* 1 300
= 1340 59
refl 5801
law 5803
subst 5802 300 5439 5768 5804
* 781 5
* 1232 1
* 5 301
= 5807 5808
spec 85 127 1819
spec 5809 5 5810
* 295 5
= 1357 1417
spec 2204 1 2205
refl 5812
law 5815
subst 5813 295 781 5814 5816
= 1 1357
* 294 1
* 231 59
= 5819 5820
spec 5787 1 5788
spec 5821 5 5822
subst 5818 5812 5753 5823 5816
subst 5800 5812 5806 5817 5824
subst 5800 5806 5801 5811 5825
subst 5800 5801 5440 5805 5826
refl 5761
law 5828
subst 5799 5753 5440 5827 5829
subst 5762 5763 5452 5797 5830
* 231 1881
+ 1269 301
= 5832 5833
spec 2217 64 2218
spec 5834 277 5835
subst 5759 5761 5452 5831 5836
refl 5757
law 5838
subst 5758 5754 5452 5837 5839
+ 1 1270
= 1271 5841
refl 5755
law 5843
subst 5842 5753 5440 5827 5844
subst 5756 5757 5453 5840 5845
spec 5834 3422 5835
subst 5752 5755 5453 5846 5847
refl 5750
law 5849
subst 5751 5747 5453 5848 5850
+ 1 1256
= 1257 5852
= 1255 1
* 1 295
= 1407 59
refl 5855
law 5857
subst 5856 295 781 5814 5858
* 781 1
spec 5809 1 5810
* 295 1
= 1415 64
refl 5862
law 5864
subst 5863 295 781 5814 5865
= 1 1415
spec 5821 1 5822
subst 5867 5862 5746 5868 5865
subst 5854 5862 5860 5866 5869
subst 5854 5860 5855 5861 5870
subst 5854 5855 5438 5859 5871
refl 5748
law 5873
subst 5853 5746 5438 5872 5874
subst 5749 5750 5454 5851 5875
* 231 881
+ 1255 301
= 5877 5878
spec 2217 278 2218
spec 5879 3423 5880
subst 5745 5748 5454 5876 5881
= 569 301
refl 352
law 5884
subst 5883 282 3424 3491 5885
subst 5743 5744 5454 5882 5886
refl 4922
law 5888
subst 5742 352 5454 5887 5889
subst 5730 5734 5731 5740 5890
subst 5730 5731 5454 5733 5891
refl 5727
law 5893
subst 5729 4922 5454 5892 5894
+ 1 4926
= 4927 5896
refl 4923
law 5898
subst 5897 351 714 846 5899
subst 5451 5727 5455 5895 5900
subst 5451 5455 5445 5726 5901
refl 4924
law 5903
subst 5450 4923 5445 5902 5904
subst 4929 5447 5445 5449 5905
subst 5446 4924 5445 5906 5904
+ 714 352
+ 728 569
= 5909 730
refl 5908
law 5911
subst 5910 352 5454 5887 5912
+ 1 569
= 570 5914
subst 5915 351 714 846 3399
subst 673 5908 5455 5913 5916
subst 673 5455 5445 5726 5917
subst 673 5445 4924 5907 5918
subst 673 4924 355 5437 5919
intro 5920
intro 5921
intro 5922
gen 5923
gen 5924
gen 5925
gen 5926
gen 5927
gen 5928
mp 365 4921 5929
intro 5930
+ 3674 146
+ 5932 302
+ 564 1292
+ 5934 296
= 5933 5935
+ 315 5934
+ 319 5932
= 5937 5938
* 2275 127
+ 5940 313
+ 398 317
+ 5941 5942
* 247 127
+ 5944 5317
+ 3693 3674
+ 5945 5946
= 5943 5947
+ 5946 1
+ 314 294
+ 5942 5950
= 5949 5951
+ 5941 1
+ 5945 5950
= 5953 5954
imp 5952 5955
imp 5948 5956
* 2332 231
+ 5958 5940
+ 562 5944
+ 5959 5960
* 2275 231
* 2332 127
+ 5962 5963
+ 3857 3693
+ 5964 5965
= 5961 5966
+ 5965 1
+ 5960 5
= 5968 5969
+ 5959 1
+ 5964 5
= 5971 5972
imp 5970 5973
imp 5967 5974
all 5975
* 2358 249
+ 5977 5958
+ 5978 17
* 2332 249
* 2358 231
+ 5980 5981
* 2275 249
+ 5983 3857
+ 5982 5984
= 5979 5985
+ 5984 1
= 5987 18
+ 5978 1
+ 5982 5
= 5989 5990
imp 5988 5991
imp 5986 5992
all 5993
all 5994
* 2378 247
+ 5996 5977
+ 5997 17
* 2358 247
* 2378 249
+ 5999 6000
+ 6001 112
= 5998 6002
+ 5997 1
+ 6001 5
= 6004 6005
imp 235 6006
imp 6003 6007
all 6008
all 6009
all 6010
* 2396 2275
+ 6012 5996
+ 6013 17
= 6014 233
+ 6013 1
= 6016 237
imp 235 6017
imp 6015 6018
all 6019
all 6020
all 6021
all 6022
spec 245 315 647
spec 6023 319 6024
spec 6011 5932 6025
spec 5995 5934 6026
spec 5976 296 6027
spec 5957 302 6028
+ 2275 231
= 6030 5041
+ 5940 1198
+ 398 694
+ 6032 6033
+ 5944 5297
+ 3693 301
+ 6035 6036
= 6034 6037
imp 6031 6038
+ 2332 249
= 6040 5061
+ 5321 5285
+ 5315 5287
= 6042 6043
imp 6041 6044
all 6045
+ 2358 17
= 6047 5163
+ 5339 5314
+ 69 5297
+ 6049 6050
+ 5320 5334
+ 5302 70
+ 6052 6053
= 6051 6054
imp 6048 6055
all 6056
all 6057
+ 2378 17
+ 2358 112
= 6059 6060
* 2378 5
+ 6062 5334
+ 6063 298
* 2378 1
+ 5339 6065
+ 6066 303
= 6064 6067
imp 6061 6068
all 6069
all 6070
all 6071
+ 2396 17
= 6073 233
* 2396 5
+ 6075 295
+ 6076 298
* 2396 1
+ 300 6078
+ 6079 303
= 6077 6080
imp 6074 6081
all 6082
all 6083
all 6084
all 6085
spec 311 247 647
spec 6086 249 6087
spec 6072 231 6088
spec 6058 127 6089
spec 6046 112 6090
spec 6039 17 6091
mp 251 6092 647
mp 5939 6029 6093
* 112 231
+ 6095 1885
+ 6096 302
+ 1234 724
+ 6098 296
= 6097 6099
+ 5932 6098
+ 5934 6096
= 6101 6102
+ 1277 1136
+ 5946 6104
* 127 249
+ 6106 6095
+ 5942 6107
= 6105 6108
+ 6107 1
+ 6104 5950
= 6110 6111
imp 6112 5952
imp 6109 6113
* 127 247
+ 6115 1143
+ 5965 6116
* 231 247
+ 6118 6106
+ 5960 6119
= 6117 6120
+ 6119 1
+ 6116 5
= 6122 6123
imp 6124 5970
imp 6121 6125
all 6126
+ 5984 17
+ 2288 5962
* 249 2275
+ 6130 6118
+ 6129 6131
= 6128 6132
+ 6131 1
= 6134 18
+ 6129 5
= 5987 6136
imp 6135 6137
imp 6133 6138
all 6139
all 6140
* 2332 247
+ 6142 5983
+ 6143 17
+ 2315 5980
+ 6145 112
= 6144 6146
+ 6143 1
+ 6145 5
= 6148 6149
imp 235 6150
imp 6147 6151
all 6152
all 6153
all 6154
* 2358 2275
+ 6156 6142
+ 6157 17
= 6158 233
+ 6157 1
= 6160 237
imp 235 6161
imp 6159 6162
all 6163
all 6164
all 6165
all 6166
spec 245 5932 647
spec 6167 5934 6168
spec 6155 6096 6169
spec 6141 6098 6170
spec 6127 296 6171
spec 6114 302 6172
= 6105 1
+ 724 6095
+ 1234 6175
+ 1885 6176
= 1 6108
= 6108 1
+ 1885 6095
+ 6098 6180
+ 6095 6106
+ 6104 6182
= 6183 1
+ 1885 6175
+ 1234 6185
+ 6095 1
+ 1277 6187
+ 1277 1
+ 6095 6189
= 6188 6190
+ 6115 8
+ 6115 1
+ 5 6193
= 6192 6194
all 6195
spec 34 1234 647
spec 6196 1885 6197
spec 6191 6175 6198
+ 724 6180
+ 1234 6200
+ 1136 6182
+ 1277 6202
= 6203 6189
+ 1136 6187
+ 6095 2182
= 6205 6206
+ 1143 8
+ 1143 1
+ 5 6209
= 6208 6210
all 6211
spec 34 724 647
spec 6212 1885 6213
spec 6207 6095 6214
refl 6201
law 6216
subst 6204 6200 6185 6215 6217
+ 6104 1
+ 1277 2182
= 6219 6220
+ 6115 5
+ 6222 1
= 6223 6192
all 6224
spec 23 1234 647
spec 6225 724 6226
spec 6221 6180 6227
subst 6184 6201 6186 6218 6228
subst 6184 6186 6177 6199 6229
+ 6098 6096
+ 6104 6107
= 6232 6219
+ 6106 1
+ 1 6106
= 6234 6235
spec 15 6095 647
spec 6236 1885 6237
refl 6231
law 6239
subst 6233 6096 6180 6238 6240
+ 1 6107
= 6108 6242
= 5942 1
+ 724 1234
+ 1 1136
= 2182 6246
spec 15 724 647
spec 6247 1234 6248
+ 724 1292
+ 1136 317
= 6251 2182
refl 6250
law 6253
subst 6252 1292 1234 1296 6254
+ 1 317
= 5942 6256
refl 5934
law 6258
subst 6257 564 724 2206 6259
subst 6244 6250 6245 6255 6260
subst 6244 6245 6098 6249 6261
refl 6102
law 6263
subst 6243 5934 6098 6262 6264
subst 6179 6231 6181 6241 6265
subst 6179 6181 6177 6230 6266
subst 6178 6102 6177 6267 6264
+ 6180 6098
+ 6182 6104
= 6270 1
+ 6095 6098
+ 1885 6272
+ 6106 6104
+ 6095 6274
= 6275 6187
= 6274 1
+ 6095 724
+ 1234 6278
+ 6106 1136
+ 1277 6280
= 6281 6189
spec 6236 724 6237
refl 6279
law 6284
subst 6282 6278 6175 6283 6285
+ 6106 6189
+ 1277 6234
= 6287 6288
+ 6118 8
+ 6118 1
+ 5 6291
= 6290 6292
all 6293
spec 34 6095 647
spec 6294 1234 6295
spec 6289 724 6296
subst 6277 6279 6176 6286 6297
refl 6273
law 6299
subst 6276 6272 6176 6298 6300
+ 6182 1
+ 6095 6234
= 6302 6303
+ 6106 5
+ 6305 1
+ 6106 8
= 6306 6307
all 6308
spec 23 1885 647
spec 6309 6095 6310
spec 6304 6098 6311
subst 6271 6273 6177 6301 6312
+ 1 6104
= 6105 6314
= 5946 1
+ 6095 146
+ 6106 3674
= 6318 6234
spec 2204 17 2205
refl 6317
law 6321
subst 6319 146 1885 6320 6322
+ 1 3674
= 5946 6324
spec 1147 112 1148
refl 5932
law 6327
subst 6325 3674 6095 6326 6328
subst 6316 6317 6096 6323 6329
subst 6316 6096 6180 6238 6330
refl 6101
law 6332
subst 6315 5932 6180 6331 6333
subst 6174 6269 6177 6313 6334
subst 6174 6177 6102 6268 6335
mp 6103 6173 6336
+ 1232 781
+ 6338 302
+ 2203 5439
+ 6340 296
= 6339 6341
+ 6096 6340
+ 6098 6338
= 6343 6344
+ 4238 1234
+ 6107 6346
+ 1263 1232
+ 6104 6348
= 6347 6349
+ 6348 1
+ 6346 5950
= 6351 6352
imp 6353 6112
imp 6350 6354
+ 4375 1277
+ 6119 6356
+ 4396 1263
+ 6116 6358
= 6357 6359
+ 6358 1
+ 6356 5
= 6361 6362
imp 6363 6124
imp 6360 6364
all 6365
+ 6131 17
* 231 2275
+ 6368 5129
* 127 2275
+ 6370 4396
+ 6369 6371
= 6367 6372
+ 6371 1
= 6374 18
+ 6369 5
= 6134 6376
imp 6375 6377
imp 6373 6378
all 6379
all 6380
* 247 2332
+ 6382 6130
+ 6383 17
* 249 2332
* 247 2275
+ 6385 6386
+ 6387 112
= 6384 6388
+ 6383 1
+ 6387 5
= 6390 6391
imp 235 6392
imp 6389 6393
all 6394
all 6395
all 6396
* 2275 2358
+ 6398 6382
+ 6399 17
= 6400 233
+ 6399 1
= 6402 237
imp 235 6403
imp 6401 6404
all 6405
all 6406
all 6407
all 6408
spec 245 6096 647
spec 6409 6098 6410
spec 6397 6338 6411
spec 6381 6340 6412
spec 6366 296 6413
spec 6355 302 6414
= 237 350
+ 6106 297
+ 4238 70
+ 6417 6418
+ 1277 295
+ 1263 59
+ 6420 6421
= 6419 6422
imp 6416 6423
= 254 595
+ 2214 301
+ 69 295
+ 6426 6427
+ 294 694
+ 300 70
+ 6429 6430
= 6428 6431
imp 6425 6432
all 6433
all 6434
+ 249 112
= 2346 6436
+ 5287 298
+ 5285 303
= 6438 6439
imp 6437 6440
all 6441
all 6442
all 6443
+ 2275 17
= 6445 233
+ 5302 295
+ 6447 298
+ 300 5297
+ 6449 303
= 6448 6450
imp 6446 6451
all 6452
all 6453
all 6454
all 6455
spec 311 112 647
spec 6456 17 6457
spec 6444 5 6458
spec 6435 1 6459
spec 307 231 6460
spec 6424 127 6461
mp 235 6462 647
mp 6345 6415 6463
+ 1292 2214
+ 6348 6465
= 6466 1
+ 5439 1232
+ 2203 6468
+ 781 6469
= 1 6352
= 6352 1
+ 781 1232
+ 6340 6473
+ 1232 1263
+ 6346 6475
= 6476 1
+ 781 6468
+ 2203 6478
+ 1232 1
+ 4238 6480
+ 4238 1
+ 1232 6482
= 6481 6483
+ 4375 8
+ 4375 1
+ 5 6486
= 6485 6487
all 6488
spec 34 2203 647
spec 6489 781 6490
spec 6484 6468 6491
+ 5439 6473
+ 2203 6493
+ 1234 6475
+ 4238 6495
= 6496 6482
+ 1234 6480
+ 1234 1
+ 1232 6499
= 6498 6500
+ 1277 8
+ 5 6189
= 6502 6503
all 6504
spec 34 5439 647
spec 6505 781 6506
spec 6501 1232 6507
refl 6494
law 6509
subst 6497 6493 6478 6508 6510
+ 6346 1
+ 4238 6499
= 6512 6513
+ 4375 5
+ 6515 1
= 6516 6485
all 6517
spec 23 2203 647
spec 6518 5439 6519
spec 6514 6473 6520
subst 6477 6494 6479 6511 6521
subst 6477 6479 6470 6492 6522
= 6352 6512
= 5950 1
+ 1263 1
+ 1 1263
= 6526 6527
spec 15 1232 647
spec 6528 781 6529
+ 1232 295
+ 1263 294
= 6532 6526
refl 6531
law 6534
subst 6533 295 781 5814 6535
+ 1 294
= 5950 6537
refl 296
law 6539
subst 6538 294 1232 1360 6540
subst 6525 6531 6338 6536 6541
subst 6525 6338 6473 6530 6542
refl 6341
law 6544
subst 6524 296 6473 6543 6545
subst 6472 6474 6470 6523 6546
subst 6471 6341 6470 6547 6545
+ 6473 6340
+ 6475 6346
= 6550 1
+ 1232 6340
+ 781 6552
+ 1263 6346
+ 1232 6554
= 6555 6480
= 6554 1
+ 1232 5439
+ 2203 6558
+ 1263 1234
+ 4238 6560
= 6561 6482
spec 6528 5439 6529
refl 6559
law 6564
subst 6562 6558 6468 6563 6565
+ 1263 6482
+ 4238 6526
= 6567 6568
+ 4396 8
+ 4396 1
+ 5 6571
= 6570 6572
all 6573
spec 34 1232 647
spec 6574 2203 6575
spec 6569 5439 6576
subst 6557 6559 6469 6566 6577
refl 6553
law 6579
subst 6556 6552 6469 6578 6580
+ 6475 1
+ 1232 6526
= 6582 6583
+ 1263 5
+ 6585 1
+ 1263 8
= 6586 6587
all 6588
spec 23 781 647
spec 6589 1232 6590
spec 6584 6340 6591
subst 6551 6553 6470 6581 6592
+ 6473 302
+ 6475 6465
= 6595 6582
= 6465 1
+ 5439 2203
+ 1 1234
= 6499 6599
spec 15 5439 647
spec 6600 2203 6601
+ 5439 301
+ 1234 2214
= 6604 6499
refl 6603
law 6606
subst 6605 301 2203 4284 6607
+ 1 2214
= 6465 6609
refl 302
law 6611
subst 6610 300 5439 5768 6612
subst 6597 6603 6598 6608 6613
subst 6597 6598 6340 6602 6614
refl 6594
law 6616
subst 6596 302 6340 6615 6617
+ 1 6465
= 6466 6619
refl 6339
law 6621
subst 6620 6338 6473 6530 6622
subst 6467 6594 6549 6618 6623
subst 6467 6549 6470 6593 6624
subst 6467 6470 6341 6548 6625
mp 6342 6464 6626
mp 6100 6337 6627
mp 5936 6094 6628
intro 6629
intro 6630
gen 6631
gen 6632
gen 6633
gen 6634
gen 6635
gen 6636
gen 6637
gen 6638
mp 331 5931 6639
intro 6640
+ 332 300
+ 5950 6642
= 6643 1
* 232 5
* 233 1
+ 6645 6646
* 6436 17
* 595 5
+ 6648 6649
= 6650 1
* 233 5
+ 6652 6646
* 595 17
+ 6654 6649
= 6655 1
* 232 1
+ 6652 6657
* 6436 5
+ 6654 6659
= 6660 1
+ 1775 5439
+ 2203 6662
+ 1417 6663
+ 146 148
+ 6465 6665
= 1 6666
= 6666 1
+ 1417 1775
+ 6340 6669
+ 1775 1885
+ 6346 6671
= 6672 1
+ 1417 6662
+ 2203 6674
+ 1775 1
+ 4238 6676
+ 1775 6482
= 6677 6678
spec 6489 1417 6490
spec 6679 6662 6680
+ 5439 6669
+ 2203 6682
+ 1234 6671
+ 4238 6684
= 6685 6482
= 6684 1
+ 5439 1775
+ 1417 6688
+ 1234 1885
+ 1775 6690
= 6691 6676
spec 6600 1775 6601
refl 6689
law 6694
subst 6692 6688 6662 6693 6695
+ 1234 6676
+ 1775 6499
= 6697 6698
spec 6505 1417 6506
spec 6699 1775 6700
subst 6687 6689 6674 6696 6701
refl 6683
law 6703
subst 6686 6682 6674 6702 6704
spec 6514 6669 6520
subst 6673 6683 6675 6705 6706
subst 6673 6675 6664 6681 6707
+ 6340 303
+ 6346 6665
= 6710 6512
= 6665 1
+ 1775 1417
spec 3748 1417 3749
+ 1775 70
+ 1885 148
= 6716 3746
refl 6715
law 6718
subst 6717 70 1417 1825 6719
+ 1 148
= 6665 6721
refl 303
law 6723
subst 6722 148 1775 3752 6724
subst 6712 6715 6713 6720 6725
subst 6712 6713 6669 6714 6726
refl 6709
law 6728
subst 6711 303 6669 6727 6729
+ 1 6665
= 6666 6731
refl 304
law 6733
subst 6732 302 6340 6615 6734
subst 6668 6709 6670 6730 6735
subst 6668 6670 6664 6708 6736
subst 6667 304 6664 6737 6734
+ 1417 2203
+ 6662 6739
+ 1885 1234
+ 1775 4238
+ 6741 6742
= 6743 1
+ 1417 6340
+ 1775 6745
+ 1775 6346
+ 1885 6747
= 6748 1
+ 1775 6340
+ 1417 6750
+ 1885 6346
+ 1775 6752
= 6753 6676
+ 1885 6482
+ 4238 3746
= 6755 6756
+ 6095 8
+ 5 6187
= 6758 6759
all 6760
spec 34 1775 647
spec 6761 2203 6762
spec 6757 5439 6763
refl 6751
law 6765
subst 6754 6750 6663 6764 6766
+ 1885 6676
+ 1775 3746
= 6768 6769
spec 6761 1417 6762
spec 6770 6340 6771
subst 6749 6751 6664 6767 6772
+ 5439 6739
+ 1775 6774
+ 1234 6742
+ 1885 6776
= 6777 3746
= 6776 1
+ 1417 6598
+ 1234 4238
+ 1775 6781
= 6782 6676
refl 6780
law 6784
subst 6783 6598 6340 6602 6785
spec 6699 2203 6700
subst 6779 6780 6745 6786 6787
refl 6775
law 6789
subst 6778 6774 6745 6788 6790
+ 6741 1
+ 1885 6499
= 6792 6793
+ 6095 5
+ 6795 1
= 6796 6758
all 6797
spec 23 1775 647
spec 6798 5439 6799
spec 6794 6739 6800
subst 6744 6775 6746 6791 6801
subst 6744 6746 6664 6773 6802
+ 6662 6657
+ 6741 6659
= 6805 6792
= 6659 1
+ 17 231
* 6808 1
+ 112 249
* 6810 5
= 6811 1
+ 70 301
+ 148 2214
= 6814 1
+ 1417 301
+ 1775 2214
= 6817 6676
refl 6816
law 6819
subst 6818 301 2203 4284 6820
= 6814 6609
refl 6813
law 6823
subst 6822 70 1417 1825 6824
subst 6815 6816 6739 6821 6825
* 6810 1
+ 297 694
= 6827 6828
spec 824 231 825
spec 6829 1 6830
subst 6812 6813 6739 6826 6831
= 6659 64
spec 5393 17 5394
refl 6657
law 6835
subst 6833 232 6808 6834 6836
subst 6807 6809 6739 6832 6837
refl 6804
law 6839
subst 6806 6657 6739 6838 6840
+ 1 6659
= 6660 6842
= 6654 1
* 748 5
* 2176 17
= 6846 1
+ 148 300
+ 146 1292
= 6849 1
+ 1775 300
+ 1885 1292
= 6852 3746
refl 6851
law 6854
subst 6853 300 5439 5768 6855
+ 1 1292
= 6849 6857
refl 6848
law 6859
subst 6858 148 1775 3752 6860
subst 6850 6851 6662 6856 6861
spec 2238 5 2244
subst 6847 6848 6662 6862 6863
= 6654 1417
refl 6652
law 6866
subst 6865 233 748 2252 6867
subst 6844 6845 6662 6864 6868
refl 6658
law 6870
subst 6843 6652 6662 6869 6871
subst 6661 6804 6740 6841 6872
subst 6661 6740 6664 6803 6873
subst 6661 6664 304 6738 6874
+ 6654 64
= 6655 6876
= 1 6436
refl 232
law 6879
subst 6878 232 233 647 6880
refl 6653
law 6882
subst 6877 233 232 6881 6883
subst 6656 6658 304 6875 6884
+ 1417 6649
= 6650 6886
refl 6647
law 6888
subst 6887 232 233 647 6889
subst 6651 6653 304 6885 6890
+ 1248 1232
+ 781 6892
+ 1313 6893
= 1 6650
+ 1313 781
+ 6892 6896
+ 342 1263
+ 6898 6468
= 6899 1
+ 1313 6473
+ 1248 6901
+ 5439 6475
+ 342 6903
= 6904 1
+ 1248 6473
+ 1313 6906
+ 342 6475
+ 5439 6908
+ 5439 1
= 6909 6910
+ 342 6480
+ 1232 1378
= 6912 6913
+ 724 8
+ 5 755
= 6915 6916
all 6917
spec 34 1248 647
spec 6918 781 6919
spec 6914 1232 6920
refl 6907
law 6922
subst 6911 6906 6893 6921 6923
+ 342 6910
+ 5439 1378
= 6925 6926
spec 6918 1313 6919
spec 6927 6473 6928
subst 6905 6907 6894 6924 6929
+ 1232 6896
+ 1248 6931
+ 1263 6468
+ 342 6933
= 6934 1378
= 6933 1
+ 1313 6338
+ 5439 6348
= 6938 6910
refl 6937
law 6940
subst 6939 6338 6473 6530 6941
+ 1263 6910
+ 5439 6526
= 6943 6944
spec 6574 1313 6575
spec 6945 781 6946
subst 6936 6937 6901 6942 6947
refl 6932
law 6949
subst 6935 6931 6901 6948 6950
+ 6898 1
+ 342 6526
= 6952 6953
+ 724 5
+ 6955 1
= 6956 6915
all 6957
spec 23 1248 647
spec 6958 1232 6959
spec 6954 6896 6960
subst 6900 6932 6902 6951 6961
subst 6900 6902 6894 6930 6962
+ 6892 6646
+ 6898 6649
= 6965 6952
= 6649 1
* 2176 5
= 6968 1
+ 300 294
= 6970 1
+ 1313 295
+ 5439 294
= 6973 6910
refl 6972
law 6975
subst 6974 295 781 5814 6976
= 6970 6537
spec 782 1 783
refl 819
law 6980
subst 6978 297 1313 6979 6981
subst 6971 6972 6896 6977 6982
spec 2238 1 2244
subst 6969 819 6896 6983 6984
= 6649 64
refl 6646
law 6987
subst 6986 233 748 2252 6988
subst 6967 818 6896 6985 6989
refl 6964
law 6991
subst 6966 6646 6896 6990 6992
+ 1 6649
= 6650 6994
= 6648 1
* 6808 5
* 6810 17
= 6998 1
+ 69 294
+ 332 314
= 7001 1
+ 1248 294
+ 342 314
= 7004 1378
refl 7003
law 7006
subst 7005 294 1232 1360 7007
+ 1 314
= 7001 7009
refl 7000
law 7011
subst 7010 69 1248 1467 7012
subst 7002 7003 6892 7008 7013
spec 6829 5 6830
subst 6999 7000 6892 7014 7015
= 6648 1417
refl 6645
law 7018
subst 7017 232 6808 6834 7019
subst 6996 6997 6892 7016 7020
subst 6995 6645 6892 7021 6889
subst 6651 6964 6897 6993 7022
subst 6651 6897 6894 6963 7023
subst 6895 6647 6894 7024 6889
+ 1313 1248
+ 6473 7026
+ 5439 342
+ 6475 7028
= 7029 1
+ 1313 6892
+ 781 7031
+ 1232 6910
+ 5439 6480
= 7033 7034
+ 5 6526
= 6587 7036
all 7037
spec 34 781 647
spec 7038 1313 7039
spec 7035 6892 7040
+ 1232 7026
+ 781 7042
+ 1263 7028
+ 1232 7044
= 7045 6480
= 7044 1
+ 1232 1248
+ 1313 7048
+ 1263 342
+ 5439 7050
= 7051 6910
spec 6528 1248 6529
refl 7049
law 7054
subst 7052 7048 6892 7053 7055
spec 6945 1248 6946
subst 7047 7049 7031 7056 7057
refl 7043
law 7059
subst 7046 7042 7031 7058 7060
spec 6584 7026 6591
subst 7030 7043 7032 7061 7062
subst 7030 7032 6894 7041 7063
+ 6473 298
+ 6475 6642
= 7066 6582
= 6642 1
+ 1248 1313
+ 1 342
= 1378 7070
spec 15 1248 647
spec 7071 1313 7072
+ 1248 297
+ 342 300
= 7075 1378
refl 7074
law 7077
subst 7076 297 1313 6979 7078
+ 1 300
= 6642 7080
refl 298
law 7082
subst 7081 69 1248 1467 7083
subst 7068 7074 7069 7079 7084
subst 7068 7069 7026 7073 7085
refl 7065
law 7087
subst 7067 298 7026 7086 7088
+ 1 6642
= 6643 7090
refl 299
law 7092
subst 7091 296 6473 6543 7093
subst 6644 7065 7027 7089 7094
subst 6644 7027 6894 7064 7095
subst 6644 6894 6647 7025 7096
subst 6644 6647 304 6891 7097
intro 7098
gen 7099
gen 7100
gen 7101
gen 7102
gen 7103
gen 7104
mp 312 6641 7105
intro 7106
= 350 1
refl 113
law 7109
= 1 237
subst 7111 113 18 647 7110
subst 7108 113 113 7110 7112
refl 18
law 7114
subst 7108 18 113 7113 7115
intro 7116
gen 7117
gen 7118
gen 7119
gen 7120
mp 293 7107 7121
intro 7122
+ 4969 0
= 7124 1
= 4969 1
s 462
s 7127
* 7128 59
+ 279 7129
* 7128 69
+ 4969 7131
= 7132 1
+ 64 3423
+ 64 7134
+ 278 7135
= 1 5398
= 5398 1
+ 64 64
+ 7139 3424
+ 1248 1248
+ 7141 1251
= 7142 1
+ 278 7134
+ 64 7144
+ 1248 881
= 7146 3434
+ 342 8
+ 5 1378
= 7148 7149
all 7150
spec 34 64 647
spec 7151 278 7152
spec 7147 7134 7153
+ 64 3424
+ 64 7155
+ 1248 1251
+ 1248 7157
= 7158 1881
spec 7147 3423 7153
refl 7156
law 7161
subst 7159 7155 7144 7160 7162
+ 7141 1
+ 1248 1881
= 7164 7165
+ 1999 1
= 7167 7148
all 7168
spec 23 64 647
spec 7169 64 7170
spec 7166 3424 7171
subst 7143 7156 7145 7163 7172
subst 7143 7145 7136 7154 7173
+ 7139 282
+ 7141 568
= 7176 7164
refl 7175
law 7178
subst 7177 282 3424 3491 7179
+ 1 568
= 5398 7181
= 4971 1881
refl 281
law 7184
subst 7183 59 64 1930 7185
refl 283
law 7187
subst 7182 281 7139 7186 7188
subst 7138 7175 7140 7180 7189
subst 7138 7140 7136 7174 7190
subst 7137 283 7136 7191 7188
+ 278 277
+ 64 7139
+ 64 7194
+ 7193 7195
+ 277 335
+ 1248 7141
+ 1248 7198
+ 7197 7199
= 7200 1
+ 277 7195
+ 278 7202
+ 335 7199
+ 277 7204
= 7205 881
= 7204 1
+ 277 7194
+ 64 7208
+ 335 7198
+ 1248 7210
= 7211 1881
= 7210 1
+ 277 7139
+ 64 7214
+ 335 7141
+ 1248 7216
= 7217 1881
= 7216 1
+ 277 64
+ 64 7220
+ 335 1248
+ 1248 7222
= 7223 1881
= 890 3452
spec 15 277 647
spec 7225 64 7226
refl 7221
law 7228
subst 7224 7220 3422 7227 7229
+ 335 1881
+ 1248 890
= 7231 7232
+ 5 2477
= 1449 7234
all 7235
spec 34 277 647
spec 7236 64 7237
spec 7233 64 7238
subst 7219 7221 3423 7230 7239
refl 7215
law 7241
subst 7218 7214 3423 7240 7242
spec 7233 7139 7238
subst 7213 7215 7134 7243 7244
refl 7209
law 7246
subst 7212 7208 7134 7245 7247
spec 7233 7194 7238
subst 7207 7209 7135 7248 7249
refl 7203
law 7251
subst 7206 7202 7135 7250 7252
+ 7197 1
+ 277 890
= 7254 7255
spec 3440 277 3441
spec 7256 7195 7257
subst 7201 7203 7136 7253 7258
+ 7193 7129
+ 7197 7131
= 7261 7254
= 7131 1
+ 51 2921
+ 51 7264
* 7265 64
* 7265 1248
= 7267 1
* 51 64
* 7264 64
+ 7269 7270
* 51 1248
* 7264 1248
+ 7272 7273
= 7274 1
+ 64 7270
+ 1248 7273
= 7277 1881
= 7273 1
* 2921 64
+ 7269 7280
* 2921 1248
+ 7272 7282
= 7283 1
+ 64 7280
+ 1248 7282
= 7286 1881
= 7282 1
+ 7269 7269
+ 7272 7272
= 7290 1
+ 64 7269
+ 1248 7272
= 7293 1881
spec 56 64 647
refl 7292
law 7296
subst 7294 7269 64 7295 7297
+ 1 7272
= 7290 7299
refl 7289
law 7301
subst 7300 7269 64 7295 7302
subst 7291 7292 7139 7298 7303
spec 2939 64 2940
subst 7288 7289 7139 7304 7305
refl 7285
law 7307
subst 7287 7280 7139 7306 7308
+ 1 7282
= 7283 7310
refl 7281
law 7312
subst 7311 7269 64 7295 7313
subst 7284 7285 7194 7309 7314
* 7264 1
+ 55 2922
= 7316 7317
spec 2863 2921 2864
spec 7318 64 7319
subst 7279 7281 7194 7315 7320
refl 7276
law 7322
subst 7278 7270 7194 7321 7323
+ 1 7273
= 7274 7325
refl 7271
law 7327
subst 7326 7269 64 7295 7328
subst 7275 7276 7195 7324 7329
* 7265 1
+ 55 7316
= 7331 7332
spec 2863 7264 2864
spec 7333 64 7334
subst 7268 7271 7195 7330 7335
* 7265 59
* 7265 69
= 7338 7331
refl 7337
law 7340
subst 7339 59 64 1930 7341
= 7131 1852
= 7128 1
+ 7264 51
= 7345 1
+ 2921 51
+ 51 7347
= 7348 375
+ 51 375
= 4618 7350
spec 2590 51 2591
spec 7351 51 7352
refl 7348
law 7354
subst 7349 7347 7264 7353 7355
+ 7264 1
+ 51 4618
= 7357 7358
spec 2590 2921 2591
spec 7359 51 7360
subst 7346 7348 7265 7356 7361
s 7264
= 1 7345
+ 7264 0
s 7365
= 7366 193
add0 7264
law 7368
refl 7366
law 7370
subst 7367 7365 7264 7369 7371
addS 7264 0
law 7373
subst 7346 7366 7363 7372 7374
refl 7345
law 7376
subst 7364 7345 7363 7375 7377
= 7128 193
= 7127 1
s 2921
= 1 7347
= 7347 1
+ 2921 0
s 7384
= 7385 193
add0 2921
law 7387
refl 7385
law 7389
subst 7386 7384 2921 7388 7390
addS 2921 0
law 7392
subst 7383 7385 7381 7391 7393
refl 7347
law 7395
subst 7382 7347 7381 7394 7396
= 7127 193
refl 7127
law 7399
subst 7398 462 2921 2956 7400
subst 7380 7381 7347 7397 7401
subst 7380 7347 7264 7353 7402
refl 7128
law 7404
subst 7379 7127 7264 7403 7405
subst 7344 7363 7345 7378 7406
subst 7344 7345 7265 7362 7407
refl 7129
law 7409
subst 7343 7128 7265 7408 7410
subst 7263 7337 7266 7342 7411
subst 7263 7266 7195 7336 7412
refl 7260
law 7414
subst 7262 7129 7195 7413 7415
+ 1 7131
= 7132 7417
spec 7225 278 7226
refl 7130
law 7420
subst 7418 279 7193 7419 7421
subst 7133 7260 7196 7416 7422
subst 7133 7196 7136 7259 7423
subst 7133 7136 283 7192 7424
* 7128 1
+ 4969 7426
= 4969 7427
subst 4094 59 0 647 4096
* 7128 0
+ 279 7430
+ 4969 7430
= 1 7432
= 7432 1
+ 7193 0
add0 7193
law 7436
+ 7193 7430
+ 7197 7430
= 7439 7254
= 7430 1
* 7265 0
mul0 7265
law 7443
* 1 0
= 7430 7445
refl 7430
law 7447
subst 7446 7128 7265 7408 7448
subst 7441 7442 0 7444 7449
refl 7438
law 7451
subst 7440 7430 0 7450 7452
+ 1 7430
= 7432 7454
refl 7431
law 7456
subst 7455 279 7193 7419 7457
subst 7434 7438 7435 7453 7458
subst 7434 7435 7193 7437 7459
subst 7433 7431 7193 7460 7457
subst 7126 7193 7431 7461 7419
subst 7428 0 59 7429 7462
subst 7126 7130 283 7425 7463
= 1 4969
refl 279
law 7466
subst 7465 279 7193 7419 7467
= 7124 1109
refl 280
law 7470
subst 7469 279 7193 7419 7471
subst 7125 7435 7193 7437 7472
subst 7125 7193 279 7468 7473
subst 7125 279 283 7464 7474
intro 7475
gen 7476
gen 7477
mp 287 7123 7478
intro 7479
= 746 1
spec 834 1 835
subst 7108 113 269 7482 7112
= 1 350
subst 7484 18 268 1512 7115
subst 7481 18 269 7483 7485
intro 7486
gen 7487
gen 7488
gen 7489
gen 7490
mp 275 7480 7491
intro 7492
+ 2275 127
+ 7494 255
= 7495 1
+ 248 113
+ 6030 237
= 7498 1
+ 250 113
+ 5041 237
= 7501 1
+ 250 18
+ 5041 350
= 7504 1
+ 17 5268
+ 5 7506
+ 252 254
= 1 7508
= 7508 1
+ 17 249
+ 5 231
+ 7511 7512
+ 112 247
+ 7514 7511
= 7515 1
+ 5 5268
+ 17 7517
+ 112 25
+ 17 113
= 7519 7520
+ 127 8
+ 5 128
= 7522 7523
all 7524
spec 34 17 647
spec 7525 5 7526
spec 7521 5268 7527
+ 249 7512
+ 17 7529
+ 247 7511
+ 112 7531
= 7532 113
= 7531 1
+ 5 250
+ 17 5041
= 7536 25
+ 247 1
+ 1 247
= 7538 7539
spec 15 249 647
spec 7540 231 7541
refl 7535
law 7543
subst 7537 250 5268 7542 7544
+ 247 25
+ 17 7538
= 7546 7547
+ 2275 8
+ 2275 1
+ 5 7550
= 7549 7551
all 7552
spec 34 249 647
spec 7553 5 7554
spec 7548 231 7555
subst 7534 7535 7517 7545 7556
refl 7530
law 7558
subst 7533 7529 7517 7557 7559
+ 7514 1
+ 112 7538
= 7561 7562
= 981 7522
all 7564
spec 23 17 647
spec 7565 249 7566
spec 7563 7512 7567
subst 7516 7530 7518 7560 7568
subst 7516 7518 7507 7528 7569
+ 7511 255
+ 7514 254
= 7572 7561
spec 5393 5 5394
refl 7571
law 7575
subst 7573 255 7512 7574 7576
+ 1 254
= 7508 7578
spec 7540 17 7541
refl 256
law 7581
subst 7579 254 7511 7580 7582
subst 7510 7571 7513 7577 7583
subst 7510 7513 7507 7570 7584
subst 7509 256 7507 7585 7582
+ 5268 268
+ 5280 746
= 7588 1
+ 5 7511
+ 231 7590
+ 17 7514
+ 249 7592
= 7593 1
+ 231 7511
+ 5 7595
+ 249 7514
+ 17 7597
= 7598 25
+ 249 113
+ 112 5391
= 7600 7601
+ 247 8
+ 5 7538
= 7603 7604
all 7605
spec 34 231 647
spec 7606 17 7607
spec 7602 249 7608
refl 7596
law 7610
subst 7599 7595 7506 7609 7611
+ 249 25
+ 17 5391
= 7613 7614
spec 7606 5 7607
spec 7615 7511 7616
subst 7594 7596 7507 7612 7617
+ 249 268
+ 231 7619
+ 247 746
+ 249 7621
= 7622 5391
= 7621 1
+ 5 254
+ 17 252
= 7626 25
refl 7625
law 7628
subst 7627 254 7511 7580 7629
spec 7548 17 7555
subst 7624 7625 7590 7630 7631
refl 7620
law 7633
subst 7623 7619 7590 7632 7634
+ 5280 1
+ 249 7538
= 7636 7637
+ 247 5
+ 7639 1
= 7640 7603
all 7641
spec 23 231 647
spec 7642 249 7643
spec 7638 268 7644
subst 7589 7620 7591 7635 7645
subst 7589 7591 7507 7618 7646
+ 5268 18
+ 5280 350
= 7649 7636
refl 7648
law 7651
subst 7650 18 268 1512 7652
+ 1 350
= 7504 7654
refl 7503
law 7656
subst 7655 250 5268 7542 7657
subst 7505 7648 7587 7653 7658
subst 7505 7587 7507 7647 7659
subst 7505 7507 256 7586 7660
+ 5041 1
= 7662 7504
subst 7663 18 113 7112 7657
subst 7502 7503 256 7661 7664
+ 1 237
= 7666 7501
= 1 6030
refl 248
law 7669
subst 7668 248 250 647 7670
refl 7500
law 7672
subst 7667 250 248 7671 7673
subst 7499 7500 256 7665 7674
+ 127 247
+ 112 7676
+ 1 7677
= 1 7498
+ 7676 269
+ 231 2275
+ 5 127
+ 7681 7682
= 7683 1
+ 1 7514
+ 127 7685
+ 127 2275
+ 5 7687
+ 231 7688
= 7689 1
+ 127 7514
+ 1 7691
+ 231 7687
+ 5 7693
= 7694 8
+ 231 128
+ 127 236
= 7696 7697
+ 249 8
+ 5 5391
= 7699 7700
all 7701
spec 34 127 647
spec 7702 112 7703
spec 7698 247 7704
refl 7692
law 7706
subst 7695 7691 7677 7705 7707
+ 231 8
+ 5 236
= 7709 7710
spec 7702 1 7703
spec 7711 7514 7712
subst 7690 7692 7678 7708 7713
+ 247 269
+ 127 7715
+ 2275 7682
+ 231 7717
= 7718 236
= 7717 1
+ 1 252
+ 5 7494
= 7722 8
+ 1 2275
= 7550 7724
spec 15 247 647
spec 7725 112 7726
refl 7721
law 7728
subst 7723 252 7514 7727 7729
+ 2332 8
+ 2332 1
+ 5 7732
= 7731 7733
all 7734
spec 34 247 647
spec 7735 1 7736
spec 7552 112 7737
subst 7720 7721 7685 7730 7738
refl 7716
law 7740
subst 7719 7715 7685 7739 7741
+ 7681 1
+ 231 7550
= 7743 7744
+ 2427 1
= 7746 7699
all 7747
spec 23 127 647
spec 7748 247 7749
spec 7745 269 7750
subst 7684 7716 7686 7742 7751
subst 7684 7686 7678 7714 7752
+ 7676 113
+ 7681 237
= 7755 7743
refl 7754
law 7757
subst 7756 113 269 7482 7758
= 7498 7666
spec 7725 127 7726
refl 7497
law 7762
subst 7760 248 7676 7761 7763
subst 7499 7754 7680 7759 7764
subst 7499 7680 7678 7753 7765
subst 7679 7497 7678 7766 7763
+ 7514 833
+ 7687 7512
= 7769 1
+ 1 7676
+ 112 7771
all 7711
spec 34 112 647
spec 7773 1 7774
spec 7524 7676 7775
+ 247 833
+ 112 7777
+ 2275 7512
+ 127 7779
= 7780 128
= 7779 1
+ 1 248
+ 5 6030
= 7784 8
refl 7783
law 7786
subst 7785 248 7676 7761 7787
spec 7552 127 7737
subst 7782 7783 7771 7788 7789
refl 7778
law 7791
subst 7781 7777 7771 7790 7792
+ 7687 1
+ 127 7550
= 7794 7795
+ 255 1
= 7797 7709
all 7798
spec 23 112 647
spec 7799 247 7800
spec 7796 833 7801
subst 7770 7778 7772 7793 7802
subst 7770 7772 7678 7776 7803
+ 7514 128
+ 7687 255
= 7806 7794
spec 2250 1 2251
refl 7805
law 7809
subst 7807 128 833 7808 7810
+ 1 255
= 7495 7812
refl 253
law 7814
subst 7813 252 7514 7727 7815
subst 7496 7805 7768 7811 7816
subst 7496 7768 7678 7804 7817
subst 7496 7678 7497 7767 7818
subst 7496 7497 256 7675 7819
intro 7820
intro 7821
gen 7822
gen 7823
gen 7824
gen 7825
gen 7826
gen 7827
gen 7828
gen 7829
mp 267 7493 7830
intro 7831
+ 236 350
+ 237 350
= 7833 7834
+ 232 1
= 7746 7836
= 2427 232
imp 7837 7838
+ 2346 1
= 7840 8
= 2346 5
imp 7841 7842
all 7843
spec 40 236 647
spec 7844 237 7845
spec 7839 350 7846
mp 7835 7847 647
intro 7848
+ 2427 233
= 7850 1
+ 232 113
+ 6436 237
= 7853 1
+ 233 18
+ 595 350
= 7856 1
+ 17 748
+ 5 7858
+ 232 233
= 1 7860
= 7860 1
+ 7682 746
+ 6808 748
= 7864 1
+ 127 746
+ 5 7866
+ 231 748
+ 17 7868
= 7869 25
= 7868 1
+ 17 233
+ 112 595
= 7873 113
refl 7872
law 7875
subst 7874 233 748 2252 7876
+ 231 113
+ 112 236
= 7878 7879
spec 7702 17 7703
spec 7880 112 7881
subst 7871 7872 7858 7877 7882
refl 7867
law 7884
subst 7870 7866 7858 7883 7885
+ 6808 1
+ 17 236
= 7887 7888
+ 112 8
= 159 7890
all 7891
spec 23 5 647
spec 7892 127 7893
spec 7889 746 7894
subst 7865 7867 7859 7886 7895
+ 7682 350
+ 6808 233
= 7898 7887
refl 7897
law 7900
subst 7899 350 746 836 7901
+ 1 233
= 7860 7903
spec 2250 5 2251
refl 7834
law 7906
subst 7904 237 7682 7905 7907
subst 7862 7897 7863 7902 7908
subst 7862 7863 7859 7896 7909
subst 7861 7834 7859 7910 7907
+ 748 268
+ 2176 746
= 7913 1
+ 17 127
+ 5 7915
+ 112 7916
+ 112 231
+ 17 7918
+ 127 7919
= 7920 1
+ 112 7915
+ 5 7922
+ 127 7918
+ 17 7924
= 7925 25
+ 127 113
+ 112 128
= 7927 7928
spec 7773 17 7774
spec 7929 127 7930
refl 7923
law 7932
subst 7926 7922 7858 7931 7933
+ 127 25
+ 17 128
= 7935 7936
spec 7773 5 7774
spec 7937 7915 7938
subst 7921 7923 7859 7934 7939
+ 127 268
+ 112 7941
+ 231 746
+ 127 7943
= 7944 128
= 7943 1
+ 5 133
+ 17 3164
= 7948 25
spec 2250 17 2251
refl 7947
law 7951
subst 7949 133 7915 7950 7952
+ 231 25
= 7954 7888
spec 7702 5 7703
spec 7955 17 7956
subst 7946 7947 7916 7953 7957
refl 7942
law 7959
subst 7945 7941 7916 7958 7960
+ 2176 1
= 7962 7697
spec 7799 127 7800
spec 7963 268 7964
subst 7914 7942 7917 7961 7965
subst 7914 7917 7859 7940 7966
+ 748 18
+ 2176 350
= 7969 7962
refl 7968
law 7971
subst 7970 18 268 1512 7972
= 7856 7654
refl 7855
law 7975
subst 7974 233 748 2252 7976
subst 7857 7968 7912 7973 7977
subst 7857 7912 7859 7967 7978
subst 7857 7859 7834 7911 7979
= 7666 7856
+ 595 1
= 7982 7856
subst 7983 18 113 7112 7976
subst 7981 233 232 6881 7984
subst 7854 7855 7834 7980 7985
+ 1 7919
= 1 7853
+ 6808 269
+ 6810 7682
= 7990 1
+ 1 7918
+ 17 7992
+ 5 113
= 7890 7994
spec 7525 1 7526
spec 7995 7918 7996
+ 231 269
+ 17 7998
+ 249 7682
+ 112 8000
= 8001 113
= 8000 1
+ 1 3164
+ 5 3183
= 8005 8
spec 5393 112 5394
refl 8004
law 8008
subst 8006 3164 7918 8007 8009
spec 7606 1 7607
spec 7701 112 8011
subst 8003 8004 7992 8010 8012
refl 7999
law 8014
subst 8002 7998 7992 8013 8015
+ 6810 1
= 8017 7601
spec 7565 231 7566
spec 8018 269 8019
subst 7991 7999 7993 8016 8020
subst 7991 7993 7987 7997 8021
+ 6808 113
+ 6810 237
= 8024 8017
refl 8023
law 8026
subst 8025 113 269 7482 8027
= 7853 7666
refl 7852
law 8030
subst 8029 232 6808 6834 8031
subst 7854 8023 7989 8028 8032
subst 7854 7989 7987 8022 8033
subst 7988 7852 7987 8034 8031
+ 1558 746
+ 5 249
+ 8037 748
= 8038 1
+ 1 7943
+ 249 748
+ 5 8041
= 8042 8
= 8041 1
+ 112 3183
= 8045 113
refl 7948
law 8047
subst 8046 3164 7918 8007 8048
spec 7602 112 7608
subst 8044 7948 7919 8049 8050
refl 8040
law 8052
subst 8043 7943 7919 8051 8053
+ 8037 1
= 8055 7700
spec 22 231 2907
spec 8056 746 8057
subst 8039 8040 7987 8054 8058
+ 1558 350
+ 8037 233
= 8061 8055
refl 8060
law 8063
subst 8062 350 746 836 8064
= 7850 7903
spec 5393 1 5394
refl 7833
law 8068
subst 8066 236 1558 8067 8069
subst 7851 8060 8036 8065 8070
subst 7851 8036 7987 8059 8071
subst 7851 7987 7852 8035 8072
subst 7851 7852 7834 7986 8073
mp 7835 7849 8074
intro 8075
intro 8076
gen 8077
gen 8078
gen 8079
gen 8080
gen 8081
gen 8082
mp 246 7832 8083
intro 8084
imp 117 89
= 221 220
= 25 112
imp 8088 89
all 8089
imp 8090 89
= 113 127
imp 8092 89
all 8093
imp 8094 89
= 220 4879
= 17 112
imp 8096 8097
imp 8095 8098
= 4879 221
= 112 5
imp 8100 8101
imp 989 8102
all 8103
spec 226 5 647
spec 8104 17 8105
spec 8099 1 8106
= 128 5
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
= 8 127
imp 8113 89
all 8114
imp 8115 89
imp 8112 8116
spec 206 17 647
spec 8117 5 8118
mp 8086 8119 647
mp 8091 8107 8120
= 1 4893
subst 8122 220 221 647 4906
mp 8087 8121 8123
subst 4117 5 17 8124 4119
mp 37 647 8125
intro 8126
= 4879 220
= 112 17
imp 8128 8129
imp 132 8130
= 236 17
imp 8132 89
all 8133
imp 8134 89
imp 8135 4886
all 8136
spec 226 17 647
spec 8137 5 8138
spec 8131 1 8139
mp 117 8140 647
mp 222 8141 647
mp 37 647 8142
intro 8143
mp 8086 8127 8144
intro 8145
dne 8146
intro 8147
gen 8148
gen 8149
gen 8150
mp 230 8085 8151
intro 8152
= 2875 0
= 127 1
= 127 128
= 1 3921
refl 3919
law 8158
subst 8157 3919 112 3925 8159
subst 8156 0 1 3132 8160
subst 8155 113 17 647 8161
intro 8162
+ 64 1
= 8164 0
= 1881 0
imp 8166 191
spec 218 64 647
spec 8167 1 8168
+ 1248 5
= 8170 1
* 5 168
= 1 8172
mulS 1 5
law 8174
refl 2875
law 8176
subst 8173 2875 8164 8175 8177
subst 8171 2875 0 647 8178
mp 8165 8169 8179
mp 191 8163 8180
intro 8181
+ 4893 2875
+ 4893 0
= 8183 8184
+ 1 8172
= 8186 1109
= 8172 0
imp 8187 8188
* 17 1005
+ 1 8190
= 8191 13
= 8190 5
imp 8192 8193
all 8194
spec 46 2875 647
spec 8195 0 8196
spec 8189 4893 8197
* 127 168
+ 8199 8172
= 8200 1
* 113 6
* 237 168
= 8203 1
* 17 6
* 112 168
= 8206 1
+ 8199 0
= 1 8208
add0 4893
law 8210
refl 8184
law 8212
subst 8209 8184 4893 8211 8213
= 1 8199
refl 4893
law 8216
subst 8215 4893 8205 647 8217
subst 8207 4893 8184 8214 8218
* 1 168
= 8203 8220
refl 8202
law 8222
subst 8221 113 17 647 8223
subst 8204 8205 8184 8219 8224
+ 1775 112
+ 64 8226
+ 1 8227
= 1 8203
* 269 444
* 7682 4002
= 8231 1
+ 1 64
+ 8233 8226
+ 5 1248
+ 8235 1
+ 5 1881
= 8236 8237
spec 22 64 2907
spec 8238 8226 8239
* 1 444
* 112 444
+ 8241 8242
* 5 4002
* 127 4002
+ 8244 8245
= 8246 1
+ 8233 8242
+ 8235 8245
= 8249 8236
= 8245 1
+ 112 1775
spec 834 1775 835
* 112 51
+ 8254 148
* 127 51
+ 8256 146
= 8257 1
+ 112 148
+ 127 146
= 8260 128
refl 8259
law 8262
subst 8261 148 1775 3752 8263
= 8257 3901
spec 53 112 647
refl 8255
law 8267
subst 8265 8254 112 8266 8268
subst 8258 8259 8252 8264 8269
* 127 375
+ 8256 295
= 8271 8272
spec 794 51 795
spec 8273 5 8274
subst 8251 8255 8252 8270 8275
subst 8251 8252 8226 8253 8276
refl 8248
law 8278
subst 8250 8242 8226 8277 8279
+ 1 8245
= 8246 8281
= 8244 1
+ 52 64
+ 2811 1248
+ 1 1248
= 8285 8286
refl 8284
law 8288
subst 8287 52 1 2814 8289
spec 2820 5 2821
subst 8283 8284 8233 8290 8291
refl 8243
law 8293
subst 8282 8241 8233 8292 8294
subst 8247 8248 8234 8280 8295
* 7682 1
+ 59 295
= 8297 8298
spec 79 112 3477
spec 8299 444 8300
subst 8232 8243 8234 8296 8301
subst 8232 8234 8228 8240 8302
* 269 6
* 7682 168
= 8305 8297
refl 8304
law 8307
subst 8306 6 444 1065 8308
subst 8221 113 269 7482 8223
subst 8204 8304 8230 8309 8310
subst 8204 8230 8228 8303 8311
subst 8229 8202 8228 8312 8223
+ 8226 8233
+ 1885 127
+ 8315 8235
= 8316 1
+ 64 112
+ 1 8318
+ 1775 8319
+ 1248 127
+ 5 8321
+ 1885 8322
= 8323 1
+ 1775 8318
+ 1 8325
+ 1885 8321
+ 5 8327
= 8328 8
+ 1885 1881
+ 1248 3746
= 8330 8331
spec 6761 64 6762
spec 8332 112 8333
refl 8326
law 8335
subst 8329 8325 8227 8334 8336
+ 1885 8
+ 5 3746
= 8338 8339
spec 6761 1 6762
spec 8340 8318 8341
subst 8324 8326 8228 8337 8342
+ 112 8233
+ 1775 8344
+ 127 8235
+ 1885 8346
= 8347 3746
= 8346 1
+ 112 64
+ 1 8350
+ 127 1248
+ 5 8352
= 8353 8
spec 834 64 835
refl 8351
law 8356
subst 8354 8350 8318 8355 8357
spec 7524 64 7775
subst 8349 8351 8319 8358 8359
refl 8345
law 8361
subst 8348 8344 8319 8360 8362
+ 8315 1
+ 1885 128
= 8364 8365
spec 6798 112 6799
spec 8366 8233 8367
subst 8317 8345 8320 8363 8368
subst 8317 8320 8228 8343 8369
+ 8226 2875
+ 8315 8172
= 8372 8364
= 8172 1
= 8172 59
subst 8375 6 444 1065 8177
subst 8374 8241 8233 8292 8376
refl 8371
law 8378
subst 8373 2875 8233 8377 8379
= 8200 8186
= 8199 1
= 8199 295
subst 8383 6 444 1065 8217
subst 8382 8242 8226 8277 8384
refl 8183
law 8386
subst 8381 4893 8226 8385 8387
subst 8201 8371 8314 8380 8388
subst 8201 8314 8228 8370 8389
subst 8201 8228 8202 8313 8390
subst 8201 8202 8184 8225 8391
mp 8185 8198 8392
mp 8154 8182 8393
mp 8129 647 8394
intro 8395
gen 8396
mp 116 647 8397
intro 8398
dne 8399
intro 8400
intro 8401
gen 8402
gen 8403
gen 8404
mp 227 8153 8405
intro 8406
+ 5 193
= 8408 0
= 193 0
imp 8409 8410
imp 217 8411
all 8412
= 1109 0
= 0 0
imp 8414 8415
ind 217
intro 2773
mp 8416 8417 8418
= 9 0
nz 8
law 8421
s 18
= 8423 1
+ 17 6
= 1 8425
addS 5 1
law 8427
refl 8408
law 8429
subst 8426 8408 9 8428 8430
subst 8424 8408 0 647 8431
mp 8420 8422 8432
intro 8433
dne 8434
intro 8435
intro 8436
gen 8437
mp 8413 8419 8438
gen 8439
mp 219 8407 8440
intro 8441
= 169 17
imp 8443 89
all 8444
imp 8445 89
spec 181 5 647
spec 1092 1 1093
spec 4145 5 8448
imp 3276 89
imp 8450 1014
imp 121 8451
spec 210 5 647
spec 8452 1 8453
mp 108 8454 647
mp 187 8455 647
mp 186 8449 8456
mp 204 8457 647
mp 8446 8447 8458
intro 8459
dne 8460
intro 8461
intro 8462
gen 8463
gen 8464
mp 215 8442 8465
intro 8466
spec 475 1 647
+ 472 5
= 8469 1
= 1 112
= 1 133
refl 135
law 8473
subst 8472 135 17 647 8474
refl 17
law 8476
subst 8471 17 135 8475 8477
= 8469 128
+ 51 269
+ 112 193
+ 127 6
= 1 8482
= 8482 1
+ 112 375
+ 127 444
= 8486 1
+ 51 113
+ 51 237
= 8489 375
refl 8488
law 8491
subst 8490 113 269 7482 8492
+ 127 375
+ 51 128
= 8494 8495
spec 7773 51 7774
spec 8496 1 8497
subst 8487 8488 8480 8493 8498
= 8482 128
refl 8481
law 8501
subst 8500 193 375 1121 8502
subst 8484 8485 8480 8499 8503
subst 8483 8481 8480 8504 8502
+ 501 1
+ 574 5
= 8507 1
+ 574 1
= 8509 8495
spec 2590 112 2591
spec 8510 1 8511
subst 8508 8488 8480 8493 8512
= 8469 13
refl 1010
law 8515
subst 8514 1005 501 3935 8516
subst 8470 8506 8480 8513 8517
subst 8470 8480 8481 8505 8518
subst 8479 193 5 4904 8519
subst 8470 135 17 8478 8520
mp 4140 8468 8521
intro 8522
mp 477 647 8523
intro 8524
gen 8525
mp 196 4876 8526
intro 8527
dne 8528
mp 4143 647 8529
intro 8530
= 112 1
= 112 113
= 1 3919
add0 17
law 8535
refl 1051
law 8537
subst 8534 1051 17 8536 8538
subst 8533 0 1 3132 8539
subst 8532 25 5 647 8540
mp 37 647 8541
intro 8542
dne 8543
mp 4143 647 8544
intro 8545
mp 192 8531 8546
intro 8547
dne 8548
mp 4143 647 8549
intro 8550
gen 8551
mp 107 647 8552
intro 8553
dne 8554
intro 8555
intro 8556
gen 8557
gen 8558
mp 211 8467 8559
intro 8560
imp 186 89
= 8 168
imp 8563 89
all 8564
imp 8565 89
imp 8562 8566
all 8567
imp 206 8568
all 8569
imp 97 89
imp 8571 929
all 8572
ind 206
mp 97 647 944
intro 8575
dne 8576
intro 8577
gen 8578
mp 8573 8574 8579
= 25 1005
imp 8581 89
all 8582
imp 8583 89
= 8 472
imp 8585 89
all 8586
imp 8587 89
spec 174 17 4154
spec 8117 1 647
= 473 6
imp 8591 89
all 8592
imp 8593 89
imp 8111 8594
spec 175 17 647
spec 8595 1 8596
mp 121 8597 647
subst 1089 193 5 4904 8598
mp 4143 647 8599
intro 8600
mp 3022 8590 8601
mp 3270 8589 8602
subst 8588 193 5 4904 8603
mp 8584 647 8604
intro 8605
gen 8606
mp 196 4876 8607
intro 8608
dne 8609
mp 8566 647 8610
intro 8611
= 8 1005
imp 8613 89
all 8614
imp 8615 89
spec 97 6 647
subst 8616 0 1 3132 8617
mp 8566 647 8618
intro 8619
mp 192 8612 8620
intro 8621
dne 8622
intro 8623
gen 8624
intro 8625
gen 8626
mp 8570 8580 8627
mp 207 8561 8628
intro 8629
imp 8410 89
= 6 193
imp 8632 89
all 8633
imp 8634 89
imp 8631 8635
imp 198 8636
all 8637
imp 8415 89
= 0 193
imp 8640 89
all 8641
imp 8642 89
imp 8639 8643
ind 198
mp 8415 647 2773
intro 8646
dne 8647
intro 8648
mp 8644 8645 8649
= 193 193
spec 8633 1 647
refl 193
law 8653
mp 8651 8652 8654
intro 8655
intro 8656
intro 8657
gen 8658
mp 8638 8650 8659
mp 199 8630 8660
intro 8661
mp 186 8449 647
spec 109 5 4564
subst 4117 5 1 647 4119
mp 927 8664 8665
mp 204 8663 8666
mp 8446 8447 8667
intro 8668
intro 8669
gen 8670
gen 8671
mp 190 8662 8672
intro 8673
nz 1
law 8675
= 8408 1049
+ 1 6
= 8678 1109
= 6 0
imp 8679 8680
+ 1 168
= 8682 13
= 168 5
imp 8683 8684
all 8685
spec 46 193 647
spec 8686 0 8687
spec 8681 5 8688
= 8425 1
+ 168 5
= 8691 1
subst 8692 5 1049 4059 647
+ 51 13
= 1 8691
+ 4002 5
= 8696 1
+ 51 18
= 8698 375
refl 2588
law 8700
subst 8699 8 13 3484 8701
+ 51 25
= 4674 8703
spec 2590 5 2591
spec 8704 1 8705
subst 8697 2588 8694 8702 8706
= 8691 13
refl 7
law 8709
subst 8708 6 444 1065 8710
subst 8692 2587 8694 8707 8711
subst 8695 7 8694 8712 8710
+ 17 444
= 8714 1
+ 17 375
= 8716 8703
all 7995
spec 34 5 647
spec 8718 51 8719
spec 8717 1 8720
subst 8715 2588 8694 8702 8721
= 8425 25
subst 8723 193 375 1121 8430
subst 8690 2890 8694 8722 8724
subst 8690 8694 7 8713 8725
subst 8690 7 1049 8693 8726
mp 8677 8689 8727
mp 8410 8676 8728
mp 89 647 8729
intro 8730
gen 8731
mp 179 647 8732
intro 8733
dne 8734
intro 8735
gen 8736
mp 182 8674 8737
intro 8738
spec 1077 1 647
= 3197 193
= 1 135
refl 25
law 8743
subst 8742 25 5 647 8744
subst 4117 5 25 8745 4119
= 3197 1
+ 51 42
s 25
= 1 3198
= 3198 1
+ 42 51
+ 5 112
+ 8753 51
= 8754 1
+ 1 4002
spec 2891 17 2893
+ 1 974
+ 5 1003
= 8759 8
spec 1510 51 1511
refl 8758
law 8762
subst 8760 974 4002 8761 8763
+ 8753 1
= 8765 7994
spec 22 17 2907
spec 8766 51 8767
subst 8755 8758 8756 8764 8768
subst 8755 8756 8748 8757 8769
s 42
= 1 8754
+ 42 0
s 8773
+ 8753 0
s 8775
= 8776 193
add0 42
law 8778
refl 8774
law 8780
subst 8777 8773 42 8779 8781
addS 42 0
law 8783
subst 8755 8774 8771 8782 8784
refl 8752
law 8786
subst 8772 8752 8771 8785 8787
= 3198 193
spec 1510 1 1511
refl 8749
law 8791
subst 8789 25 42 8790 8792
subst 8751 8771 8752 8788 8793
subst 8751 8752 8748 8770 8794
subst 8750 8749 8748 8795 8792
+ 501 5
= 8797 1
+ 51 135
= 8799 375
refl 8703
law 8801
subst 8800 25 42 8790 8802
= 8506 8488
spec 2590 17 2591
spec 8804 1 8805
subst 8798 8703 8748 8803 8806
= 3197 13
= 1005 1
= 1 1003
= 1003 1
= 3920 193
refl 1052
law 8813
subst 8812 1051 17 8536 8814
addS 17 0
law 8816
subst 8811 1052 168 8815 8817
refl 974
law 8819
subst 8810 974 168 8818 8820
subst 8809 974 4002 8761 8821
refl 169
law 8823
subst 8808 168 4002 8822 8824
subst 8747 4674 8748 8807 8825
subst 8747 8748 8749 8796 8826
subst 8741 25 5 8746 8827
mp 170 8740 8828
intro 8829
mp 1079 647 8830
intro 8831
gen 8832
mp 107 647 8833
intro 8834
dne 8835
intro 8836
gen 8837
gen 8838
mp 176 8739 8839
intro 8840
spec 130 1 647
+ 113 5
= 8843 18
= 981 113
= 237 112
imp 8845 8846
= 7836 8
= 232 5
imp 8848 8849
all 8850
spec 40 113 647
spec 8851 17 8852
spec 8847 5 8853
+ 237 17
= 8855 1
+ 1 8753
+ 133 5
= 1 8858
= 8858 1
+ 7915 5
= 8861 1
+ 5 269
spec 8718 1 8719
spec 32 112 8864
+ 17 237
= 8866 25
refl 7994
law 8868
subst 8867 113 269 7482 8869
+ 7915 1
= 8871 7936
spec 7892 112 7893
spec 8872 1 8873
subst 8862 7994 8863 8870 8874
subst 8862 8863 8857 8865 8875
= 8858 13
spec 834 5 835
refl 159
law 8879
subst 8877 135 8753 8878 8880
subst 8860 8765 8857 8876 8881
subst 8859 159 8857 8882 8880
+ 269 5
+ 7682 17
= 8885 1
+ 1 135
= 7947 8
refl 8887
law 8889
subst 8888 135 8753 8878 8890
+ 7682 1
= 8892 7523
spec 22 112 2907
spec 8893 5 8894
subst 8886 8887 8857 8891 8895
= 8855 42
refl 8843
law 8898
subst 8897 113 269 7482 8899
subst 8856 8884 8857 8896 8900
subst 8856 8857 159 8883 8901
subst 8856 159 18 647 8902
mp 8844 8854 8903
mp 114 8842 8904
intro 8905
mp 132 647 8906
intro 8907
gen 8908
mp 162 647 8909
intro 8910
dne 8911
intro 8912
gen 8913
gen 8914
gen 8915
mp 167 8841 8916
intro 8917
= 3830 146
imp 8919 89
all 8920
imp 8921 89
= 3842 3674
imp 8923 89
all 8924
imp 8925 89
+ 1775 295
+ 3674 8927
= 8928 146
spec 8924 8927 647
+ 1885 64
+ 3693 8931
= 8932 1313
= 1 254
refl 255
law 8935
subst 8934 255 127 647 8936
subst 1156 127 255 8937 1550
* 254 5
+ 1885 8939
+ 3693 8940
* 254 1
= 8941 8942
subst 7111 113 17 647 7110
subst 8471 17 113 8944 8477
= 8941 1
+ 1775 6095
+ 2203 8947
+ 64 8948
* 255 113
* 254 237
= 1 8951
= 8951 1
* 7512 269
* 7511 7682
= 8955 1
+ 64 1775
+ 2203 6095
+ 8957 8958
+ 1248 1885
+ 4238 6106
+ 8960 8961
= 8962 1
+ 1775 8958
+ 64 8964
+ 1885 8961
+ 1248 8966
= 8967 1881
spec 6757 6095 6763
refl 8965
law 8970
subst 8968 8964 8948 8969 8971
+ 8960 1
= 8973 8331
spec 7169 1775 7170
spec 8974 8958 8975
subst 8963 8965 8949 8972 8976
* 5 269
* 231 269
+ 8978 8979
* 17 7682
* 249 7682
+ 8981 8982
= 8983 1
+ 8957 8979
+ 8960 8982
= 8986 8973
= 8982 1
+ 301 3674
+ 2214 3693
= 8990 1
+ 2203 3674
+ 4238 3693
= 8993 6482
refl 8992
law 8995
subst 8994 3674 6095 6326 8996
+ 1 3693
= 8990 8998
refl 8989
law 9000
subst 8999 301 2203 4284 9001
subst 8991 8992 8958 8997 9002
spec 1385 1 1386
spec 2216 112 9004
subst 8988 8989 8958 9003 9005
refl 8985
law 9007
subst 8987 8979 8958 9006 9008
+ 1 8982
= 8983 9010
= 8981 1
+ 59 1775
+ 69 1885
= 9014 3747
refl 9013
law 9016
subst 9015 59 64 1930 9017
spec 72 112 3457
subst 9012 9013 8957 9018 9019
refl 8980
law 9021
subst 9011 8978 8957 9020 9022
subst 8984 8985 8959 9009 9023
* 7511 1
+ 70 694
= 9025 9026
spec 1502 231 1503
spec 9027 269 9028
subst 8956 8980 8959 9024 9029
subst 8956 8959 8949 8977 9030
* 7512 113
* 7511 237
= 9033 9025
refl 9032
law 9035
subst 9034 113 269 7482 9036
* 1 237
= 8951 9038
refl 8950
law 9040
subst 9039 255 7512 7574 9041
subst 8953 9032 8954 9037 9042
subst 8953 8954 8949 9031 9043
subst 8952 8950 8949 9044 9041
+ 2203 1775
+ 64 9046
+ 6095 9047
+ 4238 1885
+ 1248 9049
+ 6106 9050
= 9051 1
+ 6095 9046
+ 64 9053
+ 6106 9049
+ 1248 9055
= 9056 1881
= 9055 1
+ 6095 1775
+ 2203 9059
+ 6106 1885
+ 4238 9061
= 9062 6482
spec 6236 1775 6237
refl 9060
law 9065
subst 9063 9059 8947 9064 9066
+ 6106 6482
+ 4238 6234
= 9068 9069
spec 6294 2203 6295
spec 9070 1775 9071
subst 9058 9060 8948 9067 9072
refl 9054
law 9074
subst 9057 9053 8948 9073 9075
+ 6106 1881
+ 1248 6234
= 9077 9078
spec 6294 64 6295
spec 9079 9046 9080
subst 9052 9054 8949 9076 9081
+ 1775 2239
+ 6095 9083
+ 6106 8940
= 9085 6234
= 8940 1
+ 64 2203
+ 1775 9088
+ 1248 4238
+ 1885 9090
= 9091 1
+ 1775 2203
+ 64 9093
+ 1885 4238
+ 1248 9095
= 9096 1881
spec 3748 2203 3749
refl 9094
law 9099
subst 9097 9093 9046 9098 9100
spec 8332 2203 8333
subst 9092 9094 9047 9101 9102
= 8940 3746
= 8939 1
* 7512 1
* 7511 5
= 9107 1
+ 59 301
+ 69 2214
= 9110 1
+ 64 301
+ 1248 2214
= 9113 1881
refl 9112
law 9115
subst 9114 301 2203 4284 9116
= 9110 6609
refl 9109
law 9119
subst 9118 59 64 1930 9120
subst 9111 9112 9088 9117 9121
spec 9027 1 9028
subst 9108 9109 9088 9122 9123
= 8939 64
refl 2239
law 9126
subst 9125 255 7512 7574 9127
subst 9105 9106 9088 9124 9128
refl 9083
law 9130
subst 9104 2239 9088 9129 9131
subst 9087 9089 9047 9103 9132
refl 9084
law 9134
subst 9086 9083 9047 9133 9135
+ 1 8940
= 8941 9137
+ 3674 9083
refl 9139
law 9140
subst 9138 3674 6095 6326 9141
subst 8946 9084 9048 9136 9142
subst 8946 9048 8949 9082 9143
subst 8946 8949 8950 9045 9144
subst 8943 113 17 8945 9145
subst 8933 255 127 8938 9146
mp 8929 8930 9147
intro 9148
mp 8926 647 9149
intro 9150
gen 9151
mp 116 647 9152
intro 9153
dne 9154
mp 8922 647 9155
intro 9156
gen 9157
mp 131 647 9158
intro 9159
dne 9160
intro 9161
intro 9162
gen 9163
gen 9164
gen 9165
gen 9166
mp 158 8918 9167
intro 9168
+ 3164 1
= 9170 133
imp 9171 89
all 9172
imp 9173 89
+ 3183 1
= 9175 3164
imp 9176 89
all 9177
imp 9178 89
+ 3164 8
= 9180 133
spec 9177 8 647
+ 3183 18
= 9183 269
+ 254 1
= 9183 9185
= 9183 1
+ 5 7918
+ 1 9188
+ 255 113
+ 254 237
= 1 9191
= 9191 1
+ 7512 269
+ 7511 7682
= 9195 1
+ 5 7992
spec 32 7918 8864
+ 5 7998
+ 17 8000
= 9200 25
refl 9199
law 9202
subst 9201 7998 7992 8013 9203
+ 7511 1
= 9205 7614
spec 7892 231 7893
spec 9206 269 9207
subst 9196 9199 9197 9204 9208
subst 9196 9197 9189 9198 9209
+ 7512 113
+ 7511 237
= 9212 9205
refl 9211
law 9214
subst 9213 113 269 7482 9215
= 9191 7666
refl 9190
law 9218
subst 9217 255 7512 7574 9219
subst 9193 9211 9194 9216 9220
subst 9193 9194 9189 9210 9221
subst 9192 9190 9189 9222 9219
+ 7918 13
+ 127 249
+ 9225 268
= 9226 1
+ 1 7512
+ 112 9228
+ 127 7590
= 9230 1
+ 112 7512
+ 1 9232
+ 127 7511
+ 5 9234
= 9235 8
spec 7937 231 7938
refl 9233
law 9238
subst 9236 9232 9188 9237 9239
spec 7524 7512 7775
subst 9231 9233 9189 9240 9241
+ 231 13
+ 112 9243
+ 127 7619
= 9245 128
= 7619 1
= 7625 8
refl 7812
law 9249
subst 9248 255 7512 7574 9250
spec 7701 5 8011
subst 9247 7812 9228 9251 9252
refl 9244
law 9254
subst 9246 9243 9228 9253 9255
+ 9225 1
+ 127 5391
= 9257 9258
spec 7799 231 7800
spec 9259 13 9260
subst 9227 9244 9229 9256 9261
subst 9227 9229 9189 9242 9262
+ 7918 8
+ 9225 18
= 9265 9257
refl 9264
law 9267
subst 9266 8 13 3484 9268
+ 1 18
= 9183 9270
refl 9180
law 9272
subst 9271 3164 7918 8007 9273
subst 9187 9264 9224 9269 9274
subst 9187 9224 9189 9263 9275
subst 9187 9189 9190 9223 9276
subst 9186 113 17 8945 9277
subst 9184 255 127 8938 9278
mp 9181 9182 9279
intro 9280
mp 9179 647 9281
intro 9282
gen 9283
mp 116 647 9284
intro 9285
dne 9286
mp 9174 647 9287
intro 9288
gen 9289
mp 131 647 9290
intro 9291
dne 9292
intro 9293
intro 9294
gen 9295
gen 9296
gen 9297
gen 9298
mp 145 9169 9299
intro 9300
= 7522 17
spec 3085 8 647
+ 231 18
= 9304 1
= 9304 13
= 1 127
= 1 232
refl 237
law 9309
subst 9308 237 112 647 9310
refl 112
law 9312
subst 9307 112 237 9311 9313
+ 1 7682
+ 232 5
= 1 9316
= 9316 1
+ 6808 5
= 9319 1
+ 5 833
spec 32 127 8864
+ 17 255
= 9323 25
refl 7523
law 9325
subst 9324 128 833 7808 9326
spec 7889 1 7894
subst 9320 7523 9321 9327 9328
subst 9320 9321 9315 9322 9329
= 9316 13
refl 981
law 9332
subst 9331 237 7682 7905 9333
subst 9318 8892 9315 9330 9334
subst 9317 981 9315 9335 9333
+ 127 13
+ 231 268
= 9338 1
+ 5 232
= 9340 8
refl 7666
law 9342
subst 9341 237 7682 7905 9343
spec 7711 5 7712
subst 9339 7666 9315 9344 9345
= 9304 236
refl 7522
law 9348
subst 9347 8 13 3484 9349
subst 9305 9337 9315 9346 9350
subst 9305 9315 981 9336 9351
subst 9306 237 112 9314 9352
subst 9305 113 17 8945 9353
mp 9302 9303 9354
intro 9355
mp 3087 647 9356
intro 9357
gen 9358
mp 116 647 9359
intro 9360
dne 9361
mp 989 647 9362
intro 9363
gen 9364
mp 116 647 9365
intro 9366
dne 9367
intro 9368
intro 9369
gen 9370
gen 9371
gen 9372
mp 126 9301 9373
intro 9374
= 1049 1
spec 106 0 647
= 1051 1
subst 9378 5 1 647 1055
mp 9376 9377 9379
intro 9380
intro 9381
gen 9382
gen 9383
mp 111 9375 9384
intro 9385
= 1021 193
spec 100 51 647
= 1 6
subst 9389 193 375 1121 8654
subst 1108 375 193 9390 1104
mp 9387 9388 9391
intro 9392
gen 9393
mp 103 9386 9394
intro 9395
spec 95 1 647
spec 3 1 647
mp 3 9397 9398
intro 9399
gen 9400
mp 98 9396 9401
intro 9402
= 1109 1
spec 90 0 647
mp 9404 9405 1113
intro 9406
gen 9407
mp 93 9403 9408
intro 9409
* 69 193
* 17 221
= 9411 9412
imp 84 9413
all 9414
* 59 0
* 5 7445
= 9416 9417
ind 84
* 69 0
= 9420 1
* 5 0
* 17 0
= 9423 70
= 1 9422
mul0 1
law 9426
refl 7445
law 9428
subst 9425 7445 0 9427 9429
refl 9422
law 9431
subst 9424 0 7445 9430 9432
= 1 9423
mul0 5
law 9435
subst 9434 9422 0 9436 9432
subst 1168 9422 9417 9433 9437
mul0 59
law 9439
subst 9421 0 9417 9438 9440
mp 9418 9419 9441
* 332 6
= 9443 1
+ 82 69
* 332 5
+ 9446 332
= 9447 1
+ 83 69
* 112 69
+ 9450 332
= 9451 1
+ 59 5
* 17 9453
+ 69 17
* 112 9455
= 9456 297
= 1 8205
mulS 5 1
law 9459
refl 221
law 9461
subst 9458 221 9453 9460 9462
refl 9454
law 9464
subst 9457 9453 221 9463 9465
= 1 9456
+ 69 1
* 112 9468
+ 9450 297
= 9469 9470
spec 810 59 811
spec 9471 5 9472
subst 9467 9454 9449 9473 9465
subst 9452 9454 9412 9466 9474
+ 1 332
= 9447 9476
refl 9445
law 9478
subst 9477 82 83 647 9479
subst 9448 9449 9412 9475 9480
mulS 69 1
law 9482
subst 9444 9445 9412 9481 9483
intro 9484
gen 9485
mp 9415 9442 9486
gen 9487
gen 9488
mp 87 9410 9489
intro 9490
* 350 5
= 9492 1
+ 1417 64
+ 1775 1248
= 9495 1
+ 70 64
+ 148 1248
+ 148 1
= 9498 9499
spec 66 1 647
spec 65 5 9501
refl 9497
law 9503
subst 9500 64 59 9502 9504
= 9495 8286
spec 65 17 9501
refl 9494
law 9508
subst 9506 1417 70 9507 9509
subst 9496 9497 77 9505 9510
* 5 113
+ 1775 59
= 9512 9513
spec 73 17 2017
spec 9514 5 9515
subst 2012 9494 77 9511 9516
* 350 1
= 9518 1516
spec 66 18 647
spec 9519 1 9520
subst 9493 1604 77 9517 9521
gen 9522
gen 9523
gen 9524
mp 81 9491 9525
intro 9526
* 17 8408
+ 69 220
= 9528 9529
imp 72 9530
all 9531
* 5 1109
+ 59 9422
= 9533 9534
ind 72
* 17 1049
= 9537 1
= 69 1
+ 59 0
+ 69 0
= 9541 9468
refl 9540
law 9543
subst 9542 0 9422 9437 9544
= 1 9541
add0 59
law 9547
subst 9546 9540 59 9548 9544
subst 9539 9540 9534 9545 9549
= 9537 70
refl 9533
law 9552
subst 9551 1109 1 1113 9553
subst 9538 59 9534 9550 9554
mp 9535 9536 9555
* 112 8425
= 9557 1
* 17 9
* 112 8423
= 9560 1
+ 68 17
* 112 18
+ 9563 112
= 9564 1
+ 71 17
+ 332 148
+ 9567 112
= 9568 1
+ 70 17
+ 69 9570
+ 148 112
+ 332 9572
+ 332 1
= 9573 9574
mulS 17 1
law 9576
subst 8122 220 9570 9577 4906
refl 9571
law 9579
subst 9575 9570 220 9578 9580
+ 9567 1
+ 332 9499
= 9582 9583
+ 564 5
+ 9585 1
+ 564 8
= 9586 9587
all 9588
spec 23 69 647
spec 9589 70 9590
spec 9584 17 9591
subst 9569 9571 9529 9581 9592
= 9564 269
refl 9562
law 9595
subst 9594 68 71 647 9596
subst 9565 9566 9529 9593 9597
mulS 17 8
law 9599
subst 9561 9562 9529 9598 9600
= 9557 297
refl 9528
law 9603
subst 9602 8408 9 8428 9604
subst 9558 9559 9529 9601 9605
intro 9606
gen 9607
mp 9532 9556 9608
gen 9609
gen 9610
mp 75 9527 9611
intro 9612
* 193 5
= 221 9614
imp 65 9615
all 9616
= 7445 48
ind 65
= 9422 1
* 0 5
= 1 9621
spec 49 1 647
refl 48
law 9624
subst 9622 48 0 9623 9625
subst 9620 0 48 9626 9427
mp 9618 9619 9627
= 8205 1
= 9455 1
+ 64 5
* 6 17
= 1 9632
spec 62 1 647
spec 61 5 9634
refl 9614
law 9636
subst 9633 9614 9631 9635 9637
= 9455 42
refl 9453
law 9640
subst 9639 59 64 647 9641
subst 9630 9631 9614 9638 9642
subst 9629 9453 9614 9643 9460
intro 9644
gen 9645
mp 9617 9628 9646
gen 9647
mp 67 9613 9648
intro 9649
* 6 193
+ 221 193
= 9651 9652
imp 61 9653
all 9654
* 193 0
+ 7445 0
= 9656 9657
ind 61
* 6 0
= 9660 1
+ 9422 0
= 1 9662
add0 7445
law 9664
refl 9657
law 9666
subst 9663 9657 7445 9665 9667
subst 1168 7445 9657 9668 9430
mul0 193
law 9670
subst 9661 0 9657 9669 9671
mp 9658 9659 9672
* 168 6
= 9674 1
+ 58 6
* 168 5
+ 9677 168
= 9678 1
+ 60 6
+ 69 5
+ 9681 168
= 9682 1
+ 60 5
s 9684
+ 9681 17
s 9686
= 9687 1
+ 9453 1
s 9689
+ 9455 5
s 9691
= 9692 1
+ 9453 193
+ 9455 6
= 9695 8678
refl 9694
law 9697
subst 9696 9453 221 9463 9698
= 1 9695
addS 9453 1
law 9701
subst 9700 9694 9690 9702 9698
subst 9693 9694 9652 9699 9703
= 9687 193
+ 9681 1
+ 9468 5
= 9706 9707
+ 332 5
+ 9709 1
+ 9574 5
= 9710 9711
all 9712
spec 29 59 647
spec 9713 1 9714
spec 9708 5 9715
refl 9685
law 9717
subst 9705 9684 9689 9716 9718
subst 9688 9690 9652 9704 9719
addS 60 5
law 9721
subst 9683 9685 9652 9720 9722
= 9678 8682
refl 9676
law 9725
subst 9724 58 60 647 9726
subst 9679 9680 9652 9723 9727
mulS 6 1
law 9729
subst 9675 9676 9652 9728 9730
intro 9731
gen 9732
mp 9655 9673 9733
gen 9734
mp 63 9650 9735
intro 9736
* 51 193
= 9738 193
imp 56 9739
all 9740
* 51 0
= 9742 0
ind 56
mul0 51
law 9745
mp 9743 9744 9746
* 51 6
= 9748 1
+ 55 51
+ 2831 51
= 9751 1
+ 55 0
s 9753
+ 2831 0
s 9755
= 9756 1
s 55
s 2831
= 9759 193
refl 9758
law 9761
subst 9760 55 1 647 9762
= 9756 193
add0 55
law 9765
refl 9754
law 9767
subst 9764 9753 55 9766 9768
subst 9757 9758 193 9763 9769
addS 55 0
law 9771
subst 9752 9754 193 9770 9772
mulS 51 1
law 9774
subst 9749 9750 193 9773 9775
intro 9776
gen 9777
mp 9741 9747 9778
mp 57 9737 9779
intro 9780
= 2811 1
+ 7445 1
+ 9422 5
= 9784 1
= 9784 13
refl 9783
law 9787
subst 9786 7445 0 9427 9788
subst 9785 2 1 9398 9789
mulS 1 0
law 9791
subst 9782 9783 1 9790 9792
gen 9793
mp 54 9781 9794
intro 9795
= 4877 0
imp 49 9797
all 9798
= 681 0
ind 49
mp 9800 9801 697
= 4896 1
+ 48 0
+ 9621 0
= 9805 1
add0 48
law 9807
subst 9806 48 0 647 9808
mulS 0 1
law 9810
subst 9803 9804 0 9809 9811
intro 9812
gen 9813
mp 9799 9802 9814
mp 50 9796 9815
intro 9816
= 113 25
imp 9818 8129
= 128 8
imp 9820 4885
all 9821
spec 40 17 647
spec 9822 5 9823
spec 9819 1 9824
= 135 1
= 8753 1
spec 14 5 1103
subst 9827 13 8 9828 647
subst 9826 42 8 9829 8790
mp 36 9825 9830
intro 9831
gen 9832
gen 9833
gen 9834
mp 47 9817 9835
intro 9836
+ 17 193
= 9838 8408
imp 9839 37
imp 38 9840
all 9841
= 1049 1109
imp 9843 104
ind 38
subst 9378 1109 1 1113 647
subst 3276 1049 1 9846 4059
intro 9847
mp 9844 9845 9848
= 8749 9
inj 25 8
law 9851
+ 112 6
= 9853 1
subst 9854 8408 9 8428 647
= 1 9853
addS 17 1
law 9857
refl 9838
law 9859
subst 9856 9838 8749 9858 9860
subst 8751 9838 9 9855 9861
mp 9850 9852 9862
mp 36 647 9863
intro 9864
intro 9865
gen 9866
mp 9842 9849 9867
gen 9868
gen 9869
mp 41 9837 9870
intro 9871
+ 112 18
= 9873 1
+ 350 5
= 9875 1
+ 268 1
+ 746 1
= 9878 7520
spec 7892 17 7893
spec 9879 1 9880
= 9875 13
refl 19
law 9883
subst 9882 18 268 1512 9884
subst 9876 9877 31 9881 9885
= 1 9875
+ 350 1
= 9888 7519
spec 7565 5 7566
spec 9889 1 9890
subst 9887 19 20 9891 9884
subst 9874 19 31 9886 9892
gen 9893
gen 9894
gen 9895
mp 35 9872 9896
intro 9897
+ 17 13
+ 135 17
= 1 9900
spec 7565 1 7566
spec 7891 5 9902
refl 26
law 9904
subst 9901 26 9899 9903 9905
= 9873 113
refl 20
law 9908
subst 9907 8 13 3484 9909
subst 9874 9899 26 9906 9910
subst 9876 20 26 9911 9891
gen 9912
gen 9913
gen 9914
mp 30 9898 9915
intro 9916
+ 18 193
+ 17 8408
= 9918 9919
imp 21 9920
all 9921
+ 8 0
+ 5 1109
= 9923 9924
ind 21
+ 18 0
= 9927 1
= 18 25
= 1 1049
refl 1109
law 9931
subst 9930 1109 1 1113 9932
subst 9929 1 1109 9933 679
add0 8
law 9935
subst 9928 8 9924 9934 9936
mp 9925 9926 9937
+ 350 6
= 9939 1
s 19
s 9875
= 9942 1
s 20
s 9873
= 9945 1
+ 17 9
+ 112 8423
= 9948 113
refl 9947
law 9950
subst 9949 9 8408 8431 9951
= 1 9948
addS 17 8
law 9954
subst 9953 9947 9944 9955 9951
subst 9946 9947 9919 9952 9956
= 9942 193
refl 9941
law 9959
subst 9958 19 20 647 9960
subst 9943 9944 9919 9957 9961
addS 18 1
law 9963
subst 9940 9941 9919 9962 9964
intro 9965
gen 9966
mp 9922 9938 9967
gen 9968
gen 9969
mp 24 9917 9970
intro 9971
+ 193 5
= 8408 9973
imp 14 9974
all 9975
= 1109 2
ind 14
= 1 5283
refl 2
law 9980
subst 9979 2 1 9398 9981
subst 9376 1 2 9982 1113
mp 9977 9978 9983
s 13
+ 6 17
= 1 9986
spec 11 1 647
spec 10 5 9988
refl 9973
law 9990
subst 9987 9973 9985 9989 9991
= 8423 193
refl 9
law 9994
subst 9993 8 13 647 9995
subst 8424 9985 9973 9992 9996
subst 8690 9 9973 9997 8428
intro 9998
gen 9999
mp 9976 9984 10000
gen 10001
mp 16 9972 10002
intro 10003
+ 6 193
s 8408
= 10005 10006
imp 10 10007
all 10008
+ 193 0
= 10010 1110
ind 10
+ 6 0
= 10013 1
subst 8632 1 1109 9933 8654
add0 193
law 10016
subst 10014 193 1110 10015 10017
mp 10011 10012 10018
+ 168 6
= 10020 1
s 7
s 8691
= 10023 1
s 9
s 8423
= 10026 193
refl 10025
law 10028
subst 10027 9 8408 8431 10029
= 10023 193
refl 10022
law 10032
subst 10031 7 9 647 10033
subst 10024 10025 10006 10030 10034
addS 6 1
law 10036
subst 10021 10022 10006 10035 10037
intro 10038
gen 10039
mp 10009 10019 10040
gen 10041
mp 12 10004 10042
intro 10043
+ 0 193
= 10045 193
imp 3 10046
all 10047
+ 0 0
= 10049 0
ind 3
mp 10050 10051 1569
+ 0 6
= 10053 1
s 2
s 5283
= 10056 193
refl 10055
law 10058
subst 10057 2 1 647 10059
addS 0 1
law 10061
subst 10054 10055 193 10060 10062
intro 10063
gen 10064
mp 10048 10052 10065
mp 4 10044 10066"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → ((((n2 + n3) = 0) → False) → ((n4 + n5) = 0))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (((n2 + n3) = 0) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((n4 + n5) = 0) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((∀ n7 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n7) = n2) → False)) → False) → ((n0 = (n6 * n6)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → ((((n0 + n1) = 0) → False) → (((n2 + n3) = (Nat.succ 0)) → ((n4 + n5) = 0))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((n4 + n5) = 0) → ((n2 + n3) = (Nat.succ 0))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → ((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → ((((n2 + n3) = 0) → False) → ((n4 + n5) = 0))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → ((∃ n6 : Nat, ((n1 + n6) = n0)) → (((n2 + n3) = 0) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) → (((n4 + n5) = 0) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n0))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n7) = n2)) → ((n0 = (n6 * n6)) → False))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → ((((n0 + n1) = 0) → False) → (((n2 + n3) = (Nat.succ 0)) → ((n4 + n5) = 0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n2 + n3) * (n2 + n3)) + (n1 * ((n4 + n5) * (n4 + n5)))) = ((Nat.succ 0) + (n0 * ((n4 + n5) * (n4 + n5))))) → (((n4 + n5) = 0) → ((n2 + n3) = (Nat.succ 0)))))))))))))))))))) :=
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
