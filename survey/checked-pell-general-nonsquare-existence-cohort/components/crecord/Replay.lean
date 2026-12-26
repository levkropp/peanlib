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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
s 2
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
v n5
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 32
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
= 24 75
imp 104 9
all 105
imp 106 9
s 49
v n8
* 108 109
s 108
+ 110 111
* 5 112
s 113
+ 114 3
= 115 55
imp 116 9
all 117
imp 118 9
+ 60 113
= 39 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 119 125
imp 126 9
imp 48 127
imp 107 128
all 129
all 130
s 39
+ 132 3
* 73 5
s 134
= 133 135
imp 136 9
all 137
imp 138 9
* 3 135
+ 140 39
= 13 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 148 9
imp 131 149
imp 150 9
imp 151 9
imp 22 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
imp 103 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 166 9
all 167
imp 168 9
all 169
all 170
* 108 32
+ 172 111
+ 173 3
= 174 5
imp 175 9
all 176
imp 177 9
imp 166 178
all 179
all 180
all 181
= 24 109
imp 183 9
all 184
imp 185 9
imp 186 69
all 187
all 188
v n6
s 190
* 191 5
s 192
= 74 193
imp 194 9
all 195
imp 196 9
* 3 193
+ 198 32
= 13 199
imp 200 9
all 201
imp 202 9
imp 203 9
imp 197 204
imp 205 9
imp 206 9
imp 189 207
imp 208 9
imp 209 9
imp 22 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
v n9
* 108 219
+ 220 111
* 5 221
s 222
+ 223 3
= 224 55
imp 225 9
all 226
imp 227 9
+ 60 222
= 39 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 228 234
imp 235 9
imp 48 236
imp 107 237
all 238
all 239
+ 76 3
= 241 135
imp 242 9
all 243
imp 244 9
+ 140 75
= 13 246
imp 247 9
all 248
imp 249 9
imp 250 9
imp 245 251
imp 252 9
imp 253 9
imp 240 254
imp 255 9
imp 256 9
imp 22 257
imp 258 9
imp 259 9
all 260
imp 261 9
imp 262 9
all 263
imp 264 9
imp 265 9
imp 218 266
imp 267 9
imp 268 9
all 269
imp 270 9
s 109
= 24 272
imp 273 9
all 274
imp 275 9
imp 276 69
all 277
all 278
s 191
* 280 5
s 281
= 74 282
imp 283 9
all 284
imp 285 9
* 3 282
+ 287 32
= 13 288
imp 289 9
all 290
imp 291 9
imp 292 9
imp 286 293
imp 294 9
imp 295 9
imp 279 296
imp 297 9
imp 298 9
imp 22 299
imp 300 9
imp 301 9
all 302
imp 303 9
imp 304 9
all 305
imp 306 9
imp 240 149
imp 308 9
imp 309 9
imp 22 310
imp 311 9
imp 312 9
all 313
imp 314 9
imp 315 9
all 316
imp 317 9
imp 318 9
imp 307 319
imp 320 9
imp 321 9
all 322
imp 323 9
* 5 5
* 325 5
= 3 326
imp 324 327
imp 271 328
all 329
all 330
all 331
all 332
* 108 13
+ 334 111
+ 335 3
= 336 5
imp 337 9
all 338
imp 339 9
* 2 13
* 341 5
+ 341 1
* 343 325
+ 1 344
+ 342 345
s 346
+ 347 3
= 348 326
imp 349 9
all 350
imp 351 9
imp 340 352
all 353
all 354
+ 1 3
= 356 13
imp 357 9
all 358
imp 359 9
* 3 3
= 13 361
imp 362 9
all 363
= 74 5
imp 365 9
all 366
imp 367 9
+ 5 3
* 2 39
* 370 32
+ 370 1
* 32 32
* 372 373
+ 1 374
+ 371 375
s 376
= 369 377
imp 378 9
all 379
imp 380 9
+ 13 3
* 39 5
= 382 383
imp 384 9
all 385
imp 386 9
* 13 13
s 388
+ 389 3
* 39 325
* 108 39
+ 392 2
+ 391 393
= 390 394
imp 395 9
all 396
imp 397 9
s 391
+ 399 3
+ 388 393
= 400 401
imp 402 9
all 403
imp 404 9
* 32 361
= 325 406
imp 407 9
imp 408 9
imp 405 409
imp 410 9
imp 411 9
imp 398 412
imp 413 9
imp 414 9
imp 387 415
imp 416 9
imp 417 9
imp 381 418
imp 419 9
imp 420 9
imp 368 421
imp 422 9
imp 423 9
all 424
imp 425 9
imp 426 9
all 427
imp 428 9
imp 364 429
imp 360 430
all 431
all 432
* 32 325
+ 172 2
+ 434 435
= 390 436
imp 437 9
all 438
imp 439 9
s 434
+ 441 3
+ 388 435
= 442 443
imp 444 9
all 445
imp 446 9
* 13 361
= 325 448
imp 449 9
* 5 3
= 451 0
+ 373 3
* 39 388
+ 454 5
= 453 455
+ 13 5
= 356 457
imp 458 9
all 459
imp 460 9
s 457
+ 462 3
* 108 75
+ 464 2
= 463 465
imp 466 9
all 467
imp 468 9
imp 469 9
imp 461 470
imp 471 9
imp 472 9
imp 456 473
imp 474 9
imp 475 9
imp 452 476
imp 477 9
imp 478 9
all 479
imp 480 9
imp 481 9
all 482
imp 483 9
imp 450 484
imp 447 485
imp 440 486
all 487
all 488
all 489
v n17
= 24 491
imp 492 9
all 493
imp 494 9
imp 495 69
all 496
all 497
v n15
s 499
* 500 5
s 501
= 74 502
imp 503 9
all 504
imp 505 9
* 3 502
+ 507 32
= 13 508
imp 509 9
all 510
imp 511 9
imp 512 9
imp 506 513
imp 514 9
imp 515 9
imp 498 516
imp 517 9
imp 518 9
imp 22 519
imp 520 9
imp 521 9
all 522
imp 523 9
imp 524 9
all 525
imp 526 9
v n18
* 108 528
+ 529 111
* 5 530
s 531
+ 532 3
= 533 55
imp 534 9
all 535
imp 536 9
+ 60 531
= 39 538
imp 539 9
all 540
imp 541 9
imp 542 9
imp 537 543
imp 544 9
imp 48 545
imp 107 546
all 547
all 548
v n13
s 550
+ 551 3
= 552 135
imp 553 9
all 554
imp 555 9
+ 140 550
= 13 557
imp 558 9
all 559
imp 560 9
imp 561 9
imp 556 562
imp 563 9
imp 564 9
imp 549 565
imp 566 9
imp 567 9
imp 22 568
imp 569 9
imp 570 9
all 571
imp 572 9
imp 573 9
all 574
imp 575 9
imp 576 9
imp 527 577
imp 578 9
imp 579 9
all 580
imp 581 9
s 491
= 24 583
imp 584 9
all 585
imp 586 9
imp 587 69
all 588
all 589
s 500
* 591 5
s 592
= 74 593
imp 594 9
all 595
imp 596 9
* 3 593
+ 598 32
= 13 599
imp 600 9
all 601
imp 602 9
imp 603 9
imp 597 604
imp 605 9
imp 606 9
imp 590 607
imp 608 9
imp 609 9
imp 22 610
imp 611 9
imp 612 9
all 613
imp 614 9
imp 615 9
all 616
imp 617 9
v n12
s 619
+ 620 3
= 621 135
imp 622 9
all 623
imp 624 9
+ 140 619
= 13 626
imp 627 9
all 628
imp 629 9
imp 630 9
imp 625 631
imp 632 9
imp 633 9
imp 549 634
imp 635 9
imp 636 9
imp 22 637
imp 638 9
imp 639 9
all 640
imp 641 9
imp 642 9
all 643
imp 644 9
imp 645 9
imp 618 646
imp 647 9
imp 648 9
all 649
imp 650 9
v n10
s 652
+ 653 3
= 654 25
imp 655 9
all 656
imp 657 9
+ 25 3
= 659 219
imp 660 9
all 661
imp 662 9
+ 109 3
* 550 25
= 664 665
imp 666 9
all 667
imp 668 9
* 75 39
= 670 0
* 25 25
+ 672 39
* 190 190
* 619 674
+ 675 75
= 673 676
+ 190 75
= 356 678
imp 679 9
all 680
imp 681 9
s 678
+ 683 3
* 108 550
+ 685 2
= 684 686
imp 687 9
all 688
imp 689 9
imp 690 9
imp 682 691
imp 692 9
imp 693 9
imp 677 694
imp 695 9
imp 696 9
imp 671 697
imp 698 9
= 133 678
imp 700 9
all 701
imp 702 9
+ 75 39
* 704 5
+ 705 32
= 706 25
imp 707 9
imp 703 708
imp 709 9
= 74 678
imp 711 9
all 712
imp 713 9
* 704 3
+ 715 13
= 716 190
imp 717 9
imp 714 718
imp 719 9
+ 191 3
= 721 686
imp 722 9
all 723
imp 724 9
= 241 686
imp 726 9
all 727
imp 728 9
= 133 686
imp 730 9
all 731
imp 732 9
= 74 686
imp 734 9
all 735
imp 736 9
* 108 619
+ 738 2
* 739 75
+ 740 39
* 739 741
+ 742 32
* 739 743
+ 744 13
= 652 745
imp 746 9
imp 737 747
imp 748 9
imp 749 9
imp 733 750
imp 751 9
imp 752 9
imp 729 753
imp 754 9
imp 755 9
imp 725 756
imp 757 9
imp 758 9
imp 720 759
imp 760 9
imp 761 9
imp 710 762
imp 763 9
imp 764 9
imp 699 765
imp 766 9
imp 767 9
imp 669 768
imp 769 9
imp 770 9
imp 663 771
imp 772 9
imp 773 9
imp 658 774
imp 775 9
imp 776 9
imp 651 777
imp 778 9
imp 779 9
imp 582 780
imp 781 9
imp 782 9
all 783
imp 784 9
imp 785 9
all 786
imp 787 9
imp 788 9
all 789
imp 790 9
imp 791 9
all 792
imp 793 9
imp 794 9
all 795
imp 796 9
imp 797 9
all 798
imp 799 9
imp 800 9
all 801
imp 802 9
imp 803 9
all 804
imp 805 9
imp 806 9
all 807
imp 808 9
imp 809 9
all 810
imp 811 9
imp 812 9
all 813
imp 814 9
imp 364 815
imp 360 816
all 817
all 818
imp 490 819
imp 433 820
imp 355 821
imp 333 822
imp 182 823
imp 171 824"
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
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 8 6
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
s 17
+ 77 1
= 78 6
imp 79 44
all 80
imp 81 44
imp 58 82
all 83
all 84
= 7 5
imp 86 44
all 87
imp 88 44
imp 89 44
all 90
= 78 5
imp 92 44
all 93
imp 94 44
imp 54 44
imp 95 96
all 97
all 98
= 1 0
imp 100 44
s 1
= 5 102
imp 103 44
all 104
imp 105 44
imp 101 106
all 107
imp 96 95
imp 58 109
all 110
all 111
s 0
s 113
+ 114 1
* 113 5
s 116
= 115 117
imp 118 44
all 119
imp 120 44
* 1 117
+ 122 113
= 17 123
imp 124 44
all 125
imp 126 44
imp 127 44
imp 121 128
imp 129 44
v n7
= 78 131
imp 132 44
all 133
imp 134 44
* 77 62
s 136
= 7 137
imp 138 44
all 139
imp 140 44
v n4
* 1 137
+ 143 5
= 142 144
imp 145 44
all 146
imp 147 44
imp 148 44
imp 141 149
imp 150 44
s 114
* 5 152
s 153
+ 154 1
s 77
* 156 62
s 157
= 155 158
imp 159 44
all 160
imp 161 44
* 1 158
+ 163 153
= 142 164
imp 165 44
all 166
imp 167 44
imp 168 44
imp 162 169
imp 170 44
imp 151 171
imp 135 172
all 173
all 174
s 62
+ 176 1
v n5
s 178
* 179 5
s 180
= 177 181
imp 182 44
all 183
imp 184 44
* 1 181
+ 186 62
= 17 187
imp 188 44
all 189
imp 190 44
imp 191 44
imp 185 192
imp 193 44
imp 194 44
imp 175 195
imp 196 44
imp 197 44
imp 130 198
imp 199 44
imp 200 44
all 201
imp 202 44
imp 203 44
all 204
imp 205 44
= 78 178
imp 207 44
all 208
imp 209 44
s 152
v n8
* 211 212
s 211
+ 213 214
* 5 215
s 216
+ 217 1
= 218 158
imp 219 44
all 220
imp 221 44
+ 163 216
= 142 223
imp 224 44
all 225
imp 226 44
imp 227 44
imp 222 228
imp 229 44
imp 151 230
imp 210 231
all 232
all 233
s 142
+ 235 1
* 176 5
s 237
= 236 238
imp 239 44
all 240
imp 241 44
* 1 238
+ 243 142
= 17 244
imp 245 44
all 246
imp 247 44
imp 248 44
imp 242 249
imp 250 44
imp 251 44
imp 234 252
imp 253 44
imp 254 44
imp 130 255
imp 256 44
imp 257 44
all 258
imp 259 44
imp 260 44
all 261
imp 262 44
imp 263 44
imp 206 264
imp 265 44
imp 266 44
all 267
imp 268 44
imp 269 44
all 270
imp 271 44
all 272
all 273
imp 274 274
* 211 62
+ 276 214
+ 277 1
= 278 5
imp 279 44
all 280
imp 281 44
imp 269 282
all 283
all 284
all 285
imp 286 286
= 78 212
imp 288 44
all 289
imp 290 44
imp 291 172
all 292
all 293
v n6
s 295
* 296 5
s 297
= 177 298
imp 299 44
all 300
imp 301 44
* 1 298
+ 303 62
= 17 304
imp 305 44
all 306
imp 307 44
imp 308 44
imp 302 309
imp 310 44
imp 311 44
imp 294 312
imp 313 44
imp 314 44
imp 130 315
imp 316 44
imp 317 44
all 318
imp 319 44
imp 320 44
all 321
imp 322 44
v n9
* 211 324
+ 325 214
* 5 326
s 327
+ 328 1
= 329 158
imp 330 44
all 331
imp 332 44
+ 163 327
= 142 334
imp 335 44
all 336
imp 337 44
imp 338 44
imp 333 339
imp 340 44
imp 151 341
imp 210 342
all 343
all 344
+ 179 1
= 346 238
imp 347 44
all 348
imp 349 44
+ 243 178
= 17 351
imp 352 44
all 353
imp 354 44
imp 355 44
imp 350 356
imp 357 44
imp 358 44
imp 345 359
imp 360 44
imp 361 44
imp 130 362
imp 363 44
imp 364 44
all 365
imp 366 44
imp 367 44
all 368
imp 369 44
imp 370 44
imp 323 371
imp 372 44
imp 373 44
all 374
imp 375 44
s 212
= 78 377
imp 378 44
all 379
imp 380 44
imp 381 172
all 382
all 383
s 296
* 385 5
s 386
= 177 387
imp 388 44
all 389
imp 390 44
* 1 387
+ 392 62
= 17 393
imp 394 44
all 395
imp 396 44
imp 397 44
imp 391 398
imp 399 44
imp 400 44
imp 384 401
imp 402 44
imp 403 44
imp 130 404
imp 405 44
imp 406 44
all 407
imp 408 44
imp 409 44
all 410
imp 411 44
imp 345 252
imp 413 44
imp 414 44
imp 130 415
imp 416 44
imp 417 44
all 418
imp 419 44
imp 420 44
all 421
imp 422 44
imp 423 44
imp 412 424
imp 425 44
imp 426 44
all 427
imp 428 44
* 5 5
* 430 5
= 1 431
imp 429 432
imp 376 433
all 434
all 435
all 436
all 437
imp 438 438
+ 113 1
= 440 17
imp 441 44
all 442
imp 443 44
* 1 1
= 17 445
imp 446 44
all 447
= 177 5
imp 449 44
all 450
imp 451 44
* 114 142
* 453 62
+ 453 113
* 62 62
* 455 456
+ 113 457
+ 454 458
s 459
= 8 460
imp 461 44
all 462
imp 463 44
* 142 5
= 25 465
imp 466 44
all 467
imp 468 44
* 17 17
s 470
+ 471 1
* 142 430
* 211 142
+ 474 114
+ 473 475
= 472 476
imp 477 44
all 478
imp 479 44
s 473
+ 481 1
+ 470 475
= 482 483
imp 484 44
all 485
imp 486 44
* 62 445
= 430 488
imp 489 44
imp 490 44
imp 487 491
imp 492 44
imp 493 44
imp 480 494
imp 495 44
imp 496 44
imp 469 497
imp 498 44
imp 499 44
imp 464 500
imp 501 44
imp 502 44
imp 452 503
imp 504 44
imp 505 44
all 506
imp 507 44
imp 508 44
all 509
imp 510 44
imp 448 511
imp 444 512
all 513
all 514
imp 515 515
* 211 17
+ 517 214
+ 518 1
= 519 5
imp 520 44
all 521
imp 522 44
* 114 17
* 524 5
+ 524 113
* 526 430
+ 113 527
+ 525 528
s 529
+ 530 1
= 531 431
imp 532 44
all 533
imp 534 44
imp 523 535
all 536
all 537
imp 538 538
* 62 430
+ 276 114
+ 540 541
= 472 542
imp 543 44
all 544
imp 545 44
s 540
+ 547 1
+ 470 541
= 548 549
imp 550 44
all 551
imp 552 44
* 17 445
= 430 554
imp 555 44
* 5 1
= 557 0
+ 456 1
* 142 470
+ 560 5
= 559 561
= 440 18
imp 563 44
all 564
imp 565 44
s 18
+ 567 1
* 211 178
+ 569 114
= 568 570
imp 571 44
all 572
imp 573 44
imp 574 44
imp 566 575
imp 576 44
imp 577 44
imp 562 578
imp 579 44
imp 580 44
imp 558 581
imp 582 44
imp 583 44
all 584
imp 585 44
imp 586 44
all 587
imp 588 44
imp 556 589
imp 553 590
imp 546 591
all 592
all 593
all 594
imp 595 595
= 440 5
imp 597 44
all 598
imp 599 44
imp 600 106
all 601
= 440 6
imp 603 44
all 604
imp 605 44
all 606
= 7 176
imp 608 44
all 609
imp 610 44
* 176 1
+ 612 5
= 613 17
imp 614 44
all 615
imp 616 44
imp 617 44
imp 611 618
imp 619 44
imp 620 44
all 621
imp 622 44
all 623
all 624
= 7 62
imp 626 44
all 627
imp 628 44
* 17 5
+ 630 1
= 631 62
imp 632 44
imp 629 633
imp 634 44
imp 635 44
all 636
imp 637 44
imp 638 44
all 639
imp 640 44
imp 600 641
all 642
all 643
imp 206 424
imp 645 44
imp 646 44
all 647
imp 648 44
imp 649 44
all 650
imp 651 44
hyp
mp 274 653 653
spec 273 5 654
spec 652 1 655
v n18
= 78 657
imp 658 44
all 659
imp 660 44
imp 661 172
all 662
all 663
v n16
s 665
* 666 5
s 667
= 177 668
imp 669 44
all 670
imp 671 44
* 1 668
+ 673 62
= 17 674
imp 675 44
all 676
imp 677 44
imp 678 44
imp 672 679
imp 680 44
imp 681 44
imp 664 682
imp 683 44
imp 684 44
imp 130 685
imp 686 44
imp 687 44
all 688
imp 689 44
imp 690 44
all 691
imp 692 44
v n19
* 211 694
+ 695 214
* 5 696
s 697
+ 698 1
= 699 158
imp 700 44
all 701
imp 702 44
+ 163 697
= 142 704
imp 705 44
all 706
imp 707 44
imp 708 44
imp 703 709
imp 710 44
imp 151 711
imp 210 712
all 713
all 714
v n13
s 716
+ 717 1
= 718 238
imp 719 44
all 720
imp 721 44
+ 243 716
= 17 723
imp 724 44
all 725
imp 726 44
imp 727 44
imp 722 728
imp 729 44
imp 730 44
imp 715 731
imp 732 44
imp 733 44
imp 130 734
imp 735 44
imp 736 44
all 737
imp 738 44
imp 739 44
all 740
imp 741 44
imp 742 44
imp 693 743
imp 744 44
imp 745 44
all 746
imp 747 44
s 657
= 78 749
imp 750 44
all 751
imp 752 44
imp 753 172
all 754
all 755
s 666
* 757 5
s 758
= 177 759
imp 760 44
all 761
imp 762 44
* 1 759
+ 764 62
= 17 765
imp 766 44
all 767
imp 768 44
imp 769 44
imp 763 770
imp 771 44
imp 772 44
imp 756 773
imp 774 44
imp 775 44
imp 130 776
imp 777 44
imp 778 44
all 779
imp 780 44
imp 781 44
all 782
imp 783 44
v n12
s 785
+ 786 1
= 787 238
imp 788 44
all 789
imp 790 44
+ 243 785
= 17 792
imp 793 44
all 794
imp 795 44
imp 796 44
imp 791 797
imp 798 44
imp 799 44
imp 715 800
imp 801 44
imp 802 44
imp 130 803
imp 804 44
imp 805 44
all 806
imp 807 44
imp 808 44
all 809
imp 810 44
imp 811 44
imp 784 812
imp 813 44
imp 814 44
all 815
imp 816 44
v n10
s 818
+ 819 1
= 820 131
imp 821 44
all 822
imp 823 44
+ 131 1
= 825 324
imp 826 44
all 827
imp 828 44
+ 212 1
v n14
* 831 131
= 830 832
imp 833 44
all 834
imp 835 44
* 178 142
= 837 0
* 131 131
+ 839 142
* 295 295
* 716 841
+ 842 178
= 840 843
+ 295 178
= 440 845
imp 846 44
all 847
imp 848 44
s 845
+ 850 1
* 211 831
+ 852 114
= 851 853
imp 854 44
all 855
imp 856 44
imp 857 44
imp 849 858
imp 859 44
imp 860 44
imp 844 861
imp 862 44
imp 863 44
imp 838 864
imp 865 44
= 236 845
imp 867 44
all 868
imp 869 44
+ 178 142
* 871 5
+ 872 62
= 873 131
imp 874 44
imp 870 875
imp 876 44
= 177 845
imp 878 44
all 879
imp 880 44
* 871 1
+ 882 17
= 883 295
imp 884 44
imp 881 885
imp 886 44
+ 296 1
= 888 853
imp 889 44
all 890
imp 891 44
= 346 853
imp 893 44
all 894
imp 895 44
= 236 853
imp 897 44
all 898
imp 899 44
= 177 853
imp 901 44
all 902
imp 903 44
* 211 716
+ 905 114
* 906 178
+ 907 142
* 906 908
+ 909 62
* 906 910
+ 911 17
= 818 912
imp 913 44
imp 904 914
imp 915 44
imp 916 44
imp 900 917
imp 918 44
imp 919 44
imp 896 920
imp 921 44
imp 922 44
imp 892 923
imp 924 44
imp 925 44
imp 887 926
imp 927 44
imp 928 44
imp 877 929
imp 930 44
imp 931 44
imp 866 932
imp 933 44
imp 934 44
imp 836 935
imp 936 44
imp 937 44
imp 829 938
imp 939 44
imp 940 44
imp 824 941
imp 942 44
imp 943 44
imp 817 944
imp 945 44
imp 946 44
imp 748 947
imp 948 44
imp 949 44
all 950
imp 951 44
imp 952 44
all 953
imp 954 44
imp 955 44
all 956
imp 957 44
imp 958 44
all 959
imp 960 44
imp 961 44
all 962
imp 963 44
imp 964 44
all 965
imp 966 44
imp 967 44
all 968
imp 969 44
imp 970 44
all 971
imp 972 44
imp 973 44
all 974
imp 975 44
imp 976 44
all 977
imp 978 44
imp 979 44
all 980
imp 981 44
imp 429 44
all 983
* 211 818
+ 985 214
* 5 986
s 987
+ 988 1
= 989 158
imp 990 44
all 991
imp 992 44
+ 163 987
= 142 994
imp 995 44
all 996
imp 997 44
imp 998 44
imp 993 999
imp 1000 44
imp 151 1001
imp 210 1002
all 1003
all 1004
imp 1005 252
imp 1006 44
imp 1007 44
imp 130 1008
imp 1009 44
imp 1010 44
all 1011
imp 1012 44
imp 1013 44
all 1014
imp 1015 44
imp 1016 44
imp 206 1017
imp 1018 44
imp 1019 44
all 1020
imp 1021 44
imp 1022 44
all 1023
imp 1024 44
spec 273 17 654
spec 1025 6 1026
= 78 694
imp 1028 44
all 1029
imp 1030 44
imp 1031 172
all 1032
all 1033
v n17
s 1035
* 1036 5
s 1037
= 177 1038
imp 1039 44
all 1040
imp 1041 44
* 1 1038
+ 1043 62
= 17 1044
imp 1045 44
all 1046
imp 1047 44
imp 1048 44
imp 1042 1049
imp 1050 44
imp 1051 44
imp 1034 1052
imp 1053 44
imp 1054 44
imp 130 1055
imp 1056 44
imp 1057 44
all 1058
imp 1059 44
imp 1060 44
all 1061
imp 1062 44
v n20
* 211 1064
+ 1065 214
* 5 1066
s 1067
+ 1068 1
= 1069 158
imp 1070 44
all 1071
imp 1072 44
+ 163 1067
= 142 1074
imp 1075 44
all 1076
imp 1077 44
imp 1078 44
imp 1073 1079
imp 1080 44
imp 151 1081
imp 210 1082
all 1083
all 1084
imp 1085 731
imp 1086 44
imp 1087 44
imp 130 1088
imp 1089 44
imp 1090 44
all 1091
imp 1092 44
imp 1093 44
all 1094
imp 1095 44
imp 1096 44
imp 1063 1097
imp 1098 44
imp 1099 44
all 1100
imp 1101 44
s 694
= 78 1103
imp 1104 44
all 1105
imp 1106 44
imp 1107 172
all 1108
all 1109
s 1036
* 1111 5
s 1112
= 177 1113
imp 1114 44
all 1115
imp 1116 44
* 1 1113
+ 1118 62
= 17 1119
imp 1120 44
all 1121
imp 1122 44
imp 1123 44
imp 1117 1124
imp 1125 44
imp 1126 44
imp 1110 1127
imp 1128 44
imp 1129 44
imp 130 1130
imp 1131 44
imp 1132 44
all 1133
imp 1134 44
imp 1135 44
all 1136
imp 1137 44
imp 1085 800
imp 1139 44
imp 1140 44
imp 130 1141
imp 1142 44
imp 1143 44
all 1144
imp 1145 44
imp 1146 44
all 1147
imp 1148 44
imp 1149 44
imp 1138 1150
imp 1151 44
imp 1152 44
all 1153
imp 1154 44
v n15
* 1156 131
= 830 1157
imp 1158 44
all 1159
imp 1160 44
* 831 841
+ 1162 178
= 840 1163
* 211 1156
+ 1165 114
= 851 1166
imp 1167 44
all 1168
imp 1169 44
imp 1170 44
imp 849 1171
imp 1172 44
imp 1173 44
imp 1164 1174
imp 1175 44
imp 1176 44
imp 838 1177
imp 1178 44
= 888 1166
imp 1180 44
all 1181
imp 1182 44
= 346 1166
imp 1184 44
all 1185
imp 1186 44
= 236 1166
imp 1188 44
all 1189
imp 1190 44
= 177 1166
imp 1192 44
all 1193
imp 1194 44
* 853 178
+ 1196 142
* 853 1197
+ 1198 62
* 853 1199
+ 1200 17
= 818 1201
imp 1202 44
imp 1195 1203
imp 1204 44
imp 1205 44
imp 1191 1206
imp 1207 44
imp 1208 44
imp 1187 1209
imp 1210 44
imp 1211 44
imp 1183 1212
imp 1213 44
imp 1214 44
imp 887 1215
imp 1216 44
imp 1217 44
imp 877 1218
imp 1219 44
imp 1220 44
imp 1179 1221
imp 1222 44
imp 1223 44
imp 1161 1224
imp 1225 44
imp 1226 44
imp 829 1227
imp 1228 44
imp 1229 44
imp 824 1230
imp 1231 44
imp 1232 44
imp 1155 1233
imp 1234 44
imp 1235 44
imp 1102 1236
imp 1237 44
imp 1238 44
all 1239
imp 1240 44
imp 1241 44
all 1242
imp 1243 44
imp 1244 44
all 1245
imp 1246 44
imp 1247 44
all 1248
imp 1249 44
imp 1250 44
all 1251
imp 1252 44
imp 1253 44
all 1254
imp 1255 44
imp 1256 44
all 1257
imp 1258 44
imp 1259 44
all 1260
imp 1261 44
imp 1262 44
all 1263
imp 1264 44
imp 1265 44
all 1266
imp 1267 44
imp 1268 44
all 1269
imp 1270 44
+ 474 214
+ 1272 1
= 1273 17
imp 1274 44
all 1275
imp 1276 44
= 236 5
imp 1278 44
all 1279
imp 1280 44
* 114 295
* 1282 142
+ 1282 113
* 142 142
* 1284 1285
+ 113 1286
+ 1283 1287
s 1288
= 8 1289
imp 1290 44
all 1291
imp 1292 44
* 295 5
= 25 1294
imp 1295 44
all 1296
imp 1297 44
* 295 430
* 211 295
+ 1300 114
+ 1299 1301
= 472 1302
imp 1303 44
all 1304
imp 1305 44
s 1299
+ 1307 1
+ 470 1301
= 1308 1309
imp 1310 44
all 1311
imp 1312 44
* 178 445
= 430 1314
imp 1315 44
imp 1316 44
imp 1313 1317
imp 1318 44
imp 1319 44
imp 1306 1320
imp 1321 44
imp 1322 44
imp 1298 1323
imp 1324 44
imp 1325 44
imp 1293 1326
imp 1327 44
imp 1328 44
imp 1281 1329
imp 1330 44
imp 1331 44
all 1332
imp 1333 44
imp 1334 44
all 1335
= 142 445
imp 1337 44
all 1338
= 440 142
imp 1340 44
all 1341
imp 1342 44
= 440 178
imp 1344 44
all 1345
imp 1346 44
= 178 445
imp 1348 44
all 1349
* 114 131
* 1351 62
+ 1351 113
* 1353 456
+ 113 1354
+ 1352 1355
s 1356
= 8 1357
imp 1358 44
all 1359
imp 1360 44
* 131 5
= 25 1362
imp 1363 44
all 1364
imp 1365 44
* 131 430
* 211 131
+ 1368 114
+ 1367 1369
= 472 1370
imp 1371 44
all 1372
imp 1373 44
s 1367
+ 1375 1
+ 470 1369
= 1376 1377
imp 1378 44
all 1379
imp 1380 44
* 295 445
= 430 1382
imp 1383 44
imp 1384 44
imp 1381 1385
imp 1386 44
imp 1387 44
imp 1374 1388
imp 1389 44
imp 1390 44
imp 1366 1391
imp 1392 44
imp 1393 44
imp 1361 1394
imp 1395 44
imp 1396 44
imp 452 1397
imp 1398 44
imp 1399 44
all 1400
imp 1401 44
imp 1402 44
all 1403
imp 1404 44
imp 1350 1405
imp 1347 1406
mp 515 653 653
spec 514 62 1408
spec 1407 5 1409
mp 1343 1410 653
mp 1339 1411 653
= 78 1064
imp 1413 44
all 1414
imp 1415 44
imp 1416 172
all 1417
all 1418
* 749 5
s 1420
= 177 1421
imp 1422 44
all 1423
imp 1424 44
* 1 1421
+ 1426 62
= 17 1427
imp 1428 44
all 1429
imp 1430 44
imp 1431 44
imp 1425 1432
imp 1433 44
imp 1434 44
imp 1419 1435
imp 1436 44
imp 1437 44
imp 130 1438
imp 1439 44
imp 1440 44
all 1441
imp 1442 44
imp 1443 44
all 1444
imp 1445 44
v n21
* 211 1447
+ 1448 214
* 5 1449
s 1450
+ 1451 1
= 1452 158
imp 1453 44
all 1454
imp 1455 44
+ 163 1450
= 142 1457
imp 1458 44
all 1459
imp 1460 44
imp 1461 44
imp 1456 1462
imp 1463 44
imp 151 1464
imp 210 1465
all 1466
all 1467
imp 1468 731
imp 1469 44
imp 1470 44
imp 130 1471
imp 1472 44
imp 1473 44
all 1474
imp 1475 44
imp 1476 44
all 1477
imp 1478 44
imp 1479 44
imp 1446 1480
imp 1481 44
imp 1482 44
all 1483
imp 1484 44
s 1064
= 78 1486
imp 1487 44
all 1488
imp 1489 44
imp 1490 172
all 1491
all 1492
s 749
* 1494 5
s 1495
= 177 1496
imp 1497 44
all 1498
imp 1499 44
* 1 1496
+ 1501 62
= 17 1502
imp 1503 44
all 1504
imp 1505 44
imp 1506 44
imp 1500 1507
imp 1508 44
imp 1509 44
imp 1493 1510
imp 1511 44
imp 1512 44
imp 130 1513
imp 1514 44
imp 1515 44
all 1516
imp 1517 44
imp 1518 44
all 1519
imp 1520 44
imp 1468 800
imp 1522 44
imp 1523 44
imp 130 1524
imp 1525 44
imp 1526 44
all 1527
imp 1528 44
imp 1529 44
all 1530
imp 1531 44
imp 1532 44
imp 1521 1533
imp 1534 44
imp 1535 44
all 1536
imp 1537 44
* 665 131
= 830 1539
imp 1540 44
all 1541
imp 1542 44
* 1156 841
+ 1544 178
= 840 1545
* 211 665
+ 1547 114
= 851 1548
imp 1549 44
all 1550
imp 1551 44
imp 1552 44
imp 849 1553
imp 1554 44
imp 1555 44
imp 1546 1556
imp 1557 44
imp 1558 44
imp 838 1559
imp 1560 44
= 888 1548
imp 1562 44
all 1563
imp 1564 44
= 346 1548
imp 1566 44
all 1567
imp 1568 44
= 236 1548
imp 1570 44
all 1571
imp 1572 44
= 177 1548
imp 1574 44
all 1575
imp 1576 44
* 1166 178
+ 1578 142
* 1166 1579
+ 1580 62
* 1166 1581
+ 1582 17
= 818 1583
imp 1584 44
imp 1577 1585
imp 1586 44
imp 1587 44
imp 1573 1588
imp 1589 44
imp 1590 44
imp 1569 1591
imp 1592 44
imp 1593 44
imp 1565 1594
imp 1595 44
imp 1596 44
imp 887 1597
imp 1598 44
imp 1599 44
imp 877 1600
imp 1601 44
imp 1602 44
imp 1561 1603
imp 1604 44
imp 1605 44
imp 1543 1606
imp 1607 44
imp 1608 44
imp 829 1609
imp 1610 44
imp 1611 44
imp 824 1612
imp 1613 44
imp 1614 44
imp 1538 1615
imp 1616 44
imp 1617 44
imp 1485 1618
imp 1619 44
imp 1620 44
all 1621
imp 1622 44
imp 1623 44
all 1624
imp 1625 44
imp 1626 44
all 1627
imp 1628 44
imp 1629 44
all 1630
imp 1631 44
imp 1632 44
all 1633
imp 1634 44
imp 1635 44
all 1636
imp 1637 44
imp 1638 44
all 1639
imp 1640 44
imp 1641 44
all 1642
imp 1643 44
imp 1644 44
all 1645
imp 1646 44
imp 1647 44
all 1648
imp 1649 44
imp 1650 44
all 1651
imp 1652 44
= 78 1447
imp 1654 44
all 1655
imp 1656 44
imp 1657 172
all 1658
all 1659
* 1103 5
s 1661
= 177 1662
imp 1663 44
all 1664
imp 1665 44
* 1 1662
+ 1667 62
= 17 1668
imp 1669 44
all 1670
imp 1671 44
imp 1672 44
imp 1666 1673
imp 1674 44
imp 1675 44
imp 1660 1676
imp 1677 44
imp 1678 44
imp 130 1679
imp 1680 44
imp 1681 44
all 1682
imp 1683 44
imp 1684 44
all 1685
imp 1686 44
v n22
* 211 1688
+ 1689 214
* 5 1690
s 1691
+ 1692 1
= 1693 158
imp 1694 44
all 1695
imp 1696 44
+ 163 1691
= 142 1698
imp 1699 44
all 1700
imp 1701 44
imp 1702 44
imp 1697 1703
imp 1704 44
imp 151 1705
imp 210 1706
all 1707
all 1708
imp 1709 731
imp 1710 44
imp 1711 44
imp 130 1712
imp 1713 44
imp 1714 44
all 1715
imp 1716 44
imp 1717 44
all 1718
imp 1719 44
imp 1720 44
imp 1687 1721
imp 1722 44
imp 1723 44
all 1724
imp 1725 44
s 1447
= 78 1727
imp 1728 44
all 1729
imp 1730 44
imp 1731 172
all 1732
all 1733
s 1103
* 1735 5
s 1736
= 177 1737
imp 1738 44
all 1739
imp 1740 44
* 1 1737
+ 1742 62
= 17 1743
imp 1744 44
all 1745
imp 1746 44
imp 1747 44
imp 1741 1748
imp 1749 44
imp 1750 44
imp 1734 1751
imp 1752 44
imp 1753 44
imp 130 1754
imp 1755 44
imp 1756 44
all 1757
imp 1758 44
imp 1759 44
all 1760
imp 1761 44
imp 1709 800
imp 1763 44
imp 1764 44
imp 130 1765
imp 1766 44
imp 1767 44
all 1768
imp 1769 44
imp 1770 44
all 1771
imp 1772 44
imp 1773 44
imp 1762 1774
imp 1775 44
imp 1776 44
all 1777
imp 1778 44
* 1035 131
= 830 1780
imp 1781 44
all 1782
imp 1783 44
* 665 841
+ 1785 178
= 840 1786
* 211 1035
+ 1788 114
= 851 1789
imp 1790 44
all 1791
imp 1792 44
imp 1793 44
imp 849 1794
imp 1795 44
imp 1796 44
imp 1787 1797
imp 1798 44
imp 1799 44
imp 838 1800
imp 1801 44
= 888 1789
imp 1803 44
all 1804
imp 1805 44
= 346 1789
imp 1807 44
all 1808
imp 1809 44
= 236 1789
imp 1811 44
all 1812
imp 1813 44
= 177 1789
imp 1815 44
all 1816
imp 1817 44
* 1548 178
+ 1819 142
* 1548 1820
+ 1821 62
* 1548 1822
+ 1823 17
= 818 1824
imp 1825 44
imp 1818 1826
imp 1827 44
imp 1828 44
imp 1814 1829
imp 1830 44
imp 1831 44
imp 1810 1832
imp 1833 44
imp 1834 44
imp 1806 1835
imp 1836 44
imp 1837 44
imp 887 1838
imp 1839 44
imp 1840 44
imp 877 1841
imp 1842 44
imp 1843 44
imp 1802 1844
imp 1845 44
imp 1846 44
imp 1784 1847
imp 1848 44
imp 1849 44
imp 829 1850
imp 1851 44
imp 1852 44
imp 824 1853
imp 1854 44
imp 1855 44
imp 1779 1856
imp 1857 44
imp 1858 44
imp 1726 1859
imp 1860 44
imp 1861 44
all 1862
imp 1863 44
imp 1864 44
all 1865
imp 1866 44
imp 1867 44
all 1868
imp 1869 44
imp 1870 44
all 1871
imp 1872 44
imp 1873 44
all 1874
imp 1875 44
imp 1876 44
all 1877
imp 1878 44
imp 1879 44
all 1880
imp 1881 44
imp 1882 44
all 1883
imp 1884 44
imp 1885 44
all 1886
imp 1887 44
imp 1888 44
all 1889
imp 1890 44
imp 1891 44
all 1892
imp 1893 44
= 8 62
imp 1895 44
all 1896
imp 1897 44
* 131 470
+ 1899 5
= 559 1900
+ 213 114
= 568 1902
imp 1903 44
all 1904
imp 1905 44
imp 1906 44
imp 566 1907
imp 1908 44
imp 1909 44
imp 1901 1910
imp 1911 44
imp 1912 44
imp 558 1913
imp 1914 44
imp 1915 44
all 1916
imp 1917 44
imp 1918 44
all 1919
s 456
+ 1921 1
= 1922 1370
imp 1923 44
all 1924
imp 1925 44
+ 456 1369
= 1376 1927
imp 1928 44
all 1929
imp 1930 44
= 470 1382
imp 1932 44
+ 1285 1
* 212 470
+ 1935 5
= 1934 1936
+ 325 114
= 568 1938
imp 1939 44
all 1940
imp 1941 44
imp 1942 44
imp 566 1943
imp 1944 44
imp 1945 44
imp 1937 1946
imp 1947 44
imp 1948 44
imp 558 1949
imp 1950 44
imp 1951 44
all 1952
imp 1953 44
imp 1954 44
all 1955
imp 1956 44
imp 1933 1957
imp 1931 1958
imp 1926 1959
* 212 430
+ 1961 1902
= 472 1962
imp 1963 44
all 1964
imp 1965 44
s 1961
+ 1967 1
+ 470 1902
= 1968 1969
imp 1970 44
all 1971
imp 1972 44
* 131 445
= 430 1974
imp 1975 44
* 324 470
+ 1977 5
= 559 1978
+ 985 114
= 568 1980
imp 1981 44
all 1982
imp 1983 44
imp 1984 44
imp 566 1985
imp 1986 44
imp 1987 44
imp 1979 1988
imp 1989 44
imp 1990 44
imp 558 1991
imp 1992 44
imp 1993 44
all 1994
imp 1995 44
imp 1996 44
all 1997
imp 1998 44
imp 1976 1999
imp 1973 2000
imp 1966 2001
all 2002
mp 595 653 653
spec 594 178 2004
spec 2003 5 2005
spec 1960 1 2006
mp 1306 2007 653
mp 1313 2008 653
mp 1316 2009 653
= 78 1688
imp 2011 44
all 2012
imp 2013 44
imp 2014 172
all 2015
all 2016
* 1486 5
s 2018
= 177 2019
imp 2020 44
all 2021
imp 2022 44
* 1 2019
+ 2024 62
= 17 2025
imp 2026 44
all 2027
imp 2028 44
imp 2029 44
imp 2023 2030
imp 2031 44
imp 2032 44
imp 2017 2033
imp 2034 44
imp 2035 44
imp 130 2036
imp 2037 44
imp 2038 44
all 2039
imp 2040 44
imp 2041 44
all 2042
imp 2043 44
v n23
* 211 2045
+ 2046 214
* 5 2047
s 2048
+ 2049 1
= 2050 158
imp 2051 44
all 2052
imp 2053 44
+ 163 2048
= 142 2055
imp 2056 44
all 2057
imp 2058 44
imp 2059 44
imp 2054 2060
imp 2061 44
imp 151 2062
imp 210 2063
all 2064
all 2065
imp 2066 731
imp 2067 44
imp 2068 44
imp 130 2069
imp 2070 44
imp 2071 44
all 2072
imp 2073 44
imp 2074 44
all 2075
imp 2076 44
imp 2077 44
imp 2044 2078
imp 2079 44
imp 2080 44
all 2081
imp 2082 44
s 1688
= 78 2084
imp 2085 44
all 2086
imp 2087 44
imp 2088 172
all 2089
all 2090
s 1486
* 2092 5
s 2093
= 177 2094
imp 2095 44
all 2096
imp 2097 44
* 1 2094
+ 2099 62
= 17 2100
imp 2101 44
all 2102
imp 2103 44
imp 2104 44
imp 2098 2105
imp 2106 44
imp 2107 44
imp 2091 2108
imp 2109 44
imp 2110 44
imp 130 2111
imp 2112 44
imp 2113 44
all 2114
imp 2115 44
imp 2116 44
all 2117
imp 2118 44
imp 2066 800
imp 2120 44
imp 2121 44
imp 130 2122
imp 2123 44
imp 2124 44
all 2125
imp 2126 44
imp 2127 44
all 2128
imp 2129 44
imp 2130 44
imp 2119 2131
imp 2132 44
imp 2133 44
all 2134
imp 2135 44
* 657 131
= 830 2137
imp 2138 44
all 2139
imp 2140 44
* 1035 841
+ 2142 178
= 840 2143
* 211 657
+ 2145 114
= 851 2146
imp 2147 44
all 2148
imp 2149 44
imp 2150 44
imp 849 2151
imp 2152 44
imp 2153 44
imp 2144 2154
imp 2155 44
imp 2156 44
imp 838 2157
imp 2158 44
= 888 2146
imp 2160 44
all 2161
imp 2162 44
= 346 2146
imp 2164 44
all 2165
imp 2166 44
= 236 2146
imp 2168 44
all 2169
imp 2170 44
= 177 2146
imp 2172 44
all 2173
imp 2174 44
* 1789 178
+ 2176 142
* 1789 2177
+ 2178 62
* 1789 2179
+ 2180 17
= 818 2181
imp 2182 44
imp 2175 2183
imp 2184 44
imp 2185 44
imp 2171 2186
imp 2187 44
imp 2188 44
imp 2167 2189
imp 2190 44
imp 2191 44
imp 2163 2192
imp 2193 44
imp 2194 44
imp 887 2195
imp 2196 44
imp 2197 44
imp 877 2198
imp 2199 44
imp 2200 44
imp 2159 2201
imp 2202 44
imp 2203 44
imp 2141 2204
imp 2205 44
imp 2206 44
imp 829 2207
imp 2208 44
imp 2209 44
imp 824 2210
imp 2211 44
imp 2212 44
imp 2136 2213
imp 2214 44
imp 2215 44
imp 2083 2216
imp 2217 44
imp 2218 44
all 2219
imp 2220 44
imp 2221 44
all 2222
imp 2223 44
imp 2224 44
all 2225
imp 2226 44
imp 2227 44
all 2228
imp 2229 44
imp 2230 44
all 2231
imp 2232 44
imp 2233 44
all 2234
imp 2235 44
imp 2236 44
all 2237
imp 2238 44
imp 2239 44
all 2240
imp 2241 44
imp 2242 44
all 2243
imp 2244 44
imp 2245 44
all 2246
imp 2247 44
imp 2248 44
all 2249
imp 2250 44
= 78 2045
imp 2252 44
all 2253
imp 2254 44
imp 2255 172
all 2256
all 2257
* 1727 5
s 2259
= 177 2260
imp 2261 44
all 2262
imp 2263 44
* 1 2260
+ 2265 62
= 17 2266
imp 2267 44
all 2268
imp 2269 44
imp 2270 44
imp 2264 2271
imp 2272 44
imp 2273 44
imp 2258 2274
imp 2275 44
imp 2276 44
imp 130 2277
imp 2278 44
imp 2279 44
all 2280
imp 2281 44
imp 2282 44
all 2283
imp 2284 44
v n24
* 211 2286
+ 2287 214
* 5 2288
s 2289
+ 2290 1
= 2291 158
imp 2292 44
all 2293
imp 2294 44
+ 163 2289
= 142 2296
imp 2297 44
all 2298
imp 2299 44
imp 2300 44
imp 2295 2301
imp 2302 44
imp 151 2303
imp 210 2304
all 2305
all 2306
imp 2307 731
imp 2308 44
imp 2309 44
imp 130 2310
imp 2311 44
imp 2312 44
all 2313
imp 2314 44
imp 2315 44
all 2316
imp 2317 44
imp 2318 44
imp 2285 2319
imp 2320 44
imp 2321 44
all 2322
imp 2323 44
s 2045
= 78 2325
imp 2326 44
all 2327
imp 2328 44
imp 2329 172
all 2330
all 2331
s 1727
* 2333 5
s 2334
= 177 2335
imp 2336 44
all 2337
imp 2338 44
* 1 2335
+ 2340 62
= 17 2341
imp 2342 44
all 2343
imp 2344 44
imp 2345 44
imp 2339 2346
imp 2347 44
imp 2348 44
imp 2332 2349
imp 2350 44
imp 2351 44
imp 130 2352
imp 2353 44
imp 2354 44
all 2355
imp 2356 44
imp 2357 44
all 2358
imp 2359 44
imp 2307 800
imp 2361 44
imp 2362 44
imp 130 2363
imp 2364 44
imp 2365 44
all 2366
imp 2367 44
imp 2368 44
all 2369
imp 2370 44
imp 2371 44
imp 2360 2372
imp 2373 44
imp 2374 44
all 2375
imp 2376 44
* 694 131
= 830 2378
imp 2379 44
all 2380
imp 2381 44
* 657 841
+ 2383 178
= 840 2384
+ 695 114
= 851 2386
imp 2387 44
all 2388
imp 2389 44
imp 2390 44
imp 849 2391
imp 2392 44
imp 2393 44
imp 2385 2394
imp 2395 44
imp 2396 44
imp 838 2397
imp 2398 44
= 888 2386
imp 2400 44
all 2401
imp 2402 44
= 346 2386
imp 2404 44
all 2405
imp 2406 44
= 236 2386
imp 2408 44
all 2409
imp 2410 44
= 177 2386
imp 2412 44
all 2413
imp 2414 44
* 2146 178
+ 2416 142
* 2146 2417
+ 2418 62
* 2146 2419
+ 2420 17
= 818 2421
imp 2422 44
imp 2415 2423
imp 2424 44
imp 2425 44
imp 2411 2426
imp 2427 44
imp 2428 44
imp 2407 2429
imp 2430 44
imp 2431 44
imp 2403 2432
imp 2433 44
imp 2434 44
imp 887 2435
imp 2436 44
imp 2437 44
imp 877 2438
imp 2439 44
imp 2440 44
imp 2399 2441
imp 2442 44
imp 2443 44
imp 2382 2444
imp 2445 44
imp 2446 44
imp 829 2447
imp 2448 44
imp 2449 44
imp 824 2450
imp 2451 44
imp 2452 44
imp 2377 2453
imp 2454 44
imp 2455 44
imp 2324 2456
imp 2457 44
imp 2458 44
all 2459
imp 2460 44
imp 2461 44
all 2462
imp 2463 44
imp 2464 44
all 2465
imp 2466 44
imp 2467 44
all 2468
imp 2469 44
imp 2470 44
all 2471
imp 2472 44
imp 2473 44
all 2474
imp 2475 44
imp 2476 44
all 2477
imp 2478 44
imp 2479 44
all 2480
imp 2481 44
imp 2482 44
all 2483
imp 2484 44
imp 2485 44
all 2486
imp 2487 44
imp 2488 44
all 2489
imp 2490 44
+ 142 62
= 7 2492
imp 2493 44
all 2494
imp 2495 44
+ 62 17
* 2497 5
+ 2498 1
= 2499 178
imp 2500 44
imp 2496 2501
imp 2502 44
imp 2503 44
all 2504
imp 2505 44
imp 2506 44
all 2507
= 631 295
imp 2509 44
imp 629 2510
imp 2511 44
imp 2512 44
all 2513
imp 2514 44
imp 2515 44
all 2516
imp 2517 44
imp 600 2518
spec 643 62 653
spec 2519 8 2520
mp 566 2521 653
= 78 2286
imp 2523 44
all 2524
imp 2525 44
imp 2526 172
all 2527
all 2528
* 2084 5
s 2530
= 177 2531
imp 2532 44
all 2533
imp 2534 44
* 1 2531
+ 2536 62
= 17 2537
imp 2538 44
all 2539
imp 2540 44
imp 2541 44
imp 2535 2542
imp 2543 44
imp 2544 44
imp 2529 2545
imp 2546 44
imp 2547 44
imp 130 2548
imp 2549 44
imp 2550 44
all 2551
imp 2552 44
imp 2553 44
all 2554
imp 2555 44
v n25
* 211 2557
+ 2558 214
* 5 2559
s 2560
+ 2561 1
= 2562 158
imp 2563 44
all 2564
imp 2565 44
+ 163 2560
= 142 2567
imp 2568 44
all 2569
imp 2570 44
imp 2571 44
imp 2566 2572
imp 2573 44
imp 151 2574
imp 210 2575
all 2576
all 2577
imp 2578 731
imp 2579 44
imp 2580 44
imp 130 2581
imp 2582 44
imp 2583 44
all 2584
imp 2585 44
imp 2586 44
all 2587
imp 2588 44
imp 2589 44
imp 2556 2590
imp 2591 44
imp 2592 44
all 2593
imp 2594 44
s 2286
= 78 2596
imp 2597 44
all 2598
imp 2599 44
imp 2600 172
all 2601
all 2602
s 2084
* 2604 5
s 2605
= 177 2606
imp 2607 44
all 2608
imp 2609 44
* 1 2606
+ 2611 62
= 17 2612
imp 2613 44
all 2614
imp 2615 44
imp 2616 44
imp 2610 2617
imp 2618 44
imp 2619 44
imp 2603 2620
imp 2621 44
imp 2622 44
imp 130 2623
imp 2624 44
imp 2625 44
all 2626
imp 2627 44
imp 2628 44
all 2629
imp 2630 44
imp 2578 800
imp 2632 44
imp 2633 44
imp 130 2634
imp 2635 44
imp 2636 44
all 2637
imp 2638 44
imp 2639 44
all 2640
imp 2641 44
imp 2642 44
imp 2631 2643
imp 2644 44
imp 2645 44
all 2646
imp 2647 44
* 1064 131
= 830 2649
imp 2650 44
all 2651
imp 2652 44
* 694 841
+ 2654 178
= 840 2655
+ 1065 114
= 851 2657
imp 2658 44
all 2659
imp 2660 44
imp 2661 44
imp 849 2662
imp 2663 44
imp 2664 44
imp 2656 2665
imp 2666 44
imp 2667 44
imp 838 2668
imp 2669 44
= 888 2657
imp 2671 44
all 2672
imp 2673 44
= 346 2657
imp 2675 44
all 2676
imp 2677 44
= 236 2657
imp 2679 44
all 2680
imp 2681 44
= 177 2657
imp 2683 44
all 2684
imp 2685 44
* 2386 178
+ 2687 142
* 2386 2688
+ 2689 62
* 2386 2690
+ 2691 17
= 818 2692
imp 2693 44
imp 2686 2694
imp 2695 44
imp 2696 44
imp 2682 2697
imp 2698 44
imp 2699 44
imp 2678 2700
imp 2701 44
imp 2702 44
imp 2674 2703
imp 2704 44
imp 2705 44
imp 887 2706
imp 2707 44
imp 2708 44
imp 877 2709
imp 2710 44
imp 2711 44
imp 2670 2712
imp 2713 44
imp 2714 44
imp 2653 2715
imp 2716 44
imp 2717 44
imp 829 2718
imp 2719 44
imp 2720 44
imp 824 2721
imp 2722 44
imp 2723 44
imp 2648 2724
imp 2725 44
imp 2726 44
imp 2595 2727
imp 2728 44
imp 2729 44
all 2730
imp 2731 44
imp 2732 44
all 2733
imp 2734 44
imp 2735 44
all 2736
imp 2737 44
imp 2738 44
all 2739
imp 2740 44
imp 2741 44
all 2742
imp 2743 44
imp 2744 44
all 2745
imp 2746 44
imp 2747 44
all 2748
imp 2749 44
imp 2750 44
all 2751
imp 2752 44
imp 2753 44
all 2754
imp 2755 44
imp 2756 44
all 2757
imp 2758 44
imp 2759 44
all 2760
imp 2761 44
= 78 2557
imp 2763 44
all 2764
imp 2765 44
imp 2766 172
all 2767
all 2768
* 2325 5
s 2770
= 177 2771
imp 2772 44
all 2773
imp 2774 44
* 1 2771
+ 2776 62
= 17 2777
imp 2778 44
all 2779
imp 2780 44
imp 2781 44
imp 2775 2782
imp 2783 44
imp 2784 44
imp 2769 2785
imp 2786 44
imp 2787 44
imp 130 2788
imp 2789 44
imp 2790 44
all 2791
imp 2792 44
imp 2793 44
all 2794
imp 2795 44
v n26
* 211 2797
+ 2798 214
* 5 2799
s 2800
+ 2801 1
= 2802 158
imp 2803 44
all 2804
imp 2805 44
+ 163 2800
= 142 2807
imp 2808 44
all 2809
imp 2810 44
imp 2811 44
imp 2806 2812
imp 2813 44
imp 151 2814
imp 210 2815
all 2816
all 2817
imp 2818 731
imp 2819 44
imp 2820 44
imp 130 2821
imp 2822 44
imp 2823 44
all 2824
imp 2825 44
imp 2826 44
all 2827
imp 2828 44
imp 2829 44
imp 2796 2830
imp 2831 44
imp 2832 44
all 2833
imp 2834 44
s 2557
= 78 2836
imp 2837 44
all 2838
imp 2839 44
imp 2840 172
all 2841
all 2842
s 2325
* 2844 5
s 2845
= 177 2846
imp 2847 44
all 2848
imp 2849 44
* 1 2846
+ 2851 62
= 17 2852
imp 2853 44
all 2854
imp 2855 44
imp 2856 44
imp 2850 2857
imp 2858 44
imp 2859 44
imp 2843 2860
imp 2861 44
imp 2862 44
imp 130 2863
imp 2864 44
imp 2865 44
all 2866
imp 2867 44
imp 2868 44
all 2869
imp 2870 44
imp 2818 800
imp 2872 44
imp 2873 44
imp 130 2874
imp 2875 44
imp 2876 44
all 2877
imp 2878 44
imp 2879 44
all 2880
imp 2881 44
imp 2882 44
imp 2871 2883
imp 2884 44
imp 2885 44
all 2886
imp 2887 44
* 1447 131
= 830 2889
imp 2890 44
all 2891
imp 2892 44
* 1064 841
+ 2894 178
= 840 2895
+ 1448 114
= 851 2897
imp 2898 44
all 2899
imp 2900 44
imp 2901 44
imp 849 2902
imp 2903 44
imp 2904 44
imp 2896 2905
imp 2906 44
imp 2907 44
imp 838 2908
imp 2909 44
= 888 2897
imp 2911 44
all 2912
imp 2913 44
= 346 2897
imp 2915 44
all 2916
imp 2917 44
= 236 2897
imp 2919 44
all 2920
imp 2921 44
= 177 2897
imp 2923 44
all 2924
imp 2925 44
* 2657 178
+ 2927 142
* 2657 2928
+ 2929 62
* 2657 2930
+ 2931 17
= 818 2932
imp 2933 44
imp 2926 2934
imp 2935 44
imp 2936 44
imp 2922 2937
imp 2938 44
imp 2939 44
imp 2918 2940
imp 2941 44
imp 2942 44
imp 2914 2943
imp 2944 44
imp 2945 44
imp 887 2946
imp 2947 44
imp 2948 44
imp 877 2949
imp 2950 44
imp 2951 44
imp 2910 2952
imp 2953 44
imp 2954 44
imp 2893 2955
imp 2956 44
imp 2957 44
imp 829 2958
imp 2959 44
imp 2960 44
imp 824 2961
imp 2962 44
imp 2963 44
imp 2888 2964
imp 2965 44
imp 2966 44
imp 2835 2967
imp 2968 44
imp 2969 44
all 2970
imp 2971 44
imp 2972 44
all 2973
imp 2974 44
imp 2975 44
all 2976
imp 2977 44
imp 2978 44
all 2979
imp 2980 44
imp 2981 44
all 2982
imp 2983 44
imp 2984 44
all 2985
imp 2986 44
imp 2987 44
all 2988
imp 2989 44
imp 2990 44
all 2991
imp 2992 44
imp 2993 44
all 2994
imp 2995 44
imp 2996 44
all 2997
imp 2998 44
imp 2999 44
all 3000
imp 3001 44
= 7 845
imp 3003 44
all 3004
imp 3005 44
+ 872 1
= 3007 295
imp 3008 44
imp 3006 3009
imp 3010 44
imp 3011 44
all 3012
imp 3013 44
imp 3014 44
all 3015
= 440 2492
imp 3017 44
all 3018
imp 3019 44
= 631 131
imp 3021 44
imp 629 3022
imp 3023 44
imp 3024 44
all 3025
imp 3026 44
imp 3027 44
all 3028
imp 3029 44
imp 600 3030
spec 643 142 653
spec 3031 2497 3032
mp 3020 3033 653
= 78 2797
imp 3035 44
all 3036
imp 3037 44
imp 3038 172
all 3039
all 3040
* 2596 5
s 3042
= 177 3043
imp 3044 44
all 3045
imp 3046 44
* 1 3043
+ 3048 62
= 17 3049
imp 3050 44
all 3051
imp 3052 44
imp 3053 44
imp 3047 3054
imp 3055 44
imp 3056 44
imp 3041 3057
imp 3058 44
imp 3059 44
imp 130 3060
imp 3061 44
imp 3062 44
all 3063
imp 3064 44
imp 3065 44
all 3066
imp 3067 44
v n27
* 211 3069
+ 3070 214
* 5 3071
s 3072
+ 3073 1
= 3074 158
imp 3075 44
all 3076
imp 3077 44
+ 163 3072
= 142 3079
imp 3080 44
all 3081
imp 3082 44
imp 3083 44
imp 3078 3084
imp 3085 44
imp 151 3086
imp 210 3087
all 3088
all 3089
imp 3090 731
imp 3091 44
imp 3092 44
imp 130 3093
imp 3094 44
imp 3095 44
all 3096
imp 3097 44
imp 3098 44
all 3099
imp 3100 44
imp 3101 44
imp 3068 3102
imp 3103 44
imp 3104 44
all 3105
imp 3106 44
s 2797
= 78 3108
imp 3109 44
all 3110
imp 3111 44
imp 3112 172
all 3113
all 3114
s 2596
* 3116 5
s 3117
= 177 3118
imp 3119 44
all 3120
imp 3121 44
* 1 3118
+ 3123 62
= 17 3124
imp 3125 44
all 3126
imp 3127 44
imp 3128 44
imp 3122 3129
imp 3130 44
imp 3131 44
imp 3115 3132
imp 3133 44
imp 3134 44
imp 130 3135
imp 3136 44
imp 3137 44
all 3138
imp 3139 44
imp 3140 44
all 3141
imp 3142 44
imp 3090 800
imp 3144 44
imp 3145 44
imp 130 3146
imp 3147 44
imp 3148 44
all 3149
imp 3150 44
imp 3151 44
all 3152
imp 3153 44
imp 3154 44
imp 3143 3155
imp 3156 44
imp 3157 44
all 3158
imp 3159 44
* 1688 131
= 830 3161
imp 3162 44
all 3163
imp 3164 44
* 1447 841
+ 3166 178
= 840 3167
+ 1689 114
= 851 3169
imp 3170 44
all 3171
imp 3172 44
imp 3173 44
imp 849 3174
imp 3175 44
imp 3176 44
imp 3168 3177
imp 3178 44
imp 3179 44
imp 838 3180
imp 3181 44
= 888 3169
imp 3183 44
all 3184
imp 3185 44
= 346 3169
imp 3187 44
all 3188
imp 3189 44
= 236 3169
imp 3191 44
all 3192
imp 3193 44
= 177 3169
imp 3195 44
all 3196
imp 3197 44
* 2897 178
+ 3199 142
* 2897 3200
+ 3201 62
* 2897 3202
+ 3203 17
= 818 3204
imp 3205 44
imp 3198 3206
imp 3207 44
imp 3208 44
imp 3194 3209
imp 3210 44
imp 3211 44
imp 3190 3212
imp 3213 44
imp 3214 44
imp 3186 3215
imp 3216 44
imp 3217 44
imp 887 3218
imp 3219 44
imp 3220 44
imp 877 3221
imp 3222 44
imp 3223 44
imp 3182 3224
imp 3225 44
imp 3226 44
imp 3165 3227
imp 3228 44
imp 3229 44
imp 829 3230
imp 3231 44
imp 3232 44
imp 824 3233
imp 3234 44
imp 3235 44
imp 3160 3236
imp 3237 44
imp 3238 44
imp 3107 3239
imp 3240 44
imp 3241 44
all 3242
imp 3243 44
imp 3244 44
all 3245
imp 3246 44
imp 3247 44
all 3248
imp 3249 44
imp 3250 44
all 3251
imp 3252 44
imp 3253 44
all 3254
imp 3255 44
imp 3256 44
all 3257
imp 3258 44
imp 3259 44
all 3260
imp 3261 44
imp 3262 44
all 3263
imp 3264 44
imp 3265 44
all 3266
imp 3267 44
imp 3268 44
all 3269
imp 3270 44
imp 3271 44
all 3272
imp 3273 44
= 78 3069
imp 3275 44
all 3276
imp 3277 44
imp 3278 172
all 3279
all 3280
* 2836 5
s 3282
= 177 3283
imp 3284 44
all 3285
imp 3286 44
* 1 3283
+ 3288 62
= 17 3289
imp 3290 44
all 3291
imp 3292 44
imp 3293 44
imp 3287 3294
imp 3295 44
imp 3296 44
imp 3281 3297
imp 3298 44
imp 3299 44
imp 130 3300
imp 3301 44
imp 3302 44
all 3303
imp 3304 44
imp 3305 44
all 3306
imp 3307 44
v n28
* 211 3309
+ 3310 214
* 5 3311
s 3312
+ 3313 1
= 3314 158
imp 3315 44
all 3316
imp 3317 44
+ 163 3312
= 142 3319
imp 3320 44
all 3321
imp 3322 44
imp 3323 44
imp 3318 3324
imp 3325 44
imp 151 3326
imp 210 3327
all 3328
all 3329
imp 3330 731
imp 3331 44
imp 3332 44
imp 130 3333
imp 3334 44
imp 3335 44
all 3336
imp 3337 44
imp 3338 44
all 3339
imp 3340 44
imp 3341 44
imp 3308 3342
imp 3343 44
imp 3344 44
all 3345
imp 3346 44
s 3069
= 78 3348
imp 3349 44
all 3350
imp 3351 44
imp 3352 172
all 3353
all 3354
s 2836
* 3356 5
s 3357
= 177 3358
imp 3359 44
all 3360
imp 3361 44
* 1 3358
+ 3363 62
= 17 3364
imp 3365 44
all 3366
imp 3367 44
imp 3368 44
imp 3362 3369
imp 3370 44
imp 3371 44
imp 3355 3372
imp 3373 44
imp 3374 44
imp 130 3375
imp 3376 44
imp 3377 44
all 3378
imp 3379 44
imp 3380 44
all 3381
imp 3382 44
imp 3330 800
imp 3384 44
imp 3385 44
imp 130 3386
imp 3387 44
imp 3388 44
all 3389
imp 3390 44
imp 3391 44
all 3392
imp 3393 44
imp 3394 44
imp 3383 3395
imp 3396 44
imp 3397 44
all 3398
imp 3399 44
* 2045 131
= 830 3401
imp 3402 44
all 3403
imp 3404 44
* 1688 841
+ 3406 178
= 840 3407
+ 2046 114
= 851 3409
imp 3410 44
all 3411
imp 3412 44
imp 3413 44
imp 849 3414
imp 3415 44
imp 3416 44
imp 3408 3417
imp 3418 44
imp 3419 44
imp 838 3420
imp 3421 44
= 888 3409
imp 3423 44
all 3424
imp 3425 44
= 346 3409
imp 3427 44
all 3428
imp 3429 44
= 236 3409
imp 3431 44
all 3432
imp 3433 44
= 177 3409
imp 3435 44
all 3436
imp 3437 44
* 3169 178
+ 3439 142
* 3169 3440
+ 3441 62
* 3169 3442
+ 3443 17
= 818 3444
imp 3445 44
imp 3438 3446
imp 3447 44
imp 3448 44
imp 3434 3449
imp 3450 44
imp 3451 44
imp 3430 3452
imp 3453 44
imp 3454 44
imp 3426 3455
imp 3456 44
imp 3457 44
imp 887 3458
imp 3459 44
imp 3460 44
imp 877 3461
imp 3462 44
imp 3463 44
imp 3422 3464
imp 3465 44
imp 3466 44
imp 3405 3467
imp 3468 44
imp 3469 44
imp 829 3470
imp 3471 44
imp 3472 44
imp 824 3473
imp 3474 44
imp 3475 44
imp 3400 3476
imp 3477 44
imp 3478 44
imp 3347 3479
imp 3480 44
imp 3481 44
all 3482
imp 3483 44
imp 3484 44
all 3485
imp 3486 44
imp 3487 44
all 3488
imp 3489 44
imp 3490 44
all 3491
imp 3492 44
imp 3493 44
all 3494
imp 3495 44
imp 3496 44
all 3497
imp 3498 44
imp 3499 44
all 3500
imp 3501 44
imp 3502 44
all 3503
imp 3504 44
imp 3505 44
all 3506
imp 3507 44
imp 3508 44
all 3509
imp 3510 44
imp 3511 44
all 3512
imp 3513 44
* 2897 1156
+ 3515 831
* 2897 3516
+ 3517 785
* 2897 3518
+ 3519 818
= 3520 3204
imp 3521 44
imp 3198 3522
imp 3523 44
imp 3524 44
imp 3194 3525
imp 3526 44
imp 3527 44
imp 3190 3528
imp 3529 44
imp 3530 44
imp 3186 3531
imp 3532 44
imp 3533 44
imp 887 3534
imp 3535 44
imp 3536 44
imp 877 3537
imp 3538 44
imp 3539 44
imp 3182 3540
imp 3541 44
imp 3542 44
imp 3165 3543
imp 3544 44
imp 3545 44
imp 829 3546
imp 3547 44
imp 3548 44
imp 824 3549
imp 3550 44
imp 3551 44
imp 3160 3552
imp 3553 44
imp 3554 44
imp 3107 3555
imp 3556 44
imp 3557 44
all 3558
imp 3559 44
imp 3560 44
all 3561
imp 3562 44
imp 3563 44
all 3564
imp 3565 44
imp 3566 44
all 3567
imp 3568 44
imp 3569 44
all 3570
imp 3571 44
imp 3572 44
all 3573
imp 3574 44
imp 3575 44
all 3576
imp 3577 44
imp 3578 44
all 3579
imp 3580 44
imp 3581 44
all 3582
imp 3583 44
imp 3584 44
all 3585
imp 3586 44
v n11
* 211 3588
+ 3589 114
* 3590 178
+ 3591 142
* 3590 3592
+ 3593 17
* 3590 3594
+ 3595 1
spec 3512 3596 653
+ 2084 1
= 3598 238
imp 3599 44
all 3600
imp 3601 44
+ 243 1688
= 17 3603
imp 3604 44
all 3605
imp 3606 44
imp 3607 44
imp 3602 3608
imp 3609 44
imp 3610 44
imp 2818 3611
imp 3612 44
imp 3613 44
imp 130 3614
imp 3615 44
imp 3616 44
all 3617
imp 3618 44
imp 3619 44
all 3620
imp 3621 44
imp 3622 44
imp 2796 3623
imp 3624 44
imp 3625 44
all 3626
imp 3627 44
+ 1103 1
= 3629 131
imp 3630 44
all 3631
imp 3632 44
* 2657 831
+ 3634 716
* 2657 3635
+ 3636 3588
* 2657 3637
+ 3638 324
= 3639 2932
imp 3640 44
imp 2926 3641
imp 3642 44
imp 3643 44
imp 2922 3644
imp 3645 44
imp 3646 44
imp 2918 3647
imp 3648 44
imp 3649 44
imp 2914 3650
imp 3651 44
imp 3652 44
imp 887 3653
imp 3654 44
imp 3655 44
imp 877 3656
imp 3657 44
imp 3658 44
imp 2910 3659
imp 3660 44
imp 3661 44
imp 2893 3662
imp 3663 44
imp 3664 44
imp 829 3665
imp 3666 44
imp 3667 44
imp 3633 3668
imp 3669 44
imp 3670 44
imp 2888 3671
imp 3672 44
imp 3673 44
imp 3628 3674
imp 3675 44
imp 3676 44
all 3677
imp 3678 44
imp 3679 44
all 3680
imp 3681 44
imp 3682 44
all 3683
imp 3684 44
imp 3685 44
all 3686
imp 3687 44
imp 3688 44
all 3689
imp 3690 44
imp 3691 44
all 3692
imp 3693 44
imp 3694 44
all 3695
imp 3696 44
imp 3697 44
all 3698
imp 3699 44
imp 3700 44
all 3701
imp 3702 44
spec 3585 324 653
+ 1727 1
= 3705 238
imp 3706 44
all 3707
imp 3708 44
+ 243 1447
= 17 3710
imp 3711 44
all 3712
imp 3713 44
imp 3714 44
imp 3709 3715
imp 3716 44
imp 3717 44
imp 2578 3718
imp 3719 44
imp 3720 44
imp 130 3721
imp 3722 44
imp 3723 44
all 3724
imp 3725 44
imp 3726 44
all 3727
imp 3728 44
imp 3729 44
imp 2556 3730
imp 3731 44
imp 3732 44
all 3733
imp 3734 44
+ 1486 1
= 3736 238
imp 3737 44
all 3738
imp 3739 44
+ 243 1064
= 17 3741
imp 3742 44
all 3743
imp 3744 44
imp 3745 44
imp 3740 3746
imp 3747 44
imp 3748 44
imp 2578 3749
imp 3750 44
imp 3751 44
imp 130 3752
imp 3753 44
imp 3754 44
all 3755
imp 3756 44
imp 3757 44
all 3758
imp 3759 44
imp 3760 44
imp 2631 3761
imp 3762 44
imp 3763 44
all 3764
imp 3765 44
+ 749 1
= 3767 131
imp 3768 44
all 3769
imp 3770 44
= 825 1035
imp 3772 44
all 3773
imp 3774 44
* 2386 716
+ 3776 785
* 2386 3777
+ 3778 818
* 2386 3779
+ 3780 212
= 3781 2692
imp 3782 44
imp 2686 3783
imp 3784 44
imp 3785 44
imp 2682 3786
imp 3787 44
imp 3788 44
imp 2678 3789
imp 3790 44
imp 3791 44
imp 2674 3792
imp 3793 44
imp 3794 44
imp 887 3795
imp 3796 44
imp 3797 44
imp 877 3798
imp 3799 44
imp 3800 44
imp 2670 3801
imp 3802 44
imp 3803 44
imp 2653 3804
imp 3805 44
imp 3806 44
imp 3775 3807
imp 3808 44
imp 3809 44
imp 3771 3810
imp 3811 44
imp 3812 44
imp 3766 3813
imp 3814 44
imp 3815 44
imp 3735 3816
imp 3817 44
imp 3818 44
all 3819
imp 3820 44
imp 3821 44
all 3822
imp 3823 44
imp 3824 44
all 3825
imp 3826 44
imp 3827 44
all 3828
imp 3829 44
imp 3830 44
all 3831
imp 3832 44
imp 3833 44
all 3834
imp 3835 44
imp 3836 44
all 3837
imp 3838 44
imp 3839 44
all 3840
imp 3841 44
spec 3701 212 653
imp 2307 3749
imp 3844 44
imp 3845 44
imp 130 3846
imp 3847 44
imp 3848 44
all 3849
imp 3850 44
imp 3851 44
all 3852
imp 3853 44
imp 3854 44
imp 2285 3855
imp 3856 44
imp 3857 44
all 3858
imp 3859 44
= 3629 238
imp 3861 44
all 3862
imp 3863 44
+ 243 694
= 17 3865
imp 3866 44
all 3867
imp 3868 44
imp 3869 44
imp 3864 3870
imp 3871 44
imp 3872 44
imp 2307 3873
imp 3874 44
imp 3875 44
imp 130 3876
imp 3877 44
imp 3878 44
all 3879
imp 3880 44
imp 3881 44
all 3882
imp 3883 44
imp 3884 44
imp 2360 3885
imp 3886 44
imp 3887 44
all 3888
imp 3889 44
+ 1036 1
= 3891 131
imp 3892 44
all 3893
imp 3894 44
= 825 665
imp 3896 44
all 3897
imp 3898 44
+ 1156 1
= 3900 2378
imp 3901 44
all 3902
imp 3903 44
* 831 831
+ 3905 142
= 3906 2384
imp 3907 2394
imp 3908 44
imp 3909 44
imp 838 3910
imp 3911 44
= 873 831
imp 3913 44
imp 870 3914
imp 3915 44
* 2146 785
+ 3917 3588
* 2146 3918
+ 3919 324
* 2146 3920
+ 3921 131
= 3922 2421
imp 3923 44
imp 2415 3924
imp 3925 44
imp 3926 44
imp 2411 3927
imp 3928 44
imp 3929 44
imp 2407 3930
imp 3931 44
imp 3932 44
imp 2403 3933
imp 3934 44
imp 3935 44
imp 887 3936
imp 3937 44
imp 3938 44
imp 3916 3939
imp 3940 44
imp 3941 44
imp 3912 3942
imp 3943 44
imp 3944 44
imp 3904 3945
imp 3946 44
imp 3947 44
imp 3899 3948
imp 3949 44
imp 3950 44
imp 3895 3951
imp 3952 44
imp 3953 44
imp 3890 3954
imp 3955 44
imp 3956 44
imp 3860 3957
imp 3958 44
imp 3959 44
all 3960
imp 3961 44
imp 3962 44
all 3963
imp 3964 44
imp 3965 44
all 3966
imp 3967 44
imp 3968 44
all 3969
imp 3970 44
imp 3971 44
all 3972
imp 3973 44
imp 3974 44
all 3975
imp 3976 44
imp 3977 44
all 3978
imp 3979 44
spec 3840 131 653
imp 2066 3873
imp 3982 44
imp 3983 44
imp 130 3984
imp 3985 44
imp 3986 44
all 3987
imp 3988 44
imp 3989 44
all 3990
imp 3991 44
imp 3992 44
imp 2044 3993
imp 3994 44
imp 3995 44
all 3996
imp 3997 44
= 3767 238
imp 3999 44
all 4000
imp 4001 44
+ 243 657
= 17 4003
imp 4004 44
all 4005
imp 4006 44
imp 4007 44
imp 4002 4008
imp 4009 44
imp 4010 44
imp 2066 4011
imp 4012 44
imp 4013 44
imp 130 4014
imp 4015 44
imp 4016 44
all 4017
imp 4018 44
imp 4019 44
all 4020
imp 4021 44
imp 4022 44
imp 2119 4023
imp 4024 44
imp 4025 44
all 4026
imp 4027 44
+ 666 1
= 4029 716
imp 4030 44
all 4031
imp 4032 44
+ 716 1
= 4034 1156
imp 4035 44
all 4036
imp 4037 44
+ 831 1
* 657 716
= 4039 4040
imp 4041 44
all 4042
imp 4043 44
* 716 716
+ 4045 142
* 785 785
* 1035 4047
+ 4048 178
= 4046 4049
imp 4050 2154
imp 4051 44
imp 4052 44
imp 838 4053
imp 4054 44
= 873 716
imp 4056 44
imp 870 4057
imp 4058 44
= 883 785
imp 4060 44
imp 881 4061
imp 4062 44
* 1789 3588
+ 4064 818
* 1789 4065
+ 4066 212
* 1789 4067
+ 4068 295
= 4069 2181
imp 4070 44
imp 2175 4071
imp 4072 44
imp 4073 44
imp 2171 4074
imp 4075 44
imp 4076 44
imp 2167 4077
imp 4078 44
imp 4079 44
imp 2163 4080
imp 4081 44
imp 4082 44
imp 4063 4083
imp 4084 44
imp 4085 44
imp 4059 4086
imp 4087 44
imp 4088 44
imp 4055 4089
imp 4090 44
imp 4091 44
imp 4044 4092
imp 4093 44
imp 4094 44
imp 4038 4095
imp 4096 44
imp 4097 44
imp 4033 4098
imp 4099 44
imp 4100 44
imp 4028 4101
imp 4102 44
imp 4103 44
imp 3998 4104
imp 4105 44
imp 4106 44
all 4107
imp 4108 44
imp 4109 44
all 4110
imp 4111 44
imp 4112 44
all 4113
imp 4114 44
imp 4115 44
all 4116
imp 4117 44
imp 4118 44
all 4119
imp 4120 44
imp 4121 44
all 4122
imp 4123 44
spec 3978 295 653
imp 1709 4011
imp 4126 44
imp 4127 44
imp 130 4128
imp 4129 44
imp 4130 44
all 4131
imp 4132 44
imp 4133 44
all 4134
imp 4135 44
imp 4136 44
imp 1687 4137
imp 4138 44
imp 4139 44
all 4140
imp 4141 44
= 3891 238
imp 4143 44
all 4144
imp 4145 44
+ 243 1035
= 17 4147
imp 4148 44
all 4149
imp 4150 44
imp 4151 44
imp 4146 4152
imp 4153 44
imp 4154 44
imp 1709 4155
imp 4156 44
imp 4157 44
imp 130 4158
imp 4159 44
imp 4160 44
all 4161
imp 4162 44
imp 4163 44
all 4164
imp 4165 44
imp 4166 44
imp 1762 4167
imp 4168 44
imp 4169 44
all 4170
imp 4171 44
s 1156
+ 4173 1
= 4174 785
imp 4175 44
all 4176
imp 4177 44
+ 785 1
= 4179 831
imp 4180 44
all 4181
imp 4182 44
* 1035 785
= 4034 4184
imp 4185 44
all 4186
imp 4187 44
* 818 142
= 4189 0
+ 4047 142
* 3588 3588
* 665 4192
+ 4193 818
= 4191 4194
+ 3588 178
= 440 4196
imp 4197 44
all 4198
imp 4199 44
s 4196
+ 4201 1
= 4202 1789
imp 4203 44
all 4204
imp 4205 44
imp 4206 44
imp 4200 4207
imp 4208 44
imp 4209 44
imp 4195 4210
imp 4211 44
imp 4212 44
imp 4190 4213
imp 4214 44
= 236 4196
imp 4216 44
all 4217
imp 4218 44
+ 818 142
* 4220 5
+ 4221 62
= 4222 785
imp 4223 44
imp 4219 4224
imp 4225 44
= 177 4196
imp 4227 44
all 4228
imp 4229 44
* 4220 1
+ 4231 17
= 4232 3588
imp 4233 44
imp 4230 4234
imp 4235 44
s 3588
+ 4237 1
= 4238 1789
imp 4239 44
all 4240
imp 4241 44
* 1548 818
+ 4243 324
* 1548 4244
+ 4245 131
* 1548 4246
+ 4247 178
+ 4243 142
* 1548 4249
+ 4250 62
* 1548 4251
+ 4252 17
= 4248 4253
imp 4254 44
imp 1818 4255
imp 4256 44
imp 4257 44
imp 1814 4258
imp 4259 44
imp 4260 44
imp 1810 4261
imp 4262 44
imp 4263 44
imp 4242 4264
imp 4265 44
imp 4266 44
imp 4236 4267
imp 4268 44
imp 4269 44
imp 4226 4270
imp 4271 44
imp 4272 44
imp 4215 4273
imp 4274 44
imp 4275 44
imp 4188 4276
imp 4277 44
imp 4278 44
imp 4183 4279
imp 4280 44
imp 4281 44
imp 4178 4282
imp 4283 44
imp 4284 44
imp 4172 4285
imp 4286 44
imp 4287 44
imp 4142 4288
imp 4289 44
imp 4290 44
all 4291
imp 4292 44
imp 4293 44
all 4294
imp 4295 44
imp 4296 44
all 4297
imp 4298 44
imp 4299 44
all 4300
imp 4301 44
imp 4302 44
all 4303
imp 4304 44
spec 4122 178 653
imp 1468 4155
imp 4307 44
imp 4308 44
imp 130 4309
imp 4310 44
imp 4311 44
all 4312
imp 4313 44
imp 4314 44
all 4315
imp 4316 44
imp 4317 44
imp 1446 4318
imp 4319 44
imp 4320 44
all 4321
imp 4322 44
= 4029 238
imp 4324 44
all 4325
imp 4326 44
+ 243 665
= 17 4328
imp 4329 44
all 4330
imp 4331 44
imp 4332 44
imp 4327 4333
imp 4334 44
imp 4335 44
imp 1468 4336
imp 4337 44
imp 4338 44
imp 130 4339
imp 4340 44
imp 4341 44
all 4342
imp 4343 44
imp 4344 44
all 4345
imp 4346 44
imp 4347 44
imp 1521 4348
imp 4349 44
imp 4350 44
all 4351
imp 4352 44
s 831
+ 4354 1
= 4355 3588
imp 4356 44
all 4357
imp 4358 44
+ 3588 1
= 4360 716
imp 4361 44
all 4362
imp 4363 44
* 665 3588
= 4179 4365
imp 4366 44
all 4367
imp 4368 44
* 324 212
= 4370 0
+ 4192 212
* 818 818
* 1156 4373
+ 4374 324
= 4372 4375
+ 818 324
= 440 4377
imp 4378 44
all 4379
imp 4380 44
s 4377
+ 4382 1
= 4383 1548
imp 4384 44
all 4385
imp 4386 44
imp 4387 44
imp 4381 4388
imp 4389 44
imp 4390 44
imp 4376 4391
imp 4392 44
imp 4393 44
imp 4371 4394
imp 4395 44
= 236 4377
imp 4397 44
all 4398
imp 4399 44
+ 324 212
* 4401 5
+ 4402 62
= 4403 3588
imp 4404 44
imp 4400 4405
imp 4406 44
= 177 4377
imp 4408 44
all 4409
imp 4410 44
* 4401 1
+ 4412 17
= 4413 818
imp 4414 44
imp 4411 4415
imp 4416 44
= 820 1548
imp 4418 44
all 4419
imp 4420 44
s 324
+ 4422 1
= 4423 1548
imp 4424 44
all 4425
imp 4426 44
* 1166 324
+ 4428 212
* 1166 4429
+ 4430 295
* 1166 4431
+ 4432 142
+ 4430 62
* 1166 4434
+ 4435 17
= 4433 4436
imp 4437 44
imp 1577 4438
imp 4439 44
imp 4440 44
imp 1573 4441
imp 4442 44
imp 4443 44
imp 4427 4444
imp 4445 44
imp 4446 44
imp 4421 4447
imp 4448 44
imp 4449 44
imp 4417 4450
imp 4451 44
imp 4452 44
imp 4407 4453
imp 4454 44
imp 4455 44
imp 4396 4456
imp 4457 44
imp 4458 44
imp 4369 4459
imp 4460 44
imp 4461 44
imp 4364 4462
imp 4463 44
imp 4464 44
imp 4359 4465
imp 4466 44
imp 4467 44
imp 4353 4468
imp 4469 44
imp 4470 44
imp 4323 4471
imp 4472 44
imp 4473 44
all 4474
imp 4475 44
imp 4476 44
all 4477
imp 4478 44
imp 4479 44
all 4480
imp 4481 44
imp 4482 44
all 4483
imp 4484 44
spec 4303 142 653
imp 1085 4336
imp 4487 44
imp 4488 44
imp 130 4489
imp 4490 44
imp 4491 44
all 4492
imp 4493 44
imp 4494 44
all 4495
imp 4496 44
imp 4497 44
imp 1063 4498
imp 4499 44
imp 4500 44
all 4501
imp 4502 44
= 4174 238
imp 4504 44
all 4505
imp 4506 44
+ 243 1156
= 17 4508
imp 4509 44
all 4510
imp 4511 44
imp 4512 44
imp 4507 4513
imp 4514 44
imp 4515 44
imp 1085 4516
imp 4517 44
imp 4518 44
imp 130 4519
imp 4520 44
imp 4521 44
all 4522
imp 4523 44
imp 4524 44
all 4525
imp 4526 44
imp 4527 44
imp 1138 4528
imp 4529 44
imp 4530 44
all 4531
imp 4532 44
= 718 818
imp 4534 44
all 4535
imp 4536 44
+ 818 1
= 4538 785
imp 4539 44
all 4540
imp 4541 44
* 1156 818
= 4360 4543
imp 4544 44
all 4545
imp 4546 44
* 212 131
= 4548 0
+ 4373 131
* 324 324
* 831 4551
+ 4552 212
= 4550 4553
= 440 4401
imp 4555 44
all 4556
imp 4557 44
s 4401
+ 4559 1
= 4560 1166
imp 4561 44
all 4562
imp 4563 44
imp 4564 44
imp 4558 4565
imp 4566 44
imp 4567 44
imp 4554 4568
imp 4569 44
imp 4570 44
imp 4549 4571
imp 4572 44
= 888 4401
imp 4574 44
all 4575
imp 4576 44
+ 212 131
* 4578 5
+ 4579 178
= 4580 818
imp 4581 44
imp 4577 4582
imp 4583 44
= 177 4401
imp 4585 44
all 4586
imp 4587 44
* 4578 1
+ 4589 17
= 4590 324
imp 4591 44
imp 4588 4592
imp 4593 44
= 4423 1166
imp 4595 44
all 4596
imp 4597 44
+ 377 1
= 4599 1166
imp 4600 44
all 4601
imp 4602 44
* 853 212
+ 4604 131
* 853 4605
+ 4606 178
* 853 4607
+ 4608 62
+ 4608 17
= 4609 4610
imp 4611 44
imp 1195 4612
imp 4613 44
imp 4614 44
imp 1183 4615
imp 4616 44
imp 4617 44
imp 4603 4618
imp 4619 44
imp 4620 44
imp 4598 4621
imp 4622 44
imp 4623 44
imp 4594 4624
imp 4625 44
imp 4626 44
imp 4584 4627
imp 4628 44
imp 4629 44
imp 4573 4630
imp 4631 44
imp 4632 44
imp 4547 4633
imp 4634 44
imp 4635 44
imp 4542 4636
imp 4637 44
imp 4638 44
imp 4537 4639
imp 4640 44
imp 4641 44
imp 4533 4642
imp 4643 44
imp 4644 44
imp 4503 4645
imp 4646 44
imp 4647 44
all 4648
imp 4649 44
imp 4650 44
all 4651
imp 4652 44
imp 4653 44
all 4654
imp 4655 44
spec 4483 17 653
imp 715 4516
imp 4658 44
imp 4659 44
imp 130 4660
imp 4661 44
imp 4662 44
all 4663
imp 4664 44
imp 4665 44
all 4666
imp 4667 44
imp 4668 44
imp 693 4669
imp 4670 44
imp 4671 44
all 4672
imp 4673 44
= 4355 238
imp 4675 44
all 4676
imp 4677 44
+ 243 831
= 17 4679
imp 4680 44
all 4681
imp 4682 44
imp 4683 44
imp 4678 4684
imp 4685 44
imp 4686 44
imp 715 4687
imp 4688 44
imp 4689 44
imp 130 4690
imp 4691 44
imp 4692 44
all 4693
imp 4694 44
imp 4695 44
all 4696
imp 4697 44
imp 4698 44
imp 784 4699
imp 4700 44
imp 4701 44
all 4702
imp 4703 44
= 787 324
imp 4705 44
all 4706
imp 4707 44
+ 324 1
= 4709 3588
imp 4710 44
all 4711
imp 4712 44
* 831 324
= 4538 4714
imp 4715 44
all 4716
imp 4717 44
* 131 295
= 4719 0
+ 4551 295
* 212 212
* 716 4722
+ 4723 131
= 4721 4724
= 440 4578
imp 4726 44
all 4727
imp 4728 44
s 4578
+ 4730 1
= 4731 853
imp 4732 44
all 4733
imp 4734 44
imp 4735 44
imp 4729 4736
imp 4737 44
imp 4738 44
imp 4725 4739
imp 4740 44
imp 4741 44
imp 4720 4742
imp 4743 44
= 346 4578
imp 4745 44
all 4746
imp 4747 44
+ 131 295
* 4749 5
+ 4750 142
= 4751 324
imp 4752 44
imp 4748 4753
imp 4754 44
= 177 4578
imp 4756 44
all 4757
imp 4758 44
* 4749 1
+ 4760 17
= 4761 212
imp 4762 44
imp 4759 4763
imp 4764 44
= 4599 853
imp 4766 44
all 4767
imp 4768 44
s 131
+ 4770 1
= 4771 853
imp 4772 44
all 4773
imp 4774 44
* 906 131
+ 4776 295
* 906 4777
+ 4778 142
* 906 4779
+ 4780 17
= 4781 4781
imp 4782 44
imp 904 4783
imp 4784 44
imp 4785 44
imp 896 4786
imp 4787 44
imp 4788 44
imp 4775 4789
imp 4790 44
imp 4791 44
imp 4769 4792
imp 4793 44
imp 4794 44
imp 4765 4795
imp 4796 44
imp 4797 44
imp 4755 4798
imp 4799 44
imp 4800 44
imp 4744 4801
imp 4802 44
imp 4803 44
imp 4718 4804
imp 4805 44
imp 4806 44
imp 4713 4807
imp 4808 44
imp 4809 44
imp 4708 4810
imp 4811 44
imp 4812 44
imp 4704 4813
imp 4814 44
imp 4815 44
imp 4674 4816
imp 4817 44
imp 4818 44
all 4819
imp 4820 44
imp 4821 44
all 4822
imp 4823 44
spec 4654 1 653
= 78 1035
imp 4826 44
all 4827
imp 4828 44
imp 4829 172
all 4830
all 4831
* 4173 5
s 4833
= 177 4834
imp 4835 44
all 4836
imp 4837 44
* 1 4834
+ 4839 62
= 17 4840
imp 4841 44
all 4842
imp 4843 44
imp 4844 44
imp 4838 4845
imp 4846 44
imp 4847 44
imp 4832 4848
imp 4849 44
imp 4850 44
imp 130 4851
imp 4852 44
imp 4853 44
all 4854
imp 4855 44
imp 4856 44
all 4857
imp 4858 44
+ 2145 214
* 5 4860
s 4861
+ 4862 1
= 4863 158
imp 4864 44
all 4865
imp 4866 44
+ 163 4861
= 142 4868
imp 4869 44
all 4870
imp 4871 44
imp 4872 44
imp 4867 4873
imp 4874 44
imp 151 4875
imp 210 4876
all 4877
all 4878
imp 4879 4687
imp 4880 44
imp 4881 44
imp 130 4882
imp 4883 44
imp 4884 44
all 4885
imp 4886 44
imp 4887 44
all 4888
imp 4889 44
imp 4890 44
imp 4859 4891
imp 4892 44
imp 4893 44
all 4894
imp 4895 44
= 78 1036
imp 4897 44
all 4898
imp 4899 44
imp 4900 172
all 4901
all 4902
s 4173
* 4904 5
s 4905
= 177 4906
imp 4907 44
all 4908
imp 4909 44
* 1 4906
+ 4911 62
= 17 4912
imp 4913 44
all 4914
imp 4915 44
imp 4916 44
imp 4910 4917
imp 4918 44
imp 4919 44
imp 4903 4920
imp 4921 44
imp 4922 44
imp 130 4923
imp 4924 44
imp 4925 44
all 4926
imp 4927 44
imp 4928 44
all 4929
imp 4930 44
imp 4879 731
imp 4932 44
imp 4933 44
imp 130 4934
imp 4935 44
imp 4936 44
all 4937
imp 4938 44
imp 4939 44
all 4940
imp 4941 44
imp 4942 44
imp 4931 4943
imp 4944 44
imp 4945 44
all 4946
imp 4947 44
= 4238 212
imp 4949 44
all 4950
imp 4951 44
= 830 818
imp 4953 44
all 4954
imp 4955 44
* 716 212
= 4709 4957
imp 4958 44
all 4959
imp 4960 44
* 295 178
= 4962 0
+ 4722 178
* 785 839
+ 4965 295
= 4964 4966
= 440 4749
imp 4968 44
all 4969
imp 4970 44
s 4749
+ 4972 1
= 4973 906
imp 4974 44
all 4975
imp 4976 44
imp 4977 44
imp 4971 4978
imp 4979 44
imp 4980 44
imp 4967 4981
imp 4982 44
imp 4983 44
imp 4963 4984
imp 4985 44
= 236 4749
imp 4987 44
all 4988
imp 4989 44
* 845 142
+ 4991 62
= 4992 212
imp 4993 44
imp 4990 4994
imp 4995 44
= 78 4749
imp 4997 44
all 4998
imp 4999 44
* 845 1
+ 5001 5
= 5002 131
imp 5003 44
imp 5000 5004
imp 5005 44
= 4771 906
imp 5007 44
all 5008
imp 5009 44
= 888 906
imp 5011 44
all 5012
imp 5013 44
= 236 906
imp 5015 44
all 5016
imp 5017 44
= 78 906
imp 5019 44
all 5020
imp 5021 44
* 211 785
+ 5023 114
* 5024 295
+ 5025 178
* 5024 5026
+ 5027 62
* 5024 5028
+ 5029 5
= 5030 5030
imp 5031 44
imp 5022 5032
imp 5033 44
imp 5034 44
imp 5018 5035
imp 5036 44
imp 5037 44
imp 5014 5038
imp 5039 44
imp 5040 44
imp 5010 5041
imp 5042 44
imp 5043 44
imp 5006 5044
imp 5045 44
imp 5046 44
imp 4996 5047
imp 5048 44
imp 5049 44
imp 4986 5050
imp 5051 44
imp 5052 44
imp 4961 5053
imp 5054 44
imp 5055 44
imp 4956 5056
imp 5057 44
imp 5058 44
imp 4952 5059
imp 5060 44
imp 5061 44
imp 4948 5062
imp 5063 44
imp 5064 44
imp 4896 5065
imp 5066 44
imp 5067 44
all 5068
imp 5069 44
spec 4822 62 653
= 78 665
imp 5072 44
all 5073
imp 5074 44
imp 5075 172
all 5076
all 5077
* 4354 5
s 5079
= 177 5080
imp 5081 44
all 5082
imp 5083 44
* 1 5080
+ 5085 62
= 17 5086
imp 5087 44
all 5088
imp 5089 44
imp 5090 44
imp 5084 5091
imp 5092 44
imp 5093 44
imp 5078 5094
imp 5095 44
imp 5096 44
imp 130 5097
imp 5098 44
imp 5099 44
all 5100
imp 5101 44
imp 5102 44
all 5103
imp 5104 44
+ 1788 214
* 5 5106
s 5107
+ 5108 1
= 5109 158
imp 5110 44
all 5111
imp 5112 44
+ 163 5107
= 142 5114
imp 5115 44
all 5116
imp 5117 44
imp 5118 44
imp 5113 5119
imp 5120 44
imp 151 5121
imp 210 5122
all 5123
all 5124
imp 5125 731
imp 5126 44
imp 5127 44
imp 130 5128
imp 5129 44
imp 5130 44
all 5131
imp 5132 44
imp 5133 44
all 5134
imp 5135 44
imp 5136 44
imp 5105 5137
imp 5138 44
imp 5139 44
all 5140
imp 5141 44
= 78 666
imp 5143 44
all 5144
imp 5145 44
imp 5146 172
all 5147
all 5148
s 4354
* 5150 5
s 5151
= 177 5152
imp 5153 44
all 5154
imp 5155 44
* 1 5152
+ 5157 62
= 17 5158
imp 5159 44
all 5160
imp 5161 44
imp 5162 44
imp 5156 5163
imp 5164 44
imp 5165 44
imp 5149 5166
imp 5167 44
imp 5168 44
imp 130 5169
imp 5170 44
imp 5171 44
all 5172
imp 5173 44
imp 5174 44
all 5175
imp 5176 44
imp 5125 800
imp 5178 44
imp 5179 44
imp 130 5180
imp 5181 44
imp 5182 44
all 5183
imp 5184 44
imp 5185 44
all 5186
imp 5187 44
imp 5188 44
imp 5177 5189
imp 5190 44
imp 5191 44
all 5192
imp 5193 44
* 785 131
= 830 5195
imp 5196 44
all 5197
imp 5198 44
* 3588 841
+ 5200 178
= 840 5201
= 851 5024
imp 5203 44
all 5204
imp 5205 44
imp 5206 44
imp 849 5207
imp 5208 44
imp 5209 44
imp 5202 5210
imp 5211 44
imp 5212 44
imp 838 5213
imp 5214 44
* 871 62
+ 5216 17
= 5217 131
imp 5218 44
imp 881 5219
imp 5220 44
= 888 5024
imp 5222 44
all 5223
imp 5224 44
= 346 5024
imp 5226 44
all 5227
imp 5228 44
= 177 5024
imp 5230 44
all 5231
imp 5232 44
= 7 5024
imp 5234 44
all 5235
imp 5236 44
= 3596 3596
imp 5238 44
imp 5237 5239
imp 5240 44
imp 5241 44
imp 5233 5242
imp 5243 44
imp 5244 44
imp 5229 5245
imp 5246 44
imp 5247 44
imp 5225 5248
imp 5249 44
imp 5250 44
imp 3011 5251
imp 5252 44
imp 5253 44
imp 5221 5254
imp 5255 44
imp 5256 44
imp 5215 5257
imp 5258 44
imp 5259 44
imp 5199 5260
imp 5261 44
imp 5262 44
imp 829 5263
imp 5264 44
imp 5265 44
imp 824 5266
imp 5267 44
imp 5268 44
imp 5194 5269
imp 5270 44
imp 5271 44
imp 5142 5272
imp 5273 44
spec 5068 5 653
mp 5142 653 653
mp 5194 653 653
mp 824 653 653
mp 829 653 653
mp 5199 653 653
mp 838 653 653
mp 5202 653 653
mp 849 653 653
mp 5206 5283 653
intro 5284
mp 5209 5282 5285
intro 5286
mp 5212 5281 5287
intro 5288
mp 5215 653 5289
mp 881 653 653
mp 5218 5291 653
intro 5292
mp 5221 653 5293
mp 3006 653 653
mp 3008 5295 653
intro 5296
mp 3011 653 5297
= 888 850
imp 5299 44
all 5300
imp 5301 44
= 4771 4972
imp 5303 44
all 5304
imp 5305 44
= 4973 5
imp 5307 44
all 5308
imp 5309 44
= 4771 5
imp 5311 44
all 5312
imp 5313 44
imp 5310 5314
imp 5306 5315
= 4599 17
imp 5317 44
all 5318
imp 5319 44
= 4599 5
imp 5321 44
all 5322
imp 5323 44
imp 58 5324
imp 5320 5325
all 5326
s 871
spec 75 179 653
spec 5327 5328 5329
spec 5316 3590 5330
+ 295 1
= 5332 845
imp 5333 44
all 5334
imp 5335 44
= 825 5
imp 5337 44
all 5338
imp 5339 44
= 4771 6
imp 5341 44
all 5342
imp 5343 44
imp 5340 5344
spec 84 178 653
spec 5345 871 5346
= 871 871
spec 5334 142 653
refl 871
law 5350
mp 5348 5349 5351
intro 5352
mp 5336 5347 5353
mp 5302 5331 5354
mp 5206 5355 653
mp 5225 653 5356
= 346 850
imp 5358 44
all 5359
imp 5360 44
= 888 4972
imp 5362 44
all 5363
imp 5364 44
= 888 5
imp 5366 44
all 5367
imp 5368 44
imp 5310 5369
imp 5365 5370
= 4771 17
imp 5372 44
all 5373
imp 5374 44
imp 58 5314
imp 5375 5376
all 5377
spec 75 235 653
spec 5378 5328 5379
spec 5371 3590 5380
+ 178 1
= 5382 845
imp 5383 44
all 5384
imp 5385 44
= 5332 5
imp 5387 44
all 5388
imp 5389 44
= 888 6
imp 5391 44
all 5392
imp 5393 44
imp 5390 5394
spec 84 142 653
spec 5395 871 5396
+ 142 178
= 5398 871
spec 5384 178 653
= 1 845
+ 1 295
= 5332 5402
spec 15 178 653
spec 5403 142 5404
subst 5401 871 5398 5405 5351
mp 5399 5400 5406
intro 5407
mp 5386 5397 5408
mp 5361 5381 5409
mp 5206 5410 653
mp 5229 653 5411
+ 845 1
= 5413 5024
imp 5414 44
all 5415
imp 5416 44
+ 4749 1
= 5418 5
imp 5419 44
all 5420
imp 5421 44
imp 5422 1281
imp 4990 5423
= 346 17
imp 5425 44
all 5426
imp 5427 44
= 346 5
imp 5429 44
all 5430
imp 5431 44
imp 58 5432
imp 5428 5433
all 5434
spec 75 77 653
spec 5435 871 5436
spec 5424 3590 5437
mp 881 5438 653
= 5413 850
imp 5440 44
all 5441
imp 5442 44
= 5418 4972
imp 5444 44
all 5445
imp 5446 44
imp 5310 5422
imp 5447 5448
+ 4578 1
= 5450 17
imp 5451 44
all 5452
imp 5453 44
= 5450 5
imp 5455 44
all 5456
imp 5457 44
imp 58 5458
imp 5454 5459
all 5460
spec 75 871 653
spec 5461 5328 5462
spec 5449 3590 5463
spec 52 871 653
mp 5443 5464 5465
mp 5206 5466 653
mp 5417 5439 5467
mp 5233 653 5468
imp 5422 95
imp 5000 5470
= 177 17
imp 5472 44
all 5473
imp 5474 44
imp 58 452
imp 5475 5476
all 5477
spec 75 102 653
spec 5478 871 5479
spec 5471 3590 5480
mp 3006 5481 653
mp 5417 5482 5467
mp 5237 653 5483
refl 3596
law 5485
mp 5238 5484 5486
intro 5487
mp 5241 5469 5488
intro 5489
mp 5244 5412 5490
intro 5491
mp 5247 5357 5492
intro 5493
mp 5250 5298 5494
intro 5495
mp 5253 5294 5496
intro 5497
mp 5256 5290 5498
intro 5499
mp 5259 5280 5500
intro 5501
mp 5262 5279 5502
intro 5503
mp 5265 5278 5504
intro 5505
mp 5268 5277 5506
intro 5507
mp 5271 5276 5508
intro 5509
mp 5274 5275 5510
intro 5511
mp 5070 5071 5512
intro 5513
mp 4824 4825 5514
intro 5515
mp 4656 4657 5516
intro 5517
mp 4485 4486 5518
intro 5519
mp 4305 4306 5520
intro 5521
mp 4124 4125 5522
intro 5523
mp 3980 3981 5524
intro 5525
mp 3842 3843 5526
intro 5527
mp 3703 3704 5528
intro 5529
mp 3587 3597 5530
intro 5531
intro 5532
mp 3008 653 653
intro 5534
intro 5535
mp 3010 653 5536
intro 5537
dne 5538
mp 3008 5533 5539
intro 5540
intro 5295
intro 5542
mp 3010 653 5543
intro 5544
dne 5545
mp 3006 5541 5546
intro 5547
mp 3011 5548 653
mp 3514 653 5549
intro 5550
gen 5551
mp 3013 653 5552
intro 5553
dne 5554
mp 3274 653 5555
intro 5556
gen 5557
mp 3016 3034 5558
intro 5559
dne 5560
intro 5561
mp 2500 653 653
intro 5563
intro 5564
mp 2502 653 5565
intro 5566
dne 5567
mp 2500 5562 5568
intro 5569
mp 2496 653 653
intro 5571
intro 5572
mp 2502 653 5573
intro 5574
dne 5575
mp 2496 5570 5576
intro 5577
mp 2503 5578 653
mp 3002 653 5579
intro 5580
gen 5581
mp 2505 653 5582
intro 5583
dne 5584
mp 2762 653 5585
intro 5586
gen 5587
mp 2508 2522 5588
intro 5589
dne 5590
intro 5591
mp 1906 653 653
intro 5593
intro 5594
mp 1908 653 5595
intro 5596
dne 5597
mp 1906 5592 5598
intro 5599
mp 566 653 653
intro 5601
intro 5602
mp 1908 653 5603
intro 5604
dne 5605
mp 566 5600 5606
intro 5607
mp 1909 653 653
intro 5609
intro 5610
mp 1911 653 5611
intro 5612
dne 5613
mp 1909 5608 5614
intro 5615
mp 1901 653 653
intro 5617
intro 5618
mp 1911 653 5619
intro 5620
dne 5621
mp 1901 5616 5622
intro 5623
mp 1912 653 653
intro 5625
intro 5626
mp 1914 653 5627
intro 5628
dne 5629
mp 1912 5624 5630
intro 5631
mp 558 653 653
intro 5633
intro 5634
mp 1914 653 5635
intro 5636
dne 5637
mp 558 5632 5638
intro 5639
mp 1915 5640 653
mp 2491 653 5641
intro 5642
gen 5643
mp 1917 653 5644
intro 5645
dne 5646
mp 2251 653 5647
intro 5648
gen 5649
mp 1920 2010 5650
intro 5651
dne 5652
intro 5653
+ 1289 1
= 5655 62
imp 5656 44
all 5657
imp 5658 44
* 1351 178
* 178 178
* 1353 5661
+ 113 5662
+ 5660 5663
s 5664
= 25 5665
imp 5666 44
all 5667
imp 5668 44
+ 5665 1
= 5670 5
imp 5671 44
all 5672
imp 5673 44
imp 5674 58
imp 5669 5675
* 114 178
* 5677 62
+ 5677 113
* 5679 456
+ 113 5680
+ 5678 5681
s 5682
spec 75 1 653
spec 74 5683 5684
spec 5676 17 5685
mp 1293 5686 653
= 5655 1289
imp 5688 44
all 5689
imp 5690 44
= 5670 5665
imp 5692 44
all 5693
imp 5694 44
imp 5674 5674
imp 5695 5696
* 114 212
* 5698 295
+ 5698 113
* 5700 841
+ 113 5701
+ 5699 5702
s 5703
+ 5704 1
= 5705 17
imp 5706 44
all 5707
imp 5708 44
= 5705 5
imp 5710 44
all 5711
imp 5712 44
imp 58 5713
imp 5709 5714
all 5715
spec 75 5683 653
spec 5716 5683 5717
spec 5697 17 5718
= 5683 5683
= 1289 1
imp 5721 5674
spec 60 5683 653
spec 5722 5683 5723
refl 5683
law 5725
mp 5720 5724 5726
mp 5691 5719 5727
* 1285 142
+ 5729 1
= 5730 62
imp 5731 44
all 5732
imp 5733 44
= 5655 5729
imp 5735 44
all 5736
imp 5737 44
* 5661 178
= 5670 5739
imp 5740 44
all 5741
imp 5742 44
+ 5739 1
= 5744 5
imp 5745 44
all 5746
imp 5747 44
imp 5748 5674
imp 5743 5749
* 456 62
spec 5716 5751 5717
spec 5750 17 5752
+ 1300 214
+ 5754 1
= 5755 142
imp 5756 44
all 5757
imp 5758 44
+ 1368 214
+ 5760 1
= 5761 5
imp 5762 44
all 5763
imp 5764 44
* 1351 5
* 1353 430
+ 113 5767
+ 5766 5768
s 5769
+ 5770 1
= 5771 431
imp 5772 44
all 5773
imp 5774 44
imp 5765 5775
mp 538 653 653
spec 537 178 5777
spec 5776 62 5778
mp 5759 5779 653
mp 5738 5753 5780
= 5751 17
= 5729 1
imp 5783 5748
spec 60 5751 653
spec 5784 17 5785
= 1 62
refl 17
law 5788
subst 5787 17 5751 653 5789
mp 5782 5786 5790
mp 5734 5781 5791
mp 5659 5728 5792
mp 5659 5687 5793
mp 1898 5654 5794
intro 5795
mp 1316 653 653
intro 5797
intro 5798
mp 1318 653 5799
intro 5800
dne 5801
mp 1316 5796 5802
intro 5803
mp 1313 653 653
intro 5805
intro 5806
mp 1318 653 5807
intro 5808
dne 5809
mp 1313 5804 5810
intro 5811
mp 1319 653 653
intro 5813
intro 5814
mp 1321 653 5815
intro 5816
dne 5817
mp 1319 5812 5818
intro 5819
mp 1306 653 653
intro 5821
intro 5822
mp 1321 653 5823
intro 5824
dne 5825
mp 1306 5820 5826
intro 5827
mp 1322 653 653
intro 5829
intro 5830
mp 1324 653 5831
intro 5832
dne 5833
mp 1322 5828 5834
intro 5835
mp 1298 653 653
intro 5837
intro 5838
mp 1324 653 5839
intro 5840
dne 5841
mp 1298 5836 5842
intro 5843
mp 1325 653 653
intro 5845
intro 5846
mp 1327 653 5847
intro 5848
dne 5849
mp 1325 5844 5850
intro 5851
mp 1293 653 653
intro 5853
intro 5854
mp 1327 653 5855
intro 5856
dne 5857
mp 1293 5852 5858
intro 5859
mp 1328 653 653
intro 5861
intro 5862
mp 1330 653 5863
intro 5864
dne 5865
mp 1328 5860 5866
intro 5867
mp 1281 653 653
intro 5869
intro 5870
mp 1330 653 5871
intro 5872
dne 5873
mp 1281 5868 5874
intro 5875
mp 1331 5876 653
mp 1894 653 5877
intro 5878
gen 5879
mp 1333 653 5880
intro 5881
dne 5882
mp 1653 653 5883
intro 5884
gen 5885
mp 1336 1412 5886
intro 5887
dne 5888
intro 5889
= 78 324
imp 5891 44
all 5892
imp 5893 44
imp 5894 172
all 5895
all 5896
* 4770 5
s 5898
= 177 5899
imp 5900 44
all 5901
imp 5902 44
* 1 5899
+ 5904 62
= 17 5905
imp 5906 44
all 5907
imp 5908 44
imp 5909 44
imp 5903 5910
imp 5911 44
imp 5912 44
imp 5897 5913
imp 5914 44
imp 5915 44
imp 130 5916
imp 5917 44
imp 5918 44
all 5919
imp 5920 44
imp 5921 44
all 5922
imp 5923 44
= 888 238
imp 5925 44
all 5926
imp 5927 44
+ 243 295
= 17 5929
imp 5930 44
all 5931
imp 5932 44
imp 5933 44
imp 5928 5934
imp 5935 44
imp 5936 44
imp 1005 5937
imp 5938 44
imp 5939 44
imp 130 5940
imp 5941 44
imp 5942 44
all 5943
imp 5944 44
imp 5945 44
all 5946
imp 5947 44
imp 5948 44
imp 5924 5949
imp 5950 44
imp 5951 44
all 5952
imp 5953 44
= 78 4422
imp 5955 44
all 5956
imp 5957 44
imp 5958 172
all 5959
all 5960
s 4770
* 5962 5
s 5963
= 177 5964
imp 5965 44
all 5966
imp 5967 44
* 1 5964
+ 5969 62
= 17 5970
imp 5971 44
all 5972
imp 5973 44
imp 5974 44
imp 5968 5975
imp 5976 44
imp 5977 44
imp 5961 5978
imp 5979 44
imp 5980 44
imp 130 5981
imp 5982 44
imp 5983 44
all 5984
imp 5985 44
imp 5986 44
all 5987
imp 5988 44
imp 5989 1017
imp 5990 44
imp 5991 44
all 5992
imp 5993 44
* 470 17
= 1 5995
imp 5994 5996
imp 5954 5997
= 78 818
imp 5999 44
all 6000
imp 6001 44
imp 6002 172
all 6003
all 6004
* 377 5
s 6006
= 177 6007
imp 6008 44
all 6009
imp 6010 44
* 1 6007
+ 6012 62
= 17 6013
imp 6014 44
all 6015
imp 6016 44
imp 6017 44
imp 6011 6018
imp 6019 44
imp 6020 44
imp 6005 6021
imp 6022 44
imp 6023 44
imp 130 6024
imp 6025 44
imp 6026 44
all 6027
imp 6028 44
imp 6029 44
all 6030
imp 6031 44
+ 3589 214
* 5 6033
s 6034
+ 6035 1
= 6036 158
imp 6037 44
all 6038
imp 6039 44
+ 163 6034
= 142 6041
imp 6042 44
all 6043
imp 6044 44
imp 6045 44
imp 6040 6046
imp 6047 44
imp 151 6048
imp 210 6049
all 6050
all 6051
imp 6052 359
imp 6053 44
imp 6054 44
imp 130 6055
imp 6056 44
imp 6057 44
all 6058
imp 6059 44
imp 6060 44
all 6061
imp 6062 44
imp 6063 44
imp 6032 6064
imp 6065 44
imp 6066 44
all 6067
imp 6068 44
= 78 819
imp 6070 44
all 6071
imp 6072 44
imp 6073 172
all 6074
all 6075
s 377
* 6077 5
s 6078
= 177 6079
imp 6080 44
all 6081
imp 6082 44
* 1 6079
+ 6084 62
= 17 6085
imp 6086 44
all 6087
imp 6088 44
imp 6089 44
imp 6083 6090
imp 6091 44
imp 6092 44
imp 6076 6093
imp 6094 44
imp 6095 44
imp 130 6096
imp 6097 44
imp 6098 44
all 6099
imp 6100 44
imp 6101 44
all 6102
imp 6103 44
imp 6052 252
imp 6105 44
imp 6106 44
imp 130 6107
imp 6108 44
imp 6109 44
all 6110
imp 6111 44
imp 6112 44
all 6113
imp 6114 44
imp 6115 44
imp 6104 6116
imp 6117 44
imp 6118 44
all 6119
imp 6120 44
imp 6121 432
imp 6069 6122
all 6123
+ 5023 214
* 5 6125
s 6126
+ 6127 1
= 6128 158
imp 6129 44
all 6130
imp 6131 44
+ 163 6126
= 142 6133
imp 6134 44
all 6135
imp 6136 44
imp 6137 44
imp 6132 6138
imp 6139 44
imp 151 6140
imp 210 6141
all 6142
all 6143
imp 6144 359
imp 6145 44
imp 6146 44
imp 130 6147
imp 6148 44
imp 6149 44
all 6150
imp 6151 44
imp 6152 44
all 6153
imp 6154 44
imp 6155 44
imp 323 6156
imp 6157 44
imp 6158 44
all 6159
imp 6160 44
imp 6144 252
imp 6162 44
imp 6163 44
imp 130 6164
imp 6165 44
imp 6166 44
all 6167
imp 6168 44
imp 6169 44
all 6170
imp 6171 44
imp 6172 44
imp 412 6173
imp 6174 44
imp 6175 44
all 6176
imp 6177 44
imp 6178 432
imp 6161 6179
all 6180
all 6181
mp 438 653 653
spec 437 62 6183
spec 6182 17 6184
spec 6124 5 6185
spec 5998 1 6186
mp 376 6187 653
mp 429 6188 653
mp 432 5890 6189
intro 6190
imp 5924 1017
imp 6192 44
imp 6193 44
all 6194
imp 6195 44
+ 569 214
+ 6197 1
= 6198 5
imp 6199 44
all 6200
imp 6201 44
imp 6196 6202
imp 206 6116
imp 6204 44
imp 6205 44
all 6206
imp 6207 44
= 5755 5
imp 6209 44
all 6210
imp 6211 44
imp 6208 6212
all 6213
mp 286 653 653
spec 285 62 6215
spec 6214 17 6216
spec 6203 5 6217
mp 376 6218 653
mp 1277 6191 6219
mp 1271 653 6220
intro 6221
gen 6222
mp 984 1027 6223
intro 6224
dne 6225
mp 982 653 6226
intro 6227
gen 6228
mp 271 656 6229
intro 6230
dne 6231
intro 6232
intro 6233
gen 6234
gen 6235
intro 6236
intro 6237
intro 6238
intro 6239
intro 6240
intro 6241
intro 6242
spec 601 1 653
mp 600 6244 653
= 7 142
imp 6246 44
all 6247
imp 6248 44
* 62 5
+ 6250 1
= 6251 142
imp 6252 44
imp 6249 6253
imp 6254 44
imp 6255 44
all 6256
imp 6257 44
imp 6258 44
all 6259
imp 6260 44
= 631 178
imp 6262 44
imp 629 6263
imp 6264 44
imp 6265 44
all 6266
imp 6267 44
imp 6268 44
all 6269
imp 6270 44
= 1 17
refl 5
law 6273
subst 6272 5 102 653 6274
= 7 77
imp 6276 44
all 6277
imp 6278 44
* 77 1
+ 6280 5
= 6281 142
imp 6282 44
all 6283
imp 6284 44
imp 6285 44
imp 6279 6286
imp 6287 44
imp 6288 44
all 6289
spec 624 1 653
spec 623 17 6291
= 7 235
imp 6293 44
all 6294
imp 6295 44
+ 237 1
= 6297 178
imp 6298 44
imp 6296 6299
imp 6300 44
imp 6301 44
all 6302
imp 6303 44
imp 6304 44
all 6305
imp 6306 44
= 7 179
imp 6308 44
all 6309
imp 6310 44
* 235 5
+ 6312 1
= 6313 295
imp 6314 44
imp 6311 6315
imp 6316 44
imp 6317 44
all 6318
imp 6319 44
imp 6320 44
all 6321
imp 6322 44
spec 6321 1 653
= 78 176
imp 6325 44
all 6326
imp 6327 44
imp 6328 6283
imp 6329 44
spec 6302 5 653
mp 6328 653 653
mp 6282 6332 653
intro 6333
mp 6330 6331 6334
intro 6335
mp 6304 6324 6336
intro 6337
mp 6323 653 6338
intro 6339
gen 6340
mp 6284 653 6341
intro 6342
dne 6343
intro 6344
mp 6285 653 653
intro 6346
intro 6347
mp 6287 653 6348
intro 6349
dne 6350
mp 6285 6345 6351
intro 6352
mp 6279 653 653
intro 6354
intro 6355
mp 6287 653 6356
intro 6357
dne 6358
mp 6279 6353 6359
intro 6360
mp 6288 6361 653
mp 6307 653 6362
intro 6363
gen 6364
mp 6290 6292 6365
intro 6366
dne 6367
subst 6271 102 5 6275 6368
mp 6261 653 6369
intro 6370
gen 6371
mp 105 6245 6372
intro 6373
dne 6374
intro 6375
gen 6376
gen 6377
mp 644 6243 6378
intro 6379
= 613 77
imp 6381 44
all 6382
imp 6383 44
imp 6384 44
imp 611 6385
imp 6386 44
imp 6387 44
all 6388
imp 6389 44
imp 623 6390
all 6391
= 6281 0
imp 6393 44
all 6394
imp 6395 44
imp 6396 44
imp 6279 6397
imp 6398 44
imp 6399 44
all 6400
imp 6401 44
ind 623
* 6 1
+ 6404 0
= 6405 0
imp 6406 44
all 6407
imp 6408 44
imp 6409 44
imp 606 6410
imp 6411 44
spec 6400 0 653
spec 606 1 653
mp 606 653 6414
* 102 0
+ 6416 0
= 6417 0
spec 6407 0 653
* 6 0
+ 6420 0
= 6421 1
mul0 102
law 6423
add0 6416
law 6425
subst 6422 6416 0 6424 6426
mp 6418 6419 6427
intro 6428
mp 6409 6415 6429
intro 6430
mp 6412 6413 6431
intro 6432
mp 6402 6403 6433
* 235 1
+ 6435 5
= 6436 176
imp 6437 44
all 6438
imp 6439 44
imp 6440 44
imp 6296 6441
imp 6442 44
imp 6443 44
all 6444
imp 6445 44
mp 617 653 653
intro 6447
intro 6448
mp 619 653 6449
intro 6450
dne 6451
* 179 1
+ 6453 5
= 6454 235
imp 6455 44
all 6456
imp 6457 44
imp 6458 44
imp 6311 6459
imp 6460 44
imp 6461 44
all 6462
imp 6463 44
= 6 176
imp 6465 44
+ 156 1
= 6467 235
imp 6468 44
all 6469
imp 6470 44
+ 6435 77
= 6472 176
imp 6473 44
all 6474
imp 6475 44
imp 6476 44
imp 6471 6477
imp 6478 44
spec 6462 6 653
= 78 235
imp 6481 44
all 6482
imp 6483 44
= 77 1
imp 6485 44
s 176
+ 6487 1
= 6488 5
imp 6489 44
all 6490
imp 6491 44
imp 6486 6492
imp 452 6493
spec 111 6 653
spec 6494 176 6495
mp 6484 6496 653
mp 6466 6497 653
mp 6471 653 6498
+ 612 6
= 6500 77
spec 6474 1 653
+ 6312 77
= 6503 1
s 613
+ 6312 17
s 6506
= 6507 102
refl 6505
law 6509
subst 6508 613 17 653 6510
addS 612 5
law 6512
subst 6504 6505 77 6511 6513
mp 6501 6502 6514
intro 6515
mp 6476 6499 6516
intro 6517
mp 6479 6480 6518
intro 6519
mp 6464 653 6520
intro 6521
= 440 235
imp 6523 44
all 6524
imp 6525 44
+ 6435 0
= 6527 176
imp 6528 44
all 6529
imp 6530 44
imp 6531 44
imp 6526 6532
imp 6533 44
spec 6462 0 653
spec 606 62 653
mp 6526 653 6536
* 176 102
+ 6538 0
= 6539 77
spec 6529 102 653
* 235 6
+ 6542 0
= 6543 1
+ 612 176
+ 6312 235
= 6546 1
* 1 5
+ 6548 1
+ 6548 77
= 6549 6550
= 1 235
= 1 77
refl 6
law 6554
subst 6553 6 176 653 6555
refl 176
law 6557
subst 6552 176 6 6556 6558
+ 6404 6
refl 6560
law 6561
subst 6551 6 176 6559 6562
subst 6547 6500 77 6514 6563
mulS 176 1
law 6565
add0 6538
law 6567
subst 6544 6538 6545 6566 6568
subst 6544 6545 77 6564 6569
mp 6540 6541 6570
intro 6571
mp 6531 6537 6572
intro 6573
mp 6534 6535 6574
intro 6575
mp 6464 653 6576
intro 6577
mp 6466 6522 6578
intro 6579
dne 6580
mp 6464 653 6581
intro 6582
gen 6583
mp 616 6452 6584
intro 6585
dne 6586
intro 6587
mp 611 653 653
intro 6589
intro 6590
mp 619 653 6591
intro 6592
dne 6593
mp 611 6588 6594
mp 6446 653 6595
intro 6596
gen 6597
mp 622 653 6598
intro 6599
dne 6600
intro 6601
gen 6602
mp 6392 6434 6603
gen 6604
mp 625 6380 6605
intro 6606
imp 47 606
spec 84 0 653
spec 6608 1 6609
spec 47 1 653
mp 47 6610 6611
gen 6612
mp 607 6607 6613
intro 6614
spec 107 1 653
= 0 1
imp 6617 44
imp 600 6618
spec 98 0 653
spec 6619 1 6620
mp 600 6621 653
= 1 5
refl 1
law 6624
subst 6623 1 0 653 6625
mp 6617 6622 6626
intro 6627
mp 101 6616 6628
intro 6629
gen 6630
mp 602 6615 6631
intro 6632
intro 653
mp 596 6633 6634
intro 6635
mp 539 6636 6634
intro 6637
mp 516 6638 6634
intro 6639
mp 439 6640 6634
intro 6641
mp 287 6642 6634
intro 6643
mp 275 6644 6634
intro 6645
mp 101 6616 653
= 236 62
imp 6648 44
all 6649
imp 6650 44
spec 6649 1 653
+ 235 5
= 6653 1
+ 62 5
+ 142 17
= 1 6656
refl 6655
law 6658
subst 6657 6655 17 653 6659
subst 5787 17 6655 6660 5789
+ 142 1
= 6653 6662
+ 1 62
+ 113 6664
+ 62 102
+ 142 6
= 1 6667
= 6667 1
+ 62 440
+ 113 5
+ 142 6671
= 6672 1
+ 113 63
+ 142 5
+ 113 6675
= 6676 440
+ 1 142
= 6662 6678
spec 15 62 653
spec 6679 1 6680
refl 6674
law 6682
subst 6677 63 6664 6681 6683
+ 142 440
+ 113 6662
= 6685 6686
+ 178 8
+ 5 5382
= 6688 6689
all 6690
spec 29 62 653
spec 6691 113 6692
spec 6687 1 6693
subst 6673 6674 6665 6684 6694
= 6667 6662
= 6 1
+ 1 113
spec 15 1 653
spec 14 113 6699
+ 5 113
= 1 6701
= 6701 1
+ 1 0
s 6704
+ 5 0
s 6706
= 6707 102
add0 1
law 6709
refl 6705
law 6711
subst 6708 6704 1 6710 6712
addS 1 0
law 6714
subst 6703 6705 102 6713 6715
refl 6698
law 6717
subst 6702 6698 102 6716 6718
subst 6697 6698 440 6700 6719
refl 6666
law 6721
subst 6696 102 440 6720 6722
subst 6669 6670 6665 6695 6723
subst 6668 6666 6665 6724 6722
+ 113 62
+ 6726 1
+ 113 142
+ 6728 5
= 6729 1
+ 6728 1
= 6731 6686
+ 6671 1
+ 113 8
= 6733 6734
all 6735
spec 23 113 653
spec 6736 62 6737
spec 6732 1 6738
subst 6730 6674 6665 6684 6739
= 6653 13
= 235 1
+ 62 113
spec 6679 113 6680
+ 142 113
= 1 6745
= 6745 1
+ 62 0
s 6748
+ 142 0
s 6750
= 6751 102
add0 62
law 6753
refl 6749
law 6755
subst 6752 6748 62 6754 6756
addS 62 0
law 6758
subst 6747 6749 176 6757 6759
refl 6743
law 6761
subst 6746 6743 176 6760 6762
subst 6742 6743 6726 6744 6763
refl 177
law 6765
subst 6741 176 6726 6764 6766
subst 6654 6727 6665 6740 6767
subst 6654 6665 6666 6725 6768
subst 6663 102 5 6275 6769
subst 6654 6655 17 6661 6770
mp 5472 6652 6771
intro 6772
mp 6651 653 6773
intro 6774
gen 6775
mp 105 6647 6776
intro 6777
dne 6778
mp 5475 653 6779
intro 6780
= 62 1
= 62 63
= 1 6748
+ 17 0
add0 17
law 6786
refl 6785
law 6788
subst 6784 6785 17 6787 6789
subst 6783 0 1 6626 6790
subst 6782 25 5 653 6791
mp 32 653 6792
intro 6793
dne 6794
mp 5475 653 6795
intro 6796
mp 101 6781 6797
intro 6798
dne 6799
mp 5475 653 6800
intro 6801
gen 6802
mp 57 653 6803
intro 6804
dne 6805
intro 6806
intro 6807
gen 6808
gen 6809
mp 112 6646 6810
intro 6811
= 102 0
imp 6813 44
= 6 102
imp 6815 44
all 6816
imp 6817 44
imp 6814 6818
imp 107 6819
all 6820
= 0 0
imp 6822 44
= 0 102
imp 6824 44
all 6825
imp 6826 44
imp 6823 6827
ind 107
refl 0
law 6830
mp 6822 653 6831
intro 6832
dne 6833
intro 6834
mp 6828 6829 6835
= 102 102
spec 6816 1 653
refl 102
law 6839
mp 6837 6838 6840
intro 6841
intro 6842
intro 6843
gen 6844
mp 6821 6836 6845
mp 108 6812 6846
intro 6847
= 78 17
imp 6849 44
all 6850
imp 6851 44
spec 90 5 653
= 8 17
imp 6854 44
all 6855
imp 6856 44
= 236 17
imp 6858 44
all 6859
imp 6860 44
imp 58 1281
imp 6861 6862
all 6863
spec 75 6 653
spec 6864 1 6865
spec 5477 5 6866
mp 95 6867 653
spec 60 1 653
spec 59 5 6869
subst 6272 5 1 653 6274
mp 6623 6870 6871
mp 6857 6868 6872
mp 6852 6853 6873
intro 6874
intro 6875
gen 6876
gen 6877
mp 99 6848 6878
intro 6879
nz 1
law 6881
+ 5 102
= 6883 6706
+ 1 6
= 6885 6704
= 6 0
imp 6886 6887
+ 1 77
= 6889 13
= 77 5
imp 6890 6891
all 6892
spec 41 102 653
spec 6893 0 6894
spec 6888 5 6895
+ 17 6
= 6897 1
+ 77 5
= 6899 1
= 1 6785
add0 5
law 6902
refl 6706
law 6904
subst 6901 6706 5 6903 6905
subst 6900 5 6706 6906 653
+ 113 13
= 1 6899
+ 113 17
+ 6910 5
= 6911 1
+ 113 18
= 6913 440
= 25 37
spec 15 5 653
spec 6915 1 6916
refl 6734
law 6918
subst 6914 8 13 6917 6919
+ 6910 1
+ 113 25
= 6921 6922
spec 6736 5 6737
spec 6923 1 6924
subst 6912 6734 6908 6920 6925
= 6899 13
spec 6915 113 6916
+ 17 113
= 1 6929
= 6929 1
s 6785
= 6932 102
refl 6707
law 6934
subst 6933 6706 5 6903 6935
addS 5 0
law 6937
subst 6931 6707 6 6936 6938
refl 6701
law 6940
subst 6930 6701 6 6939 6941
subst 6485 6701 6671 6928 6942
refl 7
law 6944
subst 6927 6 6671 6943 6945
subst 6900 6733 6908 6926 6946
subst 6909 7 6908 6947 6945
+ 5 440
+ 17 6671
= 6950 1
+ 17 440
= 6952 6922
+ 62 8
+ 5 63
= 6954 6955
all 6956
spec 29 5 653
spec 6957 113 6958
spec 6953 1 6959
subst 6951 6734 6908 6920 6960
= 6897 25
refl 6883
law 6963
subst 6962 102 440 6720 6964
subst 6898 6949 6908 6961 6965
subst 6898 6908 7 6948 6966
subst 6898 7 6706 6907 6967
mp 6884 6896 6968
mp 6813 6882 6969
mp 44 653 6970
intro 6971
gen 6972
mp 88 653 6973
intro 6974
dne 6975
intro 6976
gen 6977
mp 91 6880 6978
intro 6979
= 177 77
imp 6981 44
all 6982
imp 6983 44
spec 6982 1 653
+ 176 5
= 6986 102
= 1 6655
refl 25
law 6989
subst 6988 25 5 653 6990
subst 6272 5 25 6991 6274
= 6986 1
+ 113 37
s 25
s 6655
= 1 6996
= 6996 1
+ 37 113
+ 5 62
+ 7000 113
= 7001 1
+ 1 6910
= 6949 6734
spec 29 1 653
spec 28 113 7005
spec 7004 17 7006
+ 1 6929
+ 5 6743
= 7009 8
= 63 6664
spec 15 17 653
spec 7011 113 7012
refl 7008
law 7014
subst 7010 6929 6910 7013 7015
+ 7000 1
= 7017 6955
spec 23 1 653
spec 22 17 7019
spec 7018 113 7020
subst 7002 7008 7003 7016 7021
subst 7002 7003 6994 7007 7022
s 37
= 1 7001
+ 37 0
s 7026
+ 7000 0
s 7028
= 7029 102
add0 37
law 7031
refl 7027
law 7033
subst 7030 7026 37 7032 7034
addS 37 0
law 7036
subst 7002 7027 7024 7035 7037
refl 6999
law 7039
subst 7025 6999 7024 7038 7040
= 6996 102
spec 7011 1 7012
refl 6995
law 7044
subst 7042 25 37 7043 7045
subst 6998 7024 6999 7041 7046
subst 6998 6999 6994 7023 7047
subst 6997 6995 6994 7048 7045
+ 6726 5
= 7050 1
+ 113 6655
= 7052 440
refl 6922
law 7054
subst 7053 25 37 7043 7055
= 6727 6674
spec 6736 17 6737
spec 7057 1 7058
subst 7051 6922 6994 7056 7059
= 6986 13
= 176 1
= 1 6743
= 6743 1
= 6749 102
refl 6932
law 7066
subst 7065 6785 17 6787 7067
addS 17 0
law 7069
subst 7064 6932 77 7068 7070
refl 6929
law 7072
subst 7063 6929 77 7071 7073
subst 7062 6929 6910 7013 7074
refl 78
law 7076
subst 7061 77 6910 7075 7077
subst 6993 6921 6994 7060 7078
subst 6993 6994 6995 7049 7079
subst 6987 25 5 6992 7080
mp 79 6985 7081
intro 7082
mp 6984 653 7083
intro 7084
gen 7085
mp 57 653 7086
intro 7087
dne 7088
intro 7089
gen 7090
gen 7091
mp 85 6980 7092
intro 7093
= 6662 17
imp 7095 44
all 7096
imp 7097 44
= 5382 62
imp 7099 44
all 7100
imp 7101 44
+ 142 8
= 7103 17
spec 7100 8 653
+ 178 18
= 7106 1
= 1 6675
refl 63
law 7109
subst 7108 63 17 653 7110
subst 5787 17 63 7111 5789
= 7106 13
= 1 142
+ 178 17
= 1 7115
refl 6675
law 7117
subst 7116 6675 62 653 7118
refl 62
law 7120
subst 7114 62 6675 7119 7121
+ 5 142
+ 1 7123
+ 6675 1
+ 7115 5
= 1 7126
= 7126 1
+ 7123 1
+ 17 178
+ 7130 5
= 7131 1
+ 5 6678
spec 6957 1 6958
spec 27 142 7134
+ 5 6662
+ 178 5
+ 17 7137
= 7138 25
+ 1 178
= 5382 7140
spec 15 142 653
spec 7141 1 7142
refl 7136
law 7144
subst 7139 6662 6678 7143 7145
+ 7130 1
+ 17 5382
= 7147 7148
+ 6655 1
= 7150 6954
all 7151
spec 23 5 653
spec 7152 142 7153
spec 7149 1 7154
subst 7132 7136 7133 7146 7155
subst 7132 7133 7124 7135 7156
= 7126 13
spec 7141 5 7142
refl 7125
law 7160
subst 7158 6675 7123 7159 7161
subst 7128 7129 7124 7157 7162
subst 7127 7125 7124 7163 7161
+ 142 13
+ 5 17
+ 178 7166
= 7167 1
+ 1 6675
+ 5 7115
= 7170 8
refl 7169
law 7172
subst 7171 6675 7123 7159 7173
+ 295 8
+ 5 5332
= 7175 7176
all 7177
spec 29 142 653
spec 7178 1 7179
spec 6690 5 7180
subst 7168 7169 7124 7174 7181
= 7106 5382
refl 7103
law 7184
subst 7183 8 13 6917 7185
subst 7107 7165 7124 7182 7186
subst 7107 7124 7125 7164 7187
subst 7113 6675 62 7122 7188
subst 7107 63 17 7112 7189
mp 7104 7105 7190
intro 7191
mp 7102 653 7192
intro 7193
gen 7194
mp 66 653 7195
intro 7196
dne 7197
mp 7098 653 7198
intro 7199
gen 7200
mp 66 653 7201
intro 7202
dne 7203
intro 7204
intro 7205
gen 7206
gen 7207
gen 7208
mp 76 7094 7209
intro 7210
= 6706 1
spec 56 0 653
= 6785 1
subst 7214 5 1 653 6903
mp 7212 7213 7215
intro 7216
intro 7217
gen 7218
gen 7219
mp 61 7211 7220
intro 7221
= 6698 102
spec 50 113 653
= 1 6
subst 7225 102 440 6720 6840
subst 6703 440 102 7226 6700
mp 7223 7224 7227
intro 7228
gen 7229
mp 53 7222 7230
intro 7231
spec 45 1 653
spec 3 1 653
mp 3 7233 7234
intro 7235
gen 7236
mp 48 7232 7237
intro 7238
= 63 25
= 62 17
imp 7240 7241
= 6662 8
= 142 5
imp 7243 7244
all 7245
spec 35 17 653
spec 7246 5 7247
spec 7242 1 7248
= 6655 1
= 7000 1
spec 14 5 6699
subst 7251 13 8 7252 653
subst 7250 37 8 7253 7043
mp 31 7249 7254
intro 7255
gen 7256
gen 7257
gen 7258
mp 42 7239 7259
intro 7260
+ 17 102
= 7262 6883
imp 7263 32
imp 33 7264
all 7265
= 6706 6704
imp 7267 54
ind 33
= 17 1
subst 7214 6704 1 6710 653
subst 7270 6706 1 7271 6906
intro 7272
mp 7268 7269 7273
= 6995 9
inj 25 8
law 7276
+ 62 6
= 7278 1
addS 5 1
law 7280
subst 7279 6883 9 7281 653
= 1 7278
addS 17 1
law 7284
refl 7262
law 7286
subst 7283 7262 6995 7285 7287
subst 6998 7262 9 7282 7288
mp 7275 7277 7289
mp 31 653 7290
intro 7291
intro 7292
gen 7293
mp 7266 7274 7294
gen 7295
gen 7296
mp 36 7261 7297
intro 7298
+ 62 18
= 7300 1
+ 2497 5
= 7302 1
+ 7166 1
+ 17 62
+ 7305 1
+ 17 63
= 7306 7307
spec 7152 17 7153
spec 7308 1 7309
= 7302 13
spec 7011 5 7012
refl 19
law 7313
subst 7311 18 7166 7312 7314
subst 7303 7304 26 7310 7315
= 1 7302
+ 2497 1
+ 62 25
= 7318 7319
= 7125 7103
all 7321
spec 23 17 653
spec 7322 5 7323
spec 7320 1 7324
subst 7317 19 20 7325 7314
subst 7301 19 26 7316 7326
gen 7327
gen 7328
gen 7329
mp 30 7299 7330
intro 7331
+ 18 102
+ 17 6883
= 7333 7334
imp 21 7335
all 7336
+ 8 0
+ 5 6704
= 7338 7339
ind 21
+ 18 0
= 7342 1
= 18 25
= 1 6706
refl 6704
law 7346
subst 7345 6704 1 6710 7347
refl 8
law 7349
subst 7344 1 6704 7348 7350
add0 8
law 7352
subst 7343 8 7339 7351 7353
mp 7340 7341 7354
+ 2497 6
= 7356 1
s 19
s 7302
= 7359 1
s 20
s 7300
= 7362 1
+ 17 9
+ 62 567
= 7365 63
= 1 6897
subst 7367 6883 9 7281 6964
refl 7364
law 7369
subst 7366 9 6883 7368 7370
= 1 7365
addS 17 8
law 7373
subst 7372 7364 7361 7374 7370
subst 7363 7364 7334 7371 7375
= 7359 102
refl 7358
law 7378
subst 7377 19 20 653 7379
subst 7360 7361 7334 7376 7380
addS 18 1
law 7382
subst 7357 7358 7334 7381 7383
intro 7384
gen 7385
mp 7337 7355 7386
gen 7387
gen 7388
mp 24 7332 7389
intro 7390
+ 102 5
= 6883 7392
imp 14 7393
all 7394
= 6704 2
ind 14
+ 0 5
= 1 7398
refl 2
law 7400
subst 7399 2 1 7234 7401
subst 7212 1 2 7402 6710
mp 7396 7397 7403
= 567 1
s 13
+ 6 17
= 1 7407
spec 11 1 653
spec 10 5 7409
refl 7392
law 7411
subst 7408 7392 7406 7410 7412
= 567 102
refl 9
law 7415
subst 7414 8 13 653 7416
subst 7405 7406 7392 7413 7417
subst 6898 9 7392 7418 7281
intro 7419
gen 7420
mp 7395 7404 7421
gen 7422
mp 16 7391 7423
intro 7424
+ 6 102
s 6883
= 7426 7427
imp 10 7428
all 7429
+ 102 0
= 7431 6705
ind 10
+ 6 0
= 7434 1
subst 6815 1 6704 7348 6840
add0 102
law 7437
subst 7435 102 6705 7436 7438
mp 7432 7433 7439
+ 77 6
= 7441 1
s 7
s 6899
= 7444 1
s 9
s 567
= 7447 102
refl 7446
law 7449
subst 7448 9 6883 7368 7450
= 7444 102
refl 7443
law 7453
subst 7452 7 9 653 7454
subst 7445 7446 7427 7451 7455
addS 6 1
law 7457
subst 7442 7443 7427 7456 7458
intro 7459
gen 7460
mp 7430 7440 7461
gen 7462
mp 12 7425 7463
intro 7464
+ 0 102
= 7466 102
imp 3 7467
all 7468
+ 0 0
= 7470 0
ind 3
add0 0
law 7473
mp 7471 7472 7474
+ 0 6
= 7476 1
s 2
s 7398
= 7479 102
refl 7478
law 7481
subst 7480 2 1 653 7482
addS 0 1
law 7484
subst 7477 7478 102 7483 7485
intro 7486
gen 7487
mp 7469 7475 7488
mp 4 7465 7489"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n3) = n2) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = ((n2 * n2) * n2)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n1 * n1))))) + n2) = ((n1 * n1) * n1)) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = (Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n1 * n1)))))) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = (n0 * n3)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (n2 * n2)) + n4) = ((n0 * (n3 * n3)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (n0 * (n3 * n3))) + n4) = ((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((n2 * n2) = (n0 * (n3 * n3))) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (n1 * n1)) + n3) = ((n0 * (n2 * n2)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (n0 * (n2 * n2))) + n3) = ((n1 * n1) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((n1 * n1) = (n0 * (n2 * n2))) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((n3 * n4) = 0) → ((((((n1 * n1) + n4) = ((n0 * (n2 * n2)) + n3)) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n3 + n4)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n13) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n3) + n16) = (Nat.succ ((Nat.succ n13) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n1)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n13) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n13) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, (((n6 + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, (((n5 + n13) = (n0 * n6)) → False)) → False) → (((((((n7 * n8) = 0) → ((((((n5 * n5) + n8) = ((n0 * (n6 * n6)) + n7)) → (((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (n7 + n8)) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ (n7 + n8)) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (n7 + n8)) → False)) → False) → (((((n7 + n8) * n11) + n9) = n5) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (n7 + n8)) → False)) → False) → (((((n7 + n8) * n12) + n10) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n2 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n7) + n8)) + n9)) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)))))))))) → (∃ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n3) = n2)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)))))))))) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)))))))))) → (n3 = ((n2 * n2) * n2)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n1 * n1))))) + n2) = ((n1 * n1) * n1)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n1 * n1))))))) ∧ ((∃ n4 : Nat, ((n2 + n4) = (n0 * n3))) ∧ ((∃ n4 : Nat, (((Nat.succ (n2 * n2)) + n4) = ((n0 * (n3 * n3)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n4 : Nat, (((Nat.succ (n0 * (n3 * n3))) + n4) = ((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) ∧ (((n2 * n2) = (n0 * (n3 * n3))) → False)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (n1 * n1)) + n3) = ((n0 * (n2 * n2)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) → ((∃ n3 : Nat, (((Nat.succ (n0 * (n2 * n2))) + n3) = ((n1 * n1) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) → ((((n1 * n1) = (n0 * (n2 * n2))) → False) → (∃ n3 : Nat, (∃ n4 : Nat, (((n3 * n4) = 0) ∧ ((((n1 * n1) + n4) = ((n0 * (n2 * n2)) + n3)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n3 + n4))) ∧ (∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n13)))))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n13)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n3) + n16) = (Nat.succ ((Nat.succ n13) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n3)))))))))) ∧ ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n1))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) + n13)))))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n13)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n13) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n4)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n3) + n13) = n6)) ∧ ((∃ n13 : Nat, ((n6 + n13) = n4)) ∧ ((∃ n13 : Nat, ((n5 + n13) = (n0 * n6))) ∧ ((((n7 * n8) = 0) ∧ ((((n5 * n5) + n8) = ((n0 * (n6 * n6)) + n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (n7 + n8))) ∧ (∃ n13 : Nat, (((Nat.succ (n7 + n8)) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (n7 + n8))) ∧ ((((n7 + n8) * n11) + n9) = n5)) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (n7 + n8))) ∧ ((((n7 + n8) * n12) + n10) = n6)) ∧ ((∃ n13 : Nat, (((Nat.succ n7) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n2 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n7) + n8)) + n9)) + n10))))))))))))))))))))))))))))))))))) :=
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
