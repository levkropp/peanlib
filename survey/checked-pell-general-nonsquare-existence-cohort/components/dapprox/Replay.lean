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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n7
s 10
+ 11 2
v n6
= 12 13
imp 14 6
all 15
imp 16 6
s 13
+ 18 2
v n9
s 20
= 19 21
imp 22 6
all 23
imp 24 6
s 4
+ 26 2
= 27 20
imp 28 6
all 29
imp 30 6
v n1
s 32
+ 33 2
= 34 20
imp 35 6
all 36
imp 37 6
v n8
* 39 39
v n3
* 40 41
v n4
* 39 43
+ 42 44
+ 45 32
* 10 13
= 46 47
* 40 4
+ 49 44
+ 50 2
v n5
* 10 52
= 51 53
imp 54 6
imp 48 55
imp 56 6
imp 57 6
imp 38 58
imp 59 6
imp 60 6
imp 31 61
imp 62 6
imp 63 6
imp 25 64
imp 65 6
imp 66 6
imp 17 67
imp 68 6
imp 69 6
all 70
imp 71 6
imp 72 6
all 73
imp 74 6
imp 75 6
all 76
imp 77 6
imp 78 6
all 79
imp 80 6
imp 81 6
all 82
imp 83 6
imp 84 6
all 85
imp 86 6
imp 87 6
all 88
imp 89 6
imp 9 90
all 91
all 92
= 3 41
imp 94 6
all 95
imp 96 6
+ 41 2
= 98 13
imp 99 6
all 100
imp 101 6
= 27 13
imp 103 6
all 104
imp 105 6
= 34 13
imp 107 6
all 108
imp 109 6
* 52 52
* 111 41
+ 112 32
* 43 4
+ 114 2
= 113 115
imp 116 6
imp 110 117
imp 118 6
imp 119 6
imp 106 120
imp 121 6
imp 122 6
imp 102 123
imp 124 6
imp 125 6
imp 97 126
imp 127 6
imp 128 6
all 129
imp 130 6
imp 131 6
all 132
imp 133 6
imp 134 6
all 135
imp 136 6
imp 137 6
all 138
imp 139 6
imp 9 140
all 141
all 142
imp 93 143"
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
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 108 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 104 89
= 169 5
imp 201 89
all 202
imp 203 89
imp 200 204
imp 108 205
all 206
all 207
+ 51 1
= 209 17
imp 210 89
all 211
imp 212 89
v n7
s 214
+ 215 1
v n6
= 216 217
imp 218 89
all 219
imp 220 89
s 217
+ 222 1
v n9
s 224
= 223 225
imp 226 89
all 227
imp 228 89
= 169 224
imp 230 89
all 231
imp 232 89
= 7 224
imp 234 89
all 235
imp 236 89
v n8
* 238 238
* 239 112
* 238 127
+ 240 241
+ 242 5
* 214 217
= 243 244
* 239 17
+ 246 241
+ 247 1
v n5
* 214 249
= 248 250
imp 251 89
imp 245 252
imp 253 89
imp 254 89
imp 237 255
imp 256 89
imp 257 89
imp 233 258
imp 259 89
imp 260 89
imp 229 261
imp 262 89
imp 263 89
imp 221 264
imp 265 89
imp 266 89
all 267
imp 268 89
imp 269 89
all 270
imp 271 89
imp 272 89
all 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 278 89
all 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
imp 213 287
all 288
all 289
imp 290 290
= 209 6
imp 292 89
all 293
imp 294 89
all 295
= 209 5
imp 297 89
all 298
imp 299 89
imp 300 106
imp 301 89
imp 302 89
all 303
imp 304 89
imp 204 305
all 306
all 307
= 7 17
imp 309 89
all 310
imp 311 89
imp 192 312
all 313
all 314
imp 204 89
imp 316 196
all 317
all 318
s 127
+ 320 1
= 321 112
imp 322 89
all 323
imp 324 89
s 133
+ 326 1
= 327 135
imp 328 89
all 329
imp 330 89
imp 108 331
imp 325 332
all 333
all 334
all 335
all 336
imp 173 108
all 338
all 339
= 209 112
imp 341 89
all 342
imp 343 89
v n10
s 345
= 223 346
imp 347 89
all 348
imp 349 89
= 169 345
imp 351 89
all 352
imp 353 89
= 7 345
imp 355 89
all 356
imp 357 89
* 224 224
* 359 112
* 224 127
+ 360 361
+ 362 5
= 363 244
* 359 17
+ 365 361
+ 366 1
= 367 250
imp 368 89
imp 364 369
imp 370 89
imp 371 89
imp 358 372
imp 373 89
imp 374 89
imp 354 375
imp 376 89
imp 377 89
imp 350 378
imp 379 89
imp 380 89
imp 221 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 389 89
all 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 398 89
all 399
imp 400 89
imp 401 89
all 402
imp 403 89
imp 344 404
hyp
mp 290 406 406
spec 289 5 407
spec 405 1 408
mp 213 409 406
= 113 214
imp 411 89
all 412
imp 413 89
= 169 214
imp 415 89
all 416
imp 417 89
= 7 214
imp 419 89
all 420
imp 421 89
* 217 217
* 423 112
+ 424 5
* 249 17
+ 426 1
= 425 427
imp 428 89
imp 422 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 414 435
imp 436 89
imp 437 89
imp 344 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
= 113 238
imp 453 89
all 454
imp 455 89
= 169 238
imp 457 89
all 458
imp 459 89
= 7 238
imp 461 89
all 462
imp 463 89
* 214 214
* 465 112
+ 466 5
* 217 17
+ 468 1
= 467 469
imp 470 89
imp 464 471
imp 472 89
imp 473 89
imp 460 474
imp 475 89
imp 476 89
imp 456 477
imp 478 89
imp 479 89
imp 344 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
= 113 224
imp 495 89
all 496
imp 497 89
+ 240 5
* 214 17
+ 500 1
= 499 501
imp 502 89
imp 237 503
imp 504 89
imp 505 89
imp 233 506
imp 507 89
imp 508 89
imp 498 509
imp 510 89
imp 511 89
imp 344 512
imp 513 89
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
= 113 345
imp 527 89
all 528
imp 529 89
+ 360 5
* 238 17
+ 532 1
= 531 533
imp 534 89
imp 358 535
imp 536 89
imp 537 89
imp 354 538
imp 539 89
imp 540 89
imp 530 541
imp 542 89
imp 543 89
imp 344 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
v n11
= 113 559
imp 560 89
all 561
imp 562 89
= 169 559
imp 564 89
all 565
imp 566 89
= 7 559
imp 568 89
all 569
imp 570 89
* 345 345
* 572 112
+ 573 5
* 224 17
+ 575 1
= 574 576
imp 577 89
imp 571 578
imp 579 89
imp 580 89
imp 567 581
imp 582 89
imp 583 89
imp 563 584
imp 585 89
imp 586 89
imp 344 587
imp 588 89
imp 589 89
all 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
v n12
= 113 602
imp 603 89
all 604
imp 605 89
= 169 602
imp 607 89
all 608
imp 609 89
= 7 602
imp 611 89
all 612
imp 613 89
* 559 559
* 615 112
+ 616 5
* 345 17
+ 618 1
= 617 619
imp 620 89
imp 614 621
imp 622 89
imp 623 89
imp 610 624
imp 625 89
imp 626 89
imp 606 627
imp 628 89
imp 629 89
imp 344 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
v n13
= 113 645
imp 646 89
all 647
imp 648 89
= 169 645
imp 650 89
all 651
imp 652 89
= 7 645
imp 654 89
all 655
imp 656 89
* 602 602
* 658 112
+ 659 5
* 559 17
+ 661 1
= 660 662
imp 663 89
imp 657 664
imp 665 89
imp 666 89
imp 653 667
imp 668 89
imp 669 89
imp 649 670
imp 671 89
imp 672 89
imp 344 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 684 89
all 685
imp 686 89
+ 214 1
= 688 217
imp 689 89
imp 300 690
imp 691 89
imp 692 89
all 693
s 238
+ 695 1
= 696 5
imp 697 89
all 698
imp 699 89
+ 238 1
= 701 5
imp 702 89
imp 300 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 700 708
spec 307 217 406
spec 709 249 710
mp 221 711 406
v n14
= 113 713
imp 714 89
all 715
imp 716 89
= 169 713
imp 718 89
all 719
imp 720 89
= 7 713
imp 722 89
all 723
imp 724 89
* 645 645
* 726 112
+ 727 5
* 602 17
+ 729 1
= 728 730
imp 731 89
imp 725 732
imp 733 89
imp 734 89
imp 721 735
imp 736 89
imp 737 89
imp 717 738
imp 739 89
imp 740 89
imp 344 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
+ 249 1
= 756 127
imp 757 89
all 758
= 321 249
imp 760 89
all 761
imp 762 89
imp 763 89
s 249
+ 765 1
= 766 5
imp 767 89
all 768
imp 769 89
imp 770 89
= 8 249
imp 772 89
all 773
imp 774 89
imp 771 775
spec 318 112 406
spec 776 127 777
* 224 214
s 779
+ 780 1
= 781 779
imp 782 89
all 783
imp 784 89
* 238 217
spec 181 786 406
* 224 238
+ 788 1
= 789 779
imp 790 89
all 791
imp 792 89
= 781 788
imp 794 89
all 795
imp 796 89
* 345 238
s 798
+ 799 1
* 345 224
= 800 801
imp 802 89
all 803
imp 804 89
+ 801 1
= 806 5
imp 807 89
all 808
imp 809 89
= 800 5
imp 811 89
all 812
imp 813 89
imp 810 814
imp 805 815
* 559 224
s 817
+ 818 1
= 819 17
imp 820 89
all 821
imp 822 89
= 819 5
imp 824 89
all 825
imp 826 89
imp 108 827
imp 823 828
all 829
* 238 214
s 786
spec 125 832 406
spec 830 831 833
spec 816 786 834
* 572 127
* 345 217
+ 836 837
+ 838 17
s 839
+ 840 1
= 841 788
imp 842 89
all 843
imp 844 89
= 781 840
imp 846 89
all 847
imp 848 89
* 615 249
* 559 214
+ 850 851
+ 852 112
s 853
= 800 854
imp 855 89
all 856
imp 857 89
+ 854 1
= 859 5
imp 860 89
all 861
imp 862 89
imp 863 814
imp 858 864
* 224 249
+ 360 866
+ 867 5
s 868
spec 830 869 833
spec 865 831 870
= 832 869
= 780 1
imp 873 814
spec 110 832 406
spec 874 869 875
= 780 185
= 1 839
refl 868
law 879
subst 878 868 786 406 880
refl 832
law 882
subst 877 786 868 881 883
mp 872 876 884
mp 849 871 885
* 572 249
+ 887 837
+ 888 112
+ 889 1
= 890 788
imp 891 89
all 892
imp 893 89
= 841 889
imp 895 89
all 896
imp 897 89
* 615 217
+ 899 851
+ 900 127
= 859 901
imp 902 89
all 903
imp 904 89
+ 901 1
= 906 5
imp 907 89
all 908
imp 909 89
imp 910 863
imp 905 911
* 658 217
* 602 238
+ 913 914
+ 915 127
s 916
+ 917 1
= 918 17
imp 919 89
all 920
imp 921 89
= 918 5
imp 923 89
all 924
imp 925 89
imp 108 926
imp 922 927
all 928
* 359 127
+ 930 866
+ 931 17
spec 125 869 406
spec 929 932 933
spec 912 831 934
+ 838 572
+ 936 1
= 937 889
imp 938 89
all 939
imp 940 89
= 841 936
imp 942 89
all 943
imp 944 89
+ 852 615
= 859 946
imp 947 89
all 948
imp 949 89
+ 946 1
= 951 5
imp 952 89
all 953
imp 954 89
imp 955 863
imp 950 956
+ 867 359
spec 929 958 933
spec 957 932 959
+ 17 838
s 961
+ 962 1
= 963 936
imp 964 89
all 965
imp 966 89
= 841 962
imp 968 89
all 969
imp 970 89
+ 112 852
s 972
= 859 973
imp 974 89
all 975
imp 976 89
+ 973 1
= 978 5
imp 979 89
all 980
imp 981 89
imp 982 863
imp 977 983
+ 5 867
s 985
spec 929 986 933
spec 984 958 987
= 869 986
= 840 1
imp 990 863
spec 110 869 406
spec 991 986 992
* 112 359
* 249 224
+ 994 995
+ 5 996
+ 51 997
= 1 962
= 962 1
+ 997 51
* 127 572
* 217 345
+ 1002 1003
+ 17 1004
+ 1005 51
= 1006 1
+ 51 996
+ 5 1008
+ 17 209
+ 51 25
= 1010 1011
+ 112 8
+ 5 113
= 1013 1014
all 1015
spec 34 5 406
spec 1016 51 1017
spec 1012 996 1018
+ 996 51
+ 5 1020
+ 1004 51
+ 17 1022
= 1023 25
= 1022 1
+ 51 995
+ 994 1026
+ 1002 209
+ 1002 1
+ 51 1029
= 1028 1030
* 249 615
+ 1032 8
+ 1032 1
+ 5 1034
= 1033 1035
all 1036
spec 34 994 406
spec 1037 51 1038
spec 1031 995 1039
+ 995 51
+ 994 1041
+ 1003 51
+ 1002 1043
= 1044 1029
+ 1003 1
+ 1 1003
= 1046 1047
spec 15 995 406
spec 1048 51 1049
refl 1042
law 1051
subst 1045 1041 1026 1050 1052
+ 1004 1
+ 1002 1046
= 1054 1055
+ 1032 5
+ 1057 1
= 1058 1033
all 1059
spec 23 994 406
spec 1060 995 1061
spec 1056 51 1062
subst 1025 1042 1027 1053 1063
subst 1025 1027 1008 1040 1064
refl 1021
law 1066
subst 1024 1020 1008 1065 1067
+ 1005 1
+ 17 1054
= 1069 1070
= 159 1013
all 1072
spec 23 5 406
spec 1073 996 1074
spec 1071 51 1075
subst 1007 1021 1009 1068 1076
subst 1007 1009 998 1019 1077
s 997
= 1 1006
+ 997 0
s 1081
+ 1005 0
s 1083
= 1084 185
add0 997
law 1086
refl 1082
law 1088
subst 1085 1081 997 1087 1089
addS 997 0
law 1091
subst 1007 1082 1079 1090 1092
refl 1001
law 1094
subst 1080 1001 1079 1093 1095
= 962 185
= 961 25
= 838 1
+ 994 866
+ 1002 837
= 1101 1029
* 345 1
* 1 345
= 1103 1104
spec 66 224 406
spec 1105 249 1106
refl 1100
law 1108
subst 1102 866 995 1107 1109
+ 1 837
= 838 1111
= 836 1
* 112 224
* 224 1114
* 127 345
* 345 1116
= 1117 1
* 1114 224
* 1116 1
* 127 1103
= 1120 1121
* 249 5
* 1123 1
* 249 59
= 1124 1125
all 1126
spec 86 112 406
spec 1127 224 1128
spec 1122 224 1129
* 224 112
* 1131 224
* 345 127
* 1133 345
= 1134 1104
spec 1105 112 1106
refl 1132
law 1137
subst 1135 1131 1114 1136 1138
= 1 1134
* 1133 1
* 127 1
* 345 1142
= 1141 1143
* 559 5
* 1145 1
* 559 59
= 1146 1147
all 1148
spec 86 224 406
spec 1149 112 1150
spec 1144 224 1151
subst 1140 1132 1115 1152 1138
subst 1118 1132 1119 1139 1153
subst 1118 1119 994 1130 1154
* 224 1131
* 345 1133
= 1157 1103
refl 1156
law 1159
subst 1158 1131 1114 1136 1160
* 572 1
* 345 1103
= 1162 1163
spec 1149 224 1150
spec 1164 112 1165
subst 1113 1156 1115 1161 1166
subst 1113 1115 994 1155 1167
refl 867
law 1169
subst 1112 360 994 1168 1170
subst 1099 1100 996 1110 1171
refl 985
law 1173
subst 1098 867 996 1172 1174
refl 986
law 1176
subst 1097 985 997 1175 1177
subst 1000 1079 1001 1096 1178
subst 1000 1001 998 1078 1179
subst 999 986 998 1180 1177
= 840 185
= 839 1
+ 996 5
+ 1004 17
= 1185 1
+ 5 995
+ 994 1187
+ 1002 25
+ 17 1029
= 1189 1190
spec 1037 5 1038
spec 1191 995 1192
+ 995 5
+ 994 1194
+ 1003 17
+ 1002 1196
= 1197 1029
spec 1048 5 1049
refl 1195
law 1200
subst 1198 1194 1187 1199 1201
spec 1056 5 1062
subst 1186 1195 1188 1202 1203
subst 1186 1188 997 1193 1204
= 839 42
subst 1206 867 996 1172 880
subst 1183 1184 997 1205 1207
refl 869
law 1209
subst 1182 868 997 1208 1210
subst 990 1079 1001 1096 1211
subst 990 1001 998 1078 1212
subst 990 998 986 1181 1213
mp 989 993 1214
mp 971 988 1215
+ 572 838
+ 1217 1
= 1218 936
imp 1219 89
all 1220
imp 1221 89
= 963 1217
imp 1223 89
all 1224
imp 1225 89
+ 615 852
= 978 1227
imp 1228 89
all 1229
imp 1230 89
+ 1227 1
= 1232 5
imp 1233 89
all 1234
imp 1235 89
imp 1236 982
imp 1231 1237
+ 127 915
s 1239
+ 1240 1
= 1241 17
imp 1242 89
all 1243
imp 1244 89
= 1241 5
imp 1246 89
all 1247
imp 1248 89
imp 108 1249
imp 1245 1250
all 1251
+ 359 867
spec 125 986 406
spec 1252 1253 1254
spec 1238 958 1255
+ 838 1
= 1257 838
imp 1258 89
all 1259
imp 1260 89
= 169 572
imp 1262 89
all 1263
imp 1264 89
s 112
+ 1266 1
= 1267 615
imp 1268 89
all 1269
imp 1270 89
+ 852 1
= 1272 5
imp 1273 89
all 1274
imp 1275 89
+ 615 5
= 978 1277
imp 1278 89
all 1279
imp 1280 89
imp 1276 1281
imp 1271 1282
= 321 658
imp 1284 89
all 1285
imp 1286 89
+ 658 5
= 327 1288
imp 1289 89
all 1290
imp 1291 89
imp 108 1292
imp 1287 1293
all 1294
= 766 112
imp 1296 89
all 1297
imp 1298 89
+ 249 17
s 1300
+ 1301 1
= 1302 135
imp 1303 89
all 1304
imp 1305 89
imp 108 1306
imp 1299 1307
all 1308
all 1309
spec 336 5 406
spec 1310 359 1311
spec 1295 867 1312
spec 1283 867 1313
+ 345 1
= 1315 572
imp 1316 89
all 1317
imp 1318 89
= 1267 559
imp 1320 89
all 1321
imp 1322 89
+ 559 1
= 1324 5
imp 1325 89
all 1326
imp 1327 89
= 1267 5
imp 1329 89
all 1330
imp 1331 89
imp 1328 1332
imp 1323 1333
= 321 17
imp 1335 89
all 1336
imp 1337 89
= 321 5
imp 1339 89
all 1340
imp 1341 89
imp 108 1342
imp 1338 1343
all 1344
spec 125 6 406
spec 1345 224 1346
spec 1334 359 1347
mp 354 1348 406
* 51 345
+ 1350 1
= 1351 572
imp 1352 89
all 1353
imp 1354 89
= 1315 1350
imp 1356 89
all 1357
imp 1358 89
* 51 559
= 1324 1360
imp 1361 89
all 1362
imp 1363 89
+ 1360 1
= 1365 5
imp 1366 89
all 1367
imp 1368 89
imp 1369 1328
imp 1364 1370
+ 602 1
= 1372 17
imp 1373 89
all 1374
imp 1375 89
= 1372 5
imp 1377 89
all 1378
imp 1379 89
imp 108 1380
imp 1376 1381
all 1382
* 51 224
spec 125 224 406
spec 1383 1384 1385
spec 1371 359 1386
= 224 1384
= 345 1
imp 1389 1328
spec 110 224 406
spec 1390 1384 1391
= 1 1350
spec 56 224 406
refl 1384
law 1395
subst 1393 1384 224 1394 1396
mp 1388 1392 1397
mp 1359 1387 1398
+ 572 1
= 1400 572
imp 1401 89
all 1402
imp 1403 89
= 1365 615
imp 1405 89
all 1406
imp 1407 89
+ 615 1
= 1409 5
imp 1410 89
all 1411
imp 1412 89
imp 1413 1369
imp 1408 1414
* 51 602
+ 1416 1
= 1417 17
imp 1418 89
all 1419
imp 1420 89
= 1417 5
imp 1422 89
all 1423
imp 1424 89
imp 108 1425
imp 1421 1426
all 1427
spec 125 1384 406
spec 1428 359 1429
spec 1415 359 1430
= 1315 345
imp 1432 89
all 1433
imp 1434 89
= 209 345
imp 1436 89
all 1437
imp 1438 89
= 209 559
imp 1440 89
all 1441
imp 1442 89
= 1365 1145
imp 1444 89
all 1445
imp 1446 89
imp 1328 1447
imp 1443 1448
= 209 602
imp 1450 89
all 1451
imp 1452 89
* 51 17
+ 1454 1
* 602 5
= 1455 1456
imp 1457 89
all 1458
imp 1459 89
imp 108 1460
imp 1453 1461
all 1462
= 1455 148
imp 1464 89
all 1465
imp 1466 89
imp 108 1467
imp 344 1468
all 1469
all 1470
spec 157 51 406
spec 1471 224 1472
spec 1463 224 1473
spec 1449 224 1474
mp 1439 1475 406
spec 92 224 406
mp 1435 1476 1477
mp 1355 1431 1478
= 359 359
= 572 1
imp 1481 1413
spec 110 359 406
spec 1482 359 1483
refl 359
law 1485
mp 1480 1484 1486
mp 1404 1479 1487
mp 1355 1399 1488
mp 1319 1349 1489
mp 1265 1314 1490
spec 92 867 406
mp 1261 1491 1492
mp 1226 1256 1493
= 1253 958
= 1217 1
imp 1496 1236
spec 110 1253 406
spec 1497 958 1498
+ 995 359
+ 994 1500
= 1 936
= 936 1
+ 996 359
spec 1056 359 1062
+ 1 572
= 936 1506
refl 958
law 1508
subst 1507 867 996 1172 1509
subst 1503 1504 1501 1505 1510
subst 1502 958 1501 1511 1509
+ 359 996
+ 572 1004
= 1514 1
+ 359 995
+ 994 1516
+ 572 1003
+ 1002 1518
= 1519 1029
= 1400 1506
spec 15 359 406
spec 1521 995 1522
refl 1517
law 1524
subst 1520 1516 1500 1523 1525
+ 572 1029
+ 1002 1400
= 1527 1528
+ 615 8
+ 5 1409
= 1530 1531
all 1532
spec 34 359 406
spec 1533 994 1534
spec 1529 995 1535
subst 1515 1517 1501 1526 1536
= 1217 1400
refl 1253
law 1539
subst 1538 867 996 1172 1540
subst 1496 1513 1501 1537 1541
subst 1496 1501 958 1512 1542
mp 1495 1499 1543
mp 1222 1494 1544
mp 967 1216 1545
mp 945 960 1546
+ 888 1
= 1548 889
imp 1549 89
all 1550
imp 1551 89
= 937 888
imp 1553 89
all 1554
imp 1555 89
= 951 900
imp 1557 89
all 1558
imp 1559 89
+ 900 1
= 1561 5
imp 1562 89
all 1563
imp 1564 89
imp 1565 955
imp 1560 1566
+ 915 658
+ 1568 1
= 1569 17
imp 1570 89
all 1571
imp 1572 89
= 1569 5
imp 1574 89
all 1575
imp 1576 89
imp 108 1577
imp 1573 1578
all 1579
spec 125 958 406
spec 1580 931 1581
spec 1567 932 1582
* 572 320
+ 1584 837
+ 1585 1
= 1586 888
imp 1587 89
all 1588
imp 1589 89
= 937 1585
imp 1591 89
all 1592
imp 1593 89
* 615 765
+ 1595 851
= 951 1596
imp 1597 89
all 1598
imp 1599 89
+ 1596 1
= 1601 5
imp 1602 89
all 1603
imp 1604 89
imp 1605 955
imp 1600 1606
* 359 1266
+ 1608 866
spec 1580 1609 1581
spec 1607 931 1610
= 958 1609
imp 1503 955
spec 110 958 406
spec 1613 1609 1614
= 1 1585
= 1585 1
+ 994 359
+ 1618 995
+ 1002 572
+ 1620 1003
= 1621 1
+ 1620 1
= 1623 1528
spec 1060 359 1061
spec 1624 995 1625
subst 1622 1517 1501 1526 1626
+ 1618 866
+ 1620 837
= 1629 1623
refl 1628
law 1631
subst 1630 866 995 1107 1632
= 1585 1111
= 1584 1
+ 51 112
* 359 1636
+ 51 127
* 572 1638
= 1639 1
+ 359 994
spec 1521 994 1522
* 359 51
+ 1643 360
* 572 51
+ 1645 836
= 1646 1
+ 359 360
+ 572 836
= 1649 1400
refl 1648
law 1651
subst 1650 360 994 1168 1652
+ 1 836
= 1646 1654
spec 53 359 406
refl 1644
law 1657
subst 1655 1643 359 1656 1658
subst 1647 1648 1641 1653 1659
* 572 209
+ 1645 1162
= 1661 1662
* 615 8
* 615 5
* 615 1
+ 1665 1666
= 1664 1667
all 1668
spec 74 359 406
spec 1669 51 1670
spec 1663 112 1671
subst 1640 1644 1641 1660 1672
subst 1640 1641 1618 1642 1673
= 1584 1162
= 320 1
+ 112 51
+ 1 127
= 128 1678
spec 15 112 406
spec 1679 51 1680
+ 127 51
= 1 1682
= 1682 1
+ 112 0
s 1685
+ 127 0
s 1687
= 1688 185
add0 112
law 1690
refl 1686
law 1692
subst 1689 1685 112 1691 1693
addS 112 0
law 1695
subst 1684 1686 1266 1694 1696
refl 1677
law 1698
subst 1683 1677 1266 1697 1699
subst 1676 1677 1636 1681 1700
refl 1608
law 1702
subst 1675 1266 1636 1701 1703
subst 1635 1637 1618 1674 1704
refl 1609
law 1706
subst 1634 1608 1618 1705 1707
subst 1617 1628 1619 1633 1708
subst 1617 1619 1501 1627 1709
subst 1616 1609 1501 1710 1707
subst 1503 1501 1609 1711 1511
mp 1612 1615 1712
mp 1594 1611 1713
= 1548 888
imp 1715 89
all 1716
imp 1717 89
= 1601 900
imp 1719 89
all 1720
imp 1721 89
imp 1565 1605
imp 1722 1723
* 658 222
+ 1725 914
+ 1726 1
= 1727 17
imp 1728 89
all 1729
imp 1730 89
= 1727 5
imp 1732 89
all 1733
imp 1734 89
imp 108 1735
imp 1731 1736
all 1737
spec 125 1609 406
spec 1738 931 1739
spec 1724 931 1740
+ 837 1
= 1742 837
imp 1743 89
all 1744
imp 1745 89
+ 1584 1
= 1747 887
imp 1748 89
all 1749
imp 1750 89
+ 1595 1
= 1752 899
imp 1753 89
all 1754
imp 1755 89
+ 851 1
= 1757 5
imp 1758 89
all 1759
imp 1760 89
+ 899 5
= 1601 1762
imp 1763 89
all 1764
imp 1765 89
imp 1761 1766
imp 1756 1767
+ 1725 1
* 658 214
= 1769 1770
imp 1771 89
all 1772
imp 1773 89
+ 1725 17
+ 1775 1
+ 1770 5
= 1776 1777
imp 1778 89
all 1779
imp 1780 89
imp 108 1781
imp 1774 1782
all 1783
* 726 215
+ 1785 1
= 1786 112
imp 1787 89
all 1788
imp 1789 89
+ 1785 17
+ 1791 1
= 1792 135
imp 1793 89
all 1794
imp 1795 89
imp 108 1796
imp 1790 1797
all 1798
all 1799
spec 144 1608 406
spec 1800 930 1801
spec 1784 866 1802
spec 1768 866 1803
= 1409 615
imp 1805 89
all 1806
imp 1807 89
= 1752 1665
imp 1809 89
all 1810
imp 1811 89
imp 770 1812
imp 1808 1813
+ 658 1
= 1815 658
imp 1816 89
all 1817
imp 1818 89
* 658 17
+ 1820 1
* 658 5
= 1821 1822
imp 1823 89
all 1824
imp 1825 89
imp 108 1826
imp 1819 1827
all 1828
+ 726 1
= 1830 112
imp 1831 89
all 1832
imp 1833 89
* 726 17
+ 1835 1
= 1836 148
imp 1837 89
all 1838
imp 1839 89
imp 108 1840
imp 1834 1841
all 1842
all 1843
spec 157 359 406
spec 1844 359 1845
spec 1829 1266 1846
spec 1814 127 1847
spec 92 359 406
mp 1404 1848 1849
mp 763 1850 406
mp 1751 1804 1851
spec 92 866 406
mp 1746 1852 1853
mp 1590 1741 1854
= 931 931
= 888 1
imp 1857 1565
spec 110 931 406
spec 1858 931 1859
refl 931
law 1861
mp 1856 1860 1862
mp 1718 1855 1863
mp 1590 1714 1864
mp 1556 1583 1865
= 932 932
spec 1550 17 406
refl 932
law 1869
mp 1867 1868 1870
intro 1871
mp 1552 1866 1872
mp 941 1547 1873
mp 898 935 1874
= 932 831
= 889 1
imp 1877 910
spec 110 932 406
spec 1878 831 1879
mp 1876 1880 406
mp 894 1875 1881
mp 845 886 1882
mp 797 835 1883
= 701 214
imp 1885 89
all 1886
imp 1887 89
+ 224 1
= 1889 224
imp 1890 89
all 1891
imp 1892 89
= 1889 5
imp 1894 89
all 1895
imp 1896 89
* 345 5
= 806 1898
imp 1899 89
all 1900
imp 1901 89
imp 1897 1902
imp 1435 1903
= 1324 559
imp 1905 89
all 1906
imp 1907 89
= 662 1145
imp 1909 89
all 1910
imp 1911 89
imp 108 1912
imp 1908 1913
all 1914
= 1372 112
imp 1916 89
all 1917
imp 1918 89
= 730 148
imp 1920 89
all 1921
imp 1922 89
imp 108 1923
imp 1919 1924
all 1925
all 1926
spec 157 238 406
spec 1927 238 1928
spec 1915 214 1929
spec 1904 217 1930
spec 92 238 406
mp 1893 1931 1932
= 696 214
imp 1934 89
all 1935
imp 1936 89
= 701 695
imp 1938 89
all 1939
imp 1940 89
= 1889 225
imp 1942 89
all 1943
imp 1944 89
+ 225 1
= 1946 5
imp 1947 89
all 1948
imp 1949 89
imp 1950 1897
imp 1945 1951
= 1315 17
imp 1953 89
all 1954
imp 1955 89
= 1315 5
imp 1957 89
all 1958
imp 1959 89
imp 108 1960
imp 1956 1961
all 1962
spec 125 214 406
spec 1963 215 1964
spec 1952 217 1965
spec 102 214 406
mp 1941 1966 1967
mp 1937 1968 406
mp 1888 1933 1969
mp 793 1884 1970
mp 785 787 1971
intro 1972
mp 764 778 1973
v n15
= 113 1975
imp 1976 89
all 1977
imp 1978 89
= 169 1975
imp 1980 89
all 1981
imp 1982 89
= 7 1975
imp 1984 89
all 1985
imp 1986 89
* 713 713
* 1988 112
+ 1989 5
* 645 17
+ 1991 1
= 1990 1992
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1983 1997
imp 1998 89
imp 1999 89
imp 1979 2000
imp 2001 89
imp 2002 89
imp 344 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
spec 2015 1 406
= 209 127
imp 2019 89
all 2020
imp 2021 89
= 128 645
imp 2023 89
all 2024
imp 2025 89
+ 1820 5
* 559 112
+ 2028 1
= 2027 2029
imp 2030 89
imp 657 2031
imp 2032 89
imp 2033 89
imp 653 2034
imp 2035 89
imp 2036 89
imp 2026 2037
imp 2038 89
imp 2039 89
imp 2022 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
spec 750 5 406
= 321 602
imp 2050 89
all 2051
imp 2052 89
+ 1665 112
= 2054 619
imp 2055 89
imp 614 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 606 2062
imp 2063 89
imp 2064 89
imp 344 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
spec 2046 17 406
= 25 559
imp 2072 89
all 2073
imp 2074 89
= 321 559
imp 2076 89
all 2077
imp 2078 89
+ 1162 17
* 224 5
+ 2081 112
= 2080 2082
imp 2083 89
imp 2079 2084
imp 2085 89
imp 2086 89
imp 1323 2087
imp 2088 89
imp 2089 89
imp 2075 2090
imp 2091 89
imp 2092 89
imp 213 2093
imp 2094 89
spec 2068 112 406
mp 213 406 406
= 701 559
imp 2098 89
all 2099
imp 2100 89
= 25 238
imp 2102 89
all 2103
imp 2104 89
imp 1897 121
imp 498 2106
= 128 17
imp 2108 89
all 2109
imp 2110 89
= 128 5
imp 2112 89
all 2113
imp 2114 89
imp 108 2115
imp 2111 2116
all 2117
spec 125 5 406
spec 2118 214 2119
spec 2107 345 2120
+ 5 238
= 2122 214
spec 2103 238 406
+ 17 224
= 2125 1
+ 238 5
+ 224 17
= 1 2128
+ 1 224
= 1889 2130
spec 15 238 406
spec 2131 5 2132
refl 2127
law 2134
subst 2129 2127 2122 2133 2135
subst 2126 2127 214 406 2136
mp 2123 2124 2137
intro 2138
mp 2105 2121 2139
s 559
= 696 2141
imp 2142 89
all 2143
imp 2144 89
= 1946 6
imp 2146 89
all 2147
imp 2148 89
imp 2149 1897
spec 339 214 406
spec 2150 345 2151
mp 2145 2152 406
mp 2101 2140 2153
mp 2075 406 2154
mp 1323 406 406
mp 2079 406 406
+ 888 2080
+ 888 2082
= 2158 2159
+ 1 2054
+ 618 127
+ 1 2162
= 2161 2163
= 2054 2162
imp 2164 2165
+ 1820 127
+ 1 2167
= 2168 13
= 2167 5
imp 2169 2170
all 2171
spec 46 2080 406
spec 2172 2082 2173
spec 2166 888 2174
+ 900 2054
= 2176 1
= 853 1
+ 889 2081
+ 901 618
= 2180 1
* 5 224
* 249 572
+ 2183 1003
+ 112 2184
+ 2182 2185
+ 900 2162
= 1 2187
= 2187 1
+ 2182 112
+ 2184 2190
* 217 615
* 214 559
+ 2192 2193
* 17 345
+ 2195 127
+ 2194 2196
= 2197 1
+ 112 1003
+ 2182 2199
+ 2183 2200
+ 127 2193
+ 2195 2202
+ 2192 2203
= 2204 1
+ 2183 2199
+ 2182 2206
+ 2192 2202
+ 2195 2208
+ 2195 1
= 2209 2210
+ 2192 128
+ 2192 1
+ 127 2213
= 2212 2214
* 214 658
+ 2216 8
+ 2216 1
+ 5 2218
= 2217 2219
all 2220
spec 34 2183 406
spec 2221 112 2222
spec 2215 1003 2223
refl 2207
law 2225
subst 2211 2206 2185 2224 2226
+ 2192 2210
+ 2195 2213
= 2228 2229
spec 2221 2182 2222
spec 2230 2199 2231
subst 2205 2207 2186 2227 2232
+ 1003 2190
+ 2183 2234
+ 2193 2196
+ 2192 2236
= 2237 2213
= 2236 1
+ 1003 112
+ 2182 2240
+ 2193 127
+ 2195 2242
= 2243 2210
+ 2193 1
+ 1 2193
= 2245 2246
spec 15 1003 406
spec 2247 112 2248
refl 2241
law 2250
subst 2244 2240 2199 2249 2251
+ 2193 2210
+ 2195 2245
= 2253 2254
* 238 602
+ 2256 8
+ 2256 1
+ 5 2258
= 2257 2259
all 2260
spec 34 1003 406
spec 2261 2182 2262
spec 2255 112 2263
subst 2239 2241 2200 2252 2264
refl 2235
law 2266
subst 2238 2234 2200 2265 2267
+ 2194 1
+ 2192 2245
= 2269 2270
+ 2216 5
+ 2272 1
= 2273 2217
all 2274
spec 23 2183 406
spec 2275 1003 2276
spec 2271 2190 2277
subst 2198 2235 2201 2268 2278
subst 2198 2201 2186 2233 2279
+ 2184 2082
+ 2194 2162
= 2282 2269
= 2162 1678
spec 1105 5 1106
refl 2082
law 2286
subst 2284 2081 2182 2285 2287
refl 2281
law 2289
subst 2283 2082 2190 2288 2290
= 2187 2163
= 900 1
+ 2183 837
+ 2192 851
= 2295 2213
* 559 1
* 1 559
= 2297 2298
spec 66 345 406
spec 2299 217 2300
refl 2294
law 2302
subst 2296 837 1003 2301 2303
+ 1 851
= 900 2305
= 899 1
* 249 345
* 345 2308
* 217 559
* 559 2310
= 2311 1
* 2308 345
* 2310 1
* 217 2297
= 2314 2315
* 214 5
* 2317 1
* 214 59
= 2318 2319
all 2320
spec 86 249 406
spec 2321 345 2322
spec 2316 345 2323
* 345 249
* 2325 345
* 559 217
* 2327 559
= 2328 2298
spec 2299 249 2300
refl 2326
law 2331
subst 2329 2325 2308 2330 2332
= 1 2328
* 2327 1
* 217 1
* 559 2336
= 2335 2337
* 1456 1
* 602 59
= 2339 2340
all 2341
spec 86 345 406
spec 2342 249 2343
spec 2338 345 2344
subst 2334 2326 2309 2345 2332
subst 2312 2326 2313 2333 2346
subst 2312 2313 2183 2324 2347
* 345 2325
* 559 2327
= 2350 2297
refl 2349
law 2352
subst 2351 2325 2308 2330 2353
* 559 2297
= 1666 2355
spec 2342 345 2343
spec 2356 249 2357
subst 2307 2349 2309 2354 2358
subst 2307 2309 2183 2348 2359
refl 888
law 2361
subst 2306 887 2183 2360 2362
subst 2293 2294 2184 2304 2363
refl 2159
law 2365
subst 2292 888 2184 2364 2366
subst 2189 2281 2191 2291 2367
subst 2189 2191 2186 2280 2368
subst 2188 2159 2186 2369 2366
+ 2185 2182
+ 127 2194
+ 2372 2195
= 2373 1
+ 2182 2184
+ 112 2375
+ 127 2210
+ 2195 128
= 2377 2378
+ 249 8
+ 5 756
= 2380 2381
all 2382
spec 34 112 406
spec 2383 2182 2384
spec 2379 2184 2385
+ 2184 2182
+ 112 2387
+ 2194 2195
+ 127 2389
= 2390 128
= 2389 1
+ 2182 1003
+ 2183 2393
spec 2230 1003 2231
+ 1003 2182
+ 2183 2396
+ 2193 2195
+ 2192 2398
= 2399 2213
spec 2247 2182 2248
refl 2397
law 2402
subst 2400 2396 2393 2401 2403
spec 2271 2182 2277
subst 2392 2397 2394 2404 2405
subst 2392 2394 2375 2395 2406
refl 2388
law 2408
subst 2391 2387 2375 2407 2409
+ 2372 1
+ 127 2269
= 2411 2412
+ 249 5
+ 2414 1
= 2415 2380
all 2416
spec 23 112 406
spec 2417 2184 2418
spec 2413 2182 2419
subst 2374 2388 2376 2410 2420
subst 2374 2376 2186 2386 2421
+ 2185 2081
+ 2372 618
= 2424 2411
refl 2423
law 2426
subst 2425 2081 2182 2285 2427
+ 1 618
= 2180 2429
= 901 1
+ 2184 112
+ 2194 127
= 2433 1
+ 2183 2240
+ 2192 2242
= 2436 2213
refl 2435
law 2438
subst 2437 2240 2199 2249 2439
spec 2271 112 2277
subst 2434 2435 2206 2440 2441
subst 2434 2206 2185 2224 2442
= 901 1678
refl 889
law 2445
subst 2444 888 2184 2364 2446
subst 2431 2432 2185 2443 2447
refl 2179
law 2449
subst 2430 889 2185 2448 2450
subst 2181 2423 2371 2428 2451
subst 2181 2371 2186 2422 2452
subst 2181 2186 2159 2370 2453
= 1 2180
+ 788 2081
+ 801 618
= 2457 1
= 1 853
refl 839
law 2460
subst 2459 839 779 406 2461
= 2457 1103
= 1 238
subst 2129 2127 214 406 2135
refl 214
law 2466
subst 2464 214 2127 2465 2467
* 238 224
+ 2182 2469
* 224 2127
* 345 2128
= 1 2472
= 2472 1
* 224 2122
* 345 2125
= 2476 1
+ 2081 788
+ 618 801
= 2479 1
+ 2182 788
+ 2195 801
= 2482 2210
spec 1105 238 1106
refl 2481
law 2485
subst 2483 788 2469 2484 2486
+ 1 801
= 2479 2488
refl 2478
law 2490
subst 2489 2081 2182 2285 2491
subst 2480 2481 2470 2487 2492
* 345 25
+ 618 1103
= 2494 2495
* 559 8
+ 1145 2297
= 2497 2498
all 2499
spec 74 224 406
spec 2500 5 2501
spec 2496 238 2502
subst 2477 2478 2470 2493 2503
= 2472 1103
refl 2471
law 2506
subst 2505 2127 2122 2133 2507
subst 2474 2475 2470 2504 2508
subst 2473 2471 2470 2509 2507
+ 2469 2182
* 224 345
+ 2512 1
+ 1 2512
= 2513 2514
spec 15 2469 406
spec 2515 2182 2516
+ 2469 2081
+ 2512 618
= 2519 2513
refl 2518
law 2521
subst 2520 2081 2182 2285 2522
= 2457 2429
refl 2456
law 2525
subst 2524 788 2469 2484 2526
subst 2458 2518 2511 2523 2527
subst 2458 2511 2470 2517 2528
subst 2458 2470 2471 2510 2529
subst 2463 2127 214 2468 2530
subst 2458 779 839 2462 2531
subst 2430 889 788 406 2450
subst 2181 2456 839 2532 2533
subst 2181 2179 839 2534 2450
subst 2455 2179 839 2535 2450
subst 2178 2179 2159 2454 2536
+ 1666 851
+ 2538 112
= 2176 2539
= 1 249
+ 217 5
= 1 2542
refl 756
law 2544
subst 2543 756 127 406 2545
refl 127
law 2547
subst 2541 127 756 2546 2548
* 1 572
+ 17 2184
+ 2550 2551
* 572 756
+ 2553 837
+ 2554 17
* 615 2542
+ 2556 851
+ 2557 112
= 1 2558
= 2558 1
+ 2550 2184
+ 2561 17
* 5 615
+ 2563 2194
+ 2564 112
= 2565 1
+ 2184 17
+ 2550 2567
+ 2194 112
+ 2563 2569
+ 2563 1
= 2570 2571
= 2569 1
+ 17 1003
+ 2183 2574
+ 2192 113
+ 112 2213
= 2576 2577
spec 2221 17 2222
spec 2578 1003 2579
+ 2183 1196
+ 2193 112
+ 2192 2582
= 2583 2213
spec 2247 17 2248
refl 2581
law 2586
subst 2584 1196 2574 2585 2587
spec 2271 17 2277
subst 2573 2581 2575 2588 2589
subst 2573 2575 2551 2580 2590
refl 2568
law 2592
subst 2572 2567 2551 2591 2593
+ 2564 1
+ 2563 2269
= 2595 2596
* 17 658
+ 2598 5
+ 2599 1
+ 2598 8
= 2600 2601
all 2602
spec 23 2550 406
spec 2603 2184 2604
spec 2597 17 2605
subst 2566 2568 2552 2594 2606
+ 1 112
= 2558 2608
= 2557 1
+ 2550 2183
+ 2611 1003
+ 2563 2192
+ 2613 1
+ 2563 2213
= 2614 2615
spec 2603 2183 2604
spec 2616 1003 2617
+ 2611 837
+ 2613 851
= 2620 2614
refl 2619
law 2622
subst 2621 837 1003 2301 2623
= 2557 2305
= 2556 1
+ 1 249
* 572 2627
+ 5 217
* 615 2629
= 2630 1
+ 1162 887
+ 1665 899
= 2633 1
+ 2550 887
+ 2563 899
= 2636 2571
refl 2635
law 2638
subst 2637 887 2183 2360 2639
+ 1 899
= 2633 2641
= 1665 1
* 345 1104
* 5 559
* 559 2645
= 2646 1
* 1104 345
* 2645 1
* 5 2297
= 2649 2650
spec 86 1 406
spec 85 345 2652
spec 2651 345 2653
* 1103 345
* 1145 559
= 2656 2298
spec 2299 1 2300
refl 2655
law 2659
subst 2657 1103 1104 2658 2660
= 1 2656
spec 2342 1 2343
spec 1148 345 2663
subst 2662 2655 2644 2664 2660
subst 2647 2655 2648 2661 2665
subst 2647 2648 2550 2654 2666
* 559 1145
= 2668 2297
refl 1163
law 2670
subst 2669 1103 1104 2658 2671
spec 2356 1 2357
subst 2643 1163 2644 2672 2673
subst 2643 2644 2550 2667 2674
refl 2632
law 2676
subst 2642 1162 2550 2675 2677
subst 2634 2635 2611 2640 2678
* 658 8
* 658 1
+ 1822 2681
= 2680 2682
all 2683
spec 74 572 406
spec 2684 1 2685
spec 1668 249 2686
subst 2631 2632 2611 2679 2687
= 2556 1666
+ 217 1
+ 1 217
= 2690 2691
spec 15 249 406
spec 2692 1 2693
refl 2553
law 2695
subst 2689 756 2627 2694 2696
subst 2626 2628 2611 2688 2697
refl 2554
law 2699
subst 2625 2553 2611 2698 2700
subst 2610 2619 2612 2624 2701
subst 2610 2612 2561 2618 2702
refl 2555
law 2704
subst 2609 2554 2561 2703 2705
subst 2560 2562 2552 2607 2706
subst 2559 2555 2552 2707 2705
+ 2550 17
+ 2184 2709
+ 2563 112
+ 2194 2711
= 2712 1
+ 2550 2574
+ 2183 2714
+ 112 2193
+ 2563 2716
+ 2192 2717
= 2718 1
+ 2550 2575
+ 2192 2716
+ 2563 2721
= 2722 2571
refl 2720
law 2724
subst 2723 2575 2551 2580 2725
+ 2192 2571
= 2727 2615
spec 2221 2550 2222
spec 2728 2574 2729
subst 2719 2720 2552 2726 2730
+ 1003 2709
+ 2183 2732
+ 2193 2711
+ 2192 2734
= 2735 2213
= 2734 1
+ 2550 1196
+ 2563 2582
= 2739 2571
refl 2738
law 2741
subst 2740 1196 2574 2585 2742
+ 2193 2571
+ 2563 2245
= 2744 2745
spec 2261 2550 2262
spec 2746 17 2747
subst 2737 2738 2714 2743 2748
refl 2733
law 2750
subst 2736 2732 2714 2749 2751
spec 2271 2709 2277
subst 2713 2733 2715 2752 2753
subst 2713 2715 2552 2731 2754
+ 2184 2080
+ 2194 2054
= 2757 2269
= 2054 2608
refl 2080
law 2760
subst 2759 1162 2550 2675 2761
refl 2756
law 2763
subst 2758 2080 2709 2762 2764
= 2176 2161
refl 2158
law 2767
subst 2766 888 2184 2364 2768
subst 2177 2756 2710 2765 2769
subst 2177 2710 2552 2755 2770
subst 2177 2552 2555 2708 2771
subst 2540 756 127 2549 2772
subst 2177 839 2159 2537 2773
mp 2160 2175 2774
mp 2083 2157 2775
intro 2776
mp 2086 2156 2777
intro 2778
mp 2089 2155 2779
intro 2780
mp 2092 2097 2781
intro 2782
mp 2095 2096 2783
intro 2784
mp 2070 2071 2785
intro 2786
mp 2048 2049 2787
intro 2788
mp 752 2018 2789
intro 2790
mp 2017 406 2791
intro 2792
gen 2793
mp 759 1974 2794
intro 2795
dne 2796
intro 2797
mp 689 406 406
intro 2799
intro 2800
mp 691 406 2801
intro 2802
dne 2803
mp 689 2798 2804
intro 2805
mp 300 406 406
intro 2807
intro 2808
mp 691 406 2809
intro 2810
dne 2811
mp 300 2806 2812
intro 2813
mp 692 2814 406
mp 755 406 2815
intro 2816
gen 2817
mp 694 712 2818
intro 2819
dne 2820
intro 2821
mp 251 406 406
intro 2823
intro 2824
mp 253 406 2825
intro 2826
dne 2827
mp 251 2822 2828
intro 2829
mp 245 406 406
intro 2831
intro 2832
mp 253 406 2833
intro 2834
dne 2835
mp 245 2830 2836
intro 2837
mp 254 406 406
intro 2839
intro 2840
mp 256 406 2841
intro 2842
dne 2843
mp 254 2838 2844
intro 2845
mp 237 406 406
intro 2847
intro 2848
mp 256 406 2849
intro 2850
dne 2851
mp 237 2846 2852
intro 2853
mp 257 406 406
intro 2855
intro 2856
mp 259 406 2857
intro 2858
dne 2859
mp 257 2854 2860
intro 2861
mp 233 406 406
intro 2863
intro 2864
mp 259 406 2865
intro 2866
dne 2867
mp 233 2862 2868
intro 2869
mp 260 406 406
intro 2871
intro 2872
mp 262 406 2873
intro 2874
dne 2875
mp 260 2870 2876
intro 2877
mp 229 406 406
intro 2879
intro 2880
mp 262 406 2881
intro 2882
dne 2883
mp 229 2878 2884
intro 2885
mp 263 406 406
intro 2887
intro 2888
mp 265 406 2889
intro 2890
dne 2891
mp 263 2886 2892
intro 2893
mp 221 406 406
intro 2895
intro 2896
mp 265 406 2897
intro 2898
dne 2899
mp 221 2894 2900
intro 2901
mp 266 2902 406
mp 687 406 2903
intro 2904
gen 2905
mp 268 406 2906
intro 2907
dne 2908
mp 644 406 2909
intro 2910
gen 2911
mp 271 406 2912
intro 2913
dne 2914
mp 601 406 2915
intro 2916
gen 2917
mp 274 406 2918
intro 2919
dne 2920
mp 558 406 2921
intro 2922
gen 2923
mp 277 406 2924
intro 2925
dne 2926
mp 526 406 2927
intro 2928
gen 2929
mp 280 406 2930
intro 2931
dne 2932
mp 494 406 2933
intro 2934
gen 2935
mp 283 406 2936
intro 2937
dne 2938
mp 452 406 2939
intro 2940
gen 2941
mp 286 410 2942
intro 2943
dne 2944
intro 2945
gen 2946
gen 2947
intro 2948
intro 2949
+ 17 51
+ 2951 1
+ 5 51
= 2952 2953
imp 2954 89
all 2955
imp 2956 89
+ 127 5
+ 2958 1
= 2959 18
imp 2960 89
all 2961
imp 2962 89
imp 2963 2111
all 2964
spec 166 5 406
spec 2965 1 2966
spec 164 51 2967
= 169 2953
imp 2969 89
all 2970
imp 2971 89
= 2952 168
imp 2973 89
all 2974
imp 2975 89
+ 1677 1
= 2977 1266
imp 2978 89
all 2979
imp 2980 89
= 2977 5
imp 2982 89
all 2983
imp 2984 89
imp 1332 2985
imp 2981 2986
+ 1 51
+ 1682 1
= 2989 17
imp 2990 89
all 2991
imp 2992 89
= 2989 5
imp 2994 89
all 2995
imp 2996 89
imp 108 2997
imp 2993 2998
all 2999
spec 125 2953 406
spec 3000 6 3001
spec 2987 2988 3002
= 2953 6
= 2951 1
imp 3005 2985
spec 110 2953 406
spec 3006 6 3007
+ 51 5
= 1 168
= 168 1
= 25 42
spec 15 5 406
spec 3012 51 3013
= 1 2951
+ 5 0
s 3016
+ 17 0
s 3018
= 3019 185
add0 5
law 3021
refl 3017
law 3023
subst 3020 3016 5 3022 3024
addS 5 0
law 3026
subst 3005 3017 6 3025 3027
refl 2953
law 3029
subst 3015 2953 6 3028 3030
subst 3011 2953 3009 3014 3031
refl 6
law 3033
subst 3010 6 3009 3032 3034
subst 3005 3009 6 3035 3014
mp 3004 3008 3036
mp 2976 3003 3037
= 7 2953
imp 3039 89
all 3040
imp 3041 89
= 1267 168
imp 3043 89
all 3044
imp 3045 89
imp 204 1332
imp 3046 3047
spec 1345 185 1346
spec 3048 2988 3049
mp 173 3050 406
= 185 2988
= 6 1
imp 3053 204
spec 110 185 406
spec 3054 2988 3055
= 1 2953
spec 15 1 406
spec 14 51 3058
refl 2988
law 3060
subst 3057 2988 209 3059 3061
= 2953 1
+ 1 0
s 3064
= 3017 185
add0 1
law 3067
refl 3065
law 3069
subst 3066 3064 1 3068 3070
addS 1 0
law 3072
subst 3063 3065 185 3071 3073
subst 3057 2988 185 3074 3061
subst 3053 2988 209 3059 3075
subst 3053 209 2988 3062 3076
mp 3052 3056 3077
mp 3042 3051 3078
mp 2972 3038 3079
mp 2957 2968 3080
intro 3081
gen 3082
gen 3083
mp 340 2950 3084
intro 3085
+ 320 17
+ 3087 1
= 3088 135
imp 3089 89
all 3090
imp 3091 89
= 327 3087
imp 3093 89
all 3094
imp 3095 89
+ 249 112
s 3097
+ 3098 1
+ 765 112
= 3099 3100
imp 3101 89
all 3102
imp 3103 89
+ 3100 1
= 3105 5
imp 3106 89
all 3107
imp 3108 89
= 3099 5
imp 3110 89
all 3111
imp 3112 89
imp 3109 3113
imp 3104 3114
+ 217 127
s 3116
+ 3117 1
= 3118 17
imp 3119 89
all 3120
imp 3121 89
= 3118 5
imp 3123 89
all 3124
imp 3125 89
imp 108 3126
imp 3122 3127
all 3128
+ 1266 5
s 135
spec 125 3131 406
spec 3129 3130 3132
spec 3115 25 3133
= 3131 3130
= 326 1
imp 3136 3113
spec 110 3131 406
spec 3137 3130 3138
= 1 3087
s 128
= 321 3141
spec 11 112 406
spec 3142 5 3143
refl 3130
law 3145
subst 3140 3130 3131 3144 3146
mp 3135 3139 3147
mp 3096 3134 3148
= 766 127
imp 3150 89
all 3151
imp 3152 89
= 3105 2958
imp 3154 89
all 3155
imp 3156 89
imp 121 3157
imp 3153 3158
= 223 249
imp 3160 89
all 3161
imp 3162 89
+ 222 17
+ 3164 1
= 3165 2414
imp 3166 89
all 3167
imp 3168 89
imp 108 3169
imp 3163 3170
all 3171
= 216 112
imp 3173 89
all 3174
imp 3175 89
+ 215 17
+ 3177 1
= 3178 135
imp 3179 89
all 3180
imp 3181 89
imp 108 3182
imp 3176 3183
all 3184
all 3185
spec 144 1266 406
spec 3186 17 3187
spec 3172 5 3188
spec 3159 1 3189
mp 325 3190 406
mp 108 3191 406
mp 3092 3149 3192
intro 3193
intro 3194
gen 3195
gen 3196
gen 3197
gen 3198
mp 337 3086 3199
intro 3200
imp 196 89
spec 314 1 406
spec 313 5 3203
mp 3202 3204 406
mp 204 406 3205
intro 3206
dne 3207
intro 3208
gen 3209
gen 3210
mp 319 3201 3211
intro 3212
= 1 5
imp 3214 89
spec 207 1 406
spec 206 5 3216
imp 121 89
= 8 112
imp 3219 89
all 3220
imp 3221 89
imp 3218 3222
spec 198 5 406
spec 3223 1 3224
mp 192 3225 406
mp 196 3217 3226
= 17 1
imp 3228 121
spec 110 5 406
spec 3229 1 3230
refl 1
law 3232
subst 3214 1 5 406 3233
mp 104 3231 3234
mp 108 406 3235
intro 3236
mp 3215 3227 3237
intro 3238
gen 3239
gen 3240
mp 315 3213 3241
intro 3242
imp 300 115
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
+ 17 185
= 3249 5
imp 3250 89
imp 295 3251
imp 3252 89
spec 3246 185 406
spec 295 1 406
mp 295 406 3255
+ 112 6
= 3257 1
+ 51 42
= 1 3130
= 3130 1
+ 51 17
+ 3262 1
+ 1636 5
= 3264 1
+ 51 135
= 3266 209
= 113 2608
spec 15 17 406
spec 3268 1 3269
refl 1011
law 3271
subst 3267 25 42 3270 3272
+ 1636 1
+ 51 113
= 3274 3275
+ 3009 1
+ 51 8
= 3277 3278
all 3279
spec 23 51 406
spec 3280 17 3281
spec 3276 1 3282
subst 3265 1011 3259 3273 3283
= 3130 13
= 1266 1
spec 3268 51 3269
= 1 1677
= 1677 1
= 1686 185
add0 17
law 3291
refl 3019
law 3293
subst 3290 3018 17 3292 3294
addS 17 0
law 3296
subst 3289 3019 168 3295 3297
refl 2951
law 3299
subst 3288 2951 168 3298 3300
subst 3286 2951 3262 3287 3301
refl 169
law 3303
subst 3285 168 3262 3302 3304
subst 3261 3263 3259 3284 3305
subst 3260 169 3259 3306 3304
+ 112 3009
= 3308 1
+ 112 209
= 3310 3275
+ 127 8
+ 5 128
= 3312 3313
all 3314
spec 34 17 406
spec 3315 51 3316
spec 3311 1 3317
subst 3309 1011 3259 3273 3318
= 3257 113
refl 3249
law 3321
subst 3320 185 209 3076 3322
subst 3258 1010 3259 3319 3323
subst 3258 3259 169 3307 3324
subst 3258 169 5 406 3325
mp 3250 3256 3326
intro 3327
mp 3253 3254 3328
intro 3329
mp 3248 406 3330
intro 3331
gen 3332
mp 203 406 3333
intro 3334
dne 3335
intro 3336
gen 3337
gen 3338
mp 308 3243 3339
intro 3340
imp 97 295
spec 175 0 406
spec 3342 1 3343
spec 97 1 406
mp 97 3344 3345
gen 3346
mp 296 3341 3347
intro 3348
intro 406
mp 291 3349 3350
intro 3351
= 1267 17
imp 3353 89
all 3354
imp 3355 89
spec 190 1 406
mp 184 3357 406
spec 323 1 406
+ 320 5
= 3360 1
= 1 112
= 1 133
refl 135
law 3364
subst 3363 135 17 406 3365
refl 17
law 3367
subst 3362 17 135 3366 3368
= 3360 128
= 1 17
refl 5
law 3372
subst 3371 5 185 406 3373
+ 51 2608
+ 112 185
+ 127 6
= 1 3377
= 3377 1
+ 127 3009
= 3380 1
+ 51 2958
= 3382 209
spec 1679 1 1680
refl 3275
law 3385
subst 3383 113 2608 3384 3386
+ 127 209
+ 51 128
= 3388 3389
spec 2383 51 2384
spec 3390 1 3391
subst 3381 3275 3375 3387 3392
= 3377 128
refl 3376
law 3395
subst 3394 185 209 3076 3396
subst 3379 3310 3375 3393 3397
subst 3378 3376 3375 3398 3396
+ 1638 5
= 3400 1
+ 1638 1
= 3402 3389
spec 3280 112 3281
spec 3403 1 3404
subst 3401 3275 3375 3387 3405
= 3360 13
refl 1267
law 3408
subst 3407 1266 1636 1701 3409
subst 3361 3274 3375 3406 3410
subst 3361 3375 3376 3399 3411
subst 3370 185 5 3374 3412
subst 3361 135 17 3369 3413
mp 3353 3359 3414
intro 3415
mp 325 406 3416
intro 3417
gen 3418
mp 188 3358 3419
intro 3420
dne 3421
mp 3356 406 3422
intro 3423
= 112 1
= 112 113
subst 3214 1 0 406 3233
= 1 1685
refl 3018
law 3429
subst 3428 3018 17 3292 3430
subst 3426 0 1 3427 3431
subst 3425 25 5 406 3432
mp 37 406 3433
intro 3434
dne 3435
mp 3356 406 3436
intro 3437
mp 184 3424 3438
intro 3439
dne 3440
mp 3356 406 3441
intro 3442
gen 3443
mp 107 406 3444
intro 3445
dne 3446
intro 3447
intro 3448
gen 3449
gen 3450
mp 208 3352 3451
intro 3452
= 8 168
imp 3454 89
all 3455
imp 3456 89
imp 316 3457
all 3458
imp 198 3459
all 3460
imp 97 89
= 8 0
imp 3463 89
all 3464
imp 3465 89
imp 3462 3466
all 3467
ind 198
mp 97 406 3345
intro 3470
dne 3471
intro 3472
gen 3473
mp 3468 3469 3474
= 25 1266
imp 3476 89
all 3477
imp 3478 89
= 8 320
imp 3480 89
all 3481
imp 3482 89
spec 175 1 406
spec 174 17 3484
imp 2115 89
= 8 127
imp 3487 89
all 3488
imp 3489 89
imp 3486 3490
spec 3491 1 406
= 321 6
imp 3493 89
all 3494
imp 3495 89
imp 2115 3496
spec 175 17 406
spec 3497 1 3498
mp 121 3499 406
subst 1342 185 5 3374 3500
mp 3356 406 3501
intro 3502
mp 3218 3492 3503
mp 3222 3485 3504
subst 3483 185 5 3374 3505
mp 3479 406 3506
intro 3507
gen 3508
mp 188 3358 3509
intro 3510
dne 3511
mp 3457 406 3512
intro 3513
= 8 1266
imp 3515 89
all 3516
imp 3517 89
spec 97 6 406
subst 3518 0 1 3427 3519
mp 3457 406 3520
intro 3521
mp 184 3514 3522
intro 3523
dne 3524
intro 3525
gen 3526
intro 3527
gen 3528
mp 3461 3475 3529
mp 199 3453 3530
intro 3531
= 185 0
imp 3533 89
= 6 185
imp 3535 89
all 3536
imp 3537 89
imp 3534 3538
imp 190 3539
all 3540
= 0 0
imp 3542 89
= 0 185
imp 3544 89
all 3545
imp 3546 89
imp 3543 3547
ind 190
refl 0
law 3550
mp 3542 406 3551
intro 3552
dne 3553
intro 3554
mp 3548 3549 3555
= 185 185
spec 3536 1 406
refl 185
law 3559
mp 3557 3558 3560
intro 3561
intro 3562
intro 3563
gen 3564
mp 3541 3556 3565
mp 191 3532 3566
intro 3567
nz 1
law 3569
+ 5 185
= 3571 3016
+ 1 6
= 3573 3064
= 6 0
imp 3574 3575
+ 1 168
= 3577 13
= 168 5
imp 3578 3579
all 3580
spec 46 185 406
spec 3581 0 3582
spec 3576 5 3583
+ 17 6
= 3585 1
+ 168 5
= 3587 1
= 1 3018
refl 3016
law 3590
subst 3589 3016 5 3022 3591
subst 3588 5 3016 3592 406
+ 51 13
= 1 3587
+ 3262 5
= 3596 1
+ 51 18
= 3598 209
spec 3012 1 3013
refl 3278
law 3601
subst 3599 8 13 3600 3602
= 3263 1011
spec 3280 5 3281
spec 3604 1 3605
subst 3597 3278 3594 3603 3606
= 3587 13
refl 7
law 3609
subst 3608 6 3009 3032 3610
subst 3588 3277 3594 3607 3611
subst 3595 7 3594 3612 3610
+ 5 209
+ 17 3009
= 3615 1
spec 1012 1 1018
subst 3616 3278 3594 3603 3617
= 3585 25
refl 3571
law 3620
subst 3619 185 209 3076 3621
subst 3586 3614 3594 3618 3622
subst 3586 3594 7 3613 3623
subst 3586 7 3016 3593 3624
mp 3572 3584 3625
mp 3533 3570 3626
mp 89 406 3627
intro 3628
gen 3629
mp 179 406 3630
intro 3631
dne 3632
intro 3633
gen 3634
mp 182 3568 3635
intro 3636
spec 3044 1 406
= 3130 185
= 1 135
refl 25
law 3641
subst 3640 25 5 406 3642
subst 3371 5 25 3643 3373
s 25
= 1 3131
= 3131 1
+ 42 51
+ 5 112
+ 3649 51
= 3650 1
+ 1 3262
= 3614 3278
spec 34 1 406
spec 33 51 3654
spec 3653 17 3655
+ 1 2951
+ 5 1677
= 3658 8
refl 3657
law 3660
subst 3659 2951 3262 3287 3661
+ 3649 1
= 3663 1014
spec 23 1 406
spec 22 17 3665
spec 3664 51 3666
subst 3651 3657 3652 3662 3667
subst 3651 3652 3259 3656 3668
s 42
= 1 3650
+ 42 0
s 3672
+ 3649 0
s 3674
= 3675 185
add0 42
law 3677
refl 3673
law 3679
subst 3676 3672 42 3678 3680
addS 42 0
law 3682
subst 3651 3673 3670 3681 3683
refl 3648
law 3685
subst 3671 3648 3670 3684 3686
= 3131 185
refl 3645
law 3689
subst 3688 25 42 3270 3690
subst 3647 3670 3648 3687 3691
subst 3647 3648 3259 3669 3692
subst 3646 3645 3259 3693 3690
subst 3261 3259 3645 3694 3306
subst 3639 25 5 3644 3695
mp 170 3638 3696
intro 3697
mp 3046 406 3698
intro 3699
gen 3700
mp 107 406 3701
intro 3702
dne 3703
intro 3704
gen 3705
gen 3706
mp 176 3637 3707
intro 3708
spec 130 1 406
+ 113 5
= 3711 18
= 2959 113
= 2958 112
imp 3713 3714
+ 1300 1
= 3716 8
= 1300 5
imp 3717 3718
all 3719
spec 40 113 406
spec 3720 17 3721
spec 3715 5 3722
+ 2958 17
= 3724 1
+ 1 3649
+ 133 5
= 1 3727
= 3727 1
+ 17 127
+ 3730 5
= 3731 1
+ 5 2608
spec 1016 1 1017
spec 32 112 3734
+ 17 2958
= 3736 25
refl 1014
law 3738
subst 3737 113 2608 3384 3739
+ 3730 1
+ 17 128
= 3741 3742
spec 1073 112 1074
spec 3743 1 3744
subst 3732 1014 3733 3740 3745
subst 3732 3733 3726 3735 3746
= 3727 13
spec 1679 5 1680
refl 159
law 3750
subst 3748 135 3649 3749 3751
subst 3729 3663 3726 3747 3752
subst 3728 159 3726 3753 3751
+ 2608 5
+ 5 127
+ 3756 17
= 3757 1
+ 1 135
+ 5 133
= 3760 8
refl 3759
law 3762
subst 3761 135 3649 3749 3763
+ 3756 1
= 3765 3313
spec 22 112 3665
spec 3766 5 3767
subst 3758 3759 3726 3764 3768
= 3724 42
refl 3711
law 3771
subst 3770 113 2608 3384 3772
subst 3725 3755 3726 3769 3773
subst 3725 3726 159 3754 3774
subst 3725 159 18 406 3775
mp 3712 3723 3776
mp 114 3710 3777
intro 3778
mp 132 406 3779
intro 3780
gen 3781
mp 162 406 3782
intro 3783
dne 3784
intro 3785
gen 3786
gen 3787
gen 3788
mp 167 3709 3789
intro 3790
* 249 112
+ 3792 1
= 3793 146
imp 3794 89
all 3795
imp 3796 89
* 217 127
+ 3798 1
= 3799 3792
imp 3800 89
all 3801
imp 3802 89
* 5 112
+ 3804 1142
+ 3792 3805
= 3806 146
spec 3801 3805 406
* 17 127
+ 3809 64
+ 3798 3810
* 1 112
= 3811 3812
+ 217 17
= 1 3814
refl 2414
law 3816
subst 3815 2414 127 406 3817
subst 2541 127 2414 3818 2548
* 3814 5
+ 3809 3820
+ 3798 3821
* 3814 1
= 3822 3823
= 1 2958
refl 113
law 3826
subst 3825 113 17 406 3827
subst 3362 17 113 3828 3368
= 3822 1
* 1 249
* 112 249
+ 3804 3832
+ 3831 3833
+ 64 3834
* 2414 113
* 3814 2958
= 1 3837
= 3837 1
+ 5 249
* 3840 2608
+ 17 217
* 3842 3756
= 3843 1
+ 64 3804
+ 3831 3832
+ 3845 3846
* 5 17
+ 3848 3809
* 5 217
* 127 217
+ 3850 3851
+ 3849 3852
= 3853 1
+ 3804 3846
+ 64 3855
+ 3809 3852
+ 3848 3857
+ 3848 1
= 3858 3859
+ 3850 1
+ 3809 3861
+ 3809 1
+ 3850 3863
= 3862 3864
+ 3832 8
+ 3832 1
+ 5 3867
= 3866 3868
all 3869
spec 34 3804 406
spec 3870 3831 3871
spec 3865 3832 3872
refl 3856
law 3874
subst 3860 3855 3834 3873 3875
+ 3849 1
+ 3848 3863
= 3877 3878
* 17 112
+ 3880 5
+ 3881 1
+ 3880 8
= 3882 3883
all 3884
spec 23 64 406
spec 3885 3804 3886
spec 3879 3846 3887
subst 3854 3856 3835 3876 3888
* 5 2608
* 249 2608
+ 3890 3891
* 17 3756
* 217 3756
+ 3893 3894
= 3895 1
+ 3845 3891
+ 3849 3894
= 3898 3877
= 3894 1
* 249 1
+ 3901 3792
* 217 5
+ 3903 3798
= 3904 1
+ 3831 3792
+ 3850 3798
= 3907 3861
* 1 217
= 2336 3909
spec 66 249 406
spec 3910 112 3911
refl 3906
law 3913
subst 3908 3792 3832 3912 3914
+ 1 3798
= 3904 3916
spec 3910 1 3911
refl 3902
law 3919
subst 3917 3901 3831 3918 3920
subst 3905 3906 3846 3915 3921
* 217 8
+ 3903 2336
= 3923 3924
* 214 8
* 214 1
+ 2317 3927
= 3926 3928
all 3929
spec 74 249 406
spec 3930 1 3931
spec 3925 112 3932
subst 3900 3902 3846 3922 3933
refl 3897
law 3935
subst 3899 3891 3846 3934 3936
+ 1 3894
= 3895 3938
= 3893 1
+ 59 3804
+ 69 3809
+ 1 3809
= 3942 3943
* 1 17
= 70 3945
spec 66 5 406
spec 3946 1 3947
refl 3941
law 3949
subst 3944 59 64 3948 3950
* 112 8
* 112 1
+ 148 3953
= 3952 3954
all 3955
spec 74 5 406
spec 3956 1 3957
spec 72 112 3958
subst 3940 3941 3845 3951 3959
refl 3892
law 3961
subst 3939 3890 3845 3960 3962
subst 3896 3897 3847 3937 3963
* 3842 1
+ 70 2336
= 3965 3966
* 135 1
+ 3953 59
= 3968 3969
all 3970
spec 80 5 406
spec 3971 249 3972
spec 3967 2608 3973
subst 3844 3892 3847 3964 3974
subst 3844 3847 3835 3889 3975
* 3840 113
* 3842 2958
= 3978 3965
refl 3977
law 3980
subst 3979 113 2608 3384 3981
* 1 2958
= 3837 3983
spec 2692 5 2693
refl 3836
law 3986
subst 3984 2414 3840 3985 3987
subst 3839 3977 3841 3982 3988
subst 3839 3841 3835 3976 3989
subst 3838 3836 3835 3990 3987
+ 3831 3804
+ 64 3992
+ 3832 3993
+ 3850 3809
+ 3848 3995
+ 3851 3996
= 3997 1
+ 3832 3992
+ 64 3999
+ 3851 3995
+ 3848 4001
= 4002 3859
= 4001 1
+ 3832 3804
+ 3831 4005
+ 3851 3809
+ 3850 4007
= 4008 3861
+ 3851 1
+ 1 3851
= 4010 4011
spec 15 3832 406
spec 4012 3804 4013
refl 4006
law 4015
subst 4009 4005 3833 4014 4016
+ 3851 3861
+ 3850 4010
= 4018 4019
* 249 214
+ 4021 8
+ 4021 1
+ 5 4023
= 4022 4024
all 4025
spec 34 3832 406
spec 4026 3831 4027
spec 4020 3804 4028
subst 4004 4006 3834 4017 4029
refl 4000
law 4031
subst 4003 3999 3834 4030 4032
+ 3851 3859
+ 3848 4010
= 4034 4035
spec 4026 64 4027
spec 4036 3992 4037
subst 3998 4000 3835 4033 4038
* 2414 1
+ 3804 4040
+ 3832 4041
+ 3851 3821
= 4043 4010
= 3821 1
+ 64 3831
+ 3804 4046
+ 3848 3850
+ 3809 4048
= 4049 1
+ 3804 3831
+ 64 4051
+ 3809 3850
+ 3848 4053
= 4054 3859
= 3863 3943
spec 15 3804 406
spec 4056 3831 4057
refl 4052
law 4059
subst 4055 4051 3992 4058 4060
+ 3809 3859
= 4062 3878
spec 3870 64 3871
spec 4063 3831 4064
subst 4050 4052 3993 4061 4065
= 3821 3863
= 3820 1
* 3840 1
* 3842 5
= 4070 1
+ 59 3901
+ 69 3903
= 4073 1
+ 64 3901
+ 3848 3903
= 4076 3859
refl 4075
law 4078
subst 4077 3901 3831 3918 4079
+ 1 3903
= 4073 4081
refl 4072
law 4083
subst 4082 59 64 3948 4084
subst 4074 4075 4046 4080 4085
spec 3967 1 3973
subst 4071 4072 4046 4086 4087
= 3820 64
refl 4040
law 4090
subst 4089 2414 3840 3985 4091
subst 4068 4069 4046 4088 4092
refl 4041
law 4094
subst 4067 4040 4046 4093 4095
subst 4045 4047 3993 4066 4096
refl 4042
law 4098
subst 4044 4041 3993 4097 4099
+ 1 3821
= 3822 4101
+ 3792 4041
refl 4103
law 4104
subst 4102 3792 3832 3912 4105
subst 3830 4042 3994 4100 4106
subst 3830 3994 3835 4039 4107
subst 3830 3835 3836 3991 4108
subst 3824 113 17 3829 4109
subst 3813 2414 127 3819 4110
mp 3807 3808 4111
intro 4112
mp 3803 406 4113
intro 4114
gen 4115
mp 116 406 4116
intro 4117
dne 4118
mp 3797 406 4119
intro 4120
gen 4121
mp 131 406 4122
intro 4123
dne 4124
intro 4125
intro 4126
gen 4127
gen 4128
gen 4129
gen 4130
mp 158 3791 4131
intro 4132
+ 3097 1
= 4134 133
imp 4135 89
all 4136
imp 4137 89
+ 3116 1
= 4139 3097
imp 4140 89
all 4141
imp 4142 89
+ 3097 8
= 4144 133
spec 4141 8 406
+ 3116 18
= 4147 2608
+ 3814 1
= 4147 4149
= 4147 1
+ 112 249
+ 5 4152
+ 1 4153
+ 2414 113
+ 3814 2958
= 1 4156
= 4156 1
+ 3840 2608
+ 3842 3756
= 4160 1
+ 1 4152
+ 5 4162
spec 32 4152 3734
+ 249 2608
+ 5 4165
+ 217 3756
+ 17 4167
= 4168 25
= 4167 1
+ 1 3097
+ 5 3116
= 4172 8
spec 2692 112 2693
refl 4171
law 4175
subst 4173 3097 4152 4174 4176
+ 217 8
+ 5 2690
= 4178 4179
+ 214 8
+ 5 688
= 4181 4182
all 4183
spec 34 249 406
spec 4184 1 4185
spec 4180 112 4186
subst 4170 4171 4162 4177 4187
refl 4166
law 4189
subst 4169 4165 4162 4188 4190
+ 3842 1
+ 17 2690
= 4192 4193
spec 1073 249 1074
spec 4194 2608 4195
subst 4161 4166 4163 4191 4196
subst 4161 4163 4154 4164 4197
+ 3840 113
+ 3842 2958
= 4200 4192
refl 4199
law 4202
subst 4201 113 2608 3384 4203
+ 1 2958
= 4156 4205
refl 4155
law 4207
subst 4206 2414 3840 3985 4208
subst 4158 4199 4159 4204 4209
subst 4158 4159 4154 4198 4210
subst 4157 4155 4154 4211 4208
+ 4152 13
+ 127 217
+ 5 17
+ 4214 4215
= 4216 1
+ 1 3840
+ 112 4218
+ 5 3842
+ 127 4220
= 4221 1
+ 112 3840
+ 1 4223
+ 127 3842
+ 5 4225
= 4226 8
+ 127 25
= 4228 3742
spec 2383 5 2384
spec 4229 249 4230
refl 4224
law 4232
subst 4227 4223 4153 4231 4233
spec 2383 1 2384
spec 3314 3840 4235
subst 4222 4224 4154 4234 4236
+ 249 13
+ 112 4238
+ 217 4215
+ 127 4240
= 4241 128
= 4240 1
+ 1 2414
+ 5 3814
= 4245 8
refl 4244
law 4247
subst 4246 2414 3840 3985 4248
spec 4180 5 4186
subst 4243 4244 4218 4249 4250
refl 4239
law 4252
subst 4242 4238 4218 4251 4253
+ 4214 1
+ 127 2690
= 4255 4256
spec 2417 249 2418
spec 4257 13 4258
subst 4217 4239 4219 4254 4259
subst 4217 4219 4154 4237 4260
+ 4152 8
+ 4214 18
= 4263 4255
refl 4262
law 4265
subst 4264 8 13 3600 4266
+ 1 18
= 4147 4268
refl 4144
law 4270
subst 4269 3097 4152 4174 4271
subst 4151 4262 4213 4267 4272
subst 4151 4213 4154 4261 4273
subst 4151 4154 4155 4212 4274
subst 4150 113 17 3829 4275
subst 4148 2414 127 3819 4276
mp 4145 4146 4277
intro 4278
mp 4143 406 4279
intro 4280
gen 4281
mp 116 406 4282
intro 4283
dne 4284
mp 4138 406 4285
intro 4286
gen 4287
mp 131 406 4288
intro 4289
dne 4290
intro 4291
intro 4292
gen 4293
gen 4294
gen 4295
gen 4296
mp 145 4133 4297
intro 4298
= 756 112
imp 4300 89
all 4301
imp 4302 89
= 3312 17
spec 4301 8 406
+ 249 18
= 4306 1
= 4306 13
= 1 127
= 1 1300
refl 2958
law 4311
subst 4310 2958 112 406 4312
refl 112
law 4314
subst 4309 112 2958 4313 4315
+ 1 3756
+ 1300 5
= 1 4318
= 4318 1
+ 17 249
+ 4321 5
= 4322 1
+ 5 1678
spec 32 127 3734
+ 17 2414
= 4326 25
= 756 2627
spec 15 127 406
spec 4328 1 4329
refl 3313
law 4331
subst 4327 128 1678 4330 4332
+ 4321 1
+ 17 756
= 4334 4335
spec 1073 127 1074
spec 4336 1 4337
subst 4323 3313 4324 4333 4338
subst 4323 4324 4317 4325 4339
= 4318 13
spec 4328 5 4329
refl 2959
law 4343
subst 4341 2958 3756 4342 4344
subst 4320 3765 4317 4340 4345
subst 4319 2959 4317 4346 4344
+ 127 13
+ 249 4215
= 4349 1
+ 5 1300
= 4351 8
refl 4205
law 4353
subst 4352 2958 3756 4342 4354
all 4180
spec 34 127 406
spec 4356 1 4357
spec 2382 5 4358
subst 4350 4205 4317 4355 4359
= 4306 756
refl 3312
law 4362
subst 4361 8 13 3600 4363
subst 4307 4348 4317 4360 4364
subst 4307 4317 2959 4347 4365
subst 4308 2958 112 4316 4366
subst 4307 113 17 3829 4367
mp 4304 4305 4368
intro 4369
mp 4303 406 4370
intro 4371
gen 4372
mp 116 406 4373
intro 4374
dne 4375
mp 2111 406 4376
intro 4377
gen 4378
mp 116 406 4379
intro 4380
dne 4381
intro 4382
intro 4383
gen 4384
gen 4385
gen 4386
mp 126 4299 4387
intro 4388
= 3016 1
spec 106 0 406
= 3018 1
subst 4392 5 1 406 3022
mp 4390 4391 4393
intro 4394
intro 4395
gen 4396
gen 4397
mp 111 4389 4398
intro 4399
= 2988 185
spec 100 51 406
= 1 6
subst 4403 185 209 3076 3560
subst 3063 209 185 4404 3059
mp 4401 4402 4405
intro 4406
gen 4407
mp 103 4400 4408
intro 4409
spec 95 1 406
spec 3 1 406
mp 3 4411 4412
intro 4413
gen 4414
mp 98 4410 4415
intro 4416
= 3064 1
spec 90 0 406
mp 4418 4419 3068
intro 4420
gen 4421
mp 93 4417 4422
intro 4423
* 69 185
* 5 185
* 17 4426
= 4425 4427
imp 84 4428
all 4429
* 59 0
* 1 0
* 5 4432
= 4431 4433
ind 84
* 69 0
= 4436 1
= 0 1
* 5 0
* 17 0
= 4440 70
= 1 4439
mul0 1
law 4443
refl 4432
law 4445
subst 4442 4432 0 4444 4446
refl 4439
law 4448
subst 4441 0 4432 4447 4449
= 1 4440
mul0 5
law 4452
subst 4451 4439 0 4453 4449
subst 4438 4439 4433 4450 4454
mul0 59
law 4456
subst 4437 0 4433 4455 4457
mp 4434 4435 4458
* 112 17
* 4460 6
= 4461 1
+ 82 69
* 4460 5
+ 4464 4460
= 4465 1
+ 83 69
* 112 69
+ 4468 4460
= 4469 1
+ 59 5
* 17 4471
+ 69 17
* 112 4473
= 4474 3953
* 17 6
= 1 4476
mulS 5 1
law 4478
refl 4426
law 4480
subst 4477 4426 4471 4479 4481
refl 4472
law 4483
subst 4475 4471 4426 4482 4484
= 1 4474
+ 69 1
* 112 4487
+ 4468 3953
= 4488 4489
* 127 8
* 127 5
+ 4492 1142
= 4491 4493
all 4494
spec 74 17 406
spec 4495 59 4496
spec 4490 5 4497
subst 4486 4472 4467 4498 4484
subst 4470 4472 4427 4485 4499
+ 1 4460
= 4465 4501
refl 4463
law 4503
subst 4502 82 83 406 4504
subst 4466 4467 4427 4500 4505
mulS 69 1
law 4507
subst 4462 4463 4427 4506 4508
intro 4509
gen 4510
mp 4430 4459 4511
gen 4512
gen 4513
mp 87 4424 4514
intro 4515
+ 112 17
* 4517 5
= 4518 1
* 1 18
* 5 4517
= 4521 1
+ 3945 64
+ 3804 3848
= 4524 1
+ 70 64
+ 148 3848
+ 148 1
= 4527 4528
spec 66 1 406
spec 65 5 4530
refl 4526
law 4532
subst 4529 64 59 4531 4533
+ 1 3848
= 4524 4535
spec 65 17 4530
refl 4523
law 4538
subst 4536 3945 70 4537 4539
subst 4525 4526 77 4534 4540
* 5 113
+ 3804 59
= 4542 4543
spec 74 1 406
spec 73 17 4545
spec 4544 5 4546
subst 4522 4523 77 4541 4547
* 4517 1
* 1 4517
= 4549 4550
spec 66 18 406
spec 4551 1 4552
subst 4519 4520 77 4548 4553
gen 4554
gen 4555
gen 4556
mp 81 4516 4557
intro 4558
* 17 3571
* 17 185
+ 69 4561
= 4560 4562
imp 72 4563
all 4564
* 5 3064
+ 59 4439
= 4566 4567
ind 72
* 17 3016
= 4570 1
= 69 1
+ 59 0
+ 69 0
= 4574 4487
refl 4573
law 4576
subst 4575 0 4439 4454 4577
= 1 4574
add0 59
law 4580
subst 4579 4573 59 4581 4577
subst 4572 4573 4567 4578 4582
= 4570 70
refl 4566
law 4585
subst 4584 3064 1 3068 4586
subst 4571 59 4567 4583 4587
mp 4568 4569 4588
* 112 3585
= 4590 1
* 17 9
s 18
* 112 4593
= 4594 1
+ 68 17
* 112 18
+ 4597 112
= 4598 1
+ 71 17
+ 4460 148
+ 4601 112
= 4602 1
+ 70 17
+ 69 4604
+ 148 112
+ 4460 4606
+ 4460 1
= 4607 4608
* 112 6
= 1 4610
mulS 17 1
law 4612
refl 4561
law 4614
subst 4611 4561 4604 4613 4615
refl 4605
law 4617
subst 4609 4604 4561 4616 4618
+ 4601 1
+ 4460 4528
= 4620 4621
* 127 112
+ 4623 5
+ 4624 1
+ 4623 8
= 4625 4626
all 4627
spec 23 69 406
spec 4628 70 4629
spec 4622 17 4630
subst 4603 4605 4562 4619 4631
= 4598 2608
refl 4596
law 4634
subst 4633 68 71 406 4635
subst 4599 4600 4562 4632 4636
mulS 17 8
law 4638
subst 4595 4596 4562 4637 4639
= 4590 3953
addS 5 1
law 4642
refl 4560
law 4644
subst 4641 3571 9 4643 4645
subst 4591 4592 4562 4640 4646
intro 4647
gen 4648
mp 4565 4589 4649
gen 4650
gen 4651
mp 75 4559 4652
intro 4653
* 185 5
= 4426 4655
imp 65 4656
all 4657
= 4432 48
ind 65
= 4439 1
* 0 5
= 1 4662
spec 49 1 406
refl 48
law 4665
subst 4663 48 0 4664 4666
subst 4661 0 48 4667 4444
mp 4659 4660 4668
= 4476 1
= 4473 1
+ 64 5
* 6 17
= 1 4673
spec 62 1 406
spec 61 5 4675
refl 4655
law 4677
subst 4674 4655 4672 4676 4678
= 4473 42
refl 4471
law 4681
subst 4680 59 64 406 4682
subst 4671 4672 4655 4679 4683
subst 4670 4471 4655 4684 4479
intro 4685
gen 4686
mp 4658 4669 4687
gen 4688
mp 67 4654 4689
intro 4690
* 6 185
+ 4426 185
= 4692 4693
imp 61 4694
all 4695
* 185 0
+ 4432 0
= 4697 4698
ind 61
* 6 0
= 4701 1
+ 4439 0
= 1 4703
add0 4432
law 4705
refl 4698
law 4707
subst 4704 4698 4432 4706 4708
subst 4438 4432 4698 4709 4447
mul0 185
law 4711
subst 4702 0 4698 4710 4712
mp 4699 4700 4713
* 168 6
= 4715 1
+ 58 6
* 168 5
+ 4718 168
= 4719 1
+ 60 6
+ 69 5
+ 4722 168
= 4723 1
+ 60 5
s 4725
+ 4722 17
s 4727
= 4728 1
+ 4471 1
s 4730
+ 4473 5
s 4732
= 4733 1
+ 4471 185
+ 4473 6
= 4736 3573
refl 4735
law 4738
subst 4737 4471 4426 4482 4739
= 1 4736
addS 4471 1
law 4742
subst 4741 4735 4731 4743 4739
subst 4734 4735 4693 4740 4744
= 4728 185
+ 4722 1
+ 4487 5
= 4747 4748
+ 4460 5
+ 4750 1
+ 4608 5
= 4751 4752
all 4753
spec 29 59 406
spec 4754 1 4755
spec 4749 5 4756
refl 4726
law 4758
subst 4746 4725 4730 4757 4759
subst 4729 4731 4693 4745 4760
addS 60 5
law 4762
subst 4724 4726 4693 4761 4763
= 4719 3577
refl 4717
law 4766
subst 4765 58 60 406 4767
subst 4720 4721 4693 4764 4768
mulS 6 1
law 4770
subst 4716 4717 4693 4769 4771
intro 4772
gen 4773
mp 4696 4714 4774
gen 4775
mp 63 4691 4776
intro 4777
* 51 185
= 4779 185
imp 56 4780
all 4781
* 51 0
= 4783 0
ind 56
mul0 51
law 4786
mp 4784 4785 4787
* 51 6
= 4789 1
+ 55 51
* 51 5
+ 4792 51
= 4793 1
+ 55 0
s 4795
+ 4792 0
s 4797
= 4798 1
s 55
s 4792
= 4801 185
refl 4800
law 4803
subst 4802 55 1 406 4804
= 4798 185
add0 55
law 4807
refl 4796
law 4809
subst 4806 4795 55 4808 4810
subst 4799 4800 185 4805 4811
addS 55 0
law 4813
subst 4794 4796 185 4812 4814
mulS 51 1
law 4816
subst 4790 4791 185 4815 4817
intro 4818
gen 4819
mp 4782 4788 4820
mp 57 4778 4821
intro 4822
* 5 51
= 4824 1
+ 4432 1
+ 4439 5
= 4827 1
= 4827 13
refl 4826
law 4830
subst 4829 4432 0 4444 4831
subst 4828 2 1 4412 4832
mulS 1 0
law 4834
subst 4825 4826 1 4833 4835
gen 4836
mp 54 4823 4837
intro 4838
* 0 185
= 4840 0
imp 49 4841
all 4842
* 0 0
= 4844 0
ind 49
mul0 0
law 4847
mp 4845 4846 4848
* 0 6
= 4850 1
+ 48 0
+ 4662 0
= 4853 1
add0 48
law 4855
subst 4854 48 0 406 4856
mulS 0 1
law 4858
subst 4851 4852 0 4857 4859
intro 4860
gen 4861
mp 4843 4849 4862
mp 50 4839 4863
intro 4864
= 113 25
= 112 17
imp 4866 4867
= 128 8
= 127 5
imp 4869 4870
all 4871
spec 40 17 406
spec 4872 5 4873
spec 4868 1 4874
= 135 1
= 3649 1
spec 14 5 3058
subst 4877 13 8 4878 406
subst 4876 42 8 4879 3270
mp 36 4875 4880
intro 4881
gen 4882
gen 4883
gen 4884
mp 47 4865 4885
intro 4886
= 3249 3571
imp 4888 37
imp 38 4889
all 4890
= 3016 3064
imp 4892 104
ind 38
subst 4392 3064 1 3068 406
subst 3228 3016 1 4895 3592
intro 4896
mp 4893 4894 4897
= 3645 9
inj 25 8
law 4900
subst 3258 3571 9 4643 406
= 1 3257
addS 17 1
law 4904
subst 4903 3249 3645 4905 3322
subst 3647 3249 9 4902 4906
mp 4899 4901 4907
mp 36 406 4908
intro 4909
intro 4910
gen 4911
mp 4891 4898 4912
gen 4913
gen 4914
mp 41 4887 4915
intro 4916
+ 112 18
= 4918 1
+ 4517 5
= 4920 1
+ 4215 1
+ 17 112
+ 4923 1
+ 17 113
= 4924 4925
spec 1073 17 1074
spec 4926 1 4927
= 4920 13
spec 3268 5 3269
refl 19
law 4931
subst 4929 18 4215 4930 4932
subst 4921 4922 31 4928 4933
= 1 4920
+ 4517 1
+ 112 25
= 4936 4937
= 2959 3312
all 4939
spec 23 17 406
spec 4940 5 4941
spec 4938 1 4942
subst 4935 19 20 4943 4932
subst 4919 19 31 4934 4944
gen 4945
gen 4946
gen 4947
mp 35 4917 4948
intro 4949
+ 17 13
+ 135 17
= 1 4952
spec 4940 1 4941
spec 1072 5 4954
refl 26
law 4956
subst 4953 26 4951 4955 4957
= 4918 113
refl 20
law 4960
subst 4959 8 13 3600 4961
subst 4919 4951 26 4958 4962
subst 4921 20 26 4963 4943
gen 4964
gen 4965
gen 4966
mp 30 4950 4967
intro 4968
+ 18 185
+ 17 3571
= 4970 4971
imp 21 4972
all 4973
+ 8 0
+ 5 3064
= 4975 4976
ind 21
+ 18 0
= 4979 1
= 18 25
= 1 3016
refl 3064
law 4983
subst 4982 3064 1 3068 4984
refl 8
law 4986
subst 4981 1 3064 4985 4987
add0 8
law 4989
subst 4980 8 4976 4988 4990
mp 4977 4978 4991
+ 4517 6
= 4993 1
s 19
s 4920
= 4996 1
s 20
s 4918
= 4999 1
+ 17 9
+ 112 4593
= 5002 113
= 1 3585
subst 5004 3571 9 4643 3621
refl 5001
law 5006
subst 5003 9 3571 5005 5007
= 1 5002
addS 17 8
law 5010
subst 5009 5001 4998 5011 5007
subst 5000 5001 4971 5008 5012
= 4996 185
refl 4995
law 5015
subst 5014 19 20 406 5016
subst 4997 4998 4971 5013 5017
addS 18 1
law 5019
subst 4994 4995 4971 5018 5020
intro 5021
gen 5022
mp 4974 4992 5023
gen 5024
gen 5025
mp 24 4969 5026
intro 5027
+ 185 5
= 3571 5029
imp 14 5030
all 5031
= 3064 2
ind 14
+ 0 5
= 1 5035
refl 2
law 5037
subst 5036 2 1 4412 5038
subst 4390 1 2 5039 3068
mp 5033 5034 5040
= 4593 1
s 13
+ 6 17
= 1 5044
spec 11 1 406
spec 10 5 5046
refl 5029
law 5048
subst 5045 5029 5043 5047 5049
= 4593 185
refl 9
law 5052
subst 5051 8 13 406 5053
subst 5042 5043 5029 5050 5054
subst 3586 9 5029 5055 4643
intro 5056
gen 5057
mp 5032 5041 5058
gen 5059
mp 16 5028 5060
intro 5061
+ 6 185
s 3571
= 5063 5064
imp 10 5065
all 5066
+ 185 0
= 5068 3065
ind 10
+ 6 0
= 5071 1
subst 3535 1 3064 4985 3560
add0 185
law 5074
subst 5072 185 3065 5073 5075
mp 5069 5070 5076
+ 168 6
= 5078 1
s 7
s 3587
= 5081 1
s 9
s 4593
= 5084 185
refl 5083
law 5086
subst 5085 9 3571 5005 5087
= 5081 185
refl 5080
law 5090
subst 5089 7 9 406 5091
subst 5082 5083 5064 5088 5092
addS 6 1
law 5094
subst 5079 5080 5064 5093 5095
intro 5096
gen 5097
mp 5067 5077 5098
gen 5099
mp 12 5062 5100
intro 5101
+ 0 185
= 5103 185
imp 3 5104
all 5105
+ 0 0
= 5107 0
ind 3
add0 0
law 5110
mp 5108 5109 5111
+ 0 6
= 5113 1
s 2
s 5035
= 5116 185
refl 5115
law 5118
subst 5117 2 1 406 5119
addS 0 1
law 5121
subst 5114 5115 185 5120 5122
intro 5123
gen 5124
mp 5106 5112 5125
mp 4 5102 5126"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → ((((((((n0 * n0) * n5) + (n0 * n4)) + n7) = (n1 * n2)) → ((((((n0 * n0) * n6) + (n0 * n4)) + n8) = (n1 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, (((n3 + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((((n0 * n0) * n2) + n4) = ((n1 * n3) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ n0))) ∧ ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) ∧ ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ ((((((n0 * n0) * n5) + (n0 * n4)) + n7) = (n1 * n2)) ∧ (((((n0 * n0) * n6) + (n0 * n4)) + n8) = (n1 * n3))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ ((((n0 * n0) * n2) + n4) = ((n1 * n3) + n5)))))))))))))) :=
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
