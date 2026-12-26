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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n4
= 12 13
imp 14 6
all 15
imp 16 6
v n6
= 12 18
imp 19 6
all 20
imp 21 6
v n5
* 23 23
* 24 10
v n2
* 23 26
+ 25 27
+ 28 2
* 13 4
= 29 30
imp 31 6
imp 22 32
imp 33 6
imp 34 6
all 35
imp 36 6
imp 37 6
all 38
imp 39 6
imp 40 6
imp 17 41
imp 42 6
imp 43 6
all 44
imp 45 6
imp 9 46
all 47
all 48
all 49"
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
* 51 1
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 5 1
= 25 5
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 1
= 105 17
imp 106 86
all 107
imp 108 86
= 105 5
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 104
imp 121 86
all 122
imp 123 86
* 119 17
+ 125 1
* 104 5
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
s 17
+ 138 1
= 139 6
imp 140 86
all 141
imp 142 86
imp 100 143
all 144
all 145
= 7 5
imp 147 86
all 148
imp 149 86
imp 150 86
all 151
= 139 5
imp 153 86
all 154
imp 155 86
imp 96 86
imp 156 157
all 158
all 159
= 1 0
imp 161 86
s 1
= 5 163
imp 164 86
all 165
imp 166 86
imp 162 167
all 168
imp 100 86
= 8 17
imp 171 86
all 172
imp 173 86
imp 170 174
all 175
all 176
imp 157 156
imp 100 178
all 179
all 180
+ 51 1
= 182 5
imp 183 86
all 184
imp 185 86
imp 186 167
all 187
= 182 6
imp 189 86
all 190
imp 191 86
all 192
s 104
= 7 194
imp 195 86
all 196
imp 197 86
* 194 1
+ 199 5
= 200 17
imp 201 86
all 202
imp 203 86
imp 204 86
imp 198 205
imp 206 86
imp 207 86
all 208
imp 209 86
all 210
all 211
= 7 104
imp 213 86
all 214
imp 215 86
+ 66 1
= 217 104
imp 218 86
imp 216 219
imp 220 86
imp 221 86
all 222
imp 223 86
imp 224 86
all 225
imp 226 86
imp 186 227
all 228
all 229
= 182 17
imp 231 86
all 232
imp 233 86
= 182 66
imp 235 86
all 236
imp 237 86
imp 186 238
imp 234 239
all 240
all 241
= 7 17
imp 243 86
all 244
imp 245 86
imp 170 246
all 247
all 248
v n5
* 250 250
= 7 251
imp 252 86
all 253
imp 254 86
* 119 119
* 256 5
+ 257 1
* 104 17
= 258 259
imp 260 86
imp 255 261
imp 262 86
imp 263 86
all 264
imp 265 86
imp 266 86
all 267
* 104 104
= 182 269
imp 270 86
all 271
imp 272 86
* 119 104
= 217 274
imp 275 86
imp 216 276
imp 277 86
imp 278 86
all 279
imp 280 86
imp 281 86
all 282
imp 283 86
imp 186 284
* 17 17
hyp
spec 229 56 287
spec 285 286 288
= 182 104
imp 290 86
all 291
imp 292 86
= 182 119
imp 294 86
all 295
imp 296 86
* 119 5
= 182 298
imp 299 86
all 300
imp 301 86
imp 186 302
imp 297 303
spec 241 17 287
spec 304 17 305
mp 293 306 287
mp 293 307 287
mp 273 289 308
= 7 250
imp 310 86
all 311
imp 312 86
v n7
= 7 314
imp 315 86
all 316
imp 317 86
v n6
* 319 319
* 320 5
* 319 17
+ 321 322
+ 323 1
* 250 119
= 324 325
imp 326 86
imp 318 327
imp 328 86
imp 329 86
all 330
imp 331 86
imp 332 86
all 333
imp 334 86
imp 335 86
imp 313 336
imp 337 86
imp 338 86
all 339
imp 340 86
= 7 319
imp 342 86
all 343
imp 344 86
v n8
= 7 346
imp 347 86
all 348
imp 349 86
* 314 314
* 351 5
* 314 17
+ 352 353
+ 354 1
* 319 250
= 355 356
imp 357 86
imp 350 358
imp 359 86
imp 360 86
all 361
imp 362 86
imp 363 86
all 364
imp 365 86
imp 366 86
imp 345 367
imp 368 86
imp 369 86
all 370
imp 371 86
* 319 5
+ 373 1
= 374 17
imp 375 86
imp 318 376
imp 377 86
imp 378 86
all 379
imp 380 86
imp 381 86
all 382
= 182 250
imp 384 86
all 385
imp 386 86
spec 229 1 287
spec 228 119 388
mp 387 389 287
v n9
= 7 391
imp 392 86
all 393
imp 394 86
* 346 346
* 396 5
* 346 17
+ 397 398
+ 399 1
* 314 319
= 400 401
imp 402 86
imp 395 403
imp 404 86
imp 405 86
all 406
imp 407 86
imp 408 86
all 409
imp 410 86
imp 411 86
imp 318 412
imp 413 86
imp 414 86
all 415
imp 416 86
v n10
= 7 418
imp 419 86
all 420
imp 421 86
* 391 391
* 423 5
* 391 17
+ 424 425
+ 426 1
* 346 314
= 427 428
imp 429 86
imp 422 430
imp 431 86
imp 432 86
all 433
imp 434 86
imp 435 86
all 436
imp 437 86
imp 438 86
imp 350 439
imp 440 86
imp 441 86
all 442
imp 443 86
= 139 314
imp 445 86
all 446
imp 447 86
* 346 104
+ 397 449
+ 450 1
= 451 401
imp 452 86
imp 395 453
imp 454 86
imp 455 86
all 456
imp 457 86
imp 458 86
all 459
imp 460 86
imp 461 86
imp 448 462
imp 463 86
spec 442 5 287
+ 314 1
= 466 17
imp 467 86
all 468
imp 469 86
imp 470 86
+ 346 1
= 472 5
imp 473 86
all 474
imp 475 86
imp 476 86
imp 477 350
spec 248 319 287
spec 478 5 479
+ 194 1
= 481 104
imp 482 86
all 483
imp 484 86
spec 151 17 287
+ 351 1
= 487 104
imp 488 86
all 489
imp 490 86
= 481 351
imp 492 86
all 493
imp 494 86
s 119
+ 496 1
= 497 396
imp 498 86
all 499
imp 500 86
+ 396 1
= 502 5
imp 503 86
all 504
imp 505 86
= 497 5
imp 507 86
all 508
imp 509 86
imp 506 510
imp 501 511
s 250
+ 513 1
= 514 17
imp 515 86
all 516
imp 517 86
= 514 5
imp 519 86
all 520
imp 521 86
imp 100 522
imp 518 523
all 524
spec 117 138 287
spec 525 320 526
spec 512 17 527
mp 495 528 287
+ 353 1
= 530 104
imp 531 86
all 532
imp 533 86
= 487 353
imp 535 86
all 536
imp 537 86
= 502 449
imp 539 86
all 540
imp 541 86
+ 449 1
= 543 5
imp 544 86
all 545
imp 546 86
imp 547 506
imp 542 548
+ 423 1
= 550 17
imp 551 86
all 552
imp 553 86
= 550 5
imp 555 86
all 556
imp 557 86
imp 100 558
imp 554 559
all 560
spec 117 320 287
spec 561 373 562
spec 549 17 563
= 466 314
imp 565 86
all 566
imp 567 86
= 472 346
imp 569 86
all 570
imp 571 86
* 346 5
= 502 573
imp 574 86
all 575
imp 576 86
imp 476 577
imp 572 578
+ 391 1
= 580 391
imp 581 86
all 582
imp 583 86
+ 425 1
* 391 5
= 585 586
imp 587 86
all 588
imp 589 86
imp 100 590
imp 584 591
all 592
+ 418 1
= 594 104
imp 595 86
all 596
imp 597 86
* 418 17
+ 599 1
= 600 127
imp 601 86
all 602
imp 603 86
imp 100 604
imp 598 605
all 606
all 607
spec 136 319 287
spec 608 319 609
spec 593 319 610
spec 579 5 611
spec 89 319 287
mp 568 612 613
mp 470 614 287
mp 538 564 615
spec 532 1 287
mp 375 617 287
intro 618
mp 534 616 619
mp 491 529 620
mp 485 486 621
intro 622
mp 471 480 623
mp 448 287 624
* 351 119
+ 626 353
+ 627 1
= 628 356
imp 629 86
imp 350 630
imp 631 86
imp 632 86
all 633
imp 634 86
spec 459 104 287
* 320 104
+ 637 373
+ 638 1
= 639 325
imp 640 86
imp 318 641
imp 642 86
spec 633 1 287
mp 318 287 287
+ 627 5
= 646 1
+ 637 374
+ 353 5
+ 626 649
= 650 1
+ 637 17
+ 626 1
= 650 653
refl 648
law 655
subst 654 374 17 287 656
subst 651 652 325 287 657
* 5 319
* 104 320
+ 659 660
+ 1 661
= 1 650
+ 1 659
+ 660 664
* 119 351
* 17 314
+ 5 667
+ 666 668
= 669 1
+ 660 659
+ 1 671
+ 666 667
+ 5 673
= 674 8
+ 666 1
+ 1 666
= 676 677
spec 15 660 287
spec 678 659 679
refl 672
law 681
subst 675 671 661 680 682
+ 666 8
+ 5 676
= 684 685
* 250 396
+ 687 8
+ 687 1
+ 5 689
= 688 690
all 691
spec 34 660 287
spec 692 1 693
spec 686 659 694
subst 670 672 662 683 695
+ 660 374
+ 666 649
= 698 676
= 649 1
+ 659 1
+ 667 1
+ 1 667
= 702 703
spec 15 659 287
spec 704 1 705
= 649 13
* 314 1
* 1 314
= 708 709
spec 63 319 287
spec 710 5 711
refl 374
law 713
subst 707 373 659 712 714
subst 700 701 664 706 715
refl 697
law 717
subst 699 374 664 716 718
+ 1 649
= 650 720
= 626 1
* 104 319
* 319 723
* 119 314
* 314 725
= 726 1
* 723 319
* 725 1
* 119 708
= 729 730
* 250 5
* 732 1
* 250 56
= 733 734
all 735
spec 83 104 287
spec 736 319 737
spec 731 319 738
* 319 104
* 740 319
* 314 119
* 742 314
= 743 709
spec 710 104 711
refl 741
law 746
subst 744 740 723 745 747
= 1 743
* 742 1
* 119 1
* 314 751
= 750 752
* 573 1
* 346 56
= 754 755
all 756
spec 83 319 287
spec 757 104 758
spec 753 319 759
subst 749 741 724 760 747
subst 727 741 728 748 761
subst 727 728 660 739 762
* 319 740
* 314 742
= 765 708
refl 764
law 767
subst 766 740 723 745 768
* 351 1
* 314 708
= 770 771
spec 757 319 758
spec 772 104 773
subst 722 764 724 769 774
subst 722 724 660 763 775
subst 721 637 660 776 656
subst 651 697 665 719 777
subst 651 665 662 696 778
subst 663 648 662 779 656
+ 661 1
+ 667 666
+ 782 5
= 783 1
+ 1 660
+ 659 785
+ 667 8
+ 5 702
= 787 788
* 104 346
+ 790 8
+ 790 1
+ 5 792
= 791 793
all 794
spec 34 659 287
spec 795 1 796
spec 789 660 797
+ 660 1
+ 659 799
+ 666 5
+ 667 801
= 802 702
spec 678 1 679
refl 800
law 805
subst 803 799 785 804 806
+ 782 1
+ 667 676
= 808 809
+ 790 5
+ 811 1
= 812 791
all 813
spec 23 659 287
spec 814 660 815
spec 810 1 816
subst 784 800 786 807 817
subst 784 786 662 798 818
= 646 13
= 627 1
+ 660 373
+ 666 353
= 823 676
refl 822
law 825
subst 824 373 659 712 826
+ 1 353
= 627 828
refl 638
law 830
subst 829 637 660 776 831
subst 821 822 671 827 832
subst 821 671 661 680 833
refl 639
law 835
subst 820 638 661 834 836
subst 647 781 662 819 837
subst 647 662 648 780 838
subst 647 648 325 658 839
mp 640 645 840
intro 841
mp 643 644 842
intro 843
mp 635 636 844
intro 845
mp 461 625 846
intro 847
mp 464 465 848
intro 849
intro 850
mp 375 287 287
intro 852
intro 853
mp 377 287 854
intro 855
dne 856
mp 375 851 857
intro 858
intro 645
intro 860
mp 377 287 861
intro 862
dne 863
mp 318 859 864
intro 865
mp 378 866 287
mp 444 287 867
intro 868
gen 869
mp 380 287 870
intro 871
dne 872
mp 417 287 873
intro 874
gen 875
mp 383 390 876
intro 877
dne 878
intro 879
mp 260 287 287
intro 881
intro 882
mp 262 287 883
intro 884
dne 885
mp 260 880 886
intro 887
mp 255 287 287
intro 889
intro 890
mp 262 287 891
intro 892
dne 893
mp 255 888 894
intro 895
mp 263 896 287
mp 372 287 897
intro 898
gen 899
mp 265 287 900
intro 901
dne 902
mp 341 287 903
intro 904
gen 905
mp 268 309 906
intro 907
dne 908
intro 909
gen 910
gen 911
gen 912
intro 913
= 1 5
imp 915 86
spec 180 1 287
spec 179 5 917
imp 113 86
= 8 104
imp 920 86
all 921
imp 922 86
imp 919 923
spec 176 5 287
spec 924 1 925
mp 170 926 287
mp 174 918 927
= 17 1
imp 929 113
spec 102 5 287
spec 930 1 931
refl 1
law 933
subst 915 1 5 287 934
mp 96 932 935
mp 100 287 936
intro 937
mp 916 928 938
intro 939
gen 940
gen 941
mp 249 914 942
intro 943
* 51 51
+ 945 1
= 946 66
imp 947 86
all 948
imp 949 86
= 182 945
imp 951 86
all 952
imp 953 86
= 946 5
imp 955 86
all 956
imp 957 86
imp 958 186
imp 954 959
imp 100 186
imp 234 961
all 962
spec 117 51 287
spec 963 945 964
spec 960 56 965
= 51 945
= 51 1
imp 968 186
spec 102 51 287
spec 969 945 970
= 1 945
spec 53 51 287
refl 945
law 974
subst 972 945 51 973 975
mp 967 971 976
mp 954 966 977
= 946 127
imp 979 86
all 980
imp 981 86
imp 186 982
imp 293 983
* 51 17
+ 985 1
= 986 298
imp 987 86
all 988
imp 989 86
imp 100 990
imp 297 991
all 992
= 986 127
imp 994 86
all 995
imp 996 86
imp 100 997
imp 293 998
all 999
all 1000
spec 136 51 287
spec 1001 5 1002
spec 993 51 1003
spec 984 1 1004
mp 234 1005 287
mp 186 1006 287
mp 950 978 1007
intro 1008
intro 1009
gen 1010
gen 1011
mp 242 944 1012
intro 1013
spec 187 1 287
mp 186 1015 287
= 7 119
imp 1017 86
all 1018
imp 1019 86
+ 127 1
= 1021 119
imp 1022 86
imp 1020 1023
imp 1024 86
imp 1025 86
all 1026
imp 1027 86
imp 1028 86
all 1029
imp 1030 86
= 217 250
imp 1032 86
imp 216 1033
imp 1034 86
imp 1035 86
all 1036
imp 1037 86
imp 1038 86
all 1039
imp 1040 86
= 1 17
refl 5
law 1043
subst 1042 5 163 287 1044
= 7 138
imp 1046 86
all 1047
imp 1048 86
* 138 1
+ 1050 5
= 1051 119
imp 1052 86
all 1053
imp 1054 86
imp 1055 86
imp 1049 1056
imp 1057 86
imp 1058 86
all 1059
spec 211 1 287
spec 210 17 1061
= 7 496
imp 1063 86
all 1064
imp 1065 86
* 194 5
+ 1067 1
= 1068 250
imp 1069 86
imp 1066 1070
imp 1071 86
imp 1072 86
all 1073
imp 1074 86
imp 1075 86
all 1076
imp 1077 86
= 7 513
imp 1079 86
all 1080
imp 1081 86
* 496 5
+ 1083 1
= 1084 319
imp 1085 86
imp 1082 1086
imp 1087 86
imp 1088 86
all 1089
imp 1090 86
imp 1091 86
all 1092
imp 1093 86
spec 1092 1 287
= 139 194
imp 1096 86
all 1097
imp 1098 86
imp 1099 1053
imp 1100 86
spec 1073 5 287
mp 1099 287 287
mp 1052 1103 287
intro 1104
mp 1101 1102 1105
intro 1106
mp 1075 1095 1107
intro 1108
mp 1094 287 1109
intro 1110
gen 1111
mp 1054 287 1112
intro 1113
dne 1114
intro 1115
mp 1055 287 287
intro 1117
intro 1118
mp 1057 287 1119
intro 1120
dne 1121
mp 1055 1116 1122
intro 1123
mp 1049 287 287
intro 1125
intro 1126
mp 1057 287 1127
intro 1128
dne 1129
mp 1049 1124 1130
intro 1131
mp 1058 1132 287
mp 1078 287 1133
intro 1134
gen 1135
mp 1060 1062 1136
intro 1137
dne 1138
subst 1041 163 5 1045 1139
mp 1031 287 1140
intro 1141
gen 1142
mp 166 1016 1143
intro 1144
dne 1145
intro 1146
gen 1147
gen 1148
mp 230 1014 1149
intro 1150
= 200 138
imp 1152 86
all 1153
imp 1154 86
imp 1155 86
imp 198 1156
imp 1157 86
imp 1158 86
all 1159
imp 1160 86
imp 210 1161
all 1162
= 1051 0
imp 1164 86
all 1165
imp 1166 86
imp 1167 86
imp 1049 1168
imp 1169 86
imp 1170 86
all 1171
imp 1172 86
ind 210
+ 55 0
= 1175 0
imp 1176 86
all 1177
imp 1178 86
imp 1179 86
imp 192 1180
imp 1181 86
spec 1171 0 287
spec 192 1 287
mp 192 287 1184
* 163 0
+ 1186 0
= 1187 0
spec 1177 0 287
* 6 0
+ 1190 0
= 1191 1
mul0 163
law 1193
add0 1186
law 1195
subst 1192 1186 0 1194 1196
mp 1188 1189 1197
intro 1198
mp 1179 1185 1199
intro 1200
mp 1182 1183 1201
intro 1202
mp 1173 1174 1203
* 496 1
+ 1205 5
= 1206 194
imp 1207 86
all 1208
imp 1209 86
imp 1210 86
imp 1066 1211
imp 1212 86
imp 1213 86
all 1214
imp 1215 86
mp 204 287 287
intro 1217
intro 1218
mp 206 287 1219
intro 1220
dne 1221
* 513 1
+ 1223 5
= 1224 496
imp 1225 86
all 1226
imp 1227 86
imp 1228 86
imp 1082 1229
imp 1230 86
imp 1231 86
all 1232
imp 1233 86
= 6 194
imp 1235 86
s 138
+ 1237 1
= 1238 496
imp 1239 86
all 1240
imp 1241 86
+ 1205 138
= 1243 194
imp 1244 86
all 1245
imp 1246 86
imp 1247 86
imp 1242 1248
imp 1249 86
spec 1232 6 287
= 139 496
imp 1252 86
all 1253
imp 1254 86
= 481 5
imp 1256 86
all 1257
imp 1258 86
= 138 1
imp 1260 86
s 194
+ 1262 1
= 1263 5
imp 1264 86
all 1265
imp 1266 86
imp 1261 1267
imp 1259 1268
spec 180 6 287
spec 1269 194 1270
mp 1255 1271 287
mp 1236 1272 287
mp 1242 287 1273
+ 199 6
= 1275 138
spec 1245 1 287
+ 1083 138
= 1278 1
s 200
+ 1083 17
s 1281
= 1282 163
refl 1280
law 1284
subst 1283 200 17 287 1285
addS 199 5
law 1287
subst 1279 1280 138 1286 1288
mp 1276 1277 1289
intro 1290
mp 1247 1274 1291
intro 1292
mp 1250 1251 1293
intro 1294
mp 1234 287 1295
intro 1296
= 182 496
imp 1298 86
all 1299
imp 1300 86
+ 1205 0
= 1302 194
imp 1303 86
all 1304
imp 1305 86
imp 1306 86
imp 1301 1307
imp 1308 86
spec 1232 0 287
spec 192 104 287
mp 1301 287 1311
* 194 163
+ 1313 0
= 1314 138
spec 1304 163 287
* 496 6
+ 1317 0
= 1318 1
+ 199 194
+ 1083 496
= 1321 1
+ 61 1
+ 61 138
= 1323 1324
= 1 496
= 1 138
refl 6
law 1328
subst 1327 6 194 287 1329
refl 194
law 1331
subst 1326 194 6 1330 1332
+ 55 6
refl 1334
law 1335
subst 1325 6 194 1333 1336
subst 1322 1275 138 1289 1337
mulS 194 1
law 1339
add0 1313
law 1341
subst 1319 1313 1320 1340 1342
subst 1319 1320 138 1338 1343
mp 1315 1316 1344
intro 1345
mp 1306 1312 1346
intro 1347
mp 1309 1310 1348
intro 1349
mp 1234 287 1350
intro 1351
mp 1236 1297 1352
intro 1353
dne 1354
mp 1234 287 1355
intro 1356
gen 1357
mp 203 1222 1358
intro 1359
dne 1360
intro 1361
mp 198 287 287
intro 1363
intro 1364
mp 206 287 1365
intro 1366
dne 1367
mp 198 1362 1368
mp 1216 287 1369
intro 1370
gen 1371
mp 209 287 1372
intro 1373
dne 1374
intro 1375
gen 1376
mp 1163 1204 1377
gen 1378
mp 212 1151 1379
intro 1380
imp 94 192
spec 145 0 287
spec 1382 1 1383
spec 94 1 287
mp 94 1384 1385
gen 1386
mp 193 1381 1387
intro 1388
spec 168 1 287
= 0 1
imp 1391 86
imp 186 1392
spec 159 0 287
spec 1393 1 1394
mp 186 1395 287
subst 915 1 0 287 934
mp 1391 1396 1397
intro 1398
mp 162 1390 1399
intro 1400
gen 1401
mp 188 1389 1402
intro 1403
= 481 17
imp 1405 86
all 1406
imp 1407 86
mp 162 1390 287
= 497 104
imp 1410 86
all 1411
imp 1412 86
spec 1411 1 287
+ 496 5
= 1415 1
+ 104 5
= 1 104
+ 119 17
= 1 1419
refl 1417
law 1421
subst 1420 1417 17 287 1422
refl 17
law 1424
subst 1418 17 1417 1423 1425
= 1415 120
+ 1 104
+ 51 1428
+ 104 163
+ 119 6
= 1 1431
= 1431 1
+ 104 182
+ 51 5
+ 119 1435
= 1436 1
+ 51 105
+ 119 5
+ 51 1439
= 1440 182
+ 1 119
= 120 1442
spec 15 104 287
spec 1443 1 1444
refl 1438
law 1446
subst 1441 105 1428 1445 1447
+ 119 182
+ 51 120
= 1449 1450
+ 250 8
+ 250 1
+ 5 1453
= 1452 1454
all 1455
spec 34 104 287
spec 1456 51 1457
spec 1451 1 1458
subst 1437 1438 1429 1448 1459
= 1431 120
= 6 1
+ 1 51
spec 15 1 287
spec 14 51 1464
+ 5 51
= 1 1466
= 1466 1
+ 1 0
s 1469
+ 5 0
s 1471
= 1472 163
add0 1
law 1474
refl 1470
law 1476
subst 1473 1469 1 1475 1477
addS 1 0
law 1479
subst 1468 1470 163 1478 1480
refl 1463
law 1482
subst 1467 1463 163 1481 1483
subst 1462 1463 182 1465 1484
refl 1430
law 1486
subst 1461 163 182 1485 1487
subst 1433 1434 1429 1460 1488
subst 1432 1430 1429 1489 1487
+ 51 104
+ 1491 1
+ 51 119
+ 1493 5
= 1494 1
+ 1493 1
= 1496 1450
+ 1435 1
+ 51 8
= 1498 1499
all 1500
spec 23 51 287
spec 1501 104 1502
spec 1497 1 1503
subst 1495 1438 1429 1448 1504
= 1415 13
= 496 1
+ 104 51
spec 1443 51 1444
+ 119 51
= 1 1510
= 1510 1
+ 104 0
s 1513
+ 119 0
s 1515
= 1516 163
add0 104
law 1518
refl 1514
law 1520
subst 1517 1513 104 1519 1521
addS 104 0
law 1523
subst 1512 1514 194 1522 1524
refl 1508
law 1526
subst 1511 1508 194 1525 1527
subst 1507 1508 1491 1509 1528
refl 481
law 1530
subst 1506 194 1491 1529 1531
subst 1416 1492 1429 1505 1532
subst 1416 1429 1430 1490 1533
subst 1427 163 5 1045 1534
subst 1416 1417 17 1426 1535
mp 1405 1414 1536
intro 1537
mp 1413 287 1538
intro 1539
gen 1540
mp 166 1409 1541
intro 1542
dne 1543
mp 1408 287 1544
intro 1545
= 104 1
= 104 105
= 1 1513
+ 17 0
add0 17
law 1551
refl 1550
law 1553
subst 1549 1550 17 1552 1554
subst 1548 0 1 1397 1555
subst 1547 25 5 287 1556
mp 37 287 1557
intro 1558
dne 1559
mp 1408 287 1560
intro 1561
mp 162 1546 1562
intro 1563
dne 1564
mp 1408 287 1565
intro 1566
gen 1567
mp 99 287 1568
intro 1569
dne 1570
intro 1571
intro 1572
gen 1573
gen 1574
mp 181 1404 1575
intro 1576
imp 156 86
= 8 138
imp 1579 86
all 1580
imp 1581 86
imp 1578 1582
all 1583
imp 176 1584
all 1585
imp 94 86
= 8 0
imp 1588 86
all 1589
imp 1590 86
imp 1587 1591
all 1592
ind 176
mp 94 287 1385
intro 1595
dne 1596
intro 1597
gen 1598
mp 1593 1594 1599
= 25 194
imp 1601 86
all 1602
imp 1603 86
= 8 496
imp 1605 86
all 1606
imp 1607 86
spec 145 1 287
spec 144 17 1609
= 120 5
imp 1611 86
all 1612
imp 1613 86
imp 1614 86
= 8 119
imp 1616 86
all 1617
imp 1618 86
imp 1615 1619
spec 1620 1 287
= 497 6
imp 1622 86
all 1623
imp 1624 86
imp 1614 1625
spec 145 17 287
spec 1626 1 1627
mp 113 1628 287
subst 510 163 5 1045 1629
mp 1408 287 1630
intro 1631
mp 919 1621 1632
mp 923 1610 1633
subst 1608 163 5 1045 1634
mp 1604 287 1635
intro 1636
gen 1637
mp 166 1409 1638
intro 1639
dne 1640
mp 1582 287 1641
intro 1642
= 8 194
imp 1644 86
all 1645
imp 1646 86
spec 94 6 287
subst 1647 0 1 1397 1648
mp 1582 287 1649
intro 1650
mp 162 1643 1651
intro 1652
dne 1653
intro 1654
gen 1655
intro 1656
gen 1657
mp 1586 1600 1658
mp 177 1577 1659
intro 1660
= 163 0
imp 1662 86
= 6 163
imp 1664 86
all 1665
imp 1666 86
imp 1663 1667
imp 168 1668
all 1669
= 0 0
imp 1671 86
= 0 163
imp 1673 86
all 1674
imp 1675 86
imp 1672 1676
ind 168
refl 0
law 1679
mp 1671 287 1680
intro 1681
dne 1682
intro 1683
mp 1677 1678 1684
= 163 163
spec 1665 1 287
refl 163
law 1688
mp 1686 1687 1689
intro 1690
intro 1691
intro 1692
gen 1693
mp 1670 1685 1694
mp 169 1661 1695
intro 1696
= 139 17
imp 1698 86
all 1699
imp 1700 86
spec 151 5 287
imp 100 1259
imp 1408 1703
= 497 17
imp 1705 86
all 1706
imp 1707 86
imp 100 510
imp 1708 1709
all 1710
spec 117 6 287
spec 1711 1 1712
spec 1704 5 1713
mp 156 1714 287
spec 102 1 287
spec 101 5 1716
subst 1042 5 1 287 1044
mp 915 1717 1718
mp 174 1715 1719
mp 1701 1702 1720
intro 1721
intro 1722
gen 1723
gen 1724
mp 160 1697 1725
intro 1726
nz 1
law 1728
+ 5 163
= 1730 1471
+ 1 6
= 1732 1469
= 6 0
imp 1733 1734
+ 1 138
= 1736 13
= 138 5
imp 1737 1738
all 1739
spec 46 163 287
spec 1740 0 1741
spec 1735 5 1742
+ 17 6
= 1744 1
+ 138 5
= 1746 1
= 1 1550
add0 5
law 1749
refl 1471
law 1751
subst 1748 1471 5 1750 1752
subst 1747 5 1471 1753 287
+ 51 13
= 1 1746
+ 51 17
+ 1757 5
= 1758 1
+ 51 18
= 1760 182
= 25 42
spec 15 5 287
spec 1762 1 1763
refl 1499
law 1765
subst 1761 8 13 1764 1766
+ 1757 1
+ 51 25
= 1768 1769
spec 1501 5 1502
spec 1770 1 1771
subst 1759 1499 1755 1767 1772
= 1746 13
spec 1762 51 1763
+ 17 51
= 1 1776
= 1776 1
s 1550
= 1779 163
refl 1472
law 1781
subst 1780 1471 5 1750 1782
addS 5 0
law 1784
subst 1778 1472 6 1783 1785
refl 1466
law 1787
subst 1777 1466 6 1786 1788
subst 1260 1466 1435 1775 1789
refl 7
law 1791
subst 1774 6 1435 1790 1792
subst 1747 1498 1755 1773 1793
subst 1756 7 1755 1794 1792
+ 5 182
+ 17 1435
= 1797 1
+ 17 182
= 1799 1769
+ 104 8
+ 5 105
= 1801 1802
all 1803
spec 34 5 287
spec 1804 51 1805
spec 1800 1 1806
subst 1798 1499 1755 1767 1807
= 1744 25
refl 1730
law 1810
subst 1809 163 182 1485 1811
subst 1745 1796 1755 1808 1812
subst 1745 1755 7 1795 1813
subst 1745 7 1471 1754 1814
mp 1731 1743 1815
mp 1662 1729 1816
mp 86 287 1817
intro 1818
gen 1819
mp 149 287 1820
intro 1821
dne 1822
intro 1823
gen 1824
mp 152 1727 1825
intro 1826
= 481 138
imp 1828 86
all 1829
imp 1830 86
spec 1829 1 287
+ 194 5
= 1833 163
= 1 1417
refl 25
law 1836
subst 1835 25 5 287 1837
subst 1042 5 25 1838 1044
= 1833 1
+ 51 42
s 25
s 1417
= 1 1843
= 1843 1
+ 42 51
+ 5 104
+ 1847 51
= 1848 1
+ 1 1757
= 1796 1499
spec 34 1 287
spec 33 51 1852
spec 1851 17 1853
+ 1 1776
+ 5 1508
= 1856 8
= 105 1428
spec 15 17 287
spec 1858 51 1859
refl 1855
law 1861
subst 1857 1776 1757 1860 1862
+ 1847 1
= 1864 1802
spec 23 1 287
spec 22 17 1866
spec 1865 51 1867
subst 1849 1855 1850 1863 1868
subst 1849 1850 1841 1854 1869
s 42
= 1 1848
+ 42 0
s 1873
+ 1847 0
s 1875
= 1876 163
add0 42
law 1878
refl 1874
law 1880
subst 1877 1873 42 1879 1881
addS 42 0
law 1883
subst 1849 1874 1871 1882 1884
refl 1846
law 1886
subst 1872 1846 1871 1885 1887
= 1843 163
spec 1858 1 1859
refl 1842
law 1891
subst 1889 25 42 1890 1892
subst 1845 1871 1846 1888 1893
subst 1845 1846 1841 1870 1894
subst 1844 1842 1841 1895 1892
+ 1491 5
= 1897 1
+ 51 1417
= 1899 182
refl 1769
law 1901
subst 1900 25 42 1890 1902
= 1492 1438
spec 1501 17 1502
spec 1904 1 1905
subst 1898 1769 1841 1903 1906
= 1833 13
= 194 1
= 1 1508
= 1508 1
= 1514 163
refl 1779
law 1913
subst 1912 1550 17 1552 1914
addS 17 0
law 1916
subst 1911 1779 138 1915 1917
refl 1776
law 1919
subst 1910 1776 138 1918 1920
subst 1909 1776 1757 1860 1921
refl 139
law 1923
subst 1908 138 1757 1922 1924
subst 1840 1768 1841 1907 1925
subst 1840 1841 1842 1896 1926
subst 1834 25 5 1839 1927
mp 140 1832 1928
intro 1929
mp 1831 287 1930
intro 1931
gen 1932
mp 99 287 1933
intro 1934
dne 1935
intro 1936
gen 1937
gen 1938
mp 146 1827 1939
intro 1940
* 250 104
+ 1942 1
= 1943 125
imp 1944 86
all 1945
imp 1946 86
* 319 119
+ 1948 1
= 1949 1942
imp 1950 86
all 1951
imp 1952 86
* 5 104
+ 1954 751
+ 1942 1955
= 1956 125
spec 1951 1955 287
* 17 119
+ 1959 61
+ 1948 1960
* 1 104
= 1961 1962
+ 250 5
= 1 250
+ 319 17
= 1 1966
refl 1964
law 1968
subst 1967 1964 119 287 1969
refl 119
law 1971
subst 1965 119 1964 1970 1972
* 1966 5
+ 1959 1974
+ 1948 1975
* 1966 1
= 1976 1977
= 1 1439
refl 105
law 1980
subst 1979 105 17 287 1981
subst 1418 17 105 1982 1425
= 1976 1
* 1 250
* 104 250
+ 1954 1986
+ 1985 1987
+ 61 1988
* 1964 105
* 1966 1439
= 1 1991
= 1991 1
+ 5 250
* 1994 1428
+ 17 319
+ 5 119
* 1996 1997
= 1998 1
+ 61 1954
+ 1985 1986
+ 2000 2001
* 5 17
+ 2003 1959
* 119 319
+ 659 2005
+ 2004 2006
= 2007 1
+ 1954 2001
+ 61 2009
+ 1959 2006
+ 2003 2011
+ 2003 1
= 2012 2013
+ 1959 701
+ 1959 1
+ 659 2016
= 2015 2017
+ 1986 8
+ 1986 1
+ 5 2020
= 2019 2021
all 2022
spec 34 1954 287
spec 2023 1985 2024
spec 2018 1986 2025
refl 2010
law 2027
subst 2014 2009 1988 2026 2028
+ 2004 1
+ 2003 2016
= 2030 2031
* 17 104
+ 2033 5
+ 2034 1
+ 2033 8
= 2035 2036
all 2037
spec 23 61 287
spec 2038 1954 2039
spec 2032 2001 2040
subst 2008 2010 1989 2029 2041
* 5 1428
* 250 1428
+ 2043 2044
* 17 1997
* 319 1997
+ 2046 2047
= 2048 1
+ 2000 2044
+ 2004 2047
= 2051 2030
= 2047 1
* 250 1
+ 2054 1942
+ 373 1948
= 2056 1
+ 1985 1942
+ 659 1948
= 2059 701
* 319 1
* 1 319
= 2061 2062
spec 63 250 287
spec 2063 104 2064
refl 2058
law 2066
subst 2060 1942 1986 2065 2067
+ 1 1948
= 2056 2069
spec 2063 1 2064
refl 2055
law 2072
subst 2070 2054 1985 2071 2073
subst 2057 2058 2001 2068 2074
* 319 8
+ 373 2061
= 2076 2077
* 314 8
* 314 5
+ 2080 708
= 2079 2081
all 2082
spec 71 250 287
spec 2083 1 2084
spec 2078 104 2085
subst 2053 2055 2001 2075 2086
refl 2050
law 2088
subst 2052 2044 2001 2087 2089
+ 1 2047
= 2048 2091
= 2046 1
+ 56 1954
+ 66 1959
+ 1 1959
= 2095 2096
* 1 17
= 67 2098
spec 63 5 287
spec 2099 1 2100
refl 2094
law 2102
subst 2097 56 61 2101 2103
* 104 8
* 104 1
+ 127 2106
= 2105 2107
all 2108
spec 71 5 287
spec 2109 1 2110
spec 69 104 2111
subst 2093 2094 2000 2104 2112
refl 2045
law 2114
subst 2092 2043 2000 2113 2115
subst 2049 2050 2002 2090 2116
* 1996 1
+ 67 2061
= 2118 2119
* 1417 1
+ 2106 56
= 2121 2122
all 2123
spec 77 5 287
spec 2124 250 2125
spec 2120 1428 2126
subst 1999 2045 2002 2117 2127
subst 1999 2002 1989 2042 2128
* 1994 105
* 1996 1439
= 2131 2118
refl 2130
law 2133
subst 2132 105 1428 1445 2134
* 1 1439
= 1991 2136
+ 319 1
+ 1 319
= 2138 2139
spec 15 250 287
spec 2140 5 2141
refl 1990
law 2143
subst 2137 1964 1994 2142 2144
subst 1993 2130 1995 2135 2145
subst 1993 1995 1989 2129 2146
subst 1992 1990 1989 2147 2144
+ 1985 1954
+ 61 2149
+ 1986 2150
+ 659 1959
+ 2003 2152
+ 2005 2153
= 2154 1
+ 1986 2149
+ 61 2156
+ 2005 2152
+ 2003 2158
= 2159 2013
= 2158 1
+ 1986 1954
+ 1985 2162
+ 2005 1959
+ 659 2164
= 2165 701
+ 2005 1
+ 1 2005
= 2167 2168
spec 15 1986 287
spec 2169 1954 2170
refl 2163
law 2172
subst 2166 2162 1987 2171 2173
+ 2005 701
+ 659 2167
= 2175 2176
* 250 314
+ 2178 8
+ 2178 1
+ 5 2180
= 2179 2181
all 2182
spec 34 1986 287
spec 2183 1985 2184
spec 2177 1954 2185
subst 2161 2163 1988 2174 2186
refl 2157
law 2188
subst 2160 2156 1988 2187 2189
+ 2005 2013
+ 2003 2167
= 2191 2192
spec 2183 61 2184
spec 2193 2149 2194
subst 2155 2157 1989 2190 2195
* 1964 1
+ 1954 2197
+ 1986 2198
+ 2005 1975
= 2200 2167
= 1975 1
+ 61 1985
+ 1954 2203
+ 2003 659
+ 1959 2205
= 2206 1
+ 1954 1985
+ 61 2208
+ 1959 659
+ 2003 2210
= 2211 2013
= 2016 2096
spec 15 1954 287
spec 2213 1985 2214
refl 2209
law 2216
subst 2212 2208 2149 2215 2217
+ 1959 2013
= 2219 2031
spec 2023 61 2024
spec 2220 1985 2221
subst 2207 2209 2150 2218 2222
= 1975 2016
= 1974 1
* 1994 1
* 1996 5
= 2227 1
+ 56 2054
+ 66 373
= 2230 1
+ 61 2054
+ 2003 373
= 2233 2013
refl 2232
law 2235
subst 2234 2054 1985 2071 2236
+ 1 373
= 2230 2238
refl 2229
law 2240
subst 2239 56 61 2101 2241
subst 2231 2232 2203 2237 2242
spec 2120 1 2126
subst 2228 2229 2203 2243 2244
= 1974 61
refl 2197
law 2247
subst 2246 1964 1994 2142 2248
subst 2225 2226 2203 2245 2249
refl 2198
law 2251
subst 2224 2197 2203 2250 2252
subst 2202 2204 2150 2223 2253
refl 2199
law 2255
subst 2201 2198 2150 2254 2256
+ 1 1975
= 1976 2258
+ 1942 2198
refl 2260
law 2261
subst 2259 1942 1986 2065 2262
subst 1984 2199 2151 2257 2263
subst 1984 2151 1989 2196 2264
subst 1984 1989 1990 2148 2265
subst 1978 105 17 1983 2266
subst 1963 1964 119 1973 2267
mp 1957 1958 2268
intro 2269
mp 1953 287 2270
intro 2271
gen 2272
mp 108 287 2273
intro 2274
dne 2275
mp 1947 287 2276
intro 2277
gen 2278
mp 123 287 2279
intro 2280
dne 2281
intro 2282
intro 2283
gen 2284
gen 2285
gen 2286
gen 2287
mp 137 1941 2288
intro 2289
= 120 17
imp 2291 86
all 2292
imp 2293 86
= 1453 104
imp 2295 86
all 2296
imp 2297 86
+ 119 8
= 2299 17
spec 2296 8 287
+ 250 18
= 2302 1
= 2302 13
= 1 119
+ 250 17
= 1 2306
refl 1439
law 2308
subst 2307 1439 104 287 2309
refl 104
law 2311
subst 2305 104 1439 2310 2312
+ 1 1997
+ 1439 1
+ 2306 5
= 1 2316
= 2316 1
+ 1997 1
+ 17 250
+ 2320 5
= 2321 1
+ 5 1442
spec 1804 1 1805
spec 32 119 2324
+ 5 120
+ 17 1964
= 2327 25
+ 1 250
= 1453 2329
spec 15 119 287
spec 2330 1 2331
refl 2326
law 2333
subst 2328 120 1442 2332 2334
+ 2320 1
+ 17 1453
= 2336 2337
+ 1417 1
= 2339 1801
all 2340
spec 23 5 287
spec 2341 119 2342
spec 2338 1 2343
subst 2322 2326 2323 2335 2344
subst 2322 2323 2314 2325 2345
= 2316 13
spec 2330 5 2331
refl 2315
law 2349
subst 2347 1439 1997 2348 2350
subst 2318 2319 2314 2346 2351
subst 2317 2315 2314 2352 2350
+ 119 13
+ 5 17
+ 250 2355
= 2356 1
+ 1 1439
+ 5 2306
= 2359 8
refl 2358
law 2361
subst 2360 1439 1997 2348 2362
+ 319 8
+ 5 2138
= 2364 2365
all 2366
spec 34 119 287
spec 2367 1 2368
spec 1455 5 2369
subst 2357 2358 2314 2363 2370
= 2302 1453
refl 2299
law 2373
subst 2372 8 13 1764 2374
subst 2303 2354 2314 2371 2375
subst 2303 2314 2315 2353 2376
subst 2304 1439 104 2313 2377
subst 2303 105 17 1983 2378
mp 2300 2301 2379
intro 2380
mp 2298 287 2381
intro 2382
gen 2383
mp 108 287 2384
intro 2385
dne 2386
mp 2294 287 2387
intro 2388
gen 2389
mp 108 287 2390
intro 2391
dne 2392
intro 2393
intro 2394
gen 2395
gen 2396
gen 2397
mp 118 2290 2398
intro 2399
= 1471 1
spec 98 0 287
= 1550 1
subst 2403 5 1 287 1750
mp 2401 2402 2404
intro 2405
intro 2406
gen 2407
gen 2408
mp 103 2400 2409
intro 2410
spec 92 1 287
spec 3 1 287
mp 3 2412 2413
intro 2414
gen 2415
mp 95 2411 2416
intro 2417
= 1469 1
spec 87 0 287
mp 2419 2420 1475
intro 2421
gen 2422
mp 90 2418 2423
intro 2424
* 66 163
* 5 163
* 17 2427
= 2426 2428
imp 81 2429
all 2430
* 56 0
* 1 0
* 5 2433
= 2432 2434
ind 81
* 66 0
= 2437 1
* 5 0
* 17 0
= 2440 67
= 1 2439
mul0 1
law 2443
refl 2433
law 2445
subst 2442 2433 0 2444 2446
refl 2439
law 2448
subst 2441 0 2433 2447 2449
= 1 2440
mul0 5
law 2452
subst 2451 2439 0 2453 2449
subst 1391 2439 2434 2450 2454
mul0 56
law 2456
subst 2438 0 2434 2455 2457
mp 2435 2436 2458
* 259 6
= 2460 1
+ 79 66
* 259 5
+ 2463 259
= 2464 1
+ 80 66
* 104 66
+ 2467 259
= 2468 1
+ 56 5
* 17 2470
+ 66 17
* 104 2472
= 2473 2106
* 17 6
= 1 2475
mulS 5 1
law 2477
refl 2427
law 2479
subst 2476 2427 2470 2478 2480
refl 2471
law 2482
subst 2474 2470 2427 2481 2483
= 1 2473
* 104 217
+ 2467 2106
= 2486 2487
* 119 8
+ 298 751
= 2489 2490
all 2491
spec 71 17 287
spec 2492 56 2493
spec 2488 5 2494
subst 2485 2471 2466 2495 2483
subst 2469 2471 2428 2484 2496
+ 1 259
= 2464 2498
refl 2462
law 2500
subst 2499 79 80 287 2501
subst 2465 2466 2428 2497 2502
mulS 66 1
law 2504
subst 2461 2462 2428 2503 2505
intro 2506
gen 2507
mp 2431 2459 2508
gen 2509
gen 2510
mp 84 2425 2511
intro 2512
+ 104 17
* 2514 5
= 2515 1
* 1 18
* 5 2514
= 2518 1
+ 2098 61
+ 1954 2003
= 2521 1
+ 67 61
+ 127 2003
= 2524 1021
spec 63 1 287
spec 62 5 2526
refl 2523
law 2528
subst 2525 61 56 2527 2529
+ 1 2003
= 2521 2531
spec 62 17 2526
refl 2520
law 2534
subst 2532 2098 67 2533 2535
subst 2522 2523 74 2530 2536
* 5 105
+ 1954 56
= 2538 2539
spec 71 1 287
spec 70 17 2541
spec 2540 5 2542
subst 2519 2520 74 2537 2543
* 2514 1
* 1 2514
= 2545 2546
spec 63 18 287
spec 2547 1 2548
subst 2516 2517 74 2544 2549
gen 2550
gen 2551
gen 2552
mp 78 2513 2553
intro 2554
* 17 1730
* 17 163
+ 66 2557
= 2556 2558
imp 69 2559
all 2560
* 5 1469
+ 56 2439
= 2562 2563
ind 69
* 17 1471
= 2566 1
= 66 1
+ 56 0
+ 66 0
= 2570 217
refl 2569
law 2572
subst 2571 0 2439 2454 2573
= 1 2570
add0 56
law 2576
subst 2575 2569 56 2577 2573
subst 2568 2569 2563 2574 2578
= 2566 67
refl 2562
law 2581
subst 2580 1469 1 1475 2582
subst 2567 56 2563 2579 2583
mp 2564 2565 2584
* 104 1744
= 2586 1
* 17 9
s 18
* 104 2589
= 2590 1
+ 65 17
* 104 18
+ 2593 104
= 2594 1
+ 68 17
+ 259 127
+ 2597 104
= 2598 1
+ 67 17
+ 66 2600
+ 127 104
+ 259 2602
+ 259 1
= 2603 2604
* 104 6
= 1 2606
mulS 17 1
law 2608
refl 2557
law 2610
subst 2607 2557 2600 2609 2611
refl 2601
law 2613
subst 2605 2600 2557 2612 2614
+ 2597 1
+ 259 1021
= 2616 2617
+ 274 5
+ 2619 1
+ 274 8
= 2620 2621
all 2622
spec 23 66 287
spec 2623 67 2624
spec 2618 17 2625
subst 2599 2601 2558 2615 2626
= 2594 1428
refl 2592
law 2629
subst 2628 65 68 287 2630
subst 2595 2596 2558 2627 2631
mulS 17 8
law 2633
subst 2591 2592 2558 2632 2634
= 2586 2106
addS 5 1
law 2637
refl 2556
law 2639
subst 2636 1730 9 2638 2640
subst 2587 2588 2558 2635 2641
intro 2642
gen 2643
mp 2561 2585 2644
gen 2645
gen 2646
mp 72 2555 2647
intro 2648
* 163 5
= 2427 2650
imp 62 2651
all 2652
= 2433 48
ind 62
= 2439 1
* 0 5
= 1 2657
spec 49 1 287
refl 48
law 2660
subst 2658 48 0 2659 2661
subst 2656 0 48 2662 2444
mp 2654 2655 2663
= 2475 1
= 2472 1
+ 61 5
* 6 17
= 1 2668
spec 59 1 287
spec 58 5 2670
refl 2650
law 2672
subst 2669 2650 2667 2671 2673
= 2472 42
refl 2470
law 2676
subst 2675 56 61 287 2677
subst 2666 2667 2650 2674 2678
subst 2665 2470 2650 2679 2478
intro 2680
gen 2681
mp 2653 2664 2682
gen 2683
mp 64 2649 2684
intro 2685
* 6 163
+ 2427 163
= 2687 2688
imp 58 2689
all 2690
+ 2433 0
= 1186 2692
ind 58
= 1190 1
+ 2439 0
= 1 2696
add0 2433
law 2698
refl 2692
law 2700
subst 2697 2692 2433 2699 2701
subst 1391 2433 2692 2702 2447
subst 2695 0 2692 2703 1194
mp 2693 2694 2704
* 138 6
= 2706 1
* 138 5
+ 2708 138
= 2709 1
+ 57 6
+ 66 5
+ 2712 138
= 2713 1
+ 57 5
s 2715
+ 2712 17
s 2717
= 2718 1
+ 2470 1
s 2720
+ 2472 5
s 2722
= 2723 1
+ 2470 163
+ 2472 6
= 2726 1732
refl 2725
law 2728
subst 2727 2470 2427 2481 2729
= 1 2726
addS 2470 1
law 2732
subst 2731 2725 2721 2733 2729
subst 2724 2725 2688 2730 2734
= 2718 163
+ 2712 1
+ 217 5
= 2737 2738
+ 259 5
+ 2740 1
+ 2604 5
= 2741 2742
all 2743
spec 29 56 287
spec 2744 1 2745
spec 2739 5 2746
refl 2716
law 2748
subst 2736 2715 2720 2747 2749
subst 2719 2721 2688 2735 2750
addS 57 5
law 2752
subst 2714 2716 2688 2751 2753
= 2709 1736
subst 2755 55 57 287 1336
subst 2710 2711 2688 2754 2756
mulS 6 1
law 2758
subst 2707 1334 2688 2757 2759
intro 2760
gen 2761
mp 2691 2705 2762
gen 2763
mp 60 2686 2764
intro 2765
* 51 163
= 2767 163
imp 53 2768
all 2769
* 51 0
= 2771 0
ind 53
mul0 51
law 2774
mp 2772 2773 2775
* 51 6
= 2777 1
+ 52 51
* 51 5
+ 2780 51
= 2781 1
+ 52 0
s 2783
+ 2780 0
s 2785
= 2786 1
s 52
s 2780
= 2789 163
refl 2788
law 2791
subst 2790 52 1 287 2792
= 2786 163
add0 52
law 2795
refl 2784
law 2797
subst 2794 2783 52 2796 2798
subst 2787 2788 163 2793 2799
addS 52 0
law 2801
subst 2782 2784 163 2800 2802
mulS 51 1
law 2804
subst 2778 2779 163 2803 2805
intro 2806
gen 2807
mp 2770 2776 2808
mp 54 2766 2809
intro 2810
* 0 163
= 2812 0
imp 49 2813
all 2814
* 0 0
= 2816 0
ind 49
mul0 0
law 2819
mp 2817 2818 2820
* 0 6
= 2822 1
+ 48 0
+ 2657 0
= 2825 1
add0 48
law 2827
subst 2826 48 0 287 2828
mulS 0 1
law 2830
subst 2823 2824 0 2829 2831
intro 2832
gen 2833
mp 2815 2821 2834
mp 50 2811 2835
intro 2836
= 105 25
= 104 17
imp 2838 2839
= 120 8
= 119 5
imp 2841 2842
all 2843
spec 40 17 287
spec 2844 5 2845
spec 2840 1 2846
= 1417 1
= 1847 1
spec 14 5 1464
subst 2849 13 8 2850 287
subst 2848 42 8 2851 1890
mp 36 2847 2852
intro 2853
gen 2854
gen 2855
gen 2856
mp 47 2837 2857
intro 2858
+ 17 163
= 2860 1730
imp 2861 37
imp 38 2862
all 2863
= 1471 1469
imp 2865 96
ind 38
subst 2403 1469 1 1475 287
subst 929 1471 1 2868 1753
intro 2869
mp 2866 2867 2870
= 1842 9
inj 25 8
law 2873
+ 104 6
= 2875 1
subst 2876 1730 9 2638 287
= 1 2875
addS 17 1
law 2879
refl 2860
law 2881
subst 2878 2860 1842 2880 2882
subst 1845 2860 9 2877 2883
mp 2872 2874 2884
mp 36 287 2885
intro 2886
intro 2887
gen 2888
mp 2864 2871 2889
gen 2890
gen 2891
mp 41 2859 2892
intro 2893
+ 104 18
= 2895 1
+ 2514 5
= 2897 1
+ 2355 1
+ 17 104
+ 2900 1
+ 17 105
= 2901 2902
spec 2341 17 2342
spec 2903 1 2904
= 2897 13
spec 1858 5 1859
refl 19
law 2908
subst 2906 18 2355 2907 2909
subst 2898 2899 31 2905 2910
= 1 2897
+ 2514 1
+ 104 25
= 2913 2914
= 2315 2299
all 2916
spec 23 17 287
spec 2917 5 2918
spec 2915 1 2919
subst 2912 19 20 2920 2909
subst 2896 19 31 2911 2921
gen 2922
gen 2923
gen 2924
mp 35 2894 2925
intro 2926
+ 17 13
+ 1417 17
= 1 2929
spec 2917 1 2918
spec 2340 5 2931
refl 26
law 2933
subst 2930 26 2928 2932 2934
= 2895 105
refl 20
law 2937
subst 2936 8 13 1764 2938
subst 2896 2928 26 2935 2939
subst 2898 20 26 2940 2920
gen 2941
gen 2942
gen 2943
mp 30 2927 2944
intro 2945
+ 18 163
+ 17 1730
= 2947 2948
imp 21 2949
all 2950
+ 8 0
+ 5 1469
= 2952 2953
ind 21
+ 18 0
= 2956 1
= 18 25
= 1 1471
refl 1469
law 2960
subst 2959 1469 1 1475 2961
refl 8
law 2963
subst 2958 1 1469 2962 2964
add0 8
law 2966
subst 2957 8 2953 2965 2967
mp 2954 2955 2968
+ 2514 6
= 2970 1
s 19
s 2897
= 2973 1
s 20
s 2895
= 2976 1
+ 17 9
+ 104 2589
= 2979 105
= 1 1744
subst 2981 1730 9 2638 1811
refl 2978
law 2983
subst 2980 9 1730 2982 2984
= 1 2979
addS 17 8
law 2987
subst 2986 2978 2975 2988 2984
subst 2977 2978 2948 2985 2989
= 2973 163
refl 2972
law 2992
subst 2991 19 20 287 2993
subst 2974 2975 2948 2990 2994
addS 18 1
law 2996
subst 2971 2972 2948 2995 2997
intro 2998
gen 2999
mp 2951 2969 3000
gen 3001
gen 3002
mp 24 2946 3003
intro 3004
+ 163 5
= 1730 3006
imp 14 3007
all 3008
= 1469 2
ind 14
+ 0 5
= 1 3012
refl 2
law 3014
subst 3013 2 1 2413 3015
subst 2401 1 2 3016 1475
mp 3010 3011 3017
= 2589 1
s 13
+ 6 17
= 1 3021
spec 11 1 287
spec 10 5 3023
refl 3006
law 3025
subst 3022 3006 3020 3024 3026
= 2589 163
refl 9
law 3029
subst 3028 8 13 287 3030
subst 3019 3020 3006 3027 3031
subst 1745 9 3006 3032 2638
intro 3033
gen 3034
mp 3009 3018 3035
gen 3036
mp 16 3005 3037
intro 3038
+ 6 163
s 1730
= 3040 3041
imp 10 3042
all 3043
+ 163 0
= 3045 1470
ind 10
+ 6 0
= 3048 1
subst 1664 1 1469 2962 1689
add0 163
law 3051
subst 3049 163 1470 3050 3052
mp 3046 3047 3053
+ 138 6
= 3055 1
s 7
s 1746
= 3058 1
s 9
s 2589
= 3061 163
refl 3060
law 3063
subst 3062 9 1730 2982 3064
= 3058 163
refl 3057
law 3067
subst 3066 7 9 287 3068
subst 3059 3060 3041 3065 3069
addS 6 1
law 3071
subst 3056 3057 3041 3070 3072
intro 3073
gen 3074
mp 3044 3054 3075
gen 3076
mp 12 3039 3077
intro 3078
+ 0 163
= 3080 163
imp 3 3081
all 3082
+ 0 0
= 3084 0
ind 3
add0 0
law 3087
mp 3085 3086 3088
+ 0 6
= 3090 1
s 2
s 3012
= 3093 163
refl 3092
law 3095
subst 3094 2 1 287 3096
addS 0 1
law 3098
subst 3091 3092 163 3097 3099
intro 3100
gen 3101
mp 3083 3089 3102
mp 4 3079 3103"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((((n0 * n0) * n4) + (n0 * n3)) + n5) = (n1 * n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((((n0 * n0) * n4) + (n0 * n3)) + n5) = (n1 * n2))))))))))) :=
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
