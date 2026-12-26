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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
= 3 10
imp 11 6
all 12
imp 13 6
v n7
= 3 15
imp 16 6
all 17
imp 18 6
v n6
* 20 20
* 21 0
* 20 4
+ 22 23
+ 24 2
v n3
* 10 26
= 25 27
imp 28 6
imp 19 29
imp 30 6
imp 31 6
all 32
imp 33 6
imp 34 6
all 35
imp 36 6
imp 37 6
imp 14 38
imp 39 6
imp 40 6
all 41
imp 42 6
imp 9 43
all 44
s 4
+ 46 2
= 47 10
imp 48 6
all 49
imp 50 6
* 46 26
s 52
= 3 53
imp 54 6
all 55
imp 56 6
v n4
* 2 53
+ 59 0
= 58 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
v n9
= 3 68
imp 69 6
all 70
imp 71 6
v n8
* 73 73
* 74 0
* 73 4
+ 75 76
+ 77 2
* 15 26
= 78 79
imp 80 6
imp 72 81
imp 82 6
imp 83 6
all 84
imp 85 6
imp 86 6
all 87
imp 88 6
imp 89 6
imp 19 90
imp 91 6
imp 67 92
imp 51 93
all 94
all 95
imp 96 6
all 97
imp 98 6
imp 99 6
all 100
imp 101 6
imp 45 102
all 103
all 104
all 105"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
= 7 364
imp 758 89
all 759
imp 760 89
= 7 519
imp 762 89
all 763
imp 764 89
* 512 512
* 766 5
* 512 17
+ 767 768
+ 769 1
* 364 112
= 770 771
imp 772 89
imp 765 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
imp 761 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 379 787
all 788
= 7 723
imp 790 89
all 791
imp 792 89
* 690 690
* 794 5
* 690 17
+ 795 796
+ 797 1
* 519 112
= 798 799
imp 800 89
imp 793 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
imp 765 810
imp 811 89
imp 325 812
imp 511 813
all 814
all 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 789 822
= 7 168
imp 824 89
all 825
imp 826 89
imp 827 787
all 828
= 169 563
imp 830 89
all 831
imp 832 89
imp 833 813
all 834
all 835
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 829 842
imp 823 843
all 844
= 7 0
imp 846 89
all 847
imp 848 89
= 7 127
imp 850 89
all 851
imp 852 89
= 7 512
imp 854 89
all 855
imp 856 89
* 364 364
* 858 5
* 364 17
+ 859 860
+ 861 1
* 127 112
= 862 863
imp 864 89
imp 857 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 89
imp 853 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 849 879
all 880
= 169 0
imp 882 89
all 883
imp 884 89
= 7 690
imp 886 89
all 887
imp 888 89
* 519 519
* 890 5
* 519 17
+ 891 892
+ 893 1
* 512 112
= 894 895
imp 896 89
imp 889 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 905 89
imp 857 906
imp 907 89
imp 325 908
imp 885 909
all 910
all 911
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 881 918
ind 823
= 0 318
imp 921 89
all 922
imp 923 89
imp 924 89
imp 307 925
imp 926 89
imp 927 784
imp 885 928
all 929
all 930
imp 931 89
all 932
imp 933 89
hyp
spec 916 0 935
* 168 0
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 0 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 951 876
imp 885 952
all 953
all 954
spec 932 0 935
= 169 17
imp 957 89
all 958
imp 959 89
spec 181 5 935
= 2 17
imp 962 89
all 963
imp 964 89
= 665 0
imp 966 89
all 967
imp 968 89
= 665 5
imp 970 89
all 971
imp 972 89
imp 97 973
imp 969 974
= 562 17
imp 976 89
all 977
imp 978 89
= 562 5
imp 980 89
all 981
imp 982 89
imp 108 983
imp 979 984
all 985
spec 125 6 935
spec 986 0 987
spec 975 5 988
mp 885 989 935
spec 97 5 935
mp 965 990 991
mp 960 961 992
intro 993
dne 994
intro 995
intro 996
gen 997
gen 998
mp 955 956 999
intro 1000
mp 934 936 1001
intro 1002
intro 1003
mp 919 920 1004
imp 908 89
all 1006
imp 1007 89
imp 287 1008
spec 1009 1 935
= 25 168
imp 1011 89
all 1012
imp 1013 89
imp 121 186
imp 740 1015
= 665 17
imp 1017 89
all 1018
imp 1019 89
imp 108 973
imp 1020 1021
all 1022
spec 125 193 935
spec 1023 5 1024
spec 1016 6 1025
mp 379 1026 935
spec 102 5 935
mp 1014 1027 1028
mp 827 1010 1029
intro 1030
gen 1031
mp 789 935 1032
s 512
= 169 1034
imp 1035 89
all 1036
imp 1037 89
v n10
= 7 1039
imp 1040 89
all 1041
imp 1042 89
* 723 723
* 1044 5
* 723 17
+ 1045 1046
+ 1047 1
* 690 112
= 1048 1049
imp 1050 89
imp 1043 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 889 1060
imp 1061 89
imp 325 1062
imp 1038 1063
all 1064
all 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
s 519
= 169 1073
imp 1074 89
all 1075
imp 1076 89
v n11
= 7 1078
imp 1079 89
all 1080
imp 1081 89
* 1039 1039
* 1083 5
* 1039 17
+ 1084 1085
+ 1086 1
* 723 112
= 1087 1088
imp 1089 89
imp 1082 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 793 1099
imp 1100 89
imp 325 1101
imp 1077 1102
all 1103
all 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
* 512 364
= 894 1112
imp 1113 89
imp 889 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 857 1123
imp 1124 89
imp 1125 89
all 1126
= 665 283
imp 1128 89
all 1129
imp 1130 89
= 7 561
imp 1132 89
all 1133
imp 1134 89
imp 812 89
all 1136
imp 1137 89
imp 1135 1138
spec 1139 17 935
spec 92 168 935
mp 1131 1140 1141
s 690
= 169 1143
imp 1144 89
all 1145
imp 1146 89
v n12
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1078 1078
* 1153 5
* 1078 17
+ 1154 1155
+ 1156 1
* 1039 112
= 1157 1158
imp 1159 89
imp 1152 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1043 1169
imp 1170 89
imp 325 1171
imp 1147 1172
all 1173
all 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
* 1034 5
s 1182
= 665 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 112
= 17 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
= 169 690
imp 1197 89
all 1198
imp 1199 89
imp 528 325
imp 1200 1201
all 1202
all 1203
imp 1204 89
imp 1196 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
* 1073 5
s 1213
= 665 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 112
= 17 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
= 169 723
imp 1228 89
all 1229
imp 1230 89
imp 1231 700
all 1232
all 1233
imp 1234 89
imp 1227 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 732 325
imp 683 1244
all 1245
all 1246
imp 1247 89
imp 679 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
all 1256
= 1039 692
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 689 1262
imp 1263 89
imp 1264 325
imp 683 1265
all 1266
all 1267
imp 1268 89
imp 679 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
all 1277
all 1278
spec 715 17 935
spec 1279 5 1280
spec 1257 112 1281
spec 1243 1 1282
s 723
= 169 1284
imp 1285 89
all 1286
imp 1287 89
v n13
= 7 1289
imp 1290 89
all 1291
imp 1292 89
* 1148 1148
* 1294 5
* 1148 17
+ 1295 1296
+ 1297 1
* 1078 112
= 1298 1299
imp 1300 89
imp 1293 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1082 1310
imp 1311 89
imp 325 1312
imp 1288 1313
all 1314
all 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
s 1039
= 169 1323
imp 1324 89
all 1325
imp 1326 89
v n14
= 7 1328
imp 1329 89
all 1330
imp 1331 89
* 1289 1289
* 1333 5
* 1289 17
+ 1334 1335
+ 1336 1
* 1148 112
= 1337 1338
imp 1339 89
imp 1332 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1152 1349
imp 1350 89
imp 325 1351
imp 1327 1352
all 1353
all 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
= 364 318
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 307 1366
imp 1367 89
imp 1368 1312
imp 1288 1369
all 1370
all 1371
imp 1372 89
all 1373
imp 1374 89
spec 1359 5 935
spec 1373 1 935
= 5 519
imp 1378 89
= 665 723
imp 1380 89
all 1381
imp 1382 89
* 283 519
s 1384
= 7 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 5
= 690 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
* 1078 127
= 1298 1399
imp 1400 89
imp 1293 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1082 1410
imp 1411 89
imp 1398 1412
imp 1383 1413
= 169 1039
imp 1415 89
all 1416
imp 1417 89
imp 732 1351
imp 1418 1419
all 1420
spec 1421 5 935
spec 1414 1 1422
mp 1200 1423 935
= 7 381
imp 1425 89
all 1426
imp 1427 89
* 1 381
+ 1429 5
= 512 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 732 1437
imp 1418 1438
all 1439
all 1440
= 169 1078
imp 1442 89
all 1443
imp 1444 89
* 168 723
s 1446
= 7 1447
imp 1448 89
all 1449
imp 1450 89
* 1 1447
+ 1452 5
= 1039 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
imp 1460 528
imp 1445 1461
all 1462
all 1463
imp 624 1398
imp 1383 1465
imp 1464 1466
= 169 1148
imp 1468 89
all 1469
imp 1470 89
* 168 1039
s 1472
= 7 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 5
= 1078 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
imp 1486 699
imp 1471 1487
all 1488
all 1489
imp 1437 732
imp 1418 1491
imp 1490 1492
all 1493
* 168 1078
s 1495
= 7 1496
imp 1497 89
all 1498
imp 1499 89
* 1 1496
+ 1501 5
= 1148 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1500 1507
imp 1508 89
imp 1509 732
imp 511 1510
all 1511
all 1512
imp 528 1460
imp 740 1514
imp 1513 1515
all 1516
all 1517
* 168 1148
s 1519
= 7 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 5
= 1289 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
= 1039 521
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 518 1538
imp 1539 89
imp 1533 1540
imp 511 1541
all 1542
all 1543
= 690 643
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 641 1549
imp 1550 89
imp 1551 1486
imp 740 1552
imp 1544 1553
all 1554
all 1555
all 1556
* 168 1289
s 1558
= 7 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 5
= 1328 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 528
imp 511 1573
all 1574
all 1575
imp 747 1509
imp 740 1577
imp 1576 1578
all 1579
all 1580
all 1581
all 1582
v n15
= 1584 725
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 722 1589
imp 1590 89
imp 1591 528
imp 511 1592
all 1593
all 1594
= 1289 521
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 518 1600
imp 1601 89
imp 747 1602
imp 740 1603
imp 1595 1604
all 1605
all 1606
all 1607
all 1608
all 1609
spec 756 512 935
spec 1610 364 1611
spec 1583 112 1612
spec 1557 17 1613
spec 1518 519 1614
spec 1494 5 1615
spec 1467 1 1616
mp 1441 1617 935
mp 1200 1618 935
mp 325 1619 935
mp 528 1424 1620
intro 1621
= 25 690
imp 1623 89
all 1624
imp 1625 89
= 17 1
imp 1627 89
imp 1628 973
imp 121 1629
spec 210 5 935
spec 1630 519 1631
= 665 6
imp 1633 89
all 1634
imp 1635 89
imp 1636 121
spec 252 5 935
spec 1637 519 1638
mp 1147 1639 935
mp 1626 1632 1640
mp 1379 1641 935
mp 1200 1622 1642
mp 1171 935 1643
intro 1644
+ 1295 1338
+ 1646 1
= 1647 1155
imp 1648 89
imp 1293 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1445 1658
imp 1659 89
= 1 17
refl 5
law 1662
subst 1661 5 519 935 1663
* 1078 1039
= 1298 1665
imp 1666 89
imp 1293 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1082 1676
imp 1677 89
* 1143 112
s 1679
= 7 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 5
= 127 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
+ 563 1
= 1694 1680
imp 1695 89
all 1696
imp 1697 89
+ 1685 364
= 127 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1698 1704
imp 1705 89
+ 1034 1
* 1284 127
s 1708
= 1707 1709
imp 1710 89
all 1711
imp 1712 89
* 1 1709
+ 1714 512
= 364 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1713 1720
imp 1721 89
= 7 1709
imp 1723 89
all 1724
imp 1725 89
+ 1714 5
= 364 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
= 364 1
imp 1734 1735
imp 1722 1736
* 1323 364
s 1738
= 169 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 17
= 512 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
= 7 1739
imp 1753 89
all 1754
imp 1755 89
+ 1744 5
= 512 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 1764 104
imp 1752 1765
all 1766
* 283 512
s 1768
= 169 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 17
= 519 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
= 7 1769
imp 1783 89
all 1784
imp 1785 89
+ 1774 5
= 519 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 104
imp 1782 1795
all 1796
all 1797
= 690 462
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 460 1803
imp 1804 89
= 690 617
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 616 1810
imp 1811 89
imp 1812 104
imp 1805 1813
all 1814
all 1815
all 1816
spec 630 112 935
spec 1817 17 1818
spec 1798 519 1819
spec 1767 127 1820
spec 1737 1 1821
mp 1706 1822 935
= 169 425
imp 1824 89
all 1825
imp 1826 89
* 1 425
+ 1828 17
= 364 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
subst 1836 5 519 935 935
mp 1693 1823 1837
subst 1678 127 1 1838 935
subst 1660 519 5 1664 1839
mp 1171 935 1840
intro 1841
mp 1379 1645 1842
intro 1843
dne 1844
intro 1845
intro 1846
gen 1847
gen 1848
mp 1175 1377 1849
intro 1850
mp 1375 1376 1851
intro 1852
intro 1853
mp 1204 935 935
intro 1855
intro 1856
mp 1206 935 1857
intro 1858
dne 1859
mp 1204 1854 1860
intro 1861
mp 1196 935 935
intro 1863
intro 1864
mp 1206 935 1865
intro 1866
dne 1867
mp 1196 1862 1868
intro 1869
mp 1207 1870 935
mp 1361 935 1871
intro 1872
gen 1873
mp 1209 935 1874
intro 1875
dne 1876
mp 1322 935 1877
intro 1878
gen 1879
mp 1212 1283 1880
intro 1881
dne 1882
mp 1181 935 1883
intro 1884
gen 1885
mp 1127 1142 1886
intro 1887
dne 1888
mp 1111 935 1889
intro 1890
gen 1891
mp 818 935 1892
intro 1893
dne 1894
mp 1072 935 1895
intro 1896
gen 1897
mp 821 1033 1898
intro 1899
dne 1900
intro 1901
intro 1902
gen 1903
mp 845 1005 1904
gen 1905
gen 1906
intro 1907
imp 1398 89
all 1909
imp 732 89
all 1911
imp 1912 89
= 1039 318
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 307 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
all 1923
spec 335 512 935
spec 1924 364 1925
spec 1913 5 1926
= 169 1385
imp 1928 89
all 1929
imp 1930 89
+ 1390 17
= 690 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
* 561 690
s 1940
= 7 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 5
= 723 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
= 169 384
imp 1955 89
all 1956
imp 1957 89
* 1 384
+ 1959 17
= 512 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
= 7 384
imp 1968 89
all 1969
imp 1970 89
+ 1959 5
= 512 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1971 1977
imp 1978 89
* 561 512
s 1980
= 169 1981
imp 1982 89
all 1983
imp 1984 89
* 1 1981
+ 1986 17
= 519 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1985 1992
imp 1993 89
= 7 1981
imp 1995 89
all 1996
imp 1997 89
+ 1986 5
= 519 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1998 2004
imp 2005 89
imp 2006 104
imp 1994 2007
* 563 519
s 2009
= 169 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 17
= 690 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
= 7 2010
imp 2024 89
all 2025
imp 2026 89
+ 2015 5
= 690 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2027 2033
imp 2034 89
imp 2035 104
imp 2023 2036
all 2037
* 283 690
s 2039
= 169 2040
imp 2041 89
all 2042
imp 2043 89
* 1 2040
+ 2045 17
= 723 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2044 2051
imp 2052 89
= 7 2040
imp 2054 89
all 2055
imp 2056 89
+ 2045 5
= 723 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2064 89
imp 2065 104
imp 2053 2066
all 2067
all 2068
= 1039 462
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 460 2074
imp 2075 89
= 1039 617
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 616 2081
imp 2082 89
imp 2083 104
imp 2076 2084
all 2085
all 2086
all 2087
spec 630 364 935
spec 2088 127 2089
spec 2069 17 2090
spec 2038 1 2091
spec 2008 5 2092
= 665 127
imp 2094 89
all 2095
imp 2096 89
= 562 364
imp 2098 89
all 2099
imp 2100 89
imp 1954 2006
imp 2101 2102
imp 1460 699
imp 683 2104
all 2105
spec 2106 17 935
spec 2103 1 2107
mp 2097 2108 935
mp 1398 2109 935
mp 1979 2093 2110
mp 1967 2111 935
subst 1954 1 5 2112 935
mp 1939 935 2113
intro 2114
gen 2115
mp 1910 1927 2116
intro 2117
dne 2118
intro 2119
intro 2120
intro 2121
gen 2122
gen 2123
gen 2124
gen 2125
gen 2126
gen 2127
gen 2128
mp 757 1908 2129
intro 2130
imp 363 268
imp 229 2132
all 2133
+ 364 17
+ 2135 1
= 2136 5
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2134 2141
imp 2142 89
imp 2143 89
imp 229 2144
imp 2145 89
imp 2146 89
all 2147
+ 512 112
+ 2149 1
= 2150 5
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 271 2155
imp 2156 89
imp 2157 89
imp 229 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
spec 281 113 935
spec 2163 5 2164
* 563 5
s 2166
= 562 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 127
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
= 169 519
imp 2181 89
all 2182
imp 2183 89
imp 2184 1244
all 2185
all 2186
imp 2187 89
imp 2180 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 699 650
imp 683 2197
all 2198
all 2199
imp 2200 89
all 2201
+ 364 1
= 2203 5
imp 2204 89
all 2205
imp 2206 89
= 8 364
imp 2208 89
all 2209
imp 2210 89
imp 2211 268
imp 229 2212
all 2213
+ 512 1
= 2215 5
imp 2216 89
all 2217
imp 2218 89
imp 732 650
imp 2184 2220
all 2221
all 2222
imp 2223 89
all 2224
imp 2225 89
imp 2219 2226
imp 2214 2227
imp 229 2228
+ 519 1
= 2230 5
imp 2231 89
all 2232
imp 2233 89
imp 1460 650
imp 511 2235
all 2236
all 2237
imp 2238 89
all 2239
imp 2240 89
imp 2234 2241
imp 271 2242
imp 229 2243
all 2244
+ 690 1
= 2246 5
imp 2247 89
all 2248
imp 2249 89
= 1078 521
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 518 2255
imp 2256 89
imp 2257 650
imp 511 2258
all 2259
all 2260
imp 2261 89
all 2262
imp 2263 89
imp 2250 2264
imp 271 2265
imp 229 2266
all 2267
all 2268
spec 663 127 935
spec 2269 112 2270
spec 2245 17 2271
spec 2229 1 2272
mp 229 2273 935
mp 2134 2274 935
= 2203 2135
imp 2276 89
all 2277
imp 2278 89
= 2215 2149
imp 2280 89
all 2281
imp 2282 89
imp 2154 2219
imp 2283 2284
= 2230 17
imp 2286 89
all 2287
imp 2288 89
imp 108 2234
imp 2289 2290
all 2291
+ 127 5
spec 125 127 935
spec 2292 2293 2294
spec 2285 1 2295
= 2293 2293
spec 2277 5 935
refl 2293
law 2299
mp 2297 2298 2300
intro 2301
mp 2279 2296 2302
mp 2140 2303 935
mp 2207 2275 2304
= 1694 1183
imp 2306 89
all 2307
imp 2308 89
+ 1188 364
= 17 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2309 2315
imp 2316 89
imp 1460 325
imp 1200 2318
all 2319
all 2320
imp 2321 89
imp 2317 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
* 563 112
s 2331
= 562 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 127
= 5 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
= 127 1430
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 1428 2350
imp 2351 89
= 112 1430
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 1428 2357
imp 2358 89
imp 2352 2359
imp 2184 2360
all 2361
all 2362
imp 2363 89
imp 2345 2364
imp 2365 89
imp 2366 89
all 2367
imp 2211 416
imp 229 2369
all 2370
= 8 512
imp 2372 89
all 2373
imp 2374 89
imp 2375 497
imp 229 2376
all 2377
* 1034 127
s 2379
= 169 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 17
= 5 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
= 364 521
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 518 2398
imp 2399 89
imp 2400 535
imp 1200 2401
all 2402
all 2403
imp 2404 89
imp 2393 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 264 2410
imp 2378 2411
imp 493 2412
imp 264 368
imp 229 2414
all 2415
= 5 1960
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 1958 2421
imp 2422 89
= 512 692
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 689 2428
imp 2429 89
= 112 692
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 689 2435
imp 2436 89
imp 2430 2437
imp 511 2438
all 2439
all 2440
imp 2441 89
imp 2423 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 363 2447
imp 2416 2448
imp 359 2449
all 2450
spec 551 1 935
spec 550 5 2452
spec 2451 112 2453
spec 2413 17 2454
mp 225 2455 935
mp 2371 2456 935
= 2150 17
imp 2458 89
all 2459
imp 2460 89
= 113 2149
imp 2462 89
all 2463
imp 2464 89
+ 519 127
= 128 2466
imp 2467 89
all 2468
imp 2469 89
+ 2466 1
= 2471 5
imp 2472 89
all 2473
imp 2474 89
imp 2475 635
imp 2470 2476
= 2203 17
imp 2478 89
all 2479
imp 2480 89
imp 108 2207
imp 2481 2482
all 2483
spec 125 17 935
spec 2484 2135 2485
spec 2477 5 2486
+ 17 364
= 2488 2135
spec 2463 364 935
+ 1 112
= 113 2491
spec 15 17 935
spec 2492 364 2493
mp 2489 2490 2494
intro 2495
mp 2465 2487 2496
mp 2461 2497 935
mp 117 2457 2498
= 1707 1214
imp 2500 89
all 2501
imp 2502 89
+ 1219 512
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 1486 325
imp 1231 2512
all 2513
all 2514
imp 2515 89
imp 2511 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
spec 2522 1 935
imp 732 2359
imp 2184 2526
all 2527
all 2528
imp 2529 89
imp 2345 2530
imp 2531 89
spec 2325 17 935
mp 2345 935 935
= 665 690
imp 2535 89
all 2536
imp 2537 89
= 364 1787
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 1786 2543
imp 2544 89
= 127 1787
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 1786 2550
imp 2551 89
imp 2545 2552
imp 2538 2553
= 364 692
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 689 2559
imp 2560 89
imp 2430 2561
imp 1231 2562
all 2563
spec 2564 5 935
spec 2554 1 2565
mp 2184 2566 935
* 283 723
s 2568
= 7 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 5
= 1039 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 2545
imp 2538 2583
imp 1486 2430
imp 1231 2585
all 2586
spec 2587 5 935
spec 2584 1 2588
mp 2184 2589 935
mp 732 2590 935
mp 2352 2567 2591
intro 2592
intro 2593
gen 2594
gen 2595
mp 2529 2534 2596
intro 2597
mp 2532 2533 2598
intro 2599
mp 2327 2525 2600
intro 2601
intro 2602
mp 2363 935 935
intro 2604
intro 2605
mp 2365 935 2606
intro 2607
dne 2608
mp 2363 2603 2609
intro 2610
intro 2534
intro 2612
mp 2365 935 2613
intro 2614
dne 2615
mp 2345 2611 2616
intro 2617
mp 2366 2618 935
mp 2524 935 2619
intro 2620
gen 2621
mp 2368 2499 2622
intro 2623
dne 2624
mp 2330 935 2625
intro 2626
gen 2627
mp 2202 2305 2628
intro 2629
dne 2630
intro 2631
mp 2140 935 935
intro 2633
intro 2634
mp 2142 935 2635
intro 2636
dne 2637
mp 2140 2632 2638
intro 2639
mp 2134 935 935
intro 2641
intro 2642
mp 2142 935 2643
intro 2644
dne 2645
mp 2134 2640 2646
intro 2647
mp 2143 935 935
intro 2649
intro 2650
mp 2145 935 2651
intro 2652
dne 2653
mp 2143 2648 2654
intro 2655
mp 229 935 935
intro 2657
intro 2658
mp 2145 935 2659
intro 2660
dne 2661
mp 229 2656 2662
intro 2663
mp 2146 2664 935
mp 2196 935 2665
intro 2666
gen 2667
mp 2148 2165 2668
intro 2669
dne 2670
gen 2671
gen 2672
gen 2673
gen 2674
mp 716 2131 2675
intro 2676
= 169 127
imp 2678 89
all 2679
imp 2680 89
imp 699 2359
imp 2681 2682
all 2683
all 2684
imp 2685 89
all 2686
imp 2687 89
imp 264 2688
all 2689
= 25 17
imp 2691 89
all 2692
imp 2693 89
spec 2689 5 935
spec 92 5 935
mp 2694 2695 2696
intro 2697
= 169 561
imp 2699 89
all 2700
imp 2701 89
imp 2702 2682
all 2703
all 2704
imp 2705 89
all 2706
imp 2707 89
imp 423 2708
imp 2689 2709
all 2710
imp 885 651
all 2712
all 2713
imp 2714 89
all 2715
imp 2716 89
imp 965 2717
ind 2689
imp 1437 927
imp 885 2720
all 2721
all 2722
spec 2715 0 935
mp 2723 2724 999
intro 2725
intro 2726
mp 2718 2719 2727
mp 264 935 935
imp 732 535
imp 833 2730
all 2731
all 2732
imp 2733 89
all 2734
imp 2735 89
imp 1794 89
all 2737
imp 699 89
all 2739
imp 2740 89
= 723 318
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 307 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
all 2751
spec 335 364 935
spec 2752 127 2753
spec 2741 5 2754
imp 1460 2437
imp 1038 2756
all 2757
all 2758
imp 2759 89
all 2760
imp 2761 89
* 561 364
s 2763
= 169 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 17
= 5 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2561 2437
imp 683 2778
all 2779
all 2780
imp 2781 89
imp 2777 2782
imp 2783 89
imp 2784 89
all 2785
= 216 364
imp 2787 89
all 2788
imp 2789 89
= 59 512
imp 2791 89
all 2792
imp 2793 89
imp 2211 2794
imp 229 2795
all 2796
* 563 512
s 2798
= 169 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 17
= 5 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
= 512 725
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 722 2817
imp 2818 89
= 112 725
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 722 2824
imp 2825 89
imp 2819 2826
imp 2184 2827
all 2828
all 2829
imp 2830 89
imp 2812 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2211 2836
imp 2797 2837
imp 2790 2838
= 216 512
imp 2840 89
all 2841
imp 2842 89
= 59 519
imp 2844 89
all 2845
imp 2846 89
imp 264 2847
imp 229 2848
all 2849
= 5 1932
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 1931 2855
imp 2856 89
= 519 1453
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 1451 2862
imp 2863 89
= 112 1453
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 1451 2869
imp 2870 89
imp 2864 2871
imp 511 2872
all 2873
all 2874
imp 2875 89
imp 2857 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2375 2881
imp 2850 2882
imp 2843 2883
all 2884
= 690 521
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 518 2890
imp 2891 89
imp 2892 535
imp 511 2893
all 2894
all 2895
imp 2896 89
imp 507 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 264 2902
imp 500 2903
imp 493 2904
all 2905
all 2906
spec 551 5 935
spec 2907 112 2908
spec 2885 17 2909
spec 2839 1 2910
mp 359 2911 935
= 8 519
imp 2913 89
all 2914
imp 2915 89
imp 2916 2794
imp 229 2917
spec 2918 1 935
mp 229 2919 935
= 128 512
imp 2921 89
all 2922
imp 2923 89
= 25 364
imp 2925 89
all 2926
imp 2927 89
imp 2207 108
imp 2928 2929
spec 125 1 935
spec 124 112 2931
spec 2930 364 2932
mp 363 2933 935
mp 2924 2934 935
mp 2375 2920 2935
intro 2936
intro 2937
gen 2938
mp 371 2912 2939
= 2230 127
imp 2941 89
all 2942
imp 2943 89
imp 2250 108
imp 1626 2945
spec 124 512 2931
spec 2946 112 2947
* 561 519
s 2949
= 7 2950
imp 2951 89
all 2952
imp 2953 89
* 1 2950
+ 2955 5
= 690 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
= 8 690
imp 2964 89
all 2965
imp 2966 89
imp 2963 2967
= 8 723
imp 2969 89
all 2970
imp 2971 89
imp 732 2972
all 2973
= 8 1039
imp 2975 89
all 2976
imp 2977 89
imp 1920 2978
all 2979
all 2980
spec 556 512 935
spec 2981 364 2982
spec 2974 17 2983
spec 2968 1 2984
mp 1794 2985 935
mp 2916 2948 2986
mp 2944 2987 935
mp 363 2940 2988
imp 1486 2826
imp 1077 2990
all 2991
all 2992
imp 2993 89
all 2994
imp 2995 89
spec 2994 1 935
= 5 364
imp 2998 89
= 665 519
imp 3000 89
all 3001
imp 3002 89
= 512 2058
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 2057 3008
imp 3009 89
= 127 2058
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 2057 3015
imp 3016 89
imp 3010 3017
imp 3003 3018
= 364 1453
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 1451 3024
imp 3025 89
imp 2864 3026
imp 1200 3027
all 3028
spec 3029 5 935
spec 3019 1 3030
mp 683 3031 935
* 283 1039
s 3033
= 7 3034
imp 3035 89
all 3036
imp 3037 89
* 1 3034
+ 3039 5
= 1078 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3038 3045
imp 3046 89
imp 3047 3010
imp 3003 3048
imp 1509 2864
imp 1200 3050
all 3051
spec 3052 5 935
spec 3049 1 3053
mp 683 3054 935
mp 1460 3055 935
mp 2561 3032 3056
intro 3057
= 25 512
imp 3059 89
all 3060
imp 3061 89
spec 1630 364 1631
spec 1637 364 1638
mp 1038 3064 935
mp 3062 3063 3065
mp 2999 3066 935
mp 683 3058 3067
mp 2437 935 3068
intro 3069
* 6 690
s 3071
= 169 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 17
= 127 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
subst 1661 5 364 935 1663
* 1034 723
s 3087
= 7 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 5
= 1039 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
* 1073 690
s 3102
= 7 3103
imp 3104 89
all 3105
imp 3106 89
* 1 3103
+ 3108 5
= 127 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3107 3114
imp 3115 89
= 562 3088
imp 3117 89
all 3118
imp 3119 89
+ 3093 127
= 1039 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3120 3126
imp 3127 89
* 1073 1039
s 3129
= 1694 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 364
= 1078 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
= 7 3130
imp 3144 89
all 3145
imp 3146 89
+ 3135 5
= 1078 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
= 127 1
imp 3155 3156
imp 3143 3157
* 1143 1078
s 3159
= 169 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 17
= 1148 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
= 7 3160
imp 3174 89
all 3175
imp 3176 89
+ 3165 5
= 1148 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3177 3183
imp 3184 89
imp 3185 104
imp 3173 3186
all 3187
* 283 1148
s 3189
= 169 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 17
= 1289 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
= 7 3190
imp 3204 89
all 3205
imp 3206 89
+ 3195 5
= 1289 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
imp 3215 104
imp 3203 3216
all 3217
all 3218
= 1328 462
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 460 3224
imp 3225 89
= 1328 617
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 616 3231
imp 3232 89
imp 3233 104
imp 3226 3234
all 3235
all 3236
all 3237
spec 630 723 935
spec 3238 690 3239
spec 3219 364 3240
spec 3188 112 3241
spec 3158 1 3242
mp 3128 3243 935
mp 3101 3244 935
subst 3116 112 1 3245 935
intro 3246
* 6 1039
s 3248
= 169 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 17
= 1078 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
= 1 512
refl 364
law 3264
subst 3263 364 5 3086 3265
subst 3262 5 364 3266 935
mp 3101 3247 3267
subst 3085 364 5 3086 3268
mp 2437 935 3269
intro 3270
mp 2999 3070 3271
intro 3272
dne 3273
intro 3274
intro 3275
gen 3276
gen 3277
mp 2759 2997 3278
intro 3279
intro 3280
mp 2781 935 935
intro 3282
intro 3283
mp 2783 935 3284
intro 3285
dne 3286
mp 2781 3281 3287
intro 3288
mp 2777 935 935
intro 3290
intro 3291
mp 2783 935 3292
intro 3293
dne 3294
mp 2777 3289 3295
intro 3296
mp 2784 3297 935
mp 2996 935 3298
intro 3299
gen 3300
mp 2786 2989 3301
intro 3302
dne 3303
mp 2762 935 3304
intro 3305
gen 3306
mp 2738 2755 3307
intro 3308
dne 3309
mp 2736 935 3310
intro 3311
gen 3312
mp 2687 2729 3313
intro 3314
dne 3315
intro 3316
imp 186 108
imp 1014 3318
spec 124 193 2931
spec 3319 17 3320
spec 102 1 935
mp 102 3321 3322
mp 423 3323 935
mp 264 3317 3324
intro 3325
intro 3326
gen 3327
mp 2711 2728 3328
mp 2690 2698 3329
intro 3330
intro 3331
intro 3332
gen 3333
gen 3334
gen 3335
gen 3336
mp 664 2677 3337
intro 3338
+ 470 5
= 3340 364
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 616 3345
imp 3346 89
+ 470 17
= 3348 364
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 460 3353
imp 3354 89
= 665 2764
imp 3356 89
all 3357
imp 3358 89
* 2764 1
+ 3360 112
= 3361 512
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
= 7 2764
imp 3369 89
all 3370
imp 3371 89
+ 3360 5
= 3373 512
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 3380 1627
imp 3368 3381
* 2799 1
+ 3383 17
= 3384 519
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 2803 3389
imp 3390 89
= 7 2799
imp 3392 89
all 3393
imp 3394 89
+ 3383 5
= 3396 519
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 104
imp 3391 3404
all 3405
= 587 690
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 586 3411
imp 3412 89
= 289 690
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 287 3418
imp 3419 89
imp 3420 104
imp 3413 3421
all 3422
all 3423
spec 606 127 935
spec 3424 302 3425
spec 3406 5 3426
spec 3382 1 3427
+ 2769 5
= 512 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3372 3434
imp 3435 89
imp 3436 3380
* 514 1
+ 3438 5
= 3439 519
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 518 3444
imp 3445 89
imp 528 3446
all 3447
= 690 318
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 307 3453
imp 3454 89
= 309 690
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 307 3460
imp 3461 89
imp 3455 3462
all 3463
all 3464
spec 611 127 935
spec 3465 112 3466
spec 3448 17 3467
spec 3437 5 3468
mp 469 3469 935
mp 3355 3428 3470
spec 3437 1 3468
mp 624 3472 935
mp 3347 3471 3473
intro 3474
intro 3475
gen 3476
gen 3477
gen 3478
gen 3479
gen 3480
mp 631 3339 3481
intro 3482
mp 307 935 935
intro 3484
intro 3485
mp 324 935 3486
intro 3487
dne 3488
mp 307 935 3489
mp 322 935 935
intro 3491
intro 3492
mp 324 935 3493
intro 3494
dne 3495
spec 3350 1 935
* 428 5
+ 3498 17
= 3499 1
= 1 364
refl 127
law 3502
subst 3501 127 318 935 3503
= 3499 42
= 470 461
spec 66 303 935
spec 3506 1 3507
refl 309
law 3509
subst 3505 308 317 3508 3510
subst 3500 318 127 3504 3511
mp 310 3497 3512
intro 3513
mp 3352 935 3514
intro 3515
gen 3516
mp 321 3496 3517
intro 3518
dne 3519
mp 313 3490 3520
intro 3521
intro 3522
gen 3523
gen 3524
gen 3525
gen 3526
mp 612 3483 3527
intro 3528
imp 573 89
all 3530
= 112 17
+ 568 17
= 569 3533
+ 1 127
= 3535 2491
= 127 112
imp 3536 3537
+ 1 364
= 3539 13
= 364 5
imp 3540 3541
all 3542
spec 46 112 935
spec 3543 17 3544
spec 3538 568 3545
* 563 17
+ 3547 127
= 3548 1
= 512 1
* 563 1
+ 3551 112
+ 3547 112
= 3552 3553
= 1 5
imp 264 1627
imp 121 3556
spec 214 5 935
spec 3557 1 3558
= 665 563
imp 3560 89
all 3561
imp 3562 89
= 562 1034
imp 3564 89
all 3565
imp 3566 89
+ 2166 112
= 3568 512
+ 3551 127
= 3570 512
imp 3571 204
imp 3569 3572
imp 3567 3573
= 1694 1073
imp 3575 89
all 3576
imp 3577 89
+ 1182 127
= 3579 519
* 1034 1
+ 3581 364
= 3582 519
imp 3583 204
imp 3580 3584
imp 3578 3585
all 3586
= 1707 1143
imp 3588 89
all 3589
imp 3590 89
+ 1213 364
= 3592 690
* 1073 1
+ 3594 17
= 3595 690
imp 3596 204
imp 3593 3597
imp 3591 3598
all 3599
all 3600
= 562 1284
imp 3602 89
all 3603
imp 3604 89
* 1143 5
+ 3606 112
= 3607 723
* 1143 1
+ 3609 17
= 3610 723
imp 3611 204
imp 3608 3612
imp 3605 3613
all 3614
all 3615
all 3616
= 569 1039
= 572 1039
imp 3619 204
imp 3618 3620
imp 567 3621
all 3622
all 3623
all 3624
all 3625
spec 581 364 935
spec 3626 127 3627
spec 3617 17 3628
spec 3601 112 3629
spec 3587 1 3630
spec 3574 5 3631
mp 3563 3632 935
mp 573 3633 935
mp 570 3634 935
mp 108 3559 3635
= 1694 1034
imp 3637 89
all 3638
imp 3639 89
= 3548 512
= 3552 512
imp 3642 264
imp 3641 3643
imp 3640 3644
= 1707 1073
imp 3646 89
all 3647
imp 3648 89
+ 1182 364
= 3650 519
+ 3581 127
= 3652 519
imp 3653 204
imp 3651 3654
imp 3649 3655
all 3656
+ 1073 1
= 3658 1143
imp 3659 89
all 3660
imp 3661 89
+ 1213 512
= 3663 690
imp 3664 3597
imp 3662 3665
all 3666
all 3667
spec 3617 112 3628
spec 3668 17 3669
spec 3657 5 3670
spec 3645 1 3671
mp 567 3672 935
mp 570 3673 935
mp 573 3674 935
mp 204 3636 3675
subst 1661 5 1 3676 1663
refl 1
law 3678
subst 3555 1 5 3677 3679
refl 3533
law 3681
subst 3554 5 1 3680 3682
= 1 3568
refl 572
law 3685
subst 3684 572 364 935 3686
subst 3550 572 3533 3683 3687
subst 3549 364 3533 3688 935
mp 3534 3546 3689
mp 3532 935 3690
intro 3691
gen 3692
mp 3531 935 3693
intro 3694
dne 3695
mp 37 935 3696
intro 3697
gen 3698
mp 590 935 3699
intro 3700
dne 3701
intro 3702
mp 598 935 935
intro 3704
intro 3705
mp 600 935 3706
intro 3707
dne 3708
mp 598 3703 3709
intro 3710
mp 287 935 935
intro 3712
intro 3713
mp 600 935 3714
intro 3715
dne 3716
mp 287 3711 3717
intro 3718
mp 601 3719 935
intro 3720
mp 591 935 935
intro 3722
intro 3723
mp 593 935 3724
intro 3725
dne 3726
mp 591 3721 3727
intro 3728
mp 586 935 935
intro 3730
intro 3731
mp 593 935 3732
intro 3733
dne 3734
mp 586 3729 3735
intro 3736
mp 594 3737 935
intro 3738
intro 3739
gen 3740
gen 3741
gen 3742
gen 3743
mp 607 3529 3744
intro 3745
s 3548
+ 3747 1
= 3748 3548
imp 3749 89
all 3750
imp 3751 89
spec 181 569 935
+ 3568 1
= 3754 3548
imp 3755 89
all 3756
imp 3757 89
= 3748 3568
imp 3759 89
all 3760
imp 3761 89
* 1034 112
+ 3763 364
s 3764
+ 3765 1
* 1034 17
+ 3767 127
= 3766 3768
imp 3769 89
all 3770
imp 3771 89
+ 3768 1
= 3773 5
imp 3774 89
all 3775
imp 3776 89
= 3766 5
imp 3778 89
all 3779
imp 3780 89
imp 3777 3781
imp 3772 3782
* 1073 127
+ 3784 512
s 3785
+ 3786 1
= 3787 17
imp 3788 89
all 3789
imp 3790 89
= 3787 5
imp 3792 89
all 3793
imp 3794 89
imp 108 3795
imp 3791 3796
all 3797
s 569
spec 125 3799 935
spec 3798 572 3800
spec 3783 569 3801
+ 3547 563
+ 3803 1
= 3804 3568
imp 3805 89
all 3806
imp 3807 89
= 3748 3803
imp 3809 89
all 3810
imp 3811 89
+ 3763 1034
= 3766 3813
imp 3814 89
all 3815
imp 3816 89
+ 3813 1
= 3818 5
imp 3819 89
all 3820
imp 3821 89
imp 3822 3781
imp 3817 3823
+ 568 561
spec 3798 3825 3800
spec 3824 572 3826
+ 3547 561
+ 3828 1
= 3829 3803
imp 3830 89
all 3831
imp 3832 89
= 3748 3828
imp 3834 89
all 3835
imp 3836 89
+ 3763 563
= 3766 3838
imp 3839 89
all 3840
imp 3841 89
+ 3838 1
= 3843 5
imp 3844 89
all 3845
imp 3846 89
imp 3847 3781
imp 3842 3848
+ 568 283
spec 3798 3850 3800
spec 3849 3825 3851
= 3799 3850
= 3747 1
imp 3854 3781
spec 110 3799 935
spec 3855 3850 3856
= 1 3828
addS 568 112
law 3859
refl 3850
law 3861
subst 3858 3850 3799 3860 3862
mp 3853 3857 3863
mp 3837 3852 3864
+ 3547 1
= 3866 3547
imp 3867 89
all 3868
imp 3869 89
+ 3763 1
= 3871 3763
imp 3872 89
all 3873
imp 3874 89
= 1694 5
imp 3876 89
all 3877
imp 3878 89
+ 3763 5
= 3843 3880
imp 3881 89
all 3882
imp 3883 89
imp 3879 3884
imp 3875 3885
+ 3784 1
= 3887 3784
imp 3888 89
all 3889
imp 3890 89
+ 3784 17
+ 3892 1
+ 3784 5
= 3893 3894
imp 3895 89
all 3896
imp 3897 89
imp 108 3898
imp 3891 3899
all 3900
* 1143 364
+ 3902 1
= 3903 112
imp 3904 89
all 3905
imp 3906 89
+ 3902 17
+ 3908 1
= 3909 135
imp 3910 89
all 3911
imp 3912 89
imp 108 3913
imp 3907 3914
all 3915
all 3916
spec 144 568 935
spec 3917 568 3918
spec 3901 283 3919
spec 3886 561 3920
spec 92 568 935
mp 3870 3921 3922
mp 567 3923 935
mp 3833 3865 3924
mp 3812 3827 3925
+ 2166 1
= 3927 3568
imp 3928 89
all 3929
imp 3930 89
= 3804 2166
imp 3932 89
all 3933
imp 3934 89
= 3818 3767
imp 3936 89
all 3937
imp 3938 89
+ 3767 1
= 3940 5
imp 3941 89
all 3942
imp 3943 89
imp 3944 3822
imp 3939 3945
+ 3784 1073
+ 3947 1
= 3948 17
imp 3949 89
all 3950
imp 3951 89
= 3948 5
imp 3953 89
all 3954
imp 3955 89
imp 108 3956
imp 3952 3957
all 3958
spec 125 3825 935
spec 3959 571 3960
spec 3946 572 3961
* 563 168
+ 3963 1
= 3964 2166
imp 3965 89
all 3966
imp 3967 89
= 3804 3963
imp 3969 89
all 3970
imp 3971 89
* 1034 283
= 3818 3973
imp 3974 89
all 3975
imp 3976 89
+ 3973 1
= 3978 5
imp 3979 89
all 3980
imp 3981 89
imp 3982 3822
imp 3977 3983
* 561 6
spec 3959 3985 3960
spec 3984 571 3986
= 3825 3985
= 3803 1
imp 3989 3822
spec 110 3825 935
spec 3990 3985 3991
= 1 3963
mulS 561 5
law 3994
refl 3985
law 3996
subst 3993 3985 3825 3995 3997
mp 3988 3992 3998
mp 3972 3987 3999
= 1694 563
imp 4001 89
all 4002
imp 4003 89
= 1707 1034
imp 4005 89
all 4006
imp 4007 89
= 3978 1182
imp 4009 89
all 4010
imp 4011 89
imp 973 4012
imp 4008 4013
= 3658 1073
imp 4015 89
all 4016
imp 4017 89
* 1073 17
+ 4019 1
= 4020 1213
imp 4021 89
all 4022
imp 4023 89
imp 108 4024
imp 4018 4025
all 4026
+ 1143 1
= 4028 112
imp 4029 89
all 4030
imp 4031 89
* 1143 17
+ 4033 1
= 4034 148
imp 4035 89
all 4036
imp 4037 89
imp 108 4038
imp 4032 4039
all 4040
all 4041
spec 157 561 935
spec 4042 561 4043
spec 4027 6 4044
spec 4014 1 4045
spec 92 561 935
mp 4004 4046 4047
mp 186 4048 935
mp 3968 4000 4049
mp 3935 3962 4050
= 572 572
spec 3929 17 935
mp 4052 4053 3686
intro 4054
mp 3931 4051 4055
mp 3808 3926 4056
mp 3762 3802 4057
= 572 569
= 3568 1
imp 4060 3777
spec 110 572 935
spec 4061 569 4062
= 1 3548
refl 569
law 4065
subst 4064 569 364 935 4066
subst 4060 364 569 4067 935
mp 4059 4063 4068
mp 3758 4058 4069
mp 3752 3753 4070
intro 4071
imp 204 89
spec 559 1 935
spec 558 5 4074
mp 4073 4075 935
mp 186 4072 4076
intro 4077
dne 4078
intro 4079
intro 4080
intro 4081
gen 4082
gen 4083
gen 4084
gen 4085
gen 4086
gen 4087
mp 582 3746 4088
intro 4089
imp 3555 89
spec 210 1 935
spec 209 5 4092
imp 272 264
spec 206 5 935
spec 4094 1 4095
mp 200 4096 935
mp 204 4093 4097
imp 1627 121
spec 110 5 935
spec 4099 1 4100
subst 3555 1 5 935 3679
mp 104 4101 4102
mp 108 935 4103
intro 4104
mp 4091 4098 4105
intro 4106
gen 4107
gen 4108
mp 560 4090 4109
intro 4110
+ 5 317
= 4112 127
spec 2926 317 935
* 5 428
+ 17 4115
= 4116 1
= 25 42
spec 15 5 935
spec 4118 317 4119
subst 4117 318 127 3504 4120
mp 4113 4114 4121
intro 4122
mp 2928 935 4123
intro 4124
gen 4125
mp 321 3496 4126
intro 4127
dne 4128
intro 4129
gen 4130
gen 4131
gen 4132
gen 4133
mp 557 4111 4134
intro 4135
* 6 364
s 4137
* 4138 1
* 2764 17
s 4140
= 4139 4141
imp 4142 89
all 4143
imp 4144 89
imp 853 4145
all 4146
imp 4147 89
all 4148
imp 204 368
imp 229 4150
all 4151
* 6 512
s 4153
* 4154 1
* 1769 17
s 4156
= 4155 4157
imp 4158 89
all 4159
imp 4160 89
imp 423 4161
all 4162
imp 4163 89
all 4164
imp 4165 89
imp 4152 4166
imp 359 4167
spec 442 17 935
spec 4168 5 4169
mp 493 4170 935
mp 500 4171 935
+ 2769 112
= 5 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 3359 4178
imp 4179 89
imp 699 2437
imp 683 4181
all 4182
all 4183
imp 4184 89
imp 4180 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
s 3498
* 427 364
+ 4192 17
* 4191 4193
+ 364 4194
= 4195 462
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 460 4200
imp 4201 89
* 2799 112
s 4203
* 2798 519
+ 4205 127
* 4204 4206
+ 519 4207
= 4208 521
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 518 4213
imp 4214 89
imp 528 4215
imp 511 4216
all 4217
all 4218
imp 4219 89
imp 4202 4220
imp 4221 89
s 308
* 302 127
+ 4224 5
* 4223 4225
+ 127 4226
spec 4188 4227 935
= 25 427
imp 4229 89
all 4230
imp 4231 89
imp 121 1636
spec 175 5 935
spec 4233 302 4234
= 128 427
imp 4236 89
all 4237
imp 4238 89
= 25 127
imp 4240 89
all 4241
imp 4242 89
= 113 364
imp 4244 89
all 4245
imp 4246 89
imp 2207 121
imp 4247 4248
= 128 17
imp 4250 89
all 4251
imp 4252 89
imp 108 635
imp 4253 4254
all 4255
spec 125 5 935
spec 4256 112 4257
spec 4249 302 4258
mp 4243 4259 935
* 51 127
+ 4261 1
= 4262 427
imp 4263 89
all 4264
imp 4265 89
= 128 4261
imp 4267 89
all 4268
imp 4269 89
* 51 364
= 2203 4271
imp 4272 89
all 4273
imp 4274 89
+ 4271 1
= 4276 5
imp 4277 89
all 4278
imp 4279 89
imp 4280 2207
imp 4275 4281
= 2215 17
imp 4283 89
all 4284
imp 4285 89
imp 108 2219
imp 4286 4287
all 4288
* 51 112
spec 125 112 935
spec 4289 4290 4291
spec 4282 302 4292
= 112 4290
imp 3156 2207
spec 110 112 935
spec 4295 4290 4296
= 1 4261
spec 56 112 935
refl 4290
law 4300
subst 4298 4290 112 4299 4301
mp 4294 4297 4302
mp 4270 4293 4303
= 128 127
imp 4305 89
all 4306
imp 4307 89
= 216 283
imp 4309 89
all 4310
imp 4311 89
= 216 561
imp 4313 89
all 4314
imp 4315 89
= 4276 568
imp 4317 89
all 4318
imp 4319 89
imp 2207 4320
imp 4316 4321
= 216 563
imp 4323 89
all 4324
imp 4325 89
* 51 17
+ 4327 1
= 4328 2166
imp 4329 89
all 4330
imp 4331 89
imp 108 4332
imp 4326 4333
all 4334
= 4328 148
imp 4336 89
all 4337
imp 4338 89
imp 108 4339
imp 493 4340
all 4341
all 4342
spec 157 51 935
spec 4343 168 4344
spec 4335 112 4345
spec 4322 112 4346
spec 220 17 935
mp 4312 4347 4348
spec 92 112 935
mp 4308 4349 4350
mp 4266 4304 4351
mp 4239 4260 4352
mp 4232 4235 4353
mp 460 935 4354
* 1 4225
+ 4356 127
* 4357 303
+ 4358 5
= 4227 4359
spec 4197 4357 935
s 470
* 4362 4193
+ 364 4363
* 1 4193
+ 4365 364
* 4366 428
+ 4367 17
= 4364 4368
s 3360
* 2763 512
+ 4371 5
* 4370 4372
+ 512 4373
* 1 4372
+ 4375 512
* 4376 2764
+ 4377 5
= 4374 4378
all 4379
s 3383
* 2798 17
+ 4382 5
* 4381 4383
+ 17 4384
* 1 4383
+ 4386 17
* 4387 2799
+ 4388 5
= 4385 4389
all 4390
all 4391
spec 455 302 935
spec 4392 127 4393
spec 4380 5 4394
spec 4369 1 4395
mp 4360 4361 4396
intro 4397
mp 4199 4355 4398
intro 4399
mp 4202 935 4400
= 3438 4207
imp 4402 89
all 4403
imp 4404 89
* 1385 1
= 4406 5
imp 4407 89
all 4408
imp 4409 89
+ 690 5
= 4411 1932
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 1931 4416
imp 4417 89
imp 4410 4418
imp 1939 4419
+ 4371 112
* 4141 4421
= 169 1941
imp 4423 89
all 4424
imp 4425 89
+ 1946 17
= 723 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
* 1941 1
= 4435 5
imp 4436 89
all 4437
imp 4438 89
+ 723 5
= 4440 4427
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4426 4445
imp 4446 89
imp 4439 4447
imp 4434 4448
all 4449
= 169 2569
imp 4451 89
all 4452
imp 4453 89
+ 2574 17
= 1039 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
* 2569 1
= 4463 5
imp 4464 89
all 4465
imp 4466 89
+ 1039 5
= 4468 4455
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4454 4473
imp 4474 89
imp 4467 4475
imp 4462 4476
all 4477
all 4478
= 1078 462
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 460 4484
imp 4485 89
+ 1078 5
= 4487 462
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 460 4492
imp 4493 89
imp 474 4494
imp 4486 4495
all 4496
all 4497
all 4498
spec 488 512 935
spec 4499 364 4500
spec 4479 5 4501
spec 4450 1 4502
spec 4420 4422 4503
mp 528 4504 935
= 3438 4204
imp 4506 89
all 4507
imp 4508 89
* 1034 519
s 4510
* 4511 127
s 4512
= 4406 4513
imp 4514 89
all 4515
imp 4516 89
* 4513 5
= 4406 4518
imp 4519 89
all 4520
imp 4521 89
imp 4517 4522
= 4435 17
imp 4524 89
all 4525
imp 4526 89
= 4435 69
imp 4528 89
all 4529
imp 4530 89
imp 4527 4531
all 4532
spec 249 4138 935
spec 4533 4141 4534
spec 4523 4421 4535
* 6 519
s 4537
* 4538 1
= 4539 4513
imp 4540 89
all 4541
imp 4542 89
imp 857 4543
spec 4544 5 935
mp 511 4545 935
mp 4509 4536 4546
mp 4405 4505 4547
intro 4548
intro 4549
gen 4550
gen 4551
mp 4219 4401 4552
intro 4553
mp 4222 4228 4554
intro 4555
mp 4190 935 4556
intro 4557
gen 4558
mp 4149 4172 4559
intro 4560
dne 4561
intro 4562
intro 4563
intro 4564
gen 4565
gen 4566
gen 4567
gen 4568
mp 552 4136 4569
intro 4570
mp 460 935 935
intro 4572
intro 4573
mp 468 935 4574
intro 4575
dne 4576
mp 460 935 4577
mp 466 935 935
intro 4579
intro 4580
mp 468 935 4581
intro 4582
dne 4583
+ 512 17
= 4585 4173
imp 4586 89
all 4587
imp 4588 89
= 3360 17
imp 4590 89
all 4591
+ 519 112
+ 2804 127
= 4593 4594
imp 4595 89
all 4596
imp 4597 89
* 8 2764
+ 4599 112
= 4585 4600
spec 4596 8 935
* 18 2799
+ 4603 127
= 2491 4604
* 5 2764
+ 4606 112
= 1 519
refl 512
law 4609
subst 4608 512 4607 935 4610
* 17 2799
+ 4612 127
+ 4613 1
= 4614 4604
= 1 112
* 2799 5
= 1 4617
refl 3360
law 4619
subst 4618 3360 17 935 4620
refl 17
law 4622
subst 4616 17 3360 4621 4623
+ 4613 4617
= 4625 1
* 127 364
* 1 4627
* 1 364
* 5 4627
* 5 364
+ 4631 112
+ 4630 4632
+ 5 4633
+ 4629 4634
+ 4628 4635
+ 1 4636
= 1 4604
= 4604 1
+ 4630 4631
+ 5 4640
+ 4629 4641
+ 4628 4642
+ 1 4643
+ 4644 112
* 364 512
* 5 4646
* 5 512
* 17 4646
* 17 512
+ 4649 4650
+ 17 4651
+ 4648 4652
+ 4647 4653
+ 5 4654
+ 4655 127
= 4656 1
+ 4643 112
+ 1 4658
+ 4654 127
+ 5 4660
= 4661 8
= 4660 1
+ 4642 112
+ 4628 4664
+ 4653 127
+ 4647 4666
+ 4647 1
= 4667 4668
= 4666 1
+ 4641 112
+ 4629 4671
+ 4652 127
+ 4648 4673
+ 4648 1
= 4674 4675
= 4673 1
+ 4640 112
+ 5 4678
+ 4651 127
+ 17 4680
= 4681 25
+ 4651 1
+ 4650 1
+ 4649 4684
= 4683 4685
* 512 519
* 112 4687
+ 4688 5
+ 4689 1
+ 4688 8
= 4690 4691
all 4692
spec 23 4630 935
spec 4693 4631 4694
spec 4686 112 4695
refl 4679
law 4697
subst 4682 4678 4633 4696 4698
+ 4652 1
+ 17 4683
= 4700 4701
+ 112 8
= 159 4703
all 4704
spec 23 5 935
spec 4705 4640 4706
spec 4702 112 4707
subst 4677 4679 4634 4699 4708
refl 4672
law 4710
subst 4676 4671 4634 4709 4711
+ 4653 1
+ 4648 4700
= 4713 4714
* 17 519
+ 4716 5
+ 4717 1
+ 4716 8
= 4718 4719
all 4720
spec 23 4629 935
spec 4721 4641 4722
spec 4715 112 4723
subst 4670 4672 4635 4712 4724
refl 4665
law 4726
subst 4669 4664 4635 4725 4727
+ 4654 1
+ 4647 4713
= 4729 4730
* 17 4687
+ 4732 5
+ 4733 1
+ 4732 8
= 4734 4735
all 4736
spec 23 4628 935
spec 4737 4642 4738
spec 4731 112 4739
subst 4663 4665 4636 4728 4740
refl 4659
law 4742
subst 4662 4658 4636 4741 4743
+ 4655 1
+ 5 4729
= 4745 4746
spec 23 1 935
spec 22 4643 4748
spec 4747 112 4749
subst 4657 4659 4637 4744 4750
= 4604 3535
= 4603 1
+ 4627 364
+ 51 4754
* 13 4755
+ 5 17
+ 4646 512
+ 51 4758
* 4757 4759
= 4760 1
+ 4628 4629
+ 1 4762
+ 4763 4641
+ 4647 4648
+ 5 4765
+ 4766 4652
= 4767 1
+ 4762 4641
+ 1 4769
+ 4765 4652
+ 5 4771
= 4772 8
+ 4765 1
+ 4647 4675
= 4774 4775
spec 4737 4629 4738
spec 4776 4641 4777
refl 4770
law 4779
subst 4773 4769 4643 4778 4780
+ 4766 1
+ 5 4774
= 4782 4783
spec 22 4762 4748
spec 4784 4641 4785
subst 4768 4770 4644 4781 4786
* 1 4755
* 5 4755
+ 4788 4789
* 5 4759
* 17 4759
+ 4791 4792
= 4793 1
+ 4763 4789
+ 4766 4792
= 4796 4782
= 4792 1
* 5 51
* 5 4754
+ 4799 4800
* 17 51
* 17 4758
+ 4802 4803
= 4804 1
+ 5 4800
+ 17 4803
= 4807 25
+ 4646 1
* 17 4809
+ 4649 70
= 4810 4811
* 112 8
+ 148 238
= 4813 4814
all 4815
spec 74 5 935
spec 4816 4627 4817
spec 4812 364 4818
refl 4806
law 4820
subst 4808 4800 4640 4819 4821
+ 1 4803
= 4804 4823
spec 53 5 935
refl 4801
law 4826
subst 4824 4799 5 4825 4827
subst 4805 4806 4641 4822 4828
* 17 216
+ 4802 70
= 4830 4831
spec 4816 51 4817
spec 4832 4754 4833
subst 4798 4801 4641 4829 4834
refl 4795
law 4836
subst 4797 4789 4641 4835 4837
+ 1 4792
= 4793 4839
= 4791 1
* 1 4754
+ 52 4842
* 5 4758
+ 4799 4844
= 4845 1
+ 1 4842
+ 5 4844
= 4848 8
* 5 4809
+ 4647 59
= 4850 4851
spec 74 1 935
spec 73 4627 4853
spec 4852 364 4854
refl 4847
law 4856
subst 4849 4842 4762 4855 4857
+ 1 4844
= 4845 4859
spec 53 1 935
refl 4843
law 4862
subst 4860 52 1 4861 4863
subst 4846 4847 4763 4858 4864
* 5 216
+ 4799 59
= 4866 4867
spec 73 51 4853
spec 4868 4754 4869
subst 4841 4843 4763 4865 4870
refl 4790
law 4872
subst 4840 4788 4763 4871 4873
subst 4794 4795 4764 4838 4874
* 4757 1
+ 59 70
= 4876 4877
spec 80 1 935
spec 79 5 4879
spec 4878 4755 4880
subst 4761 4790 4764 4875 4881
subst 4761 4764 4644 4787 4882
* 13 2764
* 4757 2799
= 4885 4876
= 2799 1
+ 4754 51
+ 4758 51
= 4889 1
+ 51 364
+ 4627 4891
+ 4646 216
+ 51 4809
= 4893 4894
+ 4687 8
+ 4687 1
+ 5 4897
= 4896 4898
all 4899
spec 34 4627 935
spec 4900 51 4901
spec 4895 364 4902
+ 364 51
+ 4627 4904
+ 512 51
+ 4646 4906
= 4907 4809
+ 1 512
= 2215 4909
spec 15 364 935
spec 4910 51 4911
refl 4905
law 4913
subst 4908 4904 4891 4912 4914
+ 4758 1
+ 4646 2215
= 4916 4917
+ 4687 5
+ 4919 1
= 4920 4896
all 4921
spec 23 4627 935
spec 4922 364 4923
spec 4918 51 4924
subst 4890 4905 4892 4915 4925
subst 4890 4892 4755 4903 4926
s 4754
= 1 4889
+ 4754 0
s 4930
+ 4758 0
s 4932
= 4933 193
add0 4754
law 4935
refl 4931
law 4937
subst 4934 4930 4754 4936 4938
addS 4754 0
law 4940
subst 4890 4931 4928 4939 4941
refl 4888
law 4943
subst 4929 4888 4928 4942 4944
= 2799 193
= 2798 1
+ 51 127
* 4948 364
* 4891 512
= 4950 1
+ 364 4627
spec 4910 4627 4911
+ 4271 4627
* 51 512
+ 4955 4646
+ 1 4646
= 4956 4957
spec 56 364 935
refl 4954
law 4960
subst 4958 4271 364 4959 4961
* 4891 1
* 364 1
+ 55 4964
= 4963 4965
+ 51 5
* 4967 1
+ 55 59
= 4968 4969
all 4970
spec 80 51 935
spec 4971 127 4972
spec 4966 364 4973
subst 4951 4954 4952 4962 4974
subst 4951 4952 4754 4953 4975
* 1 512
= 2798 4977
= 563 1
+ 127 51
= 2203 3539
spec 15 127 935
spec 4981 51 4982
= 1 4904
= 4904 1
+ 127 0
s 4986
+ 364 0
s 4988
= 4989 193
add0 127
law 4991
refl 4987
law 4993
subst 4990 4986 127 4992 4994
addS 127 0
law 4996
subst 4985 4987 561 4995 4997
refl 4980
law 4999
subst 4984 4980 561 4998 5000
subst 4979 4980 4948 4983 5001
refl 2763
law 5003
subst 4978 561 4948 5002 5004
subst 4947 4949 4754 4976 5005
refl 2764
law 5007
subst 4946 2763 4754 5006 5008
subst 4887 4928 4888 4945 5009
subst 4887 4888 4755 4927 5010
refl 4884
law 5012
subst 4886 2764 4755 5011 5013
= 4603 2804
spec 4118 1 4119
refl 4599
law 5017
subst 5015 8 13 5016 5018
subst 4753 4884 4756 5014 5019
subst 4753 4756 4644 4883 5020
refl 4600
law 5022
subst 4752 4599 4644 5021 5023
subst 4639 4645 4637 4751 5024
subst 4638 4600 4637 5025 5023
+ 4634 4763
+ 4650 127
+ 4649 5028
+ 17 5029
+ 5030 4766
= 5031 1
+ 4629 4633
+ 4628 5033
+ 1 5034
+ 5 5035
+ 4648 5029
+ 4647 5037
+ 5 5038
+ 17 5039
= 5040 1
+ 5 5034
+ 1 5042
+ 17 5038
+ 5 5044
= 5045 8
= 5044 1
+ 5 5033
+ 4628 5048
+ 17 5037
+ 4647 5050
= 5051 4668
+ 17 4675
+ 4648 25
= 5053 5054
+ 5 113
= 4703 5056
all 5057
spec 34 5 935
spec 5058 4629 5059
spec 5055 4633 5060
refl 5049
law 5062
subst 5052 5048 4635 5061 5063
+ 17 4668
+ 4647 25
= 5065 5066
spec 5058 4628 5059
spec 5067 5033 5068
subst 5047 5049 4636 5064 5069
refl 5043
law 5071
subst 5046 5042 4636 5070 5072
spec 5058 1 5059
spec 32 5034 5074
subst 5041 5043 4637 5073 5075
+ 4633 4763
+ 5 5077
+ 5029 4766
+ 17 5079
= 5080 25
= 5079 1
+ 4629 4632
+ 4628 5083
+ 1 5084
+ 4630 5085
+ 4648 5028
+ 4647 5087
+ 5 5088
+ 4649 5089
= 5090 1
+ 4630 5084
+ 1 5092
+ 4649 5088
+ 5 5094
= 5095 8
= 5094 1
+ 4630 5083
+ 4628 5098
+ 4649 5087
+ 4647 5100
= 5101 4668
+ 4649 4675
+ 4649 1
+ 4648 5104
= 5103 5105
+ 4688 1
+ 5 5107
= 4691 5108
all 5109
spec 34 4630 935
spec 5110 4629 5111
spec 5106 4632 5112
refl 5099
law 5114
subst 5102 5098 5033 5113 5115
+ 4649 4668
+ 4647 5104
= 5117 5118
spec 5110 4628 5111
spec 5119 5083 5120
subst 5097 5099 5034 5116 5121
refl 5093
law 5123
subst 5096 5092 5034 5122 5124
+ 4649 8
+ 5 5104
= 5126 5127
spec 5110 1 5111
spec 5128 5084 5129
subst 5091 5093 5035 5125 5130
+ 4632 4763
+ 4630 5132
+ 5028 4766
+ 4649 5134
= 5135 5104
= 5134 1
+ 4629 112
+ 4628 5138
+ 1 5139
+ 4631 5140
+ 4648 127
+ 4647 5142
+ 5 5143
+ 4650 5144
= 5145 1
+ 4631 5139
+ 1 5147
+ 4650 5143
+ 5 5149
= 5150 8
= 5149 1
+ 4631 5138
+ 4628 5153
+ 4650 5142
+ 4647 5155
= 5156 4668
+ 4650 4675
+ 4648 4684
= 5158 5159
* 112 519
+ 5161 8
+ 5161 1
+ 5 5163
= 5162 5164
all 5165
spec 34 4631 935
spec 5166 4629 5167
spec 5160 112 5168
refl 5154
law 5170
subst 5157 5153 5083 5169 5171
+ 4650 4668
+ 4647 4684
= 5173 5174
spec 5166 4628 5167
spec 5175 5138 5176
subst 5152 5154 5084 5172 5177
refl 5148
law 5179
subst 5151 5147 5084 5178 5180
+ 4650 8
+ 5 4684
= 5182 5183
spec 5166 1 5167
spec 5184 5139 5185
subst 5146 5148 5085 5181 5186
+ 112 4763
+ 4631 5188
+ 127 4766
+ 4650 5190
= 5191 4684
= 5190 1
+ 112 4762
+ 1 5194
+ 127 4765
+ 5 5196
= 5197 8
= 5196 1
+ 112 4629
+ 4628 5200
+ 127 4648
+ 4647 5202
= 5203 4668
= 128 3535
spec 15 112 935
spec 5205 4629 5206
refl 5201
law 5208
subst 5204 5200 5138 5207 5209
+ 127 4668
+ 4647 128
= 5211 5212
+ 364 8
+ 5 2203
= 5214 5215
all 5216
spec 34 112 935
spec 5217 4628 5218
spec 5213 4629 5219
subst 5199 5201 5139 5210 5220
refl 5195
law 5222
subst 5198 5194 5139 5221 5223
+ 127 8
+ 5 128
= 5225 5226
spec 5217 1 5218
spec 5227 4762 5228
subst 5193 5195 5140 5224 5229
refl 5189
law 5231
subst 5192 5188 5140 5230 5232
+ 5028 1
+ 4650 128
= 5234 5235
+ 5161 5
+ 5237 1
= 5238 5162
all 5239
spec 23 4631 935
spec 5240 112 5241
spec 5236 4763 5242
subst 5137 5189 5141 5233 5243
subst 5137 5141 5085 5187 5244
refl 5133
law 5246
subst 5136 5132 5085 5245 5247
+ 5029 1
+ 4649 5234
= 5249 5250
spec 4693 4632 4694
spec 5251 4763 5252
subst 5082 5133 5086 5248 5253
subst 5082 5086 5035 5131 5254
refl 5078
law 5256
subst 5081 5077 5035 5255 5257
+ 5030 1
+ 17 5249
= 5259 5260
spec 4705 4633 4706
spec 5261 4763 5262
subst 5032 5078 5036 5258 5263
subst 5032 5036 4637 5076 5264
+ 4634 3360
+ 5030 4617
= 5267 5259
= 4617 1
* 4755 1
* 4759 5
= 5271 1
* 4754 1
+ 55 5273
* 51 5
* 4758 5
+ 5275 5276
= 5277 1
+ 1 5273
+ 5 5276
= 5280 8
= 5276 1
* 4627 1
+ 5283 4964
* 4646 5
* 512 5
+ 5285 5286
= 5287 1
+ 4628 4964
+ 4647 5286
= 5290 4668
* 512 1
= 5292 4977
spec 66 364 935
spec 5293 1 5294
refl 5289
law 5296
subst 5291 4964 4629 5295 5297
+ 1 5286
= 5287 5299
= 5285 1
* 127 4629
* 364 4648
= 5303 1
* 1 127
* 5305 364
* 4631 1
* 5 4964
= 5307 5308
spec 86 1 935
spec 85 127 5310
spec 5309 364 5311
* 127 1
* 5313 364
* 364 5
* 5315 512
= 5316 4977
= 4964 4629
spec 66 127 935
spec 5318 1 5319
refl 5314
law 5321
subst 5317 5313 5305 5320 5322
= 1 5316
* 5315 1
* 364 59
= 5325 5326
* 5286 1
* 512 59
= 5328 5329
all 5330
spec 86 127 935
spec 5331 1 5332
spec 5327 364 5333
subst 5324 5314 5302 5334 5322
subst 5304 5314 5306 5323 5335
subst 5304 5306 4628 5312 5336
* 127 4964
* 364 5286
= 5339 4964
refl 5338
law 5341
subst 5340 4964 4629 5295 5342
* 4646 1
* 364 5292
= 5344 5345
spec 5331 364 5332
spec 5346 1 5347
subst 5301 5338 5302 5343 5348
subst 5301 5302 4628 5337 5349
refl 5284
law 5351
subst 5300 5283 4628 5350 5352
subst 5288 5289 4762 5298 5353
* 4758 1
+ 5344 5292
= 5355 5356
* 4919 1
* 4687 1
+ 5359 59
= 5358 5360
all 5361
spec 80 4627 935
spec 5362 364 5363
spec 5357 1 5364
subst 5282 5284 4762 5354 5365
refl 5279
law 5367
subst 5281 5273 4762 5366 5368
+ 1 5276
= 5277 5370
spec 56 1 935
refl 5274
law 5373
subst 5371 55 1 5372 5374
subst 5278 5279 4763 5369 5375
* 4759 1
+ 55 5355
= 5377 5378
spec 4971 4754 4972
spec 5379 1 5380
subst 5272 5274 4763 5376 5381
= 4617 64
subst 5383 2764 4755 5011 4620
subst 5269 5270 4763 5382 5384
refl 5266
law 5386
subst 5268 3360 4763 5385 5387
+ 1 4617
= 4625 5389
= 4613 1
= 4613 3535
= 4612 1
= 4612 70
refl 4606
law 5395
subst 5394 2764 4755 5011 5396
subst 5393 4789 4641 4835 5397
refl 4607
law 5399
subst 5392 4606 4641 5398 5400
subst 5391 4671 4634 4709 5401
+ 4607 3360
refl 5403
law 5404
subst 5390 4607 4634 5402 5405
subst 4626 5266 5027 5388 5406
subst 4626 5027 4637 5265 5407
subst 4626 4637 4600 5026 5408
subst 4615 3360 17 4624 5409
subst 4605 4607 512 4611 5410
mp 4601 4602 5411
intro 5412
mp 4598 935 5413
intro 5414
gen 5415
mp 4592 935 5416
intro 5417
dne 5418
mp 4589 935 5419
intro 5420
gen 5421
mp 465 4584 5422
intro 5423
dne 5424
mp 479 4578 5425
intro 5426
intro 5427
intro 5428
gen 5429
gen 5430
gen 5431
gen 5432
gen 5433
mp 489 4571 5434
intro 5435
+ 863 17
* 666 5437
+ 112 5438
= 5439 1
* 5 112
* 1 5441
* 17 112
* 1 5443
* 112 112
* 17 5445
* 1 5446
+ 17 5443
+ 5 5448
+ 5447 5449
+ 5444 5450
+ 5442 5451
+ 64 5452
* 5 5437
+ 5454 112
* 5455 561
+ 5456 17
= 1 5457
= 5457 1
+ 5447 5448
+ 5444 5460
+ 5442 5461
+ 64 5462
+ 5463 5
* 5 17
* 17 127
* 5 5466
* 112 127
* 5 5468
* 127 127
* 112 5470
* 5 5471
+ 112 5468
+ 5472 5473
+ 5469 5474
+ 5467 5475
+ 5465 5476
+ 5477 17
= 5478 1
+ 5462 5
+ 64 5480
+ 5476 17
+ 5465 5482
+ 5465 1
= 5483 5484
= 5482 1
+ 5461 5
+ 5442 5487
+ 5475 17
+ 5467 5489
+ 5467 1
= 5490 5491
= 5489 1
+ 5460 5
+ 5444 5494
+ 5474 17
+ 5469 5496
+ 5469 1
= 5497 5498
= 5496 1
+ 5448 5
+ 5447 5501
+ 5473 17
+ 5472 5503
+ 5472 1
= 5504 5505
= 5503 1
+ 5 5443
+ 17 5508
+ 112 25
+ 17 113
= 5510 5511
all 5227
spec 34 17 935
spec 5513 5 5514
spec 5512 5443 5515
+ 5443 5
+ 17 5517
+ 5468 17
+ 112 5519
= 5520 113
+ 5468 1
+ 1 5468
= 5522 5523
spec 15 5443 935
spec 5524 5 5525
refl 5518
law 5527
subst 5521 5517 5508 5526 5528
+ 5473 1
+ 112 5522
= 5530 5531
+ 2293 1
= 5533 5225
all 5534
spec 23 17 935
spec 5535 5443 5536
spec 5532 5 5537
subst 5507 5518 5509 5529 5538
subst 5507 5509 5449 5516 5539
refl 5502
law 5541
subst 5506 5501 5449 5540 5542
+ 5474 1
+ 5472 5530
= 5544 5545
* 127 858
* 17 5547
+ 5548 5
+ 5549 1
+ 5548 8
= 5550 5551
all 5552
spec 23 5447 935
spec 5553 5448 5554
spec 5546 5 5555
subst 5500 5502 5450 5543 5556
refl 5495
law 5558
subst 5499 5494 5450 5557 5559
+ 5475 1
+ 5469 5544
= 5561 5562
* 17 4627
+ 5564 5
+ 5565 1
+ 5564 8
= 5566 5567
all 5568
spec 23 5444 935
spec 5569 5460 5570
spec 5563 5 5571
subst 5493 5495 5451 5560 5572
refl 5488
law 5574
subst 5492 5487 5451 5573 5575
+ 5476 1
+ 5467 5561
= 5577 5578
* 112 364
* 17 5580
+ 5581 5
+ 5582 1
+ 5581 8
= 5583 5584
all 5585
spec 23 5442 935
spec 5586 5461 5587
spec 5579 5 5588
subst 5486 5488 5452 5576 5589
refl 5481
law 5591
subst 5485 5480 5452 5590 5592
+ 5477 1
+ 5465 5577
= 5594 5595
+ 5517 1
+ 5443 8
= 5597 5598
all 5599
spec 23 64 935
spec 5600 5462 5601
spec 5596 5 5602
subst 5479 5481 5453 5593 5603
= 5457 42
= 5456 1
+ 5444 17
+ 64 5607
+ 51 112
* 5608 5609
+ 5469 112
+ 5465 5611
* 5612 4948
= 5613 1
+ 64 5442
+ 5615 5461
+ 5465 5467
+ 5617 1
+ 5465 5491
= 5618 5619
spec 5600 5442 5601
spec 5620 5461 5621
* 64 5609
* 5607 5609
+ 5623 5624
* 5465 4948
* 5611 4948
+ 5626 5627
= 5628 1
+ 5615 5624
+ 5617 5627
= 5631 5618
= 5627 1
+ 5444 5447
+ 5634 5448
+ 5469 5472
+ 5636 1
+ 5469 5505
= 5637 5638
spec 5569 5447 5570
spec 5639 5448 5640
* 5444 5609
* 17 5609
+ 5642 5643
* 5469 4948
* 112 4948
+ 5645 5646
= 5647 1
+ 5634 5643
+ 5636 5646
= 5650 5637
= 5646 1
+ 4802 5443
* 112 51
+ 5654 5468
= 5655 5523
spec 53 17 935
refl 5653
law 5658
subst 5656 4802 17 5657 5659
* 112 216
+ 5654 238
= 5661 5662
* 127 8
* 127 5
+ 5665 5313
= 5664 5666
all 5667
spec 74 17 935
spec 5668 51 5669
spec 5663 112 5670
subst 5652 5653 5448 5660 5671
refl 5649
law 5673
subst 5651 5643 5448 5672 5674
+ 1 5646
= 5647 5676
= 5645 1
* 5444 51
* 5444 112
+ 5679 5680
* 5469 51
* 5469 127
+ 5682 5683
= 5684 1
+ 5444 5680
+ 5469 5683
= 5687 5498
= 5683 1
* 5443 112
* 1 5690
* 5468 127
* 5 5692
= 5693 59
* 5468 1
* 112 5313
= 5695 5696
* 5665 1
* 127 59
= 5698 5699
all 5700
spec 86 17 935
spec 5701 112 5702
spec 5697 112 5703
refl 5691
law 5705
subst 5694 5690 5446 5704 5706
* 5469 1
* 5 5695
= 5708 5709
spec 85 5443 5310
spec 5710 112 5711
subst 5689 5691 5447 5707 5712
refl 5686
law 5714
subst 5688 5680 5447 5713 5715
+ 1 5683
= 5684 5717
spec 53 5444 935
refl 5681
law 5720
subst 5718 5679 5444 5719 5721
subst 5685 5686 5634 5716 5722
* 5469 216
+ 5682 5708
= 5724 5725
* 5564 8
* 5564 5
* 5564 1
+ 5728 5729
= 5727 5730
all 5731
spec 74 5444 935
spec 5732 51 5733
spec 5726 112 5734
subst 5678 5681 5634 5723 5735
refl 5644
law 5737
subst 5677 5642 5634 5736 5738
subst 5648 5649 5635 5675 5739
* 5611 1
+ 5708 238
= 5741 5742
* 5565 1
+ 5729 59
= 5744 5745
all 5746
spec 80 5444 935
spec 5747 17 5748
spec 5743 5609 5749
subst 5633 5644 5635 5740 5750
subst 5633 5635 5461 5641 5751
refl 5630
law 5753
subst 5632 5624 5461 5752 5754
+ 1 5627
= 5628 5756
= 5626 1
* 64 51
* 64 112
+ 5759 5760
* 5465 51
* 5465 127
+ 5762 5763
= 5764 1
+ 64 5760
+ 5465 5763
= 5767 5484
* 5465 1
* 5 70
= 5769 5770
spec 85 5 5310
spec 5771 112 5772
refl 5766
law 5774
subst 5768 5760 5442 5773 5775
+ 1 5763
= 5764 5777
spec 53 64 935
refl 5761
law 5780
subst 5778 5759 64 5779 5781
subst 5765 5766 5615 5776 5782
* 5465 216
+ 5762 5769
= 5784 5785
* 5443 8
* 5443 5
* 5443 1
+ 5788 5789
= 5787 5790
all 5791
spec 74 64 935
spec 5792 51 5793
spec 5786 112 5794
subst 5758 5761 5615 5783 5795
refl 5625
law 5797
subst 5757 5623 5615 5796 5798
subst 5629 5630 5616 5755 5799
* 5612 1
+ 5769 5741
= 5801 5802
* 5517 1
+ 5789 59
= 5804 5805
all 5806
spec 80 64 935
spec 5807 5607 5808
spec 5803 5609 5809
subst 5614 5625 5616 5800 5810
subst 5614 5616 5463 5622 5811
* 5608 283
* 5612 561
= 5814 5801
= 561 1
+ 112 51
spec 5205 51 5206
= 1 4980
= 4980 1
+ 112 0
s 5821
= 4987 193
add0 112
law 5824
refl 5822
law 5826
subst 5823 5821 112 5825 5827
addS 112 0
law 5829
subst 5820 5822 283 5828 5830
refl 5817
law 5832
subst 5819 5817 283 5831 5833
subst 5816 5817 5609 5818 5834
refl 5813
law 5836
subst 5815 283 5609 5835 5837
* 1 561
= 5456 5839
= 5455 1
+ 64 5444
+ 5842 17
+ 5465 5469
+ 5844 1
+ 5465 5498
= 5845 5846
spec 5600 5444 5601
spec 5847 17 5848
= 5455 2491
= 5454 1
* 1 5508
* 5 25
+ 5465 59
= 5853 5854
spec 73 5 4853
spec 5855 5443 5856
= 5454 59
= 5437 1
= 5437 42
= 5313 5305
spec 66 112 935
spec 5861 17 5862
refl 445
law 5864
subst 5860 348 5443 5863 5865
subst 5859 5517 5508 5526 5866
refl 448
law 5868
subst 5858 445 5508 5867 5869
subst 5851 5852 5842 5857 5870
refl 449
law 5872
subst 5850 448 5842 5871 5873
subst 5841 5843 5608 5849 5874
refl 450
law 5876
subst 5840 449 5608 5875 5877
subst 5606 5813 5610 5838 5878
subst 5606 5610 5463 5812 5879
refl 451
law 5881
subst 5605 450 5463 5880 5882
subst 5459 5464 5453 5604 5883
subst 5458 451 5453 5884 5882
+ 5447 5508
+ 5444 5886
+ 5442 5887
+ 64 5888
+ 17 5889
+ 17 5468
+ 5472 5891
+ 5469 5892
+ 5467 5893
+ 5465 5894
+ 112 5895
= 5896 1
+ 17 5888
+ 64 5898
+ 112 5894
+ 5465 5900
= 5901 5484
= 5900 1
+ 17 5887
+ 5442 5904
+ 112 5893
+ 5467 5906
= 5907 5491
= 5906 1
+ 17 5886
+ 5444 5910
+ 112 5892
+ 5469 5912
= 5913 5498
= 5912 1
+ 5447 5509
+ 112 5891
+ 5472 5917
= 5918 5505
refl 5916
law 5920
subst 5919 5509 5449 5516 5921
+ 112 5505
+ 5472 113
= 5923 5924
spec 5513 5447 5514
spec 5925 5508 5926
subst 5915 5916 5450 5922 5927
refl 5911
law 5929
subst 5914 5910 5450 5928 5930
+ 112 5498
+ 5469 113
= 5932 5933
spec 5513 5444 5514
spec 5934 5886 5935
subst 5909 5911 5451 5931 5936
refl 5905
law 5938
subst 5908 5904 5451 5937 5939
+ 112 5491
+ 5467 113
= 5941 5942
spec 5513 5442 5514
spec 5943 5887 5944
subst 5903 5905 5452 5940 5945
refl 5899
law 5947
subst 5902 5898 5452 5946 5948
+ 112 5484
+ 5465 113
= 5950 5951
spec 5513 64 5514
spec 5952 5888 5953
subst 5897 5899 5453 5949 5954
= 5439 113
= 5438 1
* 1 112
+ 1 5958
+ 51 5959
* 5960 5508
* 5 127
+ 5 5962
+ 51 5963
* 5964 5891
= 5965 1
+ 5442 5634
+ 64 5967
+ 5508 5968
+ 5467 5636
+ 5465 5970
+ 5891 5971
= 5972 1
+ 5447 5443
+ 5444 5974
+ 5442 5975
+ 64 5976
+ 5 5977
+ 5472 5468
+ 5469 5979
+ 5467 5980
+ 5465 5981
+ 17 5982
= 5983 1
+ 5 5976
+ 64 5985
+ 17 5981
+ 5465 5987
= 5988 5484
= 5987 1
+ 5 5975
+ 5442 5991
+ 17 5980
+ 5467 5993
= 5994 5491
= 5993 1
+ 5 5974
+ 5444 5997
+ 17 5979
+ 5469 5999
= 6000 5498
+ 17 5505
+ 5472 25
= 6002 6003
spec 5058 5447 5059
spec 6004 5443 6005
refl 5998
law 6007
subst 6001 5997 5886 6006 6008
+ 17 5498
+ 5469 25
= 6010 6011
spec 5058 5444 5059
spec 6012 5974 6013
subst 5996 5998 5887 6009 6014
refl 5992
law 6016
subst 5995 5991 5887 6015 6017
+ 17 5491
+ 5467 25
= 6019 6020
spec 5058 5442 5059
spec 6021 5975 6022
subst 5990 5992 5888 6018 6023
refl 5986
law 6025
subst 5989 5985 5888 6024 6026
+ 17 5484
+ 5465 25
= 6028 6029
spec 5058 64 5059
spec 6030 5976 6031
subst 5984 5986 5889 6027 6032
+ 5443 5968
+ 5 6034
+ 5468 5971
+ 17 6036
= 6037 25
= 6036 1
+ 5443 5967
+ 64 6040
+ 5468 5970
+ 5465 6042
= 6043 5484
= 6042 1
+ 5443 5634
+ 5442 6046
+ 5468 5636
+ 5467 6048
= 6049 5491
= 6048 1
+ 5443 5447
+ 5444 6052
+ 5468 5472
+ 5469 6054
= 6055 5498
spec 5524 5447 5525
refl 6053
law 6058
subst 6056 6052 5974 6057 6059
+ 5468 5498
+ 5469 5522
= 6061 6062
+ 4627 8
+ 4627 1
+ 5 6065
= 6064 6066
all 6067
spec 34 5443 935
spec 6068 5444 6069
spec 6063 5447 6070
subst 6051 6053 5975 6060 6071
refl 6047
law 6073
subst 6050 6046 5975 6072 6074
+ 5468 5491
+ 5467 5522
= 6076 6077
spec 6068 5442 6069
spec 6078 5634 6079
subst 6045 6047 5976 6075 6080
refl 6041
law 6082
subst 6044 6040 5976 6081 6083
+ 5468 5484
+ 5465 5522
= 6085 6086
spec 6068 64 6069
spec 6087 5967 6088
subst 6039 6041 5977 6084 6089
refl 6035
law 6091
subst 6038 6034 5977 6090 6092
+ 5891 1
+ 17 5522
= 6094 6095
spec 4705 5443 4706
spec 6096 5968 6097
subst 5973 6035 5978 6093 6098
subst 5973 5978 5889 6033 6099
* 51 5508
* 5959 5508
+ 6101 6102
* 51 5891
* 5963 5891
+ 6104 6105
= 6106 1
+ 5508 6102
+ 5891 6105
= 6109 6094
= 6105 1
+ 5442 5447
+ 5842 6112
+ 5467 5472
+ 5844 6114
= 6115 1
+ 5444 6112
+ 64 6117
+ 5469 6114
+ 5465 6119
= 6120 5484
+ 5469 5491
+ 5467 5498
= 6122 6123
+ 5564 1
+ 5 6125
= 5567 6126
all 6127
spec 34 5444 935
spec 6128 5442 6129
spec 6124 5447 6130
refl 6118
law 6132
subst 6121 6117 5967 6131 6133
spec 5847 6112 5848
subst 6116 6118 5968 6134 6135
* 5958 5508
+ 5852 6137
* 5 5891
* 5962 5891
+ 6139 6140
= 6141 1
+ 5842 6137
+ 5844 6140
= 6144 5845
= 6140 1
* 5958 5
* 5958 5443
+ 6147 6148
* 5962 17
* 5962 5468
+ 6150 6151
= 6152 1
+ 5442 6148
+ 5467 6151
= 6155 5491
= 6151 1
* 112 5443
* 1 6158
* 127 5468
* 5 6160
= 6161 59
= 6160 1
* 348 112
* 863 127
= 6165 5305
refl 6164
law 6167
subst 6166 348 5443 5863 6168
= 1 6165
* 863 1
* 127 238
= 6171 6172
all 5327
spec 86 112 935
spec 6174 17 6175
spec 6173 112 6176
subst 6170 6164 6158 6177 6168
subst 6163 6164 5690 6169 6178
subst 6163 5690 5446 5704 6179
refl 6159
law 6181
subst 6162 6158 5446 6180 6182
* 5962 1
* 5 5313
= 6184 6185
spec 85 112 5310
spec 6186 5443 6187
subst 6157 6159 5447 6183 6188
refl 6154
law 6190
subst 6156 6148 5447 6189 6191
+ 1 6151
= 6152 6193
= 6150 1
* 1 148
* 5 146
= 6197 59
spec 5861 5 5862
refl 6196
law 6200
subst 6198 148 5441 6199 6201
spec 6186 5 6187
subst 6195 6196 5442 6202 6203
refl 6149
law 6205
subst 6194 6147 5442 6204 6206
subst 6153 6154 6112 6192 6207
* 5962 25
+ 6150 6184
= 6209 6210
* 17 364
* 6212 8
* 6212 5
* 6212 1
+ 6214 6215
= 6213 6216
all 6217
spec 74 5958 935
spec 6218 5 6219
spec 6211 5443 6220
subst 6146 6149 6112 6208 6221
refl 6143
law 6223
subst 6145 6137 6112 6222 6224
+ 1 6140
= 6141 6226
refl 6138
law 6228
subst 6227 5852 5842 5857 6229
subst 6142 6143 6113 6225 6230
* 5963 1
+ 59 6184
= 6232 6233
spec 79 5958 4879
spec 6234 5508 6235
subst 6111 6138 6113 6231 6236
subst 6111 6113 5968 6136 6237
refl 6108
law 6239
subst 6110 6102 5968 6238 6240
+ 1 6105
= 6106 6242
= 6104 1
* 51 5443
+ 5275 6245
* 51 5468
+ 4327 6247
= 6248 1
+ 5 6245
+ 17 6247
= 6251 25
spec 56 5443 935
refl 6250
law 6254
subst 6252 6245 5443 6253 6255
+ 1 6247
= 6248 6257
spec 56 5 935
refl 6246
law 6260
subst 6258 5275 5 6259 6261
subst 6249 6250 5508 6256 6262
* 51 25
+ 4327 55
= 6264 6265
* 51 8
+ 5275 55
= 6267 6268
all 6269
spec 74 51 935
spec 6270 5 6271
spec 6266 5443 6272
subst 6244 6246 5508 6263 6273
refl 6103
law 6275
subst 6243 6101 5508 6274 6276
subst 6107 6108 5969 6241 6277
* 5964 1
+ 55 6232
= 6279 6280
spec 4971 5959 4972
spec 6281 5508 6282
subst 5966 6103 5969 6278 6283
subst 5966 5969 5889 6100 6284
* 5960 445
* 5964 5437
= 6287 6279
refl 6286
law 6289
subst 6288 445 5508 5867 6290
* 1 5437
= 5438 6292
= 666 1
+ 5959 51
+ 5963 51
= 6296 1
+ 51 5958
+ 1 6298
+ 5 216
+ 51 8
= 6300 6301
spec 34 1 935
spec 33 51 6303
spec 6302 5958 6304
+ 5958 51
+ 1 6306
+ 5962 51
+ 5 6308
= 6309 8
+ 5962 1
+ 1 5962
= 6311 6312
spec 15 5958 935
spec 6313 51 6314
refl 6307
law 6316
subst 6310 6306 6298 6315 6317
+ 5963 1
+ 5 6311
= 6319 6320
spec 22 5958 4748
spec 6321 51 6322
subst 6297 6307 6299 6318 6323
subst 6297 6299 5960 6305 6324
s 5959
= 1 6296
+ 5959 0
s 6328
+ 5963 0
s 6330
= 6331 193
add0 5959
law 6333
refl 6329
law 6335
subst 6332 6328 5959 6334 6336
addS 5959 0
law 6338
subst 6297 6329 6326 6337 6339
refl 6295
law 6341
subst 6327 6295 6326 6340 6342
= 666 193
= 568 1
* 5609 1
* 4948 5
= 6347 1
+ 55 238
+ 5275 5665
= 6350 1
+ 1 238
+ 5 5665
= 6353 8
spec 5861 1 5862
refl 6352
law 6356
subst 6354 238 5958 6355 6357
+ 1 5665
= 6350 6359
refl 6349
law 6361
subst 6360 55 1 5372 6362
subst 6351 6352 5959 6358 6363
* 4948 1
+ 55 5313
= 6365 6366
spec 4971 112 4972
spec 6367 1 6368
subst 6348 6349 5959 6364 6369
= 568 64
refl 288
law 6372
subst 6371 283 5609 5835 6373
subst 6345 6346 5959 6370 6374
refl 444
law 6376
subst 6344 288 5959 6375 6377
subst 6294 6326 6295 6343 6378
subst 6294 6295 5960 6325 6379
refl 446
law 6381
subst 6293 444 5960 6380 6382
subst 5957 6286 5961 6291 6383
subst 5957 5961 5889 6285 6384
refl 447
law 6386
subst 5956 446 5889 6385 6387
subst 5440 5890 5453 5955 6388
subst 5440 5453 451 5885 6389
gen 6390
gen 6391
gen 6392
gen 6393
mp 456 5436 6394
intro 6395
imp 423 4145
all 6397
imp 6398 89
all 6399
imp 6400 89
imp 204 6401
all 6402
spec 6402 1 935
spec 92 1 935
mp 92 6404 6405
intro 6406
imp 287 4145
all 6408
imp 6409 89
all 6410
imp 6411 89
imp 379 6412
imp 6402 6413
all 6414
imp 849 434
all 6416
imp 6417 89
all 6418
imp 6419 89
imp 97 6420
ind 6402
* 6 112
s 6423
* 6424 1
* 303 0
s 6426
= 6425 6427
imp 6428 89
all 6429
imp 6430 89
imp 849 6431
all 6432
spec 6418 0 935
spec 181 1 935
imp 97 186
imp 885 6436
spec 1023 0 1024
spec 6437 1 6438
mp 849 6439 935
spec 97 1 935
mp 97 6440 6441
mp 180 6435 6442
intro 6443
dne 6444
intro 6445
gen 6446
mp 6433 6434 6447
intro 6448
intro 6449
mp 6421 6422 6450
spec 3319 5 3320
mp 102 6452 3322
mp 379 6453 935
mp 204 935 6454
* 2799 17
s 6456
= 4155 6457
imp 6458 89
all 6459
imp 6460 89
imp 1135 6461
all 6462
imp 6463 89
all 6464
imp 6465 89
* 384 5
= 6467 4370
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
= 113 112
imp 6474 89
all 6475
imp 6476 89
* 514 5
= 6478 4381
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 853 6485
imp 4308 6486
imp 2797 6487
imp 2790 6488
imp 2375 2847
imp 229 6490
all 6491
* 685 5
s 4406
= 6493 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 379 6501
imp 2928 6502
imp 6492 6503
imp 2843 6504
all 6505
= 216 519
imp 6507 89
all 6508
imp 6509 89
= 59 690
imp 6511 89
all 6512
imp 6513 89
imp 363 6514
imp 229 6515
all 6516
* 718 5
* 2040 1
s 6519
= 6518 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 379 6527
imp 375 6528
imp 6517 6529
imp 6510 6530
all 6531
all 6532
spec 400 112 935
spec 6533 17 6534
spec 6506 17 6535
spec 6489 5 6536
mp 359 6537 935
mp 371 6538 935
spec 92 17 935
mp 6477 6539 6540
mp 740 6541 935
= 7 563
imp 6543 89
all 6544
imp 6545 89
* 4511 17
s 6547
= 4539 6548
imp 6549 89
all 6550
imp 6551 89
imp 6546 6552
all 6553
imp 6554 89
all 6555
imp 6556 89
= 7 1034
imp 6558 89
all 6559
imp 6560 89
* 3072 1
* 3103 17
s 6563
= 6562 6564
imp 6565 89
all 6566
imp 6567 89
imp 6561 6568
all 6569
imp 6570 89
all 6571
imp 6572 89
* 127 6548
+ 6574 17
* 4511 6575
s 6576
= 4539 6577
imp 6578 89
all 6579
imp 6580 89
imp 6546 6581
all 6582
* 17 4370
+ 6584 1
spec 6571 6585 935
* 718 1
= 6587 5
imp 6588 89
all 6589
imp 6590 89
s 4617
* 4204 6592
* 112 6592
+ 6594 5
* 2799 6595
s 6596
= 1 6577
* 4511 1
s 6599
* 127 6600
+ 6601 1
* 4511 6602
s 6603
* 4513 6600
= 6604 6605
* 3103 1
s 6607
* 5 6608
+ 6609 1
* 3103 6610
s 6611
* 3103 5
s 6613
* 6614 6608
= 6612 6615
all 6616
spec 411 2799 935
spec 6617 112 6618
spec 6606 5 6619
refl 6597
law 6621
subst 6598 6597 6593 6620 6622
= 1 127
imp 6624 89
* 4513 6548
= 4539 6626
imp 6627 89
all 6628
imp 6629 89
* 3103 364
s 6631
= 6587 6632
imp 6633 89
all 6634
imp 6635 89
* 6632 5
= 6587 6637
imp 6638 89
all 6639
imp 6640 89
imp 6636 6641
= 4463 17
imp 6643 89
all 6644
imp 6645 89
= 4463 69
imp 6647 89
all 6648
imp 6649 89
imp 6646 6650
all 6651
* 193 512
s 6653
spec 249 6654 935
spec 6652 4204 6655
spec 6642 6592 6656
= 6562 6632
imp 6658 89
all 6659
imp 6660 89
imp 857 6661
spec 6662 1 935
spec 209 127 4092
spec 252 1 935
spec 251 127 6665
mp 6546 6666 935
mp 2211 6664 6667
mp 6625 6668 935
mp 761 6663 6669
mp 4543 6657 6670
mp 6630 935 6671
intro 6672
* 3103 112
s 6674
* 6632 6675
= 6562 6676
imp 6677 89
all 6678
imp 6679 89
subst 3555 1 127 935 3679
* 1034 690
s 6682
* 6683 1
= 6684 5
imp 6685 89
all 6686
imp 6687 89
* 6592 4204
= 1 6626
* 4513 1
* 1 4513
= 6691 6692
spec 66 4204 935
spec 6693 6592 6694
refl 6593
law 6696
subst 6690 6593 6689 6695 6697
* 2010 1
= 6699 6548
imp 6700 89
all 6701
imp 6702 89
= 6684 6675
imp 6704 89
all 6705
imp 6706 89
* 6675 5
= 6684 6708
imp 6709 89
all 6710
imp 6711 89
imp 6707 6712
* 1073 723
s 6714
* 6715 1
= 6716 17
imp 6717 89
all 6718
imp 6719 89
= 6716 69
imp 6721 89
all 6722
imp 6723 89
imp 6720 6724
all 6725
spec 249 1981 935
spec 6726 6592 6727
spec 6713 4204 6728
* 1981 17
= 6730 6592
spec 6701 17 935
mp 6731 6732 935
intro 6733
mp 6703 6729 6734
subst 6688 6689 6593 6698 6735
subst 6680 127 1 6681 6736
mp 6630 935 6737
intro 6738
mp 6625 6673 6739
intro 6740
dne 6741
subst 6591 6593 6597 6623 6742
intro 6743
gen 6744
mp 6583 6586 6745
intro 6746
mp 6573 935 6747
intro 6748
gen 6749
mp 6470 935 6750
intro 6751
dne 6752
mp 6557 935 6753
intro 6754
gen 6755
mp 6473 6542 6756
intro 6757
dne 6758
mp 6466 935 6759
intro 6760
gen 6761
mp 6400 6455 6762
intro 6763
dne 6764
intro 6765
intro 6766
gen 6767
mp 6415 6451 6768
mp 6403 6407 6769
intro 6770
intro 6771
gen 6772
gen 6773
mp 443 6396 6774
intro 6775
s 148
* 17 6777
+ 6778 5
* 112 6779
s 6780
= 6781 1
* 17 17
* 5 6783
* 1 6784
* 1 17
+ 6786 5465
+ 6785 6787
+ 51 6788
s 348
* 6790 6777
= 1 6791
= 6791 1
+ 51 5465
+ 51 6786
* 6794 6795
+ 51 5443
+ 51 5441
* 6797 6798
= 6799 1
+ 6785 5465
+ 6795 6801
* 5 5446
+ 6803 5443
+ 6798 6804
= 6805 1
+ 6786 6801
+ 51 6807
+ 5441 6804
+ 51 6809
= 6810 216
+ 6803 1
+ 5441 6812
+ 5441 1
+ 6803 6814
= 6813 6815
+ 5466 8
+ 5466 1
+ 5 6818
= 6817 6819
all 6820
spec 34 6786 935
spec 6821 6785 6822
spec 6816 5465 6823
refl 6808
law 6825
subst 6811 6807 6788 6824 6826
+ 6798 1
+ 51 6814
= 6828 6829
+ 4967 1
= 6831 6301
all 6832
spec 23 51 935
spec 6833 6786 6834
spec 6830 6801 6835
subst 6806 6808 6789 6827 6836
* 51 6795
* 5465 6795
+ 6838 6839
* 51 6798
* 5443 6798
+ 6841 6842
= 6843 1
+ 6795 6839
+ 6798 6842
= 6846 6828
= 6842 1
+ 5465 6785
+ 5443 1
+ 1 5443
= 6850 6851
spec 15 5465 935
spec 6852 6785 6853
* 5465 6786
+ 5762 6855
* 5443 51
* 5443 5441
+ 6857 6858
= 6859 1
+ 5465 6855
+ 5443 6858
= 6862 6850
= 6858 1
* 1 6783
* 5 6865
* 5 5445
* 17 6867
= 6868 1
* 64 6783
spec 5771 6783 5772
* 59 6783
* 69 5445
* 1 5445
= 6873 6874
= 70 6786
spec 66 5 935
spec 6876 1 6877
refl 6872
law 6879
subst 6875 59 64 6878 6880
= 1 6873
* 148 1
* 112 59
= 6883 6884
all 6885
spec 86 5 935
spec 6886 1 6887
spec 84 6783 6888
subst 6882 6872 6866 6889 6880
subst 6869 6872 6870 6881 6890
subst 6869 6870 6785 6871 6891
* 17 6786
* 5 6893
* 112 5441
* 17 6895
= 6896 70
= 6895 1
* 6786 17
* 5441 1
* 5 238
= 6900 6901
spec 85 17 5310
spec 6902 17 6903
* 70 17
* 148 112
= 6906 5958
= 238 5958
spec 66 17 935
spec 6908 1 6909
refl 6905
law 6911
subst 6907 70 6786 6910 6912
= 1 6906
spec 5701 1 5702
spec 6885 17 6915
subst 6914 6905 6893 6916 6912
subst 6898 6905 6899 6913 6917
subst 6898 6899 6865 6904 6918
refl 6894
law 6920
subst 6897 6893 6865 6919 6921
* 17 238
= 5789 6923
spec 6886 17 6887
spec 6924 6786 6925
subst 6864 6894 6866 6922 6926
subst 6864 6866 6785 6892 6927
refl 6861
law 6929
subst 6863 6855 6785 6928 6930
+ 1 6858
= 6859 6932
spec 53 5465 935
refl 6856
law 6935
subst 6933 5762 5465 6934 6936
subst 6860 6861 6849 6931 6937
* 5443 216
+ 6857 5789
= 6939 6940
* 5468 8
* 5468 5
+ 6943 5695
= 6942 6944
all 6945
spec 74 5465 935
spec 6946 51 6947
spec 6941 6786 6948
subst 6848 6856 6849 6938 6949
subst 6848 6849 6801 6854 6950
refl 6845
law 6952
subst 6847 6839 6801 6951 6953
+ 1 6842
= 6843 6955
= 6841 1
* 51 51
* 51 6786
+ 6958 6959
* 51 5441
+ 6958 6961
= 6962 1
+ 51 6959
+ 51 6961
= 6965 216
spec 56 6786 935
refl 6964
law 6968
subst 6966 6959 6786 6967 6969
+ 1 6961
= 6962 6971
spec 56 51 935
refl 6960
law 6974
subst 6972 6958 51 6973 6975
subst 6963 6964 6795 6970 6976
* 51 216
+ 6958 55
= 6978 6979
spec 6270 51 6271
spec 6980 6786 6981
subst 6957 6960 6795 6977 6982
refl 6840
law 6984
subst 6956 6838 6795 6983 6985
subst 6844 6845 6802 6954 6986
* 6797 1
+ 55 5789
= 6988 6989
spec 4971 5465 4972
spec 6990 6795 6991
subst 6800 6840 6802 6987 6992
subst 6800 6802 6789 6837 6993
* 6794 402
* 6797 6777
= 6996 6988
= 6777 1
+ 6786 51
+ 1 5441
= 6814 7000
spec 15 6786 935
spec 7001 51 7002
s 6786
+ 5441 51
= 1 7005
= 7005 1
+ 6786 0
s 7008
+ 5441 0
s 7010
= 7011 193
add0 6786
law 7013
refl 7009
law 7015
subst 7012 7008 6786 7014 7016
addS 6786 0
law 7018
subst 7007 7009 7004 7017 7019
refl 6999
law 7021
subst 7006 6999 7004 7020 7022
= 6777 193
refl 402
law 7025
subst 7024 70 6786 6910 7026
subst 6998 7004 6999 7023 7027
subst 6998 6999 6795 7003 7028
refl 6995
law 7030
subst 6997 402 6795 7029 7031
* 1 6777
= 6791 7033
= 6790 1
+ 5465 51
spec 6852 51 6853
s 5465
+ 5443 51
= 1 7039
= 7039 1
+ 5465 0
s 7042
+ 5443 0
s 7044
= 7045 193
add0 5465
law 7047
refl 7043
law 7049
subst 7046 7042 5465 7048 7050
addS 5465 0
law 7052
subst 7041 7043 7038 7051 7053
refl 7036
law 7055
subst 7040 7036 7038 7054 7056
= 6790 193
spec 6908 5 6909
refl 407
law 7060
subst 7058 69 5465 7059 7061
subst 7035 7038 7036 7057 7062
subst 7035 7036 6794 7037 7063
refl 408
law 7065
subst 7034 407 6794 7064 7066
subst 6793 6995 6796 7032 7067
subst 6793 6796 6789 6994 7068
subst 6792 408 6789 7069 7066
+ 6788 51
+ 5441 5443
+ 6803 7072
+ 7073 51
= 7074 1
+ 51 6787
+ 6785 7076
+ 6803 216
+ 51 6812
= 7078 7079
* 17 5471
+ 7081 8
+ 7081 1
+ 5 7083
= 7082 7084
all 7085
spec 34 6785 935
spec 7086 51 7087
spec 7080 6787 7088
+ 6787 51
+ 6785 7090
+ 7072 51
+ 6803 7092
= 7093 6812
= 7092 1
+ 6786 6794
+ 5441 216
= 7097 6829
spec 6821 51 6822
spec 7098 5465 7099
+ 6786 7036
+ 5441 7039
= 7102 6814
refl 7101
law 7104
subst 7103 7036 6794 7037 7105
+ 7072 1
+ 5441 6850
= 7107 7108
+ 5466 5
+ 7110 1
= 7111 6817
all 7112
spec 23 6786 935
spec 7113 5465 7114
spec 7109 51 7115
subst 7095 7101 7096 7106 7116
subst 7095 7096 7076 7100 7117
refl 7091
law 7119
subst 7094 7090 7076 7118 7120
+ 7073 1
+ 6803 7107
= 7122 7123
+ 7081 5
+ 7125 1
= 7126 7082
all 7127
spec 23 6785 935
spec 7128 6787 7129
spec 7124 51 7130
subst 7075 7091 7077 7121 7131
subst 7075 7077 6789 7089 7132
s 6788
= 1 7074
+ 6788 0
s 7136
+ 7073 0
s 7138
= 7139 193
add0 6788
law 7141
refl 7137
law 7143
subst 7140 7136 6788 7142 7144
addS 6788 0
law 7146
subst 7075 7137 7134 7145 7147
refl 7071
law 7149
subst 7135 7071 7134 7148 7150
= 6781 193
= 6780 1
* 1 5465
+ 7154 5
+ 1 7155
* 17 7156
* 5 5443
+ 7158 17
+ 5 7159
* 112 7160
= 7161 1
* 17 7155
+ 70 7163
* 112 7159
+ 148 7165
= 7166 1
+ 6786 7163
+ 5441 7165
= 7169 6814
= 7165 1
* 17 7154
+ 7172 69
* 112 7158
+ 7174 348
= 7175 1
+ 6785 69
+ 6803 348
= 7178 6812
refl 7177
law 7180
subst 7179 69 5465 7059 7181
+ 1 348
= 7175 7183
= 7174 1
* 17 5465
* 1 7186
* 5 6158
= 7188 59
= 6158 1
* 5465 17
spec 6924 17 6925
* 69 17
= 6164 5958
refl 7193
law 7195
subst 7194 69 5465 7059 7196
= 1 6164
* 348 1
* 112 70
= 7199 7200
spec 5701 5 5702
spec 7201 17 7202
subst 7198 7193 7186 7203 7196
subst 7190 7193 7191 7197 7204
subst 7190 7191 6784 7192 7205
refl 7187
law 7207
subst 7189 7186 6784 7206 7208
* 6786 5465
spec 6902 5465 6903
* 70 5465
* 148 5443
= 7213 5444
refl 7212
law 7215
subst 7214 70 6786 6910 7216
= 1 7213
spec 6885 5465 6915
subst 7218 7212 7172 7219 7216
subst 7185 7212 7210 7217 7220
subst 7185 7210 7187 7211 7221
subst 7185 7187 6785 7209 7222
refl 7173
law 7224
subst 7184 7172 6785 7223 7225
subst 7176 7177 6801 7182 7226
+ 7158 1
* 112 7228
+ 7174 238
= 7229 7230
spec 5668 7154 5669
spec 7231 5 7232
subst 7171 7173 6801 7227 7233
refl 7168
law 7235
subst 7170 7163 6801 7234 7236
+ 1 7165
= 7166 7238
refl 7164
law 7240
subst 7239 70 6786 6910 7241
subst 7167 7168 6807 7237 7242
spec 5668 1 5669
spec 4815 7155 7244
subst 7162 7164 6807 7243 7245
subst 7162 6807 6788 6824 7246
= 6780 238
= 6779 1
+ 7155 1
+ 7159 5
= 7251 1
+ 7154 13
+ 7158 8
+ 5 7228
= 7254 7255
* 17 5468
+ 7257 8
+ 7257 1
+ 5 7259
= 7258 7260
all 7261
spec 34 7154 935
spec 7262 1 7263
spec 7256 5 7264
+ 7154 8
+ 7158 18
= 7267 7228
refl 7266
law 7269
subst 7268 8 13 5016 7270
+ 7159 1
+ 7158 25
= 7272 7273
+ 7257 5
+ 7275 1
= 7276 7258
all 7277
spec 23 7154 935
spec 7278 5 7279
spec 7274 1 7280
subst 7252 7266 7253 7271 7281
subst 7252 7253 7156 7265 7282
= 6779 13
= 6778 1
* 5 6795
* 17 6798
= 7287 1
+ 5 7154
spec 4118 7154 4119
* 5 6786
+ 4799 7291
* 17 5441
+ 4802 7293
= 7294 1
+ 5 7291
+ 17 7293
= 7297 25
= 7293 1
* 64 17
spec 5771 17 5772
* 59 17
* 69 112
= 7303 5958
refl 7302
law 7305
subst 7304 59 64 6878 7306
= 1 7303
spec 84 17 6888
subst 7308 7302 7291 7309 7306
subst 7299 7302 7300 7307 7310
subst 7299 7300 7154 7301 7311
refl 7296
law 7313
subst 7298 7291 7154 7312 7314
+ 1 7293
= 7294 7316
refl 7292
law 7318
subst 7317 4799 5 4825 7319
subst 7295 7296 7289 7315 7320
spec 4832 6786 4833
subst 7288 7292 7289 7321 7322
subst 7288 7289 7155 7290 7323
= 6778 70
refl 403
law 7326
subst 7325 402 6795 7029 7327
subst 7285 7286 7155 7324 7328
refl 404
law 7330
subst 7284 403 7155 7329 7331
subst 7249 7250 7156 7283 7332
refl 405
law 7334
subst 7248 404 7156 7333 7335
subst 7153 7157 6788 7247 7336
refl 406
law 7338
subst 7152 405 6788 7337 7339
subst 6782 7134 7071 7151 7340
subst 6782 7071 6789 7133 7341
subst 6782 6789 408 7070 7342
gen 7343
gen 7344
gen 7345
mp 412 6776 7346
intro 7347
* 1769 5
* 1981 1
s 7350
= 7349 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
= 58 364
imp 7359 89
all 7360
spec 2796 193 935
spec 220 1 935
mp 220 7362 7363
= 113 127
imp 7365 89
all 7366
imp 7367 89
imp 635 186
imp 2681 7369
spec 1023 17 1024
spec 7370 112 7371
+ 193 5
= 7373 17
spec 421 5 935
+ 6 17
= 7376 1
+ 51 13
+ 168 5
= 1 7379
= 7379 1
+ 51 17
+ 7382 5
= 7383 1
+ 51 18
= 7385 216
refl 6301
law 7387
subst 7386 8 13 5016 7388
+ 7382 1
+ 51 25
= 7390 7391
spec 6833 5 6834
spec 7392 1 7393
subst 7384 6301 7378 7389 7394
= 7379 13
= 168 1
+ 5 51
spec 4118 51 4119
+ 17 51
= 1 7400
= 7400 1
+ 5 0
s 7403
+ 17 0
s 7405
= 7406 193
add0 5
law 7408
refl 7404
law 7410
subst 7407 7403 5 7409 7411
addS 5 0
law 7413
subst 7402 7404 6 7412 7414
refl 7398
law 7416
subst 7401 7398 6 7415 7417
subst 7397 7398 4967 7399 7418
refl 7
law 7420
subst 7396 6 4967 7419 7421
subst 7381 6831 7378 7395 7422
subst 7380 7 7378 7423 7421
+ 216 5
spec 6833 1 6834
spec 6832 5 7426
= 7376 42
= 6 1
+ 1 51
spec 15 1 935
spec 14 51 7431
= 1 7398
= 7398 1
+ 1 0
s 7435
= 7404 193
add0 1
law 7438
refl 7436
law 7440
subst 7437 7435 1 7439 7441
addS 1 0
law 7443
subst 7434 7436 193 7442 7444
refl 7430
law 7446
subst 7433 7430 193 7445 7447
subst 7429 7430 216 7432 7448
refl 7373
law 7450
subst 7428 193 216 7449 7451
subst 7377 7425 7378 7427 7452
subst 7377 7378 7 7424 7453
subst 7377 7 17 935 7454
mp 7374 7375 7455
intro 7456
mp 423 7372 7457
mp 7368 7458 935
mp 853 7364 7459
* 2950 5
s 6699
= 7461 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
* 1769 1
* 1768 1768
* 1768 7471
s 7472
= 7470 7473
imp 7474 89
all 7475
= 216 1768
imp 7477 89
all 7478
imp 7479 89
spec 346 380 935
= 216 568
imp 7482 89
all 7483
imp 7484 89
imp 229 7485
imp 4316 7486
spec 236 168 935
spec 7487 364 7488
mp 4312 7489 4348
mp 2843 7490 935
mp 7480 7481 7491
* 563 690
s 7493
* 7494 5
s 6684
= 7495 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
* 561 17
* 561 2949
* 7504 7505
+ 7506 5
* 2950 7507
= 7508 7462
imp 7509 89
all 7510
imp 7511 89
* 283 5
* 283 1768
* 7513 7514
+ 7515 1
spec 7501 7516 935
* 1769 7516
* 1981 7515
s 7519
= 7518 7520
spec 7510 7515 935
= 7508 1
* 1769 7515
+ 7524 7470
* 2950 7506
+ 7526 7461
= 7527 1
+ 7524 7473
* 2949 2949
* 2949 7530
s 7531
+ 7526 7532
= 7533 1
* 513 7515
s 7535
+ 7524 7536
* 1384 7506
s 7538
+ 7526 7539
= 7540 1
+ 1769 513
* 7542 7515
s 7543
+ 2950 1384
* 7545 7506
s 7546
* 1 7506
s 7548
= 7547 7549
= 1 2010
= 2010 1
+ 283 168
* 7553 512
s 7554
+ 561 283
* 7556 519
s 7557
= 7558 1
+ 1768 513
s 7560
= 1 7545
+ 2950 1
+ 2949 1
s 7564
= 7563 7565
spec 11 1768 935
spec 7566 513 7567
refl 7542
law 7569
subst 7562 7542 7561 7568 7570
= 7558 193
* 7556 1
+ 571 288
= 7573 7574
+ 563 5
* 7576 1
+ 3551 59
= 7577 7578
all 7579
spec 80 283 935
spec 7580 168 7581
spec 7575 512 7582
refl 7555
law 7584
subst 7572 7554 7560 7583 7585
subst 7559 7561 7542 7571 7586
* 1 519
s 7588
= 2010 7589
+ 283 17
s 7591
= 1 7556
addS 283 17
law 7594
refl 7553
law 7596
subst 7593 7553 7592 7595 7597
= 563 193
+ 561 112
= 1 7600
refl 7591
law 7602
subst 7601 7591 127 935 7603
refl 561
law 7605
subst 7599 127 7591 7604 7606
subst 4979 7592 7553 7598 7607
refl 1981
law 7609
subst 7590 561 7553 7608 7610
subst 7552 7555 7542 7587 7611
subst 7551 1981 7542 7612 7610
refl 7544
law 7614
subst 7550 7542 1981 7613 7615
+ 7524 7535
s 7617
+ 7526 7538
s 7619
= 7620 193
= 1 7546
* 7545 1
* 2950 1
* 1384 1
+ 7624 7625
= 7623 7626
+ 7494 5
* 7628 1
* 7494 1
+ 7630 59
= 7629 7631
all 7632
spec 80 1769 935
spec 7633 513 7634
spec 7627 7515 7635
refl 7543
law 7637
subst 7622 7543 7617 7636 7638
refl 7618
law 7640
subst 7621 7617 7543 7639 7641
addS 7524 7535
law 7643
subst 7541 7618 7544 7642 7644
subst 7541 7544 7520 7616 7645
+ 7526 193
= 7533 7647
= 1 7538
= 7538 1
* 168 7513
* 512 7514
* 7651 7652
* 519 7505
* 1 7654
= 7655 7531
* 283 7504
= 1 7657
= 7657 1
* 168 5
* 283 7660
* 283 17
* 561 7662
= 7663 571
refl 7661
law 7665
subst 7664 7660 512 935 7666
+ 7158 5441
+ 5465 7668
+ 5 7669
= 1 7663
= 7663 1
+ 5 5465
* 5609 7673
* 4948 5448
= 7675 1
+ 7673 7668
+ 5448 1
+ 17 6850
= 7678 7679
spec 4705 5465 4706
spec 7680 7668 7681
* 51 7673
* 112 7673
+ 7683 7684
* 51 5448
* 127 5448
+ 7686 7687
= 7688 1
+ 7673 7684
+ 5448 7687
= 7691 7678
= 7687 1
+ 5441 7158
+ 1 5466
= 6818 7695
spec 15 5441 935
spec 7696 7158 7697
* 112 5465
+ 148 7699
* 127 5443
+ 146 7701
= 7702 1
+ 5441 7699
+ 5466 7701
= 7705 6818
= 7701 1
* 5 348
* 17 863
= 7709 70
refl 7708
law 7711
subst 7710 348 5443 5863 7712
* 5441 17
* 5466 1
* 17 5313
= 7715 7716
spec 6886 112 6887
spec 7717 17 7718
* 148 17
* 146 112
= 7721 5958
refl 7720
law 7723
subst 7722 148 5441 6199 7724
= 1 7721
* 146 1
* 127 70
= 7727 7728
spec 6174 5 6175
spec 7729 17 7730
subst 7726 7720 7699 7731 7724
subst 7707 7720 7714 7725 7732
subst 7707 7714 7708 7719 7733
subst 7707 7708 7158 7713 7734
refl 7704
law 7736
subst 7706 7699 7158 7735 7737
+ 1 7701
= 7702 7739
refl 7700
law 7741
subst 7740 148 5441 6199 7742
subst 7703 7704 7694 7738 7743
* 127 25
+ 146 5313
= 7745 7746
* 364 8
+ 5315 4964
= 7748 7749
all 7750
spec 74 112 935
spec 7751 5 7752
spec 7747 5465 7753
subst 7693 7700 7694 7744 7754
subst 7693 7694 7668 7698 7755
refl 7690
law 7757
subst 7692 7684 7668 7756 7758
+ 1 7687
= 7688 7760
= 7686 1
* 51 5465
+ 5275 7763
+ 4327 6245
= 7765 1
+ 5 7763
+ 17 6245
= 7768 25
spec 56 5465 935
refl 7767
law 7771
subst 7769 7763 5465 7770 7772
+ 1 6245
= 7765 7774
refl 7764
law 7776
subst 7775 5275 5 6259 7777
subst 7766 7767 7673 7773 7778
spec 6266 5465 6272
subst 7762 7764 7673 7779 7780
refl 7685
law 7782
subst 7761 7683 7673 7781 7783
subst 7689 7690 7677 7759 7784
spec 6367 7673 6368
subst 7676 7685 7677 7785 7786
subst 7676 7677 7670 7682 7787
* 5609 7660
* 4948 7662
= 7790 6365
= 7662 1
* 7382 5
* 5609 17
= 7794 1
+ 5275 69
+ 4327 348
= 7797 1
+ 5 69
+ 17 348
= 7800 25
refl 7799
law 7802
subst 7801 69 5465 7059 7803
= 7797 7183
refl 7796
law 7806
subst 7805 5275 5 6259 7807
subst 7798 7799 7673 7804 7808
= 6346 6349
spec 4971 17 4972
spec 7810 5 7811
subst 7795 7796 7673 7809 7812
= 7662 6786
= 283 1
spec 2492 51 2493
= 1 5817
= 5817 1
= 5822 193
add0 17
law 7820
refl 7406
law 7822
subst 7819 7405 17 7821 7823
addS 17 0
law 7825
subst 7818 7406 168 7824 7826
refl 7400
law 7828
subst 7817 7400 168 7827 7829
subst 7815 7400 7382 7816 7830
refl 7660
law 7832
subst 7814 168 7382 7831 7833
subst 7792 7793 7673 7813 7834
refl 7789
law 7836
subst 7791 7660 7673 7835 7837
* 1 7662
= 7663 7839
subst 7840 283 5609 5835 7666
subst 7672 7789 7674 7838 7841
subst 7672 7674 7670 7788 7842
subst 7671 7661 7670 7843 7666
+ 5 5441
* 7382 7845
+ 17 5466
* 5609 7847
= 7848 1
+ 5465 7158
+ 7845 7850
+ 5443 7257
+ 7847 7852
= 7853 1
+ 5441 7850
+ 5 7855
+ 5466 7852
+ 17 7857
= 7858 25
= 7857 1
+ 5465 7694
+ 5466 7257
+ 5443 7862
= 7863 6850
refl 7861
law 7865
subst 7864 7694 7668 7698 7866
+ 5466 6850
+ 5443 6818
= 7868 7869
+ 5580 8
+ 5580 1
+ 5 7872
= 7871 7873
all 7874
spec 34 5441 935
spec 7875 5465 7876
spec 7870 7158 7877
subst 7860 7861 7669 7867 7878
refl 7856
law 7880
subst 7859 7855 7669 7879 7881
+ 7847 1
+ 17 6818
= 7883 7884
spec 4705 5441 4706
spec 7885 7850 7886
subst 7854 7856 7670 7882 7887
* 51 7845
* 17 7845
+ 7889 7890
* 51 7847
* 112 7847
+ 7892 7893
= 7894 1
+ 7845 7890
+ 7847 7893
= 7897 7883
= 7893 1
+ 69 7293
* 112 5466
+ 348 7901
= 7902 1
+ 5465 7293
+ 5443 7901
= 7905 6850
= 7901 1
* 5465 112
spec 6924 112 6925
* 348 127
= 7910 5305
refl 7303
law 7912
subst 7911 69 5465 7059 7913
= 1 7910
spec 7201 112 7202
subst 7915 7303 7293 7916 7913
subst 7907 7303 7908 7914 7917
subst 7907 7908 7158 7909 7918
refl 7904
law 7920
subst 7906 7293 7158 7919 7921
+ 1 7901
= 7902 7923
refl 7900
law 7925
subst 7924 69 5465 7059 7926
subst 7903 7904 7850 7922 7927
* 112 25
+ 348 238
= 7929 7930
spec 5668 5 5669
spec 7931 5441 7932
subst 7899 7900 7850 7928 7933
refl 7896
law 7935
subst 7898 7890 7850 7934 7936
+ 1 7893
= 7894 7938
= 7892 1
+ 5275 6961
* 51 5466
+ 4327 7942
= 7943 1
+ 5 6961
+ 17 7942
= 7946 25
spec 56 5441 935
refl 7945
law 7949
subst 7947 6961 5441 7948 7950
+ 1 7942
= 7943 7952
refl 7941
law 7954
subst 7953 5275 5 6259 7955
subst 7944 7945 7845 7951 7956
spec 6266 5441 6272
subst 7940 7941 7845 7957 7958
refl 7891
law 7960
subst 7939 7889 7845 7959 7961
subst 7895 7896 7851 7937 7962
spec 7810 7845 7811
subst 7849 7891 7851 7963 7964
subst 7849 7851 7670 7888 7965
* 7382 7513
* 5609 7504
= 7968 6346
= 7504 1
* 5609 5
* 4948 17
= 7972 1
+ 5275 148
+ 4327 146
= 7975 1
+ 5 148
+ 17 146
= 7978 25
refl 7977
law 7980
subst 7979 148 5441 6199 7981
+ 1 146
= 7975 7983
refl 7974
law 7985
subst 7984 5275 5 6259 7986
subst 7976 7977 7845 7982 7987
spec 6367 5 6368
subst 7973 7974 7845 7988 7989
= 7504 6786
refl 7513
law 7992
subst 7991 283 5609 5835 7993
subst 7970 7971 7845 7990 7994
refl 7967
law 7996
subst 7969 7513 7845 7995 7997
* 1 7504
= 7657 7999
refl 7651
law 8001
subst 8000 168 7382 7831 8002
subst 7659 7967 7846 7998 8003
subst 7659 7846 7670 7966 8004
subst 7659 7670 7661 7844 8005
subst 7659 7661 1768 7667 8006
subst 7658 7651 1768 8007 8002
* 2949 1
= 8009 7531
= 1 7654
= 7654 1
* 512 283
* 8013 1768
* 519 561
* 8015 2949
* 1 2949
= 8016 8017
* 519 1
= 8019 7588
spec 66 512 935
spec 8020 283 8021
refl 8014
law 8023
subst 8018 8013 1768 8022 8024
= 1 8016
* 8015 1
* 519 571
= 8027 8028
* 690 5
* 8030 1
* 690 59
= 8031 8032
all 8033
spec 86 512 935
spec 8034 283 8035
spec 8029 1768 8036
subst 8026 8014 7652 8037 8024
subst 8012 8014 7471 8025 8038
refl 7652
law 8040
subst 8011 7652 7471 8039 8041
refl 7472
law 8043
subst 8010 7471 7652 8042 8044
subst 7656 1768 7651 8008 8045
* 7504 1
* 1384 8047
* 7657 8019
= 8048 8049
* 1940 59
* 690 1
* 568 8052
= 8051 8053
all 8054
* 3547 59
* 2166 70
= 8056 8057
all 8058
all 8059
spec 354 168 935
spec 8060 512 8061
spec 8055 7513 8062
spec 8050 7514 8063
subst 7650 7653 7472 8046 8064
refl 7535
law 8066
subst 7649 7535 7472 8065 8067
refl 7529
law 8069
subst 7648 7472 7535 8068 8070
subst 7534 7537 7520 7646 8071
+ 7526 1
= 7527 8073
refl 7525
law 8075
subst 8074 7470 7473 935 8076
subst 7528 7529 7520 8072 8077
+ 7506 1
* 2950 8079
+ 7526 7624
= 8080 8081
* 7494 8
+ 7495 7630
= 8083 8084
all 8085
spec 74 1769 935
spec 8086 7515 8087
spec 8082 1 8088
subst 7523 7525 7520 8078 8089
mp 7521 7522 8090
intro 8091
mp 7512 7517 8092
intro 8093
mp 7503 935 8094
intro 8095
gen 8096
mp 7476 7492 8097
intro 8098
dne 8099
mp 7469 935 8100
intro 8101
gen 8102
mp 7361 7460 8103
intro 8104
dne 8105
mp 7358 935 8106
intro 8107
gen 8108
mp 378 935 8109
intro 8110
dne 8111
intro 8112
intro 8113
intro 8114
intro 8115
gen 8116
gen 8117
gen 8118
gen 8119
mp 401 7348 8120
intro 8121
* 863 69
= 8123 1
* 112 83
* 112 69
* 127 8126
= 8127 1
* 112 5770
* 146 148
= 1 8130
spec 7729 70 7730
refl 350
law 8133
subst 8131 350 8129 8132 8134
= 8127 5313
= 8126 1
* 17 148
= 1 8138
= 8138 1
= 8138 70
refl 5770
law 8142
subst 8141 70 6786 6910 8143
subst 8140 7291 7154 7312 8144
subst 8139 5770 7154 8145 8143
* 17 64
= 7699 1
* 1 69
= 7708 59
refl 8149
law 8151
subst 8150 69 5465 7059 8152
* 6786 5
spec 6902 5 6903
* 70 5
= 7720 6786
refl 8156
law 8158
subst 8157 70 6786 6910 8159
= 1 7720
spec 6885 5 6915
subst 8161 8156 8147 8162 8159
subst 8148 8156 8154 8160 8163
subst 8148 8154 8149 8155 8164
subst 8148 8149 7154 8153 8165
= 8126 238
refl 83
law 8168
subst 8167 59 64 6878 8169
subst 8137 8147 7154 8166 8170
subst 8137 7154 5770 8146 8171
refl 8125
law 8173
subst 8136 83 5770 8172 8174
subst 8128 8129 350 8135 8175
spec 6173 59 6176
subst 8124 8125 350 8176 8177
gen 8178
gen 8179
gen 8180
gen 8181
mp 355 8122 8182
intro 8183
spec 337 1 935
mp 229 8185 935
* 168 1
* 17 6783
s 8188
= 8187 8189
imp 8190 89
all 8191
imp 8192 89
s 59
* 6 8194
= 8195 341
spec 8191 8194 935
s 64
* 193 8198
* 1 1
* 1 8200
s 8201
= 8199 8202
subst 1661 5 193 935 1663
s 6
* 6 5
s 8206
* 8205 8207
= 8208 1
+ 8200 8201
+ 8200 8210
+ 8200 8211
+ 1 8212
+ 1 8213
+ 1 8214
+ 51 8215
+ 51 8216
* 193 193
* 193 8218
s 8219
* 6 6
* 6 8221
s 8222
= 1 8223
= 8223 1
+ 8216 51
+ 339 340
+ 339 8227
+ 339 8228
+ 5 8229
+ 5 8230
+ 5 8231
+ 51 8232
+ 8233 51
= 8234 1
+ 8215 51
+ 51 8236
+ 8232 51
+ 51 8238
= 8239 216
= 8238 1
+ 51 8214
+ 1 8242
spec 6302 8214 6304
+ 8214 51
+ 1 8245
+ 8231 51
+ 5 8247
= 8248 8
= 8247 1
+ 51 8213
+ 1 8251
spec 6302 8213 6304
+ 8213 51
+ 1 8254
+ 8230 51
+ 5 8256
= 8257 8
= 8256 1
+ 51 8212
+ 1 8260
spec 6302 8212 6304
+ 8212 51
+ 1 8263
+ 8229 51
+ 5 8265
= 8266 8
= 8265 1
+ 51 8211
+ 8200 8269
+ 339 216
+ 339 1
+ 51 8272
= 8271 8273
+ 6783 8
+ 6783 1
+ 5 8276
= 8275 8277
all 8278
spec 34 8200 935
spec 8279 51 8280
spec 8274 8211 8281
+ 8211 51
+ 8200 8283
+ 8228 51
+ 339 8285
= 8286 8272
= 8285 1
+ 51 8210
+ 8200 8289
spec 8274 8210 8281
+ 8210 51
+ 8200 8292
+ 8227 51
+ 339 8294
= 8295 8272
= 8294 1
+ 51 8201
+ 8200 8298
spec 8274 8201 8281
+ 8201 51
+ 8200 8301
+ 340 51
+ 339 8303
= 8304 8272
+ 340 1
+ 1 340
= 8306 8307
spec 15 8201 935
spec 8308 51 8309
refl 8302
law 8311
subst 8305 8301 8298 8310 8312
+ 8227 1
+ 339 8306
= 8314 8315
+ 6783 5
+ 8317 1
= 8318 8275
all 8319
spec 23 8200 935
spec 8320 8201 8321
spec 8316 51 8322
subst 8297 8302 8299 8313 8323
subst 8297 8299 8289 8300 8324
refl 8293
law 8326
subst 8296 8292 8289 8325 8327
+ 8228 1
+ 339 8314
= 8329 8330
spec 8320 8210 8321
spec 8331 51 8332
subst 8288 8293 8290 8328 8333
subst 8288 8290 8269 8291 8334
refl 8284
law 8336
subst 8287 8283 8269 8335 8337
+ 8229 1
+ 339 8329
= 8339 8340
spec 8320 8211 8321
spec 8341 51 8342
subst 8268 8284 8270 8338 8343
subst 8268 8270 8260 8282 8344
refl 8264
law 8346
subst 8267 8263 8260 8345 8347
+ 8230 1
+ 5 8339
= 8349 8350
spec 22 8212 4748
spec 8351 51 8352
subst 8259 8264 8261 8348 8353
subst 8259 8261 8251 8262 8354
refl 8255
law 8356
subst 8258 8254 8251 8355 8357
+ 8231 1
+ 5 8349
= 8359 8360
spec 22 8213 4748
spec 8361 51 8362
subst 8250 8255 8252 8358 8363
subst 8250 8252 8242 8253 8364
refl 8246
law 8366
subst 8249 8245 8242 8365 8367
+ 8232 1
+ 5 8359
= 8369 8370
spec 22 8214 4748
spec 8371 51 8372
subst 8241 8246 8243 8368 8373
subst 8241 8243 8216 8244 8374
refl 8237
law 8376
subst 8240 8236 8216 8375 8377
+ 8233 1
+ 51 8369
= 8379 8380
spec 6833 8215 6834
spec 8381 51 8382
subst 8235 8237 8217 8378 8383
s 8216
= 1 8234
+ 8216 0
s 8387
+ 8233 0
s 8389
= 8390 193
add0 8216
law 8392
refl 8388
law 8394
subst 8391 8387 8216 8393 8395
addS 8216 0
law 8397
subst 8235 8388 8385 8396 8398
refl 8226
law 8400
subst 8386 8226 8385 8399 8401
= 8223 193
= 8222 1
+ 1 8200
+ 1 8405
+ 51 8406
* 216 8407
+ 5 339
+ 5 8409
+ 51 8410
* 4967 8411
= 8412 1
+ 1 8211
+ 8407 8414
+ 5 8228
+ 8411 8416
= 8417 1
+ 8406 8414
+ 51 8419
+ 8410 8416
+ 51 8421
= 8422 216
= 8421 1
+ 8405 8414
+ 1 8425
+ 8409 8416
+ 5 8427
= 8428 8
= 8427 1
+ 8200 8414
+ 1 8431
+ 339 8416
+ 5 8433
= 8434 8
+ 339 8
+ 5 8272
= 8436 8437
spec 8279 1 8280
spec 8438 8211 8439
refl 8432
law 8441
subst 8435 8431 8213 8440 8442
+ 8409 1
= 8444 8437
spec 22 8200 4748
spec 8445 8414 8446
subst 8430 8432 8214 8443 8447
refl 8426
law 8449
subst 8429 8425 8214 8448 8450
+ 8410 1
+ 5 8444
= 8452 8453
spec 22 8405 4748
spec 8454 8414 8455
subst 8424 8426 8215 8451 8456
refl 8420
law 8458
subst 8423 8419 8215 8457 8459
+ 8411 1
+ 51 8452
= 8461 8462
spec 6833 8406 6834
spec 8463 8414 8464
subst 8418 8420 8216 8460 8465
* 51 8407
* 1 8407
+ 8467 8468
* 51 8411
* 5 8411
+ 8470 8471
= 8472 1
+ 8407 8468
+ 8411 8471
= 8475 8461
= 8471 1
* 1 8406
+ 52 8478
* 5 8410
+ 4799 8480
= 8481 1
+ 1 8478
+ 5 8480
= 8484 8
= 8480 1
* 1 8405
+ 8200 8487
* 5 8409
+ 339 8489
= 8490 8272
* 5 8
+ 339 59
= 8492 8493
spec 73 1 4853
spec 8494 8200 8495
refl 8488
law 8497
subst 8491 8487 8210 8496 8498
spec 8494 8405 8495
subst 8486 8488 8211 8499 8500
refl 8483
law 8502
subst 8485 8478 8211 8501 8503
+ 1 8480
= 8481 8505
refl 8479
law 8507
subst 8506 52 1 4861 8508
subst 8482 8483 8414 8504 8509
spec 4868 8406 4869
subst 8477 8479 8414 8510 8511
refl 8474
law 8513
subst 8476 8468 8414 8512 8514
+ 1 8471
= 8472 8516
= 8470 1
* 51 8406
+ 6958 8519
* 51 8410
+ 6958 8521
= 8522 1
+ 51 8519
+ 51 8521
= 8525 216
= 8521 1
* 51 8405
+ 55 8528
* 51 8409
+ 5275 8530
= 8531 1
+ 1 8528
+ 5 8530
= 8534 8
= 8530 1
* 51 8200
+ 55 8537
* 51 339
+ 5275 8539
= 8540 1
+ 1 8537
+ 5 8539
= 8543 8
spec 56 8200 935
refl 8542
law 8546
subst 8544 8537 8200 8545 8547
+ 1 8539
= 8540 8549
refl 8538
law 8551
subst 8550 55 1 5372 8552
subst 8541 8542 8405 8548 8553
spec 6270 1 6271
spec 6269 8200 8555
subst 8536 8538 8405 8554 8556
refl 8533
law 8558
subst 8535 8528 8405 8557 8559
+ 1 8530
= 8531 8561
refl 8529
law 8563
subst 8562 55 1 5372 8564
subst 8532 8533 8406 8560 8565
spec 6269 8405 8555
subst 8527 8529 8406 8566 8567
refl 8524
law 8569
subst 8526 8519 8406 8568 8570
+ 1 8521
= 8522 8572
refl 8520
law 8574
subst 8573 6958 51 6973 8575
subst 8523 8524 8407 8571 8576
spec 6980 8406 6981
subst 8518 8520 8407 8577 8578
refl 8469
law 8580
subst 8517 8467 8407 8579 8581
subst 8473 8474 8415 8515 8582
spec 4971 1 4972
spec 4970 8407 8584
subst 8413 8469 8415 8583 8585
subst 8413 8415 8216 8466 8586
* 216 8218
* 4967 8221
= 8589 4968
= 8221 1
* 216 216
* 4967 4967
= 8593 1
+ 216 8405
spec 6832 8405 7426
* 1 216
+ 6978 8597
* 51 4967
* 5 4967
+ 8599 8600
= 8601 1
+ 216 8597
+ 4967 8600
= 8604 6831
= 8600 1
+ 52 8200
+ 4799 339
+ 1 339
= 8608 8609
refl 8607
law 8611
subst 8610 52 1 4861 8612
spec 4868 1 4869
subst 8606 8607 8405 8613 8614
refl 8603
law 8616
subst 8605 8597 8405 8615 8617
+ 1 8600
= 8601 8619
= 8599 1
+ 6958 5275
= 8622 1
+ 51 55
+ 51 5275
= 8625 216
refl 8624
law 8627
subst 8626 55 1 5372 8628
+ 1 5275
= 8622 8630
refl 6979
law 8632
subst 8631 6958 51 6973 8633
subst 8623 8624 216 8629 8634
spec 6980 1 6981
subst 8621 6979 216 8635 8636
refl 8598
law 8638
subst 8620 6978 216 8637 8639
subst 8602 8603 8595 8618 8640
spec 4970 216 8584
subst 8594 8598 8595 8641 8642
subst 8594 8595 8407 8596 8643
* 216 193
* 4967 6
= 8646 4968
refl 8645
law 8648
subst 8647 193 216 7449 8649
* 1 6
= 8221 8651
refl 8218
law 8653
subst 8652 193 216 7449 8654
subst 8591 8645 8592 8650 8655
subst 8591 8592 8407 8644 8656
refl 8588
law 8658
subst 8590 8218 8407 8657 8659
* 1 8221
= 8222 8661
refl 8219
law 8663
subst 8662 193 216 7449 8664
subst 8404 8588 8408 8660 8665
subst 8404 8408 8216 8587 8666
refl 8220
law 8668
subst 8403 8219 8216 8667 8669
subst 8225 8385 8226 8402 8670
subst 8225 8226 8217 8384 8671
subst 8224 8220 8217 8672 8669
+ 51 216
+ 51 8405
* 8674 8675
+ 51 4967
+ 51 8409
* 8677 8678
= 8679 1
+ 1 8414
+ 51 8681
+ 8675 8682
+ 5 8416
+ 51 8684
+ 8678 8685
= 8686 1
+ 8405 8682
+ 51 8688
+ 8409 8685
+ 51 8690
= 8691 216
= 8690 1
+ 8200 8682
+ 1 8694
+ 339 8685
+ 5 8696
= 8697 8
= 8696 1
+ 8200 8681
+ 51 8700
+ 339 8684
+ 51 8702
= 8703 216
= 8702 1
spec 8438 8414 8439
subst 8705 8432 8214 8443 8706
refl 8701
law 8708
subst 8704 8700 8214 8707 8709
spec 8274 8681 8281
subst 8699 8701 8242 8710 8711
refl 8695
law 8713
subst 8698 8694 8242 8712 8714
spec 8445 8682 8446
subst 8693 8695 8243 8715 8716
subst 8693 8243 8216 8244 8717
refl 8689
law 8719
subst 8692 8688 8216 8718 8720
+ 8678 1
+ 51 8444
= 8722 8723
spec 6833 8405 6834
spec 8724 8682 8725
subst 8687 8689 8217 8721 8726
* 51 8675
* 216 8675
+ 8728 8729
* 51 8678
* 4967 8678
+ 8731 8732
= 8733 1
+ 8675 8729
+ 8678 8732
= 8736 8722
= 8732 1
+ 1 8210
+ 8675 8739
+ 5 8227
+ 8678 8741
= 8742 1
+ 8405 8739
+ 51 8744
+ 8409 8741
+ 51 8746
= 8747 216
= 8746 1
+ 8200 8739
+ 1 8750
+ 339 8741
+ 5 8752
= 8753 8
spec 8438 8210 8439
refl 8751
law 8756
subst 8754 8750 8414 8755 8757
spec 8445 8739 8446
subst 8749 8751 8681 8758 8759
refl 8745
law 8761
subst 8748 8744 8681 8760 8762
spec 8724 8739 8725
subst 8743 8745 8682 8763 8764
* 1 8675
+ 8728 8766
* 5 8678
+ 8731 8768
= 8769 1
+ 8675 8766
+ 8678 8768
= 8772 8722
= 8768 1
+ 52 8487
+ 4799 8489
= 8776 1
+ 1 8487
+ 5 8489
= 8779 8
refl 8778
law 8781
subst 8780 8487 8210 8496 8782
+ 1 8489
= 8776 8784
refl 8775
law 8786
subst 8785 52 1 4861 8787
subst 8777 8778 8739 8783 8788
spec 4868 8405 4869
subst 8774 8775 8739 8789 8790
refl 8771
law 8792
subst 8773 8766 8739 8791 8793
+ 1 8768
= 8769 8795
= 8731 1
+ 6958 8528
+ 6958 8530
= 8799 1
+ 51 8528
+ 51 8530
= 8802 216
refl 8801
law 8804
subst 8803 8528 8405 8557 8805
= 8799 8561
refl 8798
law 8808
subst 8807 6958 51 6973 8809
subst 8800 8801 8675 8806 8810
spec 6980 8405 6981
subst 8797 8798 8675 8811 8812
refl 8767
law 8814
subst 8796 8728 8675 8813 8815
subst 8770 8771 8740 8794 8816
spec 4970 8675 8584
subst 8738 8767 8740 8817 8818
subst 8738 8740 8682 8765 8819
refl 8735
law 8821
subst 8737 8729 8682 8820 8822
+ 1 8732
= 8733 8824
refl 8730
law 8826
subst 8825 8728 8675 8813 8827
subst 8734 8735 8683 8823 8828
* 8677 1
+ 55 4968
= 8830 8831
spec 4971 216 4972
spec 8832 8675 8833
subst 8680 8730 8683 8829 8834
subst 8680 8683 8217 8727 8835
* 193 1
s 8837
* 8674 8838
* 8677 8207
= 8840 8830
= 8207 1
+ 8405 51
+ 8409 51
= 8844 1
+ 51 8200
+ 1 8846
spec 6302 8200 6304
+ 8200 51
+ 1 8849
+ 339 51
+ 5 8851
= 8852 8
= 8272 8609
spec 15 8200 935
spec 8854 51 8855
refl 8850
law 8857
subst 8853 8849 8846 8856 8858
spec 8445 51 8446
subst 8845 8850 8847 8859 8860
subst 8845 8847 8675 8848 8861
s 8405
= 1 8844
+ 8405 0
s 8865
+ 8409 0
s 8867
= 8868 193
add0 8405
law 8870
refl 8866
law 8872
subst 8869 8865 8405 8871 8873
addS 8405 0
law 8875
subst 8845 8866 8863 8874 8876
refl 8843
law 8878
subst 8864 8843 8863 8877 8879
= 8207 193
= 8206 1
* 216 1
* 4967 5
= 8884 1
+ 55 8200
+ 5275 339
= 8887 8609
refl 8886
law 8889
subst 8888 55 1 5372 8890
spec 4970 1 8584
subst 8885 8886 8405 8891 8892
= 8206 64
refl 8837
law 8895
subst 8894 193 216 7449 8896
subst 8882 8883 8405 8893 8897
refl 8838
law 8899
subst 8881 8837 8405 8898 8900
subst 8842 8863 8843 8880 8901
subst 8842 8843 8675 8862 8902
refl 8839
law 8904
subst 8841 8838 8675 8903 8905
* 1 8207
= 8208 8907
s 193
= 8205 1
+ 216 51
+ 4967 51
= 8912 1
+ 51 7430
+ 51 7398
= 8915 216
refl 8914
law 8917
subst 8916 7430 216 7432 8918
spec 6832 51 7426
subst 8913 8914 8674 8919 8920
s 216
= 1 8912
+ 216 0
s 8924
+ 4967 0
s 8926
= 8927 193
add0 216
law 8929
refl 8925
law 8931
subst 8928 8924 216 8930 8932
addS 216 0
law 8934
subst 8913 8925 8922 8933 8935
refl 8911
law 8937
subst 8923 8911 8922 8936 8938
= 8205 193
refl 8909
law 8941
subst 8940 193 216 7449 8942
subst 8910 8922 8911 8939 8943
subst 8910 8911 8674 8921 8944
* 8909 8838
refl 8946
law 8947
subst 8908 8909 8674 8945 8948
subst 8209 8839 8676 8906 8949
subst 8209 8676 8217 8836 8950
subst 8209 8217 8220 8673 8951
subst 8203 193 5 8204 8952
mp 8196 8197 8953
intro 8954
mp 8193 935 8955
intro 8956
gen 8957
mp 196 8186 8958
intro 8959
dne 8960
intro 8961
gen 8962
mp 347 8184 8963
intro 8964
spec 198 1 935
= 0 1
imp 8967 89
imp 229 8968
spec 189 0 935
spec 8969 1 8970
mp 229 8971 935
subst 3555 1 0 935 3679
mp 8967 8972 8973
intro 8974
mp 192 8966 8975
intro 8976
gen 8977
mp 338 8965 8978
intro 8979
imp 316 89
all 8981
= 3340 17
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 616 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
* 193 5
spec 300 8993 935
spec 8992 17 8994
imp 624 89
all 8996
imp 8997 89
spec 8996 1 935
imp 3347 624
* 381 1
+ 9001 5
= 9002 512
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 1428 9007
imp 9008 89
imp 9009 1437
all 9010
= 309 519
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 307 9016
imp 9017 89
= 519 318
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 307 9023
imp 9024 89
imp 9018 9025
all 9026
all 9027
spec 329 112 935
spec 9028 17 9029
spec 9011 5 9030
spec 9000 1 9031
mp 316 9032 935
mp 325 8999 9033
intro 9034
mp 8998 935 9035
intro 9036
gen 9037
mp 8982 8995 9038
intro 9039
dne 9040
gen 9041
gen 9042
gen 9043
mp 336 8980 9044
intro 9045
mp 315 935 3486
intro 9047
dne 9048
mp 307 935 9049
mp 313 935 935
intro 9051
intro 9052
mp 315 935 9053
intro 9054
dne 9055
spec 464 1 935
= 1 3499
subst 9058 309 127 935 3510
subst 1735 309 318 3511 9059
mp 319 9057 9060
intro 9061
mp 466 935 9062
intro 9063
gen 9064
mp 312 9056 9065
intro 9066
dne 9067
mp 322 9050 9068
intro 9069
intro 9070
gen 9071
gen 9072
gen 9073
gen 9074
mp 330 9046 9075
intro 9076
= 289 168
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 287 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 299 9087
all 9088
+ 8187 5
= 9090 0
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 827 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
ind 299
+ 58 0
= 9102 0
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 220 9107
imp 9108 89
spec 9098 0 935
mp 220 935 7363
* 193 0
+ 9112 0
= 9113 0
spec 9104 0 935
* 6 0
+ 9116 0
= 9117 1
mul0 193
law 9119
add0 9112
law 9121
subst 9118 9112 0 9120 9122
mp 9114 9115 9123
intro 9124
mp 9106 9111 9125
intro 9126
mp 9109 9110 9127
intro 9128
mp 9100 9101 9129
+ 571 5
= 9131 283
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 1135 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
mp 293 935 935
intro 9142
intro 9143
mp 295 935 9144
intro 9145
dne 9146
+ 3551 5
= 9148 561
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 6546 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
= 6 283
imp 9159 89
s 168
+ 9161 1
= 9162 561
imp 9163 89
all 9164
imp 9165 89
+ 571 168
= 9167 283
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9166 9172
imp 9173 89
spec 9156 6 935
imp 7397 89
s 283
+ 9177 1
= 9178 5
imp 9179 89
all 9180
imp 9181 89
imp 9176 9182
imp 973 9183
spec 210 6 935
spec 9184 283 9185
mp 2702 9186 935
mp 9160 9187 935
mp 9166 935 9188
+ 288 6
= 9190 168
spec 9169 1 935
+ 568 168
= 9193 1
s 289
s 3533
= 9196 193
refl 9195
law 9198
subst 9197 289 17 935 9199
addS 288 5
law 9201
subst 9194 9195 168 9200 9202
mp 9191 9192 9203
intro 9204
mp 9171 9189 9205
intro 9206
mp 9174 9175 9207
intro 9208
mp 9158 935 9209
intro 9210
+ 571 0
= 9212 283
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 4316 9217
imp 9218 89
spec 9156 0 935
spec 220 112 935
mp 4316 935 9221
* 283 193
+ 9223 0
= 9224 168
spec 9214 193 935
+ 3985 0
= 9227 1
+ 288 283
= 3825 1
+ 64 1
+ 64 168
= 9231 9232
= 1 561
= 1 168
refl 6
law 9236
subst 9235 6 283 935 9237
refl 283
law 9239
subst 9234 283 6 9238 9240
+ 58 6
refl 9242
law 9243
subst 9233 6 283 9241 9244
subst 9230 9190 168 9203 9245
mulS 283 1
law 9247
add0 9223
law 9249
subst 9228 9223 9229 9248 9250
subst 9228 9229 168 9246 9251
mp 9225 9226 9252
intro 9253
mp 9216 9222 9254
intro 9255
mp 9219 9220 9256
intro 9257
mp 9158 935 9258
intro 9259
mp 9160 9211 9260
intro 9261
dne 9262
mp 9158 935 9263
intro 9264
gen 9265
mp 292 9147 9266
intro 9267
dne 9268
intro 9269
mp 295 935 3714
intro 9271
dne 9272
mp 287 9270 9273
mp 9141 935 9274
intro 9275
gen 9276
mp 298 935 9277
intro 9278
dne 9279
intro 9280
gen 9281
mp 9089 9130 9282
gen 9283
mp 301 9077 9284
intro 9285
= 8 283
imp 9287 89
all 9288
imp 9289 89
imp 9290 268
imp 229 9291
all 9292
imp 9293 272
imp 9294 89
imp 9295 89
imp 229 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 280 9301
all 9302
= 8 0
imp 9304 89
all 9305
imp 9306 89
imp 9307 268
imp 229 9308
all 9309
imp 9310 200
imp 9311 89
imp 9312 89
imp 229 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
ind 280
= 59 168
imp 9320 89
all 9321
imp 9322 89
imp 9307 9323
imp 229 9324
all 9325
imp 102 89
imp 9326 9327
imp 9328 89
imp 9329 89
imp 220 9330
imp 9331 89
spec 9316 193 935
= 216 0
imp 9334 89
all 9335
imp 9336 89
spec 181 0 935
imp 108 229
imp 225 9339
all 9340
spec 125 51 935
spec 9341 1 9342
spec 9340 0 9343
mp 229 9344 935
mp 9307 9345 935
mp 9337 9338 9346
intro 9347
dne 9348
intro 9349
intro 9350
gen 9351
mp 9326 935 9352
mp 102 9353 3322
intro 9354
mp 9329 9111 9355
intro 9356
mp 9332 9333 9357
intro 9358
mp 9318 9319 9359
= 8 561
imp 9361 89
all 9362
imp 9363 89
imp 9364 268
imp 229 9365
all 9366
imp 635 89
imp 9367 9368
imp 9369 89
imp 9370 89
imp 229 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
* 5 168
= 216 9377
imp 9378 89
all 9379
imp 9380 89
* 17 283
= 59 9382
imp 9383 89
all 9384
imp 9385 89
imp 9290 9386
imp 229 9387
all 9388
= 113 9377
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9389 9394
imp 9395 89
imp 9396 89
imp 9381 9397
imp 9398 89
spec 9374 8651 935
= 216 168
imp 9401 89
all 9402
imp 9403 89
spec 236 1 935
spec 235 6 9405
mp 229 9406 935
spec 220 5 935
mp 9404 9407 9408
mp 9381 935 9409
imp 9235 89
= 70 112
imp 9412 89
all 9413
imp 9414 89
= 70 148
imp 9416 89
all 9417
imp 9418 89
imp 9415 9419
spec 249 1 935
spec 248 5 9421
spec 9420 168 9422
imp 363 416
imp 229 9424
spec 9425 1 935
mp 229 9426 935
spec 251 17 6665
spec 209 168 4092
mp 9290 9429 935
mp 9411 9430 935
mp 287 9428 9431
mp 264 9427 9432
mp 268 9423 9433
mp 9386 935 9434
intro 9435
= 64 9377
spec 9384 5 935
= 6786 9382
subst 3555 1 168 935 3679
* 1 283
= 288 9441
spec 66 168 935
spec 9442 5 9443
subst 9439 168 1 9440 9444
mp 9437 9438 9445
intro 9446
mp 9386 935 9447
intro 9448
mp 9411 9436 9449
intro 9450
dne 9451
intro 9452
intro 9453
gen 9454
mp 9389 935 9455
= 8 9377
imp 9457 89
all 9458
imp 9459 89
spec 2484 1 2485
spec 4255 8651 9461
mp 121 9462 935
spec 259 1 935
spec 258 6 9464
mp 9404 9465 9408
mp 9460 9463 9466
mp 9393 9456 9467
intro 9468
mp 9396 9410 9469
intro 9470
mp 9399 9400 9471
intro 9472
intro 9473
mp 121 935 935
intro 9475
intro 9476
mp 273 935 9477
intro 9478
dne 9479
mp 121 9474 9480
intro 9481
mp 271 935 935
intro 9483
intro 9484
mp 273 935 9485
intro 9486
dne 9487
mp 271 9482 9488
intro 9489
mp 274 935 935
intro 9491
intro 9492
mp 276 935 9493
intro 9494
dne 9495
mp 274 9490 9496
intro 9497
mp 276 935 2659
intro 9499
dne 9500
mp 229 9498 9501
intro 9502
mp 277 9503 935
mp 9376 935 9504
intro 9505
gen 9506
mp 279 935 9507
intro 9508
dne 9509
intro 9510
gen 9511
mp 9303 9360 9512
gen 9513
mp 282 9286 9514
intro 9515
+ 4802 1
= 9517 69
imp 9518 89
all 9519
imp 9520 89
= 25 4802
imp 9522 89
all 9523
imp 9524 89
= 113 5654
imp 9526 89
all 9527
imp 9528 89
+ 5654 1
= 9530 5
imp 9531 89
all 9532
imp 9533 89
imp 9534 121
imp 9529 9535
spec 4256 4799 4257
spec 9536 59 9537
= 5 4799
spec 4099 4799 4100
= 1 4802
refl 4799
law 9542
subst 9541 4799 5 4825 9543
mp 9539 9540 9544
mp 9525 9538 9545
= 9530 148
imp 9547 89
all 9548
imp 9549 89
imp 229 9550
imp 6477 9551
= 147 5665
imp 9553 89
all 9554
imp 9555 89
imp 108 9556
imp 4308 9557
all 9558
= 2203 112
imp 9560 89
all 9561
imp 9562 89
+ 860 1
= 9564 148
imp 9565 89
all 9566
imp 9567 89
imp 108 9568
imp 9563 9569
all 9570
all 9571
spec 157 5 935
spec 9572 5 9573
spec 9559 51 9574
spec 9552 1 9575
mp 2694 9576 2696
mp 229 9577 935
mp 9521 9546 9578
intro 9579
gen 9580
gen 9581
mp 260 9516 9582
intro 9583
+ 7400 1
= 9585 7398
imp 9586 89
all 9587
imp 9588 89
= 5533 18
imp 9590 89
all 9591
imp 9592 89
imp 9593 4253
all 9594
spec 166 5 935
spec 9595 1 9596
spec 164 51 9597
= 169 7398
imp 9599 89
all 9600
imp 9601 89
= 9585 168
imp 9603 89
all 9604
imp 9605 89
+ 5817 1
= 9607 283
imp 9608 89
all 9609
imp 9610 89
= 9607 5
imp 9612 89
all 9613
imp 9614 89
imp 973 9615
imp 9611 9616
+ 4980 1
= 9618 17
imp 9619 89
all 9620
imp 9621 89
= 9618 5
imp 9623 89
all 9624
imp 9625 89
imp 108 9626
imp 9622 9627
all 9628
spec 125 7398 935
spec 9629 6 9630
spec 9617 7430 9631
= 7398 6
imp 7402 9615
spec 110 7398 935
spec 9634 6 9635
subst 9235 6 4967 7419 9237
subst 7402 4967 6 9637 7399
mp 9633 9636 9638
mp 9606 9632 9639
= 7 7398
imp 9641 89
all 9642
imp 9643 89
= 665 168
imp 9645 89
all 9646
imp 9647 89
imp 186 973
imp 9648 9649
spec 986 193 987
spec 9650 7430 9651
mp 173 9652 935
= 193 7430
imp 7429 186
spec 110 193 935
spec 9655 7430 9656
subst 7433 7430 216 7432 7447
subst 7429 216 7430 9658 7449
mp 9654 9657 9659
mp 9644 9653 9660
mp 9602 9640 9661
mp 9589 9598 9662
intro 9663
gen 9664
gen 9665
mp 253 9584 9666
intro 9667
= 5313 348
imp 9669 89
all 9670
imp 9671 89
* 112 64
= 9673 69
spec 9670 64 935
* 127 5465
= 9676 1
* 238 5
* 5665 17
= 9679 6786
refl 9678
law 9681
subst 9680 238 17 935 9682
= 1 9679
spec 6174 1 6175
spec 5700 5 9685
subst 9684 9678 9673 9686 9682
subst 9677 9678 69 9683 9687
mp 9674 9675 9688
intro 9689
mp 9672 935 9690
intro 9691
gen 9692
mp 241 935 9693
intro 9694
dne 9695
intro 9696
gen 9697
gen 9698
gen 9699
mp 250 9668 9700
intro 9701
+ 6958 1
= 9703 69
imp 9704 89
all 9705
imp 9706 89
= 216 6958
imp 9708 89
all 9709
imp 9710 89
= 9703 5
imp 9712 89
all 9713
imp 9714 89
imp 9715 229
imp 9711 9716
spec 9341 6958 9342
spec 9717 59 9718
= 51 6958
= 51 1
imp 9721 229
spec 110 51 935
spec 9722 6958 9723
= 1 6958
refl 6958
law 9726
subst 9725 6958 51 6973 9727
mp 9720 9724 9728
mp 9711 9719 9729
= 9703 148
imp 9731 89
all 9732
imp 9733 89
imp 229 9734
imp 493 9735
= 4328 5665
imp 9737 89
all 9738
imp 9739 89
imp 108 9740
imp 359 9741
all 9742
spec 4343 5 4344
spec 9743 51 9744
spec 9736 1 9745
mp 225 9746 935
mp 229 9747 935
mp 9707 9730 9748
intro 9749
intro 9750
gen 9751
gen 9752
mp 237 9702 9753
intro 9754
imp 97 220
spec 175 0 935
spec 9756 1 9757
mp 97 9758 6441
gen 9759
mp 221 9755 9760
intro 9761
spec 986 1 987
spec 1022 5 9763
spec 1630 1 1631
mp 108 9765 935
mp 187 9766 935
mp 186 9764 9767
mp 204 9768 935
mp 960 961 9769
intro 9770
dne 9771
intro 9772
intro 9773
gen 9774
gen 9775
mp 215 9762 9776
intro 9777
mp 192 8966 935
= 562 112
imp 9780 89
all 9781
imp 9782 89
spec 9781 1 935
+ 561 5
= 9785 1
= 1 133
refl 135
law 9788
subst 9787 135 17 935 9789
subst 4616 17 135 9790 4623
= 9785 128
+ 51 2491
+ 112 193
+ 127 6
= 1 9795
= 9795 1
+ 112 216
+ 127 4967
= 9799 1
+ 51 113
+ 51 2293
= 9802 216
spec 5205 1 5206
refl 9801
law 9805
subst 9803 113 2491 9804 9806
+ 127 216
+ 51 128
= 9808 9809
spec 5217 51 5218
spec 9810 1 9811
subst 9800 9801 9793 9807 9812
= 9795 128
refl 9794
law 9815
subst 9814 193 216 7449 9816
subst 9797 9798 9793 9813 9817
subst 9796 9794 9793 9818 9816
+ 5609 1
+ 4948 5
= 9821 1
+ 4948 1
= 9823 9809
spec 6833 112 6834
spec 9824 1 9825
subst 9822 9801 9793 9807 9826
= 9785 13
refl 665
law 9829
subst 9828 283 5609 5835 9830
subst 9786 9820 9793 9827 9831
subst 9786 9793 9794 9819 9832
subst 9792 193 5 8204 9833
subst 9786 135 17 9791 9834
mp 1017 9784 9835
intro 9836
mp 9783 935 9837
intro 9838
gen 9839
mp 196 9779 9840
intro 9841
dne 9842
mp 1020 935 9843
intro 9844
= 112 1
= 112 113
= 1 5821
refl 7405
law 9849
subst 9848 7405 17 7821 9850
subst 9847 0 1 8973 9851
subst 9846 25 5 935 9852
mp 37 935 9853
intro 9854
dne 9855
mp 1020 935 9856
intro 9857
mp 192 9845 9858
intro 9859
dne 9860
mp 1020 935 9861
intro 9862
gen 9863
mp 107 935 9864
intro 9865
dne 9866
intro 9867
intro 9868
gen 9869
gen 9870
mp 211 9778 9871
intro 9872
imp 186 89
= 8 168
imp 9875 89
all 9876
imp 9877 89
imp 9874 9878
all 9879
imp 206 9880
all 9881
imp 97 89
imp 9883 9307
all 9884
ind 206
mp 97 935 6441
intro 9887
dne 9888
intro 9889
gen 9890
mp 9885 9886 9891
= 25 283
imp 9893 89
all 9894
imp 9895 89
spec 175 1 935
spec 174 17 9897
imp 9368 363
spec 9899 1 935
= 562 6
imp 9901 89
all 9902
imp 9903 89
imp 635 9904
spec 175 17 935
spec 9905 1 9906
mp 121 9907 935
subst 983 193 5 8204 9908
mp 1020 935 9909
intro 9910
mp 272 9900 9911
mp 264 9898 9912
subst 9364 193 5 8204 9913
mp 9896 935 9914
intro 9915
gen 9916
mp 196 9779 9917
intro 9918
dne 9919
mp 9878 935 9920
intro 9921
spec 97 6 935
subst 9290 0 1 8973 9923
mp 9878 935 9924
intro 9925
mp 192 9922 9926
intro 9927
dne 9928
intro 9929
gen 9930
intro 9931
gen 9932
mp 9882 9892 9933
mp 207 9873 9934
intro 9935
= 193 0
imp 9937 89
= 6 193
imp 9939 89
all 9940
imp 9941 89
imp 9938 9942
imp 198 9943
all 9944
= 0 0
imp 9946 89
= 0 193
imp 9948 89
all 9949
imp 9950 89
imp 9947 9951
ind 198
refl 0
law 9954
mp 9946 935 9955
intro 9956
dne 9957
intro 9958
mp 9952 9953 9959
= 193 193
spec 9940 1 935
refl 193
law 9963
mp 9961 9962 9964
intro 9965
intro 9966
intro 9967
gen 9968
mp 9945 9960 9969
mp 199 9936 9970
intro 9971
mp 186 9764 935
spec 110 1 935
spec 109 5 9974
subst 1661 5 1 935 1663
mp 3555 9975 9976
mp 204 9973 9977
mp 960 961 9978
intro 9979
intro 9980
gen 9981
gen 9982
mp 190 9972 9983
intro 9984
nz 1
law 9986
+ 5 193
= 9988 7403
+ 1 6
= 9990 7435
= 6 0
imp 9991 9992
+ 1 168
= 9994 13
= 168 5
imp 9995 9996
all 9997
spec 46 193 935
spec 9998 0 9999
spec 9993 5 10000
+ 17 6
= 10002 1
= 1 7405
refl 7403
law 10005
subst 10004 7403 5 7409 10006
subst 7381 5 7403 10007 935
+ 17 4967
= 10009 1
+ 17 216
= 10011 7391
spec 5058 51 5059
spec 10012 1 10013
subst 10010 6301 7378 7389 10014
= 10002 25
refl 9988
law 10017
subst 10016 193 216 7449 10018
subst 10003 6300 7378 10015 10019
subst 10003 7378 7 7424 10020
subst 10003 7 7403 10008 10021
mp 9989 10001 10022
mp 9937 9987 10023
mp 89 935 10024
intro 10025
gen 10026
mp 179 935 10027
intro 10028
dne 10029
intro 10030
gen 10031
mp 182 9985 10032
intro 10033
spec 9646 1 935
+ 283 5
= 10036 193
= 1 135
refl 25
law 10039
subst 10038 25 5 935 10040
subst 1661 5 25 10041 1663
= 10036 1
+ 51 42
s 25
s 135
= 1 10046
= 10046 1
+ 42 51
+ 5 112
+ 10050 51
= 10051 1
+ 1 7382
spec 6302 17 6304
+ 1 7400
+ 5 5817
= 10056 8
refl 10055
law 10058
subst 10057 7400 7382 7816 10059
+ 10050 1
= 10061 5056
spec 22 17 4748
spec 10062 51 10063
subst 10052 10055 10053 10060 10064
subst 10052 10053 10044 10054 10065
s 42
= 1 10051
+ 42 0
s 10069
+ 10050 0
s 10071
= 10072 193
add0 42
law 10074
refl 10070
law 10076
subst 10073 10069 42 10075 10077
addS 42 0
law 10079
subst 10052 10070 10067 10078 10080
refl 10049
law 10082
subst 10068 10049 10067 10081 10083
= 10046 193
spec 2492 1 2493
refl 10045
law 10087
subst 10085 25 42 10086 10088
subst 10048 10067 10049 10084 10089
subst 10048 10049 10044 10066 10090
subst 10047 10045 10044 10091 10088
+ 5609 5
= 10093 1
+ 51 135
= 10095 216
refl 7391
law 10097
subst 10096 25 42 10086 10098
= 9820 9801
spec 6833 17 6834
spec 10100 1 10101
subst 10094 7391 10044 10099 10102
= 10036 13
refl 169
law 10105
subst 10104 168 7382 7831 10106
subst 10043 7390 10044 10103 10107
subst 10043 10044 10045 10092 10108
subst 10037 25 5 10042 10109
mp 170 10035 10110
intro 10111
mp 9648 935 10112
intro 10113
gen 10114
mp 107 935 10115
intro 10116
dne 10117
intro 10118
gen 10119
gen 10120
mp 176 10034 10121
intro 10122
spec 130 1 935
+ 113 5
= 10125 18
= 5533 113
= 2293 112
imp 10127 10128
= 2136 8
= 2135 5
imp 10130 10131
all 10132
spec 40 113 935
spec 10133 17 10134
spec 10129 5 10135
+ 2293 17
= 10137 1
+ 1 10050
+ 133 5
= 1 10140
= 10140 1
+ 17 127
+ 10143 5
= 10144 1
+ 5 2491
spec 32 112 5074
+ 17 2293
= 10148 25
refl 5056
law 10150
subst 10149 113 2491 9804 10151
+ 10143 1
+ 17 128
= 10153 10154
spec 4705 112 4706
spec 10155 1 10156
subst 10145 5056 10146 10152 10157
subst 10145 10146 10139 10147 10158
= 10140 13
spec 5205 5 5206
refl 159
law 10162
subst 10160 135 10050 10161 10163
subst 10142 10061 10139 10159 10164
subst 10141 159 10139 10165 10163
+ 2491 5
+ 5 127
+ 10168 17
= 10169 1
+ 1 135
+ 5 133
= 10172 8
refl 10171
law 10174
subst 10173 135 10050 10161 10175
+ 10168 1
= 10177 5226
spec 22 112 4748
spec 10178 5 10179
subst 10170 10171 10139 10176 10180
= 10137 42
refl 10125
law 10183
subst 10182 113 2491 9804 10184
subst 10138 10167 10139 10181 10185
subst 10138 10139 159 10166 10186
subst 10138 159 18 935 10187
mp 10126 10136 10188
mp 114 10124 10189
intro 10190
mp 132 935 10191
intro 10192
gen 10193
mp 162 935 10194
intro 10195
dne 10196
intro 10197
gen 10198
gen 10199
gen 10200
mp 167 10123 10201
intro 10202
+ 771 1
= 10204 146
imp 10205 89
all 10206
imp 10207 89
* 512 127
+ 10209 1
= 10210 771
imp 10211 89
all 10212
imp 10213 89
+ 5441 5313
+ 771 10215
= 10216 146
spec 10212 10215 935
+ 5466 64
+ 10209 10219
= 10220 5958
= 1 4585
refl 475
law 10223
subst 10222 475 127 935 10224
subst 3501 127 475 10225 3503
* 4585 5
+ 5466 10227
+ 10209 10228
* 4585 1
= 10229 10230
= 1 2293
refl 113
law 10233
subst 10232 113 17 935 10234
subst 4616 17 113 10235 4623
= 10229 1
+ 5441 5580
+ 4629 10238
+ 64 10239
* 475 113
* 4585 2293
= 1 10242
= 10242 1
+ 5 364
* 10245 2491
+ 17 512
* 10247 10168
= 10248 1
+ 64 5441
+ 4629 5580
+ 10250 10251
+ 5465 5466
* 127 512
+ 4648 10254
+ 10253 10255
= 10256 1
+ 5441 10251
+ 64 10258
+ 5466 10255
+ 5465 10260
= 10261 5484
+ 5466 4675
+ 4648 6818
= 10263 10264
spec 7875 4629 7876
spec 10265 5580 10266
refl 10259
law 10268
subst 10262 10258 10239 10267 10269
+ 10253 1
+ 5465 6818
= 10271 10272
spec 5600 5441 5601
spec 10273 10251 10274
subst 10257 10259 10240 10270 10275
* 5 2491
* 364 2491
+ 10277 10278
* 17 10168
* 512 10168
+ 10280 10281
= 10282 1
+ 10250 10278
+ 10253 10281
= 10285 10271
= 10281 1
+ 4964 771
+ 5286 10209
= 10289 1
+ 4629 771
+ 4648 10209
= 10292 4675
spec 5293 112 5294
refl 10291
law 10295
subst 10293 771 5580 10294 10296
+ 1 10209
= 10289 10298
refl 10288
law 10300
subst 10299 4964 4629 5295 10301
subst 10290 10291 10251 10297 10302
* 512 8
+ 5286 5292
= 10304 10305
* 519 8
* 519 5
+ 10308 8019
= 10307 10309
all 10310
spec 74 364 935
spec 10311 1 10312
spec 10306 112 10313
subst 10287 10288 10251 10303 10314
refl 10284
law 10316
subst 10286 10278 10251 10315 10317
+ 1 10281
= 10282 10319
= 10280 1
+ 59 5441
+ 69 5466
= 10323 7695
refl 10322
law 10325
subst 10324 59 64 6878 10326
spec 4816 1 4817
spec 72 112 10328
subst 10321 10322 10250 10327 10329
refl 10279
law 10331
subst 10320 10277 10250 10330 10332
subst 10283 10284 10252 10318 10333
* 10247 1
+ 70 5292
= 10335 10336
* 135 1
+ 238 59
= 10338 10339
all 10340
spec 80 5 935
spec 10341 364 10342
spec 10337 2491 10343
subst 10249 10279 10252 10334 10344
subst 10249 10252 10240 10276 10345
* 10245 113
* 10247 2293
= 10348 10335
refl 10347
law 10350
subst 10349 113 2491 9804 10351
* 1 2293
= 10242 10353
spec 4910 5 4911
refl 10241
law 10356
subst 10354 475 10245 10355 10357
subst 10244 10347 10246 10352 10358
subst 10244 10246 10240 10346 10359
subst 10243 10241 10240 10360 10357
+ 4629 5441
+ 64 10362
+ 5580 10363
+ 4648 5466
+ 5465 10365
+ 10254 10366
= 10367 1
+ 5580 10362
+ 64 10369
+ 10254 10365
+ 5465 10371
= 10372 5484
= 10371 1
+ 5580 5441
+ 4629 10375
+ 10254 5466
+ 4648 10377
= 10378 4675
+ 10254 1
+ 1 10254
= 10380 10381
spec 15 5580 935
spec 10382 5441 10383
refl 10376
law 10385
subst 10379 10375 10238 10384 10386
+ 10254 4675
+ 4648 10380
= 10388 10389
* 364 519
+ 10391 8
+ 10391 1
+ 5 10393
= 10392 10394
all 10395
spec 34 5580 935
spec 10396 4629 10397
spec 10390 5441 10398
subst 10374 10376 10239 10387 10399
refl 10370
law 10401
subst 10373 10369 10239 10400 10402
+ 10254 5484
+ 5465 10380
= 10404 10405
spec 10396 64 10397
spec 10406 10362 10407
subst 10368 10370 10240 10403 10408
* 475 1
+ 5441 10410
+ 5580 10411
+ 10254 10228
= 10413 10380
= 10228 1
+ 64 4629
+ 5441 10416
+ 5465 4648
+ 5466 10418
= 10419 1
+ 5441 4629
+ 64 10421
+ 5466 4648
+ 5465 10423
= 10424 5484
spec 7696 4629 7697
refl 10422
law 10427
subst 10425 10421 10362 10426 10428
+ 5466 5484
= 10430 10272
spec 7875 64 7876
spec 10431 4629 10432
subst 10420 10422 10363 10429 10433
= 10228 6818
= 10227 1
* 10245 1
* 10247 5
= 10438 1
+ 59 4964
+ 69 5286
= 10441 1
+ 64 4964
+ 5465 5286
= 10444 5484
refl 10443
law 10446
subst 10445 4964 4629 5295 10447
= 10441 5299
refl 10440
law 10450
subst 10449 59 64 6878 10451
subst 10442 10443 10416 10448 10452
spec 10337 1 10343
subst 10439 10440 10416 10453 10454
= 10227 64
refl 10410
law 10457
subst 10456 475 10245 10355 10458
subst 10436 10437 10416 10455 10459
refl 10411
law 10461
subst 10435 10410 10416 10460 10462
subst 10415 10417 10363 10434 10463
refl 10412
law 10465
subst 10414 10411 10363 10464 10466
+ 1 10228
= 10229 10468
+ 771 10411
refl 10470
law 10471
subst 10469 771 5580 10294 10472
subst 10237 10412 10364 10467 10473
subst 10237 10364 10240 10409 10474
subst 10237 10240 10241 10361 10475
subst 10231 113 17 10236 10476
subst 10221 475 127 10226 10477
mp 10217 10218 10478
intro 10479
mp 10214 935 10480
intro 10481
gen 10482
mp 116 935 10483
intro 10484
dne 10485
mp 10208 935 10486
intro 10487
gen 10488
mp 131 935 10489
intro 10490
dne 10491
intro 10492
intro 10493
gen 10494
gen 10495
gen 10496
gen 10497
mp 158 10203 10498
intro 10499
+ 364 112
+ 10501 1
= 10502 133
imp 10503 89
all 10504
imp 10505 89
+ 512 127
+ 10507 1
= 10508 10501
imp 10509 89
all 10510
imp 10511 89
+ 10501 8
= 10513 133
spec 10510 8 935
+ 10507 18
= 10516 2491
+ 4585 1
= 10516 10518
= 10516 1
+ 112 364
+ 5 10521
+ 1 10522
+ 475 113
+ 4585 2293
= 1 10525
= 10525 1
+ 10245 2491
+ 10247 10168
= 10529 1
+ 1 10521
+ 5 10531
spec 32 10521 5074
+ 364 2491
+ 5 10534
+ 512 10168
+ 17 10536
= 10537 25
= 10536 1
+ 1 10501
+ 5 10507
= 10541 8
spec 4910 112 4911
refl 10540
law 10544
subst 10542 10501 10521 10543 10545
+ 512 8
+ 5 2215
= 10547 10548
+ 519 8
+ 5 2230
= 10550 10551
all 10552
spec 34 364 935
spec 10553 1 10554
spec 10549 112 10555
subst 10539 10540 10531 10546 10556
refl 10535
law 10558
subst 10538 10534 10531 10557 10559
+ 10247 1
+ 17 2215
= 10561 10562
spec 4705 364 4706
spec 10563 2491 10564
subst 10530 10535 10532 10560 10565
subst 10530 10532 10523 10533 10566
+ 10245 113
+ 10247 2293
= 10569 10561
refl 10568
law 10571
subst 10570 113 2491 9804 10572
+ 1 2293
= 10525 10574
refl 10524
law 10576
subst 10575 475 10245 10355 10577
subst 10527 10568 10528 10573 10578
subst 10527 10528 10523 10567 10579
subst 10526 10524 10523 10580 10577
+ 10521 13
+ 127 512
+ 10583 4757
= 10584 1
+ 1 10245
+ 112 10586
+ 5 10247
+ 127 10588
= 10589 1
+ 112 10245
+ 1 10591
+ 127 10247
+ 5 10593
= 10594 8
+ 127 25
= 10596 10154
spec 5217 5 5218
spec 10597 364 10598
refl 10592
law 10600
subst 10595 10591 10522 10599 10601
spec 5227 10245 5228
subst 10590 10592 10523 10602 10603
+ 364 13
+ 112 10605
+ 512 4757
+ 127 10607
= 10608 128
= 10607 1
+ 1 475
+ 5 4585
= 10612 8
refl 10611
law 10614
subst 10613 475 10245 10355 10615
spec 10549 5 10555
subst 10610 10611 10586 10616 10617
refl 10606
law 10619
subst 10609 10605 10586 10618 10620
+ 10583 1
+ 127 2215
= 10622 10623
+ 475 1
= 10625 5214
all 10626
spec 23 112 935
spec 10627 364 10628
spec 10624 13 10629
subst 10585 10606 10587 10621 10630
subst 10585 10587 10523 10604 10631
+ 10521 8
+ 10583 18
= 10634 10622
refl 10633
law 10636
subst 10635 8 13 5016 10637
+ 1 18
= 10516 10639
refl 10513
law 10641
subst 10640 10501 10521 10543 10642
subst 10520 10633 10582 10638 10643
subst 10520 10582 10523 10632 10644
subst 10520 10523 10524 10581 10645
subst 10519 113 17 10236 10646
subst 10517 475 127 10226 10647
mp 10514 10515 10648
intro 10649
mp 10512 935 10650
intro 10651
gen 10652
mp 116 935 10653
intro 10654
dne 10655
mp 10506 935 10656
intro 10657
gen 10658
mp 131 935 10659
intro 10660
dne 10661
intro 10662
intro 10663
gen 10664
gen 10665
gen 10666
gen 10667
mp 145 10500 10668
intro 10669
= 5225 17
spec 9561 8 935
+ 364 18
= 10673 1
= 10673 13
= 1 2135
subst 10676 2293 112 935 2300
refl 112
law 10678
subst 6624 112 2293 10677 10679
+ 1 10168
+ 2135 5
= 1 10682
= 10682 1
+ 2488 5
= 10685 1
+ 5 3535
spec 32 127 5074
+ 17 475
= 10689 25
spec 4981 1 4982
refl 5226
law 10692
subst 10690 128 3535 10691 10693
+ 2488 1
+ 17 2203
= 10695 10696
spec 4705 127 4706
spec 10697 1 10698
subst 10686 5226 10687 10694 10699
subst 10686 10687 10681 10688 10700
= 10682 13
spec 4981 5 4982
refl 5533
law 10704
subst 10702 2293 10168 10703 10705
subst 10684 10177 10681 10701 10706
subst 10683 5533 10681 10707 10705
+ 127 13
+ 364 4757
= 10710 1
+ 5 2135
= 10712 8
refl 10574
law 10714
subst 10713 2293 10168 10703 10715
all 10549
spec 34 127 935
spec 10717 1 10718
spec 5216 5 10719
subst 10711 10574 10681 10716 10720
= 10673 2203
refl 5225
law 10723
subst 10722 8 13 5016 10724
subst 10674 10709 10681 10721 10725
subst 10674 10681 5533 10708 10726
subst 10675 2293 112 10680 10727
subst 10674 113 17 10236 10728
mp 10671 10672 10729
intro 10730
mp 9563 935 10731
intro 10732
gen 10733
mp 116 935 10734
intro 10735
dne 10736
mp 4253 935 10737
intro 10738
gen 10739
mp 116 935 10740
intro 10741
dne 10742
intro 10743
intro 10744
gen 10745
gen 10746
gen 10747
mp 126 10670 10748
intro 10749
= 7403 1
spec 106 0 935
= 7405 1
subst 10753 5 1 935 7409
mp 10751 10752 10754
intro 10755
intro 10756
gen 10757
gen 10758
mp 111 10750 10759
intro 10760
= 7430 193
spec 100 51 935
= 1 6
subst 10764 193 216 7449 9964
subst 7434 216 193 10765 7432
mp 10762 10763 10766
intro 10767
gen 10768
mp 103 10761 10769
intro 10770
spec 95 1 935
spec 3 1 935
mp 3 10772 10773
intro 10774
gen 10775
mp 98 10771 10776
intro 10777
= 7435 1
spec 90 0 935
mp 10779 10780 7439
intro 10781
gen 10782
mp 93 10778 10783
intro 10784
* 69 193
* 5 193
* 17 10787
= 10786 10788
imp 84 10789
all 10790
* 59 0
* 1 0
* 5 10793
= 10792 10794
ind 84
* 69 0
= 10797 1
* 5 0
* 17 0
= 10800 70
= 1 10799
mul0 1
law 10803
refl 10793
law 10805
subst 10802 10793 0 10804 10806
refl 10799
law 10808
subst 10801 0 10793 10807 10809
= 1 10800
mul0 5
law 10812
subst 10811 10799 0 10813 10809
subst 8967 10799 10794 10810 10814
mul0 59
law 10816
subst 10798 0 10794 10815 10817
mp 10795 10796 10818
* 348 6
= 10820 1
+ 82 69
* 348 5
+ 10823 348
= 10824 1
+ 83 69
+ 8126 348
= 10827 1
+ 59 5
* 17 10829
+ 69 17
* 112 10831
= 10832 238
* 17 6
= 1 10834
mulS 5 1
law 10836
refl 10787
law 10838
subst 10835 10787 10829 10837 10839
refl 10830
law 10841
subst 10833 10829 10787 10840 10842
= 1 10832
+ 69 1
* 112 10845
+ 8126 238
= 10846 10847
spec 5668 59 5669
spec 10848 5 10849
subst 10844 10830 10826 10850 10842
subst 10828 10830 10788 10843 10851
= 10824 7183
refl 10822
law 10854
subst 10853 82 83 935 10855
subst 10825 10826 10788 10852 10856
mulS 69 1
law 10858
subst 10821 10822 10788 10857 10859
intro 10860
gen 10861
mp 10791 10819 10862
gen 10863
gen 10864
mp 87 10785 10865
intro 10866
+ 112 17
* 10868 5
= 10869 1
* 1 18
* 5 10868
= 10872 1
+ 6786 64
+ 5441 5465
= 10875 1
+ 70 64
+ 148 5465
+ 148 1
= 10878 10879
spec 66 1 935
spec 65 5 10881
refl 10877
law 10883
subst 10880 64 59 10882 10884
+ 1 5465
= 10875 10886
spec 65 17 10881
refl 10874
law 10889
subst 10887 6786 70 10888 10890
subst 10876 10877 77 10885 10891
* 5 113
+ 5441 59
= 10893 10894
spec 73 17 4853
spec 10895 5 10896
subst 10873 10874 77 10892 10897
* 10868 1
* 1 10868
= 10899 10900
spec 66 18 935
spec 10901 1 10902
subst 10870 10871 77 10898 10903
gen 10904
gen 10905
gen 10906
mp 81 10867 10907
intro 10908
* 17 9988
* 17 193
+ 69 10911
= 10910 10912
imp 72 10913
all 10914
* 5 7435
+ 59 10799
= 10916 10917
ind 72
* 17 7403
= 10920 1
= 69 1
+ 59 0
+ 69 0
= 10924 10845
refl 10923
law 10926
subst 10925 0 10799 10814 10927
= 1 10924
add0 59
law 10930
subst 10929 10923 59 10931 10927
subst 10922 10923 10917 10928 10932
= 10920 70
refl 10916
law 10935
subst 10934 7435 1 7439 10936
subst 10921 59 10917 10933 10937
mp 10918 10919 10938
* 112 10002
= 10940 1
* 17 9
s 18
* 112 10943
= 10944 1
+ 68 17
* 112 18
+ 10947 112
= 10948 1
+ 71 17
+ 348 148
+ 10951 112
= 10952 1
+ 70 17
+ 69 10954
+ 148 112
+ 348 10956
+ 348 1
= 10957 10958
* 112 6
= 1 10960
mulS 17 1
law 10962
refl 10911
law 10964
subst 10961 10911 10954 10963 10965
refl 10955
law 10967
subst 10959 10954 10911 10966 10968
+ 10951 1
+ 348 10879
= 10970 10971
+ 863 5
+ 10973 1
+ 863 8
= 10974 10975
all 10976
spec 23 69 935
spec 10977 70 10978
spec 10972 17 10979
subst 10953 10955 10912 10969 10980
= 10948 2491
refl 10946
law 10983
subst 10982 68 71 935 10984
subst 10949 10950 10912 10981 10985
mulS 17 8
law 10987
subst 10945 10946 10912 10986 10988
= 10940 238
addS 5 1
law 10991
refl 10910
law 10993
subst 10990 9988 9 10992 10994
subst 10941 10942 10912 10989 10995
intro 10996
gen 10997
mp 10915 10939 10998
gen 10999
gen 11000
mp 75 10909 11001
intro 11002
= 10787 8993
imp 65 11004
all 11005
= 10793 48
ind 65
= 10799 1
* 0 5
= 1 11010
spec 49 1 935
refl 48
law 11013
subst 11011 48 0 11012 11014
subst 11009 0 48 11015 10804
mp 11007 11008 11016
= 10834 1
= 10831 1
+ 64 5
* 6 17
= 1 11021
spec 62 1 935
spec 61 5 11023
refl 8993
law 11025
subst 11022 8993 11020 11024 11026
= 10831 42
refl 10829
law 11029
subst 11028 59 64 935 11030
subst 11019 11020 8993 11027 11031
subst 11018 10829 8993 11032 10837
intro 11033
gen 11034
mp 11006 11017 11035
gen 11036
mp 67 11003 11037
intro 11038
* 6 193
+ 10787 193
= 11040 11041
imp 61 11042
all 11043
+ 10793 0
= 9112 11045
ind 61
= 9116 1
+ 10799 0
= 1 11049
add0 10793
law 11051
refl 11045
law 11053
subst 11050 11045 10793 11052 11054
subst 8967 10793 11045 11055 10807
subst 11048 0 11045 11056 9120
mp 11046 11047 11057
* 168 6
= 11059 1
+ 7660 168
= 11061 1
+ 60 6
+ 69 5
+ 11064 168
= 11065 1
+ 60 5
s 11067
+ 11064 17
s 11069
= 11070 1
+ 10829 1
s 11072
+ 10831 5
s 11074
= 11075 1
+ 10829 193
+ 10831 6
= 11078 9990
refl 11077
law 11080
subst 11079 10829 10787 10840 11081
= 1 11078
addS 10829 1
law 11084
subst 11083 11077 11073 11085 11081
subst 11076 11077 11041 11082 11086
= 11070 193
+ 11064 1
+ 10845 5
= 11089 11090
+ 445 1
+ 10958 5
= 11092 11093
all 11094
spec 29 59 935
spec 11095 1 11096
spec 11091 5 11097
refl 11068
law 11099
subst 11088 11067 11072 11098 11100
subst 11071 11073 11041 11087 11101
addS 60 5
law 11103
subst 11066 11068 11041 11102 11104
= 11061 9994
subst 11106 58 60 935 9244
subst 11062 11063 11041 11105 11107
mulS 6 1
law 11109
subst 11060 9242 11041 11108 11110
intro 11111
gen 11112
mp 11044 11058 11113
gen 11114
mp 63 11039 11115
intro 11116
* 51 193
= 11118 193
imp 56 11119
all 11120
* 51 0
= 11122 0
ind 56
mul0 51
law 11125
mp 11123 11124 11126
* 51 6
= 11128 1
+ 55 51
+ 5275 51
= 11131 1
+ 55 0
s 11133
+ 5275 0
s 11135
= 11136 1
s 55
s 5275
= 11139 193
refl 11138
law 11141
subst 11140 55 1 935 11142
= 11136 193
add0 55
law 11145
refl 11134
law 11147
subst 11144 11133 55 11146 11148
subst 11137 11138 193 11143 11149
addS 55 0
law 11151
subst 11132 11134 193 11150 11152
mulS 51 1
law 11154
subst 11129 11130 193 11153 11155
intro 11156
gen 11157
mp 11121 11127 11158
mp 57 11117 11159
intro 11160
= 4799 1
+ 10793 1
+ 10799 5
= 11164 1
= 11164 13
refl 11163
law 11167
subst 11166 10793 0 10804 11168
subst 11165 2 1 10773 11169
mulS 1 0
law 11171
subst 11162 11163 1 11170 11172
gen 11173
mp 54 11161 11174
intro 11175
* 0 193
= 11177 0
imp 49 11178
all 11179
* 0 0
= 11181 0
ind 49
mul0 0
law 11184
mp 11182 11183 11185
* 0 6
= 11187 1
+ 48 0
+ 11010 0
= 11190 1
add0 48
law 11192
subst 11191 48 0 935 11193
mulS 0 1
law 11195
subst 11188 11189 0 11194 11196
intro 11197
gen 11198
mp 11180 11186 11199
mp 50 11176 11200
intro 11201
= 113 25
imp 11203 3532
= 128 8
= 127 5
imp 11205 11206
all 11207
spec 40 17 935
spec 11208 5 11209
spec 11204 1 11210
= 135 1
= 10050 1
spec 14 5 7431
subst 11213 13 8 11214 935
subst 11212 42 8 11215 10086
mp 36 11211 11216
intro 11217
gen 11218
gen 11219
gen 11220
mp 47 11202 11221
intro 11222
+ 17 193
= 11224 9988
imp 11225 37
imp 38 11226
all 11227
= 7403 7435
imp 11229 104
ind 38
subst 10753 7435 1 7439 935
subst 1627 7403 1 11232 10007
intro 11233
mp 11230 11231 11234
= 10045 9
inj 25 8
law 11237
+ 112 6
= 11239 1
subst 11240 9988 9 10992 935
= 1 11239
addS 17 1
law 11243
refl 11224
law 11245
subst 11242 11224 10045 11244 11246
subst 10048 11224 9 11241 11247
mp 11236 11238 11248
mp 36 935 11249
intro 11250
intro 11251
gen 11252
mp 11228 11235 11253
gen 11254
gen 11255
mp 41 11223 11256
intro 11257
+ 112 18
= 11259 1
+ 10868 5
= 11261 1
+ 4757 1
+ 17 112
+ 11264 1
= 11265 5511
spec 4705 17 4706
spec 11266 1 11267
= 11261 13
spec 2492 5 2493
refl 19
law 11271
subst 11269 18 4757 11270 11272
subst 11262 11263 31 11268 11273
= 1 11261
+ 10868 1
= 11276 5510
spec 5535 5 5536
spec 11277 1 11278
subst 11275 19 20 11279 11272
subst 11260 19 31 11274 11280
gen 11281
gen 11282
gen 11283
mp 35 11258 11284
intro 11285
+ 17 13
+ 135 17
= 1 11288
spec 5535 1 5536
spec 4704 5 11290
refl 26
law 11292
subst 11289 26 11287 11291 11293
= 11259 113
refl 20
law 11296
subst 11295 8 13 5016 11297
subst 11260 11287 26 11294 11298
subst 11262 20 26 11299 11279
gen 11300
gen 11301
gen 11302
mp 30 11286 11303
intro 11304
+ 18 193
+ 17 9988
= 11306 11307
imp 21 11308
all 11309
+ 8 0
+ 5 7435
= 11311 11312
ind 21
+ 18 0
= 11315 1
= 18 25
= 1 7403
refl 7435
law 11319
subst 11318 7435 1 7439 11320
refl 8
law 11322
subst 11317 1 7435 11321 11323
add0 8
law 11325
subst 11316 8 11312 11324 11326
mp 11313 11314 11327
+ 10868 6
= 11329 1
s 19
s 11261
= 11332 1
s 20
s 11259
= 11335 1
+ 17 9
+ 112 10943
= 11338 113
= 1 10002
subst 11340 9988 9 10992 10018
refl 11337
law 11342
subst 11339 9 9988 11341 11343
= 1 11338
addS 17 8
law 11346
subst 11345 11337 11334 11347 11343
subst 11336 11337 11307 11344 11348
= 11332 193
refl 11331
law 11351
subst 11350 19 20 935 11352
subst 11333 11334 11307 11349 11353
addS 18 1
law 11355
subst 11330 11331 11307 11354 11356
intro 11357
gen 11358
mp 11310 11328 11359
gen 11360
gen 11361
mp 24 11305 11362
intro 11363
= 9988 7373
imp 14 11365
all 11366
= 7435 2
ind 14
+ 0 5
= 1 11370
refl 2
law 11372
subst 11371 2 1 10773 11373
subst 10751 1 2 11374 7439
mp 11368 11369 11375
= 10943 1
s 13
= 1 7376
spec 11 1 935
spec 10 5 11380
subst 11379 7373 11378 11381 7451
= 10943 193
refl 9
law 11384
subst 11383 8 13 935 11385
subst 11377 11378 7373 11382 11386
subst 10003 9 7373 11387 10992
intro 11388
gen 11389
mp 11367 11376 11390
gen 11391
mp 16 11364 11392
intro 11393
+ 6 193
s 9988
= 11395 11396
imp 10 11397
all 11398
+ 193 0
= 11400 7436
ind 10
+ 6 0
= 11403 1
subst 9939 1 7435 11321 9964
add0 193
law 11406
subst 11404 193 7436 11405 11407
mp 11401 11402 11408
+ 168 6
= 11410 1
s 7
s 7379
= 11413 1
s 9
s 10943
= 11416 193
refl 11415
law 11418
subst 11417 9 9988 11341 11419
= 11413 193
refl 11412
law 11422
subst 11421 7 9 935 11423
subst 11414 11415 11396 11420 11424
addS 6 1
law 11426
subst 11411 11412 11396 11425 11427
intro 11428
gen 11429
mp 11399 11409 11430
gen 11431
mp 12 11394 11432
intro 11433
+ 0 193
= 11435 193
imp 3 11436
all 11437
+ 0 0
= 11439 0
ind 3
add0 0
law 11442
mp 11440 11441 11443
+ 0 6
= 11445 1
s 2
s 11370
= 11448 193
refl 11447
law 11450
subst 11449 2 1 935 11451
addS 0 1
law 11453
subst 11446 11447 193 11452 11454
intro 11455
gen 11456
mp 11438 11444 11457
mp 4 11434 11458"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((((n0 * n0) * n5) + (n0 * n4)) + n6) = (n1 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → ((((((n0 * n0) * n7) + (n0 * n6)) + n8) = (n1 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((((n0 * n0) * n5) + (n0 * n4)) + n6) = (n1 * n3))))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ (((((n0 * n0) * n7) + (n0 * n6)) + n8) = (n1 * n5)))))))))))))))) :=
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
