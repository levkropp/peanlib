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
s 1
v n3
* 10 11
v n1
* 12 13
+ 12 1
* 13 13
* 15 16
+ 1 17
+ 14 18
s 19
+ 20 2
= 21 4
imp 22 6
all 23
imp 24 6
* 4 4
* 14 4
+ 27 18
* 26 28
s 29
+ 30 2
* 26 26
= 31 32
imp 33 6
all 34
imp 35 6
imp 25 36
imp 9 37
all 38
all 39
all 40"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 8 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
v n3
+ 90 1
= 91 17
imp 92 77
all 93
imp 94 77
= 91 5
imp 96 77
all 97
imp 98 77
imp 86 99
imp 95 100
all 101
all 102
all 103
v n4
+ 105 1
= 106 90
imp 107 77
all 108
imp 109 77
+ 105 17
+ 111 1
+ 90 5
= 112 113
imp 114 77
all 115
imp 116 77
imp 86 117
imp 110 118
all 119
all 120
all 121
all 122
* 105 17
+ 124 1
* 90 5
= 125 126
imp 127 77
all 128
imp 129 77
imp 86 130
imp 110 131
all 132
all 133
all 134
all 135
s 17
+ 137 1
= 138 6
imp 139 77
all 140
imp 141 77
imp 86 142
all 143
all 144
s 105
+ 146 1
= 147 90
imp 148 77
all 149
imp 150 77
+ 39 1
= 152 17
imp 153 77
all 154
imp 155 77
s 124
+ 157 1
= 158 126
imp 159 77
all 160
imp 161 77
imp 86 162
imp 156 163
imp 151 164
all 165
all 166
all 167
all 168
= 152 5
imp 170 77
all 171
imp 172 77
= 152 57
imp 174 77
all 175
imp 176 77
imp 173 177
imp 156 178
all 179
all 180
s 39
* 182 90
* 183 5
* 184 17
+ 183 39
* 5 5
* 186 187
+ 39 188
+ 185 189
* 17 17
* 190 191
s 192
+ 193 1
* 191 191
= 194 195
imp 196 77
all 197
imp 198 77
* 191 190
s 200
+ 201 1
= 202 193
imp 203 77
all 204
imp 205 77
* 90 90
* 182 105
* 208 17
* 209 90
+ 208 39
* 211 191
+ 39 212
+ 210 213
* 207 214
s 215
+ 216 1
* 214 207
s 218
= 217 219
imp 220 77
all 221
imp 222 77
+ 219 1
= 224 5
imp 225 77
all 226
imp 227 77
= 217 5
imp 229 77
all 230
imp 231 77
imp 228 232
imp 223 233
* 187 187
* 105 105
v n5
* 182 237
* 238 90
* 239 105
+ 238 39
* 241 207
+ 39 242
+ 240 243
* 236 244
s 245
+ 246 1
= 247 17
imp 248 77
all 249
imp 250 77
= 247 5
imp 252 77
all 253
imp 254 77
imp 86 255
imp 251 256
all 257
* 182 17
* 259 1
* 260 5
+ 259 39
* 1 1
* 262 263
+ 39 264
+ 261 265
* 266 187
s 267
* 187 266
s 269
hyp
spec 103 270 271
spec 258 268 272
spec 234 235 273
= 270 268
= 201 1
imp 276 232
spec 88 270 271
spec 277 268 278
* 1 187
* 1 280
* 5 17
* 5 282
* 1 283
* 1 284
* 5 283
* 1 286
+ 287 187
+ 287 288
+ 285 289
+ 285 290
+ 281 291
+ 39 292
= 1 193
= 193 1
+ 292 39
* 5 191
* 5 297
* 17 90
* 17 299
* 5 300
* 5 301
* 17 300
* 5 303
+ 304 191
+ 304 305
+ 302 306
+ 302 307
+ 298 308
+ 309 39
= 310 1
+ 39 291
+ 281 312
+ 298 152
+ 298 1
+ 39 315
= 314 316
* 17 207
* 17 318
+ 319 8
+ 319 1
+ 5 321
= 320 322
all 323
spec 34 281 271
spec 324 39 325
spec 317 291 326
+ 291 39
+ 281 328
+ 308 39
+ 298 330
= 331 315
= 330 1
+ 39 290
+ 285 334
+ 302 152
+ 302 1
+ 39 337
= 336 338
* 90 105
* 90 340
* 17 341
* 17 342
+ 343 8
+ 343 1
+ 5 345
= 344 346
all 347
spec 34 285 271
spec 348 39 349
spec 339 290 350
+ 290 39
+ 285 352
+ 307 39
+ 302 354
= 355 337
= 354 1
+ 39 289
+ 285 358
spec 339 289 350
+ 289 39
+ 285 361
+ 306 39
+ 302 363
= 364 337
= 363 1
+ 39 288
+ 287 367
+ 304 152
+ 304 1
+ 39 370
= 369 371
* 90 341
* 17 373
+ 374 8
+ 374 1
+ 5 376
= 375 377
all 378
spec 34 287 271
spec 379 39 380
spec 372 288 381
+ 288 39
+ 287 383
+ 305 39
+ 304 385
= 386 370
= 385 1
+ 39 187
+ 287 389
spec 372 187 381
+ 187 39
+ 287 392
+ 191 39
+ 304 394
= 395 370
+ 191 1
+ 1 191
= 397 398
spec 15 187 271
spec 399 39 400
refl 393
law 402
subst 396 392 389 401 403
+ 305 1
+ 304 397
= 405 406
+ 374 5
+ 408 1
= 409 375
all 410
spec 23 287 271
spec 411 187 412
spec 407 39 413
subst 388 393 390 404 414
subst 388 390 367 391 415
refl 384
law 417
subst 387 383 367 416 418
+ 306 1
+ 304 405
= 420 421
spec 411 288 412
spec 422 39 423
subst 366 384 368 419 424
subst 366 368 358 382 425
refl 362
law 427
subst 365 361 358 426 428
+ 307 1
+ 302 420
= 430 431
+ 343 5
+ 433 1
= 434 344
all 435
spec 23 285 271
spec 436 289 437
spec 432 39 438
subst 357 362 359 429 439
subst 357 359 334 360 440
refl 353
law 442
subst 356 352 334 441 443
+ 308 1
+ 302 430
= 445 446
spec 436 290 437
spec 447 39 448
subst 333 353 335 444 449
subst 333 335 312 351 450
refl 329
law 452
subst 332 328 312 451 453
+ 309 1
+ 298 445
= 455 456
+ 319 5
+ 458 1
= 459 320
all 460
spec 23 281 271
spec 461 291 462
spec 457 39 463
subst 311 329 313 454 464
subst 311 313 293 327 465
s 292
= 1 310
+ 292 0
s 469
+ 309 0
s 471
s 1
= 472 473
add0 292
law 475
refl 470
law 477
subst 474 469 292 476 478
addS 292 0
law 480
subst 311 470 467 479 481
refl 296
law 483
subst 468 296 467 482 484
= 193 473
= 192 1
* 1 17
* 1 488
* 1 282
+ 490 490
+ 489 491
+ 489 492
+ 263 493
+ 39 494
* 495 187
* 5 90
* 5 497
* 5 299
+ 499 499
+ 498 500
+ 498 501
+ 187 502
+ 39 503
* 504 191
= 505 1
+ 287 287
+ 285 507
+ 285 508
+ 281 509
+ 187 510
+ 304 304
+ 302 512
+ 302 513
+ 298 514
+ 191 515
= 516 1
+ 187 509
+ 281 518
+ 191 514
+ 298 520
= 521 315
= 520 1
+ 187 508
+ 285 524
+ 191 513
+ 302 526
= 527 337
= 526 1
+ 187 507
+ 285 530
+ 191 512
+ 302 532
= 533 337
= 532 1
+ 187 287
+ 287 536
+ 191 304
+ 304 538
= 539 370
spec 399 287 400
refl 537
law 542
subst 540 536 288 541 543
+ 191 370
= 545 406
+ 207 8
+ 207 1
+ 5 548
= 547 549
all 550
spec 34 187 271
spec 551 287 552
spec 546 287 553
subst 535 537 289 544 554
refl 531
law 556
subst 534 530 289 555 557
+ 191 337
+ 302 397
= 559 560
spec 551 285 552
spec 561 507 562
subst 529 531 290 558 563
refl 525
law 565
subst 528 524 290 564 566
spec 561 508 562
subst 523 525 291 567 568
refl 519
law 570
subst 522 518 291 569 571
+ 191 315
+ 298 397
= 573 574
spec 551 281 552
spec 575 509 576
subst 517 519 292 572 577
* 39 187
* 494 187
+ 579 580
* 39 191
* 503 191
+ 582 583
= 584 1
+ 187 580
+ 191 583
= 587 397
= 583 1
* 263 187
* 493 187
+ 590 591
* 187 191
* 502 191
+ 593 594
= 595 1
+ 281 591
+ 298 594
= 598 315
= 594 1
* 489 187
* 492 187
+ 601 602
* 498 191
* 501 191
+ 604 605
= 606 1
+ 285 602
+ 302 605
= 609 337
= 605 1
* 491 187
+ 601 612
* 500 191
+ 604 614
= 615 1
+ 285 612
+ 302 614
= 618 337
= 614 1
* 490 187
+ 621 621
* 499 191
+ 623 623
= 624 1
+ 287 621
+ 304 623
= 627 370
= 623 1
* 282 187
* 1 630
* 299 191
* 5 632
= 633 47
= 632 1
* 17 187
* 5 636
* 90 191
* 17 638
= 639 58
= 638 1
* 5 57
* 90 17
* 17 643
= 644 58
* 90 1
* 1 90
= 646 647
spec 54 17 271
spec 648 5 649
refl 642
law 651
subst 645 57 282 650 652
* 282 5
* 299 1
* 17 646
= 655 656
* 126 1
* 90 47
= 658 659
all 660
spec 74 5 271
spec 661 17 662
spec 657 5 663
* 57 5
* 643 17
= 666 488
refl 665
law 668
subst 667 57 282 650 669
= 1 666
* 643 1
* 90 58
= 672 673
* 105 5
* 675 1
* 105 47
= 676 677
all 678
spec 74 17 271
spec 679 5 680
spec 674 5 681
subst 671 665 636 682 669
subst 641 665 654 670 683
subst 641 654 642 664 684
subst 641 642 283 653 685
refl 637
law 687
subst 640 636 283 686 688
spec 657 187 663
subst 635 637 286 689 690
refl 631
law 692
subst 634 630 286 691 693
* 499 1
* 5 655
= 695 696
spec 74 1 271
spec 73 282 698
spec 697 187 699
subst 629 631 287 694 700
refl 626
law 702
subst 628 621 287 701 703
+ 1 623
= 624 705
refl 622
law 707
subst 706 621 287 701 708
subst 625 626 507 704 709
* 500 1
+ 695 695
= 711 712
* 17 340
+ 714 5
* 715 1
* 714 1
+ 717 47
= 716 718
all 719
spec 68 490 271
spec 720 490 721
spec 713 187 722
subst 620 622 507 710 723
refl 617
law 725
subst 619 612 507 724 726
+ 1 614
= 615 728
= 604 1
* 488 187
* 1 731
* 497 191
* 5 733
= 734 47
= 733 1
* 1 636
* 5 638
= 738 47
refl 737
law 740
subst 739 636 283 686 741
* 497 1
* 5 646
= 743 744
spec 73 17 698
spec 745 187 746
subst 736 737 284 742 747
refl 732
law 749
subst 735 731 284 748 750
* 498 1
* 5 743
= 752 753
spec 73 488 698
spec 754 187 755
subst 730 732 285 751 756
refl 613
law 758
subst 729 601 285 757 759
subst 616 617 508 727 760
* 501 1
+ 752 711
= 762 763
* 17 105
* 17 765
+ 766 5
* 767 1
* 766 1
+ 769 47
= 768 770
all 771
spec 68 489 271
spec 772 491 773
spec 764 187 774
subst 611 613 508 761 775
refl 608
law 777
subst 610 602 508 776 778
+ 1 605
= 606 780
refl 603
law 782
subst 781 601 285 757 783
subst 607 608 509 779 784
* 502 1
+ 752 762
= 786 787
spec 772 492 773
spec 788 187 789
subst 600 603 509 785 790
refl 597
law 792
subst 599 591 509 791 793
+ 1 594
= 595 795
* 187 1
* 5 47
= 797 798
spec 73 1 698
spec 799 187 800
refl 592
law 802
subst 796 590 281 801 803
subst 596 597 510 794 804
* 503 1
+ 797 786
= 806 807
+ 191 5
* 809 1
* 191 1
+ 811 47
= 810 812
all 813
spec 68 263 271
spec 814 493 815
spec 808 187 816
subst 589 592 510 805 817
refl 586
law 819
subst 588 580 510 818 820
+ 1 583
= 584 822
spec 44 187 271
refl 581
law 825
subst 823 579 187 824 826
subst 585 586 511 821 827
* 504 1
+ 43 806
= 829 830
+ 39 5
* 832 1
+ 43 47
= 833 834
all 835
spec 68 39 271
spec 836 494 837
spec 831 187 838
subst 506 581 511 828 839
subst 506 511 292 578 840
* 1 191
= 192 842
= 190 1
+ 489 489
+ 263 845
+ 39 846
+ 491 847
+ 498 498
+ 187 849
+ 39 850
+ 500 851
= 852 1
+ 489 490
+ 489 854
+ 263 855
+ 39 856
+ 490 857
+ 498 499
+ 498 859
+ 187 860
+ 39 861
+ 499 862
= 863 1
+ 490 856
+ 39 865
+ 499 861
+ 39 867
= 868 152
= 867 1
+ 490 855
+ 263 871
+ 499 860
+ 187 873
+ 187 1
= 874 875
= 873 1
+ 490 854
+ 489 878
+ 499 859
+ 498 880
+ 498 1
= 881 882
+ 499 882
+ 499 1
+ 498 885
= 884 886
+ 714 8
+ 714 1
+ 5 889
= 888 890
all 891
spec 34 490 271
spec 892 489 893
spec 887 490 894
refl 879
law 896
subst 883 878 492 895 897
spec 887 854 894
subst 877 879 493 898 899
refl 872
law 901
subst 876 871 493 900 902
+ 499 875
+ 187 885
= 904 905
spec 892 263 893
spec 906 855 907
subst 870 872 494 903 908
refl 866
law 910
subst 869 865 494 909 911
+ 499 152
+ 39 885
= 913 914
spec 892 39 893
spec 915 856 916
subst 864 866 495 912 917
+ 490 847
+ 490 919
+ 499 851
+ 499 921
= 922 885
= 921 1
+ 490 846
+ 39 925
+ 499 850
+ 39 927
= 928 152
= 927 1
+ 490 845
+ 263 931
+ 499 849
+ 187 933
= 934 875
= 933 1
+ 490 489
+ 489 937
+ 499 498
+ 498 939
= 940 882
+ 1 499
= 885 942
spec 15 490 271
spec 943 489 944
refl 938
law 946
subst 941 937 854 945 947
spec 887 489 894
subst 936 938 855 948 949
refl 932
law 951
subst 935 931 855 950 952
spec 906 845 907
subst 930 932 856 953 954
refl 926
law 956
subst 929 925 856 955 957
spec 915 846 916
subst 924 926 857 958 959
refl 920
law 961
subst 923 919 857 960 962
+ 500 1
+ 499 885
= 964 965
+ 715 1
= 967 888
all 968
spec 23 490 271
spec 969 490 970
spec 966 847 971
subst 853 920 858 963 972
subst 853 858 495 918 973
+ 491 265
+ 500 189
= 976 964
= 189 152
= 188 1
+ 17 17
+ 39 980
* 981 263
+ 90 90
+ 39 983
* 984 187
= 985 1
* 39 263
* 980 263
+ 987 988
* 983 187
+ 579 990
= 991 1
+ 263 988
+ 187 990
= 994 875
= 990 1
* 17 263
+ 997 997
* 90 187
+ 999 999
= 1000 1
+ 489 997
+ 498 999
= 1003 882
= 999 1
* 1 58
* 5 126
= 1007 47
spec 648 1 649
refl 1006
law 1010
subst 1008 58 488 1009 1011
* 488 1
spec 745 1 746
* 58 1
* 126 5
= 1016 52
refl 1015
law 1018
subst 1017 58 488 1009 1019
= 1 1016
spec 679 1 680
spec 660 1 1022
subst 1021 1015 997 1023 1019
subst 1005 1015 1013 1020 1024
subst 1005 1013 1006 1014 1025
subst 1005 1006 489 1012 1026
refl 1002
law 1028
subst 1004 997 489 1027 1029
+ 1 999
= 1000 1031
refl 998
law 1033
subst 1032 997 489 1027 1034
subst 1001 1002 845 1030 1035
* 983 1
+ 646 646
= 1037 1038
+ 105 5
* 1040 1
* 105 1
+ 1042 47
= 1041 1043
all 1044
spec 68 17 271
spec 1045 17 1046
spec 1039 263 1047
subst 996 998 845 1036 1048
refl 993
law 1050
subst 995 988 845 1049 1051
+ 1 990
= 991 1053
spec 44 263 271
refl 989
law 1056
subst 1054 987 263 1055 1057
subst 992 993 846 1052 1058
* 984 1
+ 43 1037
= 1060 1061
spec 836 980 837
spec 1062 263 1063
subst 986 989 846 1059 1064
= 188 280
= 186 1
+ 980 39
+ 983 39
= 1069 1
+ 39 17
+ 17 1071
+ 90 152
+ 39 91
= 1073 1074
+ 105 8
+ 5 106
= 1076 1077
all 1078
spec 34 17 271
spec 1079 39 1080
spec 1075 17 1081
+ 17 39
+ 17 1083
+ 90 39
+ 90 1085
= 1086 91
+ 1 90
= 91 1088
spec 15 17 271
spec 1089 39 1090
refl 1084
law 1092
subst 1087 1083 1071 1091 1093
+ 983 1
+ 90 91
= 1095 1096
+ 1040 1
= 1098 1076
all 1099
spec 23 17 271
spec 1100 17 1101
spec 1097 39 1102
subst 1070 1084 1072 1094 1103
subst 1070 1072 981 1082 1104
+ 1 39
= 186 1106
= 183 1
+ 39 39
* 1109 17
* 1109 90
= 1111 1
* 39 17
+ 1113 1113
* 39 90
+ 1115 1115
= 1116 1
+ 17 1113
+ 90 1115
= 1119 91
spec 44 17 271
refl 1118
law 1122
subst 1120 1113 17 1121 1123
+ 1 1115
= 1116 1125
refl 1114
law 1127
subst 1126 1113 17 1121 1128
subst 1117 1118 980 1124 1129
* 1109 1
+ 43 43
= 1131 1132
spec 836 39 837
spec 1133 17 1134
subst 1112 1114 980 1130 1135
= 183 647
= 1 1109
= 1109 1
+ 39 0
s 1140
= 1141 473
add0 39
law 1143
refl 1141
law 1145
subst 1142 1140 39 1144 1146
addS 39 0
law 1148
subst 1139 1141 182 1147 1149
refl 1109
law 1151
subst 1138 1109 182 1150 1152
refl 259
law 1154
subst 1137 182 1109 1153 1155
subst 1108 1110 980 1136 1156
refl 262
law 1158
subst 1107 259 980 1157 1159
subst 1067 1068 981 1105 1160
refl 264
law 1162
subst 1066 262 981 1161 1163
subst 979 982 846 1065 1164
refl 265
law 1166
subst 978 264 846 1165 1167
refl 975
law 1169
subst 977 265 847 1168 1170
+ 1 189
= 190 1172
= 185 1
+ 488 488
* 1175 5
+ 497 497
* 1177 17
= 1178 1
* 488 5
+ 1180 1180
* 497 17
+ 1182 1182
= 1183 1
+ 490 1180
+ 499 1182
= 1186 885
= 1182 1
* 1 57
* 5 643
= 1190 47
refl 1189
law 1192
subst 1191 57 282 650 1193
spec 745 5 746
subst 1188 1189 490 1194 1195
refl 1185
law 1197
subst 1187 1180 490 1196 1198
+ 1 1182
= 1183 1200
refl 1181
law 1202
subst 1201 1180 490 1196 1203
subst 1184 1185 491 1199 1204
* 1177 1
+ 743 743
= 1206 1207
+ 765 5
* 1209 1
* 765 1
+ 1211 47
= 1210 1212
all 1213
spec 68 488 271
spec 1214 488 1215
spec 1208 5 1216
subst 1179 1181 491 1205 1217
= 185 488
= 184 1
* 980 1
* 983 5
= 1222 1
+ 58 58
+ 126 126
= 1225 1
+ 488 58
+ 497 126
+ 497 1
= 1228 1229
refl 1227
law 1231
subst 1230 58 488 1009 1232
+ 1 126
= 1225 1234
refl 1224
law 1236
subst 1235 58 488 1009 1237
subst 1226 1227 1175 1233 1238
spec 1039 1 1047
subst 1223 1224 1175 1239 1240
= 184 52
refl 260
law 1243
subst 1242 259 980 1157 1244
subst 1220 1221 1175 1241 1245
refl 261
law 1247
subst 1219 260 1175 1246 1248
subst 1174 1176 491 1218 1249
refl 266
law 1251
subst 1173 261 491 1250 1252
subst 844 975 848 1171 1253
subst 844 848 495 974 1254
refl 267
law 1256
subst 843 266 495 1255 1257
subst 487 496 292 841 1258
refl 268
law 1260
subst 486 267 292 1259 1261
subst 295 467 296 485 1262
subst 295 296 293 466 1263
subst 294 268 293 1264 1261
= 201 473
= 200 1
* 187 495
* 191 504
= 1269 1
* 187 39
* 187 494
+ 1271 1272
* 191 39
* 191 503
+ 1274 1275
= 1276 1
+ 187 1272
+ 191 1275
= 1279 397
= 1275 1
* 187 263
* 187 493
+ 1282 1283
* 191 187
* 191 502
+ 1285 1286
= 1287 1
+ 281 1283
+ 298 1286
= 1290 315
= 1286 1
* 187 489
* 187 492
+ 1293 1294
* 191 498
* 191 501
+ 1296 1297
= 1298 1
+ 285 1294
+ 302 1297
= 1301 337
= 1297 1
* 187 491
+ 1293 1304
* 191 500
+ 1296 1306
= 1307 1
+ 285 1304
+ 302 1306
= 1310 337
= 1306 1
* 187 490
+ 1313 1313
* 191 499
+ 1315 1315
= 1316 1
+ 287 1313
+ 304 1315
= 1319 370
= 1315 1
* 5 284
* 17 301
= 1323 1
* 52 283
* 282 1
* 5 58
= 1326 1327
spec 73 5 698
spec 1328 283 1329
* 47 283
* 57 300
* 1 300
= 1332 1333
= 58 488
spec 54 5 271
spec 1335 1 1336
refl 1331
law 1338
subst 1334 47 52 1337 1339
= 1 1332
spec 661 1 662
spec 72 283 1342
subst 1341 1331 1322 1343 1339
subst 1324 1331 1325 1340 1344
subst 1324 1325 287 1330 1345
* 5 490
* 5 1347
* 17 499
* 17 1349
= 1350 58
= 1349 1
* 52 282
spec 1328 282 1329
* 47 282
* 57 299
* 1 299
= 1356 1357
refl 1355
law 1359
subst 1358 47 52 1337 1360
= 1 1356
spec 72 282 1342
subst 1362 1355 1347 1363 1360
subst 1352 1355 1353 1361 1364
subst 1352 1353 284 1354 1365
refl 1348
law 1367
subst 1351 1347 284 1366 1368
* 17 58
= 811 1370
spec 661 5 662
spec 1371 490 1372
subst 1321 1348 1322 1369 1373
subst 1321 1322 287 1346 1374
refl 1318
law 1376
subst 1320 1313 287 1375 1377
+ 1 1315
= 1316 1379
refl 1314
law 1381
subst 1380 1313 287 1375 1382
subst 1317 1318 507 1378 1383
* 191 885
+ 1315 811
= 1385 1386
* 207 8
* 207 5
* 207 1
+ 1389 1390
= 1388 1391
all 1392
spec 62 187 271
spec 1393 490 1394
spec 1387 490 1395
subst 1312 1314 507 1384 1396
refl 1309
law 1398
subst 1311 1304 507 1397 1399
+ 1 1306
= 1307 1401
= 1296 1
* 1 490
* 5 1404
* 5 499
* 17 1406
= 1407 1
* 1 1347
* 5 1349
= 1410 47
refl 1409
law 1412
subst 1411 1347 284 1366 1413
* 52 490
spec 1328 490 1329
* 47 490
* 57 499
* 1 499
= 1418 1419
refl 1417
law 1421
subst 1420 47 52 1337 1422
= 1 1418
spec 72 490 1342
subst 1424 1417 1405 1425 1422
subst 1408 1417 1415 1423 1426
subst 1408 1415 1409 1416 1427
subst 1408 1409 285 1414 1428
* 5 489
* 5 1430
* 17 498
* 17 1432
= 1433 58
= 1432 1
* 5 488
* 1 1436
* 17 497
* 5 1438
= 1439 47
= 1438 1
* 52 17
spec 1328 17 1329
* 47 17
* 57 90
= 1445 647
refl 1444
law 1447
subst 1446 47 52 1337 1448
= 1 1445
spec 72 17 1342
subst 1450 1444 1436 1451 1448
subst 1441 1444 1442 1449 1452
subst 1441 1442 490 1443 1453
refl 1437
law 1455
subst 1440 1436 490 1454 1456
* 52 488
spec 1328 488 1329
* 47 488
* 57 497
* 1 497
= 1461 1462
refl 1460
law 1464
subst 1463 47 52 1337 1465
= 1 1461
spec 72 488 1342
subst 1467 1460 1430 1468 1465
subst 1435 1460 1458 1466 1469
subst 1435 1458 1437 1459 1470
subst 1435 1437 1404 1457 1471
refl 1431
law 1473
subst 1434 1430 1404 1472 1474
spec 1371 489 1372
subst 1403 1431 1405 1475 1476
subst 1403 1405 285 1429 1477
refl 1305
law 1479
subst 1402 1293 285 1478 1480
subst 1308 1309 508 1400 1481
* 191 882
+ 1296 811
= 1483 1484
spec 1393 489 1394
spec 1485 491 1486
subst 1303 1305 508 1482 1487
refl 1300
law 1489
subst 1302 1294 508 1488 1490
+ 1 1297
= 1298 1492
refl 1295
law 1494
subst 1493 1293 285 1478 1495
subst 1299 1300 509 1491 1496
spec 1485 492 1486
subst 1292 1295 509 1497 1498
refl 1289
law 1500
subst 1291 1283 509 1499 1501
+ 1 1286
= 1287 1503
= 1285 1
* 1 52
* 5 1506
* 17 283
= 1508 1
* 5 52
* 1 1510
* 17 282
* 5 1512
= 1513 47
= 1512 1
* 52 5
spec 1328 5 1329
* 47 5
* 57 17
= 1519 488
refl 1518
law 1521
subst 1520 47 52 1337 1522
= 1 1519
spec 72 5 1342
subst 1524 1518 1510 1525 1522
subst 1515 1518 1516 1523 1526
subst 1515 1516 280 1517 1527
refl 1511
law 1529
subst 1514 1510 280 1528 1530
* 52 52
spec 1328 52 1329
* 47 52
* 57 282
= 1535 490
refl 1534
law 1537
subst 1536 47 52 1337 1538
= 1 1535
spec 72 52 1342
subst 1540 1534 1507 1541 1538
subst 1509 1534 1532 1539 1542
subst 1509 1532 1511 1533 1543
subst 1509 1511 281 1531 1544
* 5 263
* 5 1546
* 17 636
= 1548 58
= 636 1
* 1 47
= 642 47
refl 1551
law 1553
subst 1552 47 52 1337 1554
* 52 1
spec 1328 1 1329
* 47 1
= 665 52
refl 1558
law 1560
subst 1559 47 52 1337 1561
= 1 665
spec 72 1 1342
subst 1563 1558 1546 1564 1561
subst 1550 1558 1556 1562 1565
subst 1550 1556 1551 1557 1566
subst 1550 1551 1506 1555 1567
refl 1547
law 1569
subst 1549 1546 1506 1568 1570
spec 1371 263 1372
subst 1505 1547 1507 1571 1572
subst 1505 1507 281 1545 1573
refl 1284
law 1575
subst 1504 1282 281 1574 1576
subst 1288 1289 510 1502 1577
* 191 875
+ 1285 811
= 1579 1580
spec 1393 263 1394
spec 1581 493 1582
subst 1281 1284 510 1578 1583
refl 1278
law 1585
subst 1280 1272 510 1584 1586
+ 1 1275
= 1276 1588
spec 41 187 271
refl 1273
law 1591
subst 1589 1271 187 1590 1592
subst 1277 1278 511 1587 1593
* 191 152
+ 1274 811
= 1595 1596
spec 1393 39 1394
spec 1597 494 1598
subst 1270 1273 511 1594 1599
subst 1270 511 292 578 1600
= 200 811
refl 269
law 1603
subst 1602 266 495 1255 1604
subst 1267 1268 292 1601 1605
refl 270
law 1607
subst 1266 269 292 1606 1608
subst 276 467 296 485 1609
subst 276 296 293 466 1610
subst 276 293 268 1265 1611
mp 275 279 1612
mp 206 274 1613
+ 195 1
= 1615 195
imp 1616 77
all 1617
imp 1618 77
* 207 207
= 224 1620
imp 1621 77
all 1622
imp 1623 77
+ 1620 1
= 1625 5
imp 1626 77
all 1627
imp 1628 77
imp 1629 228
imp 1624 1630
* 244 236
s 1632
+ 1633 1
= 1634 17
imp 1635 77
all 1636
imp 1637 77
= 1634 5
imp 1639 77
all 1640
imp 1641 77
imp 86 1642
imp 1638 1643
all 1644
spec 103 268 271
spec 1645 235 1646
spec 1631 235 1647
= 397 191
imp 1649 77
all 1650
imp 1651 77
= 152 191
imp 1653 77
all 1654
imp 1655 77
s 190
+ 1657 1
= 1658 191
imp 1659 77
all 1660
imp 1661 77
s 214
+ 1663 1
= 1664 207
imp 1665 77
all 1666
imp 1667 77
= 152 207
imp 1669 77
all 1670
imp 1671 77
= 548 5
imp 1673 77
all 1674
imp 1675 77
= 224 1389
imp 1677 77
all 1678
imp 1679 77
imp 1676 1680
imp 1672 1681
imp 1668 1682
s 244
+ 1684 1
= 1685 236
imp 1686 77
all 1687
imp 1688 77
* 244 17
s 1690
+ 1691 1
* 236 5
= 1692 1693
imp 1694 77
all 1695
imp 1696 77
imp 86 1697
imp 156 1698
imp 1689 1699
all 1700
v n6
* 182 1702
* 1703 105
* 1704 237
+ 1703 39
* 1706 236
+ 39 1707
+ 1705 1708
s 1709
+ 1710 1
= 1711 90
imp 1712 77
all 1713
imp 1714 77
* 1709 17
s 1716
+ 1717 1
= 1718 126
imp 1719 77
all 1720
imp 1721 77
imp 86 1722
imp 156 1723
imp 1715 1724
all 1725
all 1726
spec 168 266 271
spec 1727 187 1728
spec 1701 187 1729
spec 1683 187 1730
+ 184 189
* 1732 17
s 1733
+ 1734 1
= 1735 191
imp 1736 77
all 1737
imp 1738 77
= 1658 1734
imp 1740 77
all 1741
imp 1742 77
+ 209 213
* 1744 90
s 1745
= 1664 1746
imp 1747 77
all 1748
imp 1749 77
+ 1746 1
= 1751 5
imp 1752 77
all 1753
imp 1754 77
= 1664 5
imp 1756 77
all 1757
imp 1758 77
imp 1755 1759
imp 1750 1760
= 1685 17
imp 1762 77
all 1763
imp 1764 77
= 1685 5
imp 1766 77
all 1767
imp 1768 77
imp 86 1769
imp 1765 1770
all 1771
+ 260 265
* 1773 5
s 1774
s 266
spec 103 1776 271
spec 1772 1775 1777
spec 1761 187 1778
+ 190 1
= 1780 1733
imp 1781 77
all 1782
imp 1783 77
+ 214 1
= 1785 5
imp 1786 77
all 1787
imp 1788 77
= 1664 6
imp 1790 77
all 1791
imp 1792 77
imp 1789 1793
spec 144 266 271
spec 1794 1774 1795
= 1780 190
imp 1797 77
all 1798
imp 1799 77
= 1785 214
imp 1801 77
all 1802
imp 1803 77
imp 1789 1789
imp 1804 1805
+ 244 1
= 1807 17
imp 1808 77
all 1809
imp 1810 77
= 1807 5
imp 1812 77
all 1813
imp 1814 77
imp 86 1815
imp 1811 1816
all 1817
spec 103 266 271
spec 1818 266 1819
spec 1806 1774 1820
= 266 266
imp 844 1789
spec 88 266 271
spec 1823 266 1824
mp 1822 1825 1252
mp 1800 1821 1826
* 189 17
+ 185 1828
+ 1829 1
= 1830 1733
imp 1831 77
all 1832
imp 1833 77
= 1780 1829
imp 1835 77
all 1836
imp 1837 77
* 213 90
+ 210 1839
= 1785 1840
imp 1841 77
all 1842
imp 1843 77
+ 1840 1
= 1845 5
imp 1846 77
all 1847
imp 1848 77
imp 1849 1789
imp 1844 1850
* 265 5
+ 261 1852
spec 1818 1853 1819
spec 1851 1774 1854
+ 189 1
= 1856 1828
imp 1857 77
all 1858
imp 1859 77
+ 185 1
= 1861 185
imp 1862 77
all 1863
imp 1864 77
+ 210 1
= 1866 210
imp 1867 77
all 1868
imp 1869 77
+ 213 1
= 1871 5
imp 1872 77
all 1873
imp 1874 77
+ 210 5
= 1785 1876
imp 1877 77
all 1878
imp 1879 77
imp 1875 1880
imp 1870 1881
+ 240 1
= 1883 240
imp 1884 77
all 1885
imp 1886 77
+ 240 17
+ 1888 1
+ 240 5
= 1889 1890
imp 1891 77
all 1892
imp 1893 77
imp 86 1894
imp 1887 1895
all 1896
+ 1705 1
= 1898 90
imp 1899 77
all 1900
imp 1901 77
+ 1705 17
+ 1903 1
= 1904 113
imp 1905 77
all 1906
imp 1907 77
imp 86 1908
imp 1902 1909
all 1910
all 1911
spec 122 261 271
spec 1912 261 1913
spec 1897 265 1914
spec 1882 1852 1915
spec 80 261 271
mp 1865 1916 1917
* 189 39
+ 1919 1
= 1920 1828
imp 1921 77
all 1922
imp 1923 77
= 1856 1919
imp 1925 77
all 1926
imp 1927 77
* 213 39
= 1871 1929
imp 1930 77
all 1931
imp 1932 77
+ 1929 1
= 1934 5
imp 1935 77
all 1936
imp 1937 77
imp 1938 1875
imp 1933 1939
+ 243 1
= 1941 17
imp 1942 77
all 1943
imp 1944 77
= 1941 5
imp 1946 77
all 1947
imp 1948 77
imp 86 1949
imp 1945 1950
all 1951
* 265 39
spec 103 265 271
spec 1952 1953 1954
spec 1940 1852 1955
= 265 1953
= 189 1
imp 1958 1875
spec 88 265 271
spec 1959 1953 1960
= 1 1919
= 1919 1
* 847 39
* 851 39
= 1965 1
* 39 39
* 846 39
+ 1967 1968
* 850 39
+ 1967 1970
= 1971 1
+ 39 1968
+ 39 1970
= 1974 152
= 1970 1
* 263 39
* 845 39
+ 1977 1978
* 849 39
+ 1271 1980
= 1981 1
+ 263 1978
+ 187 1980
= 1984 875
= 1980 1
* 489 39
+ 1987 1987
* 498 39
+ 1989 1989
= 1990 1
+ 489 1987
+ 498 1989
= 1993 882
spec 41 489 271
refl 1992
law 1996
subst 1994 1987 489 1995 1997
+ 1 1989
= 1990 1999
refl 1988
law 2001
subst 2000 1987 489 1995 2002
subst 1991 1992 845 1998 2003
* 849 1
+ 752 752
= 2005 2006
spec 772 489 773
spec 2007 39 2008
subst 1986 1988 845 2004 2009
refl 1983
law 2011
subst 1985 1978 845 2010 2012
+ 1 1980
= 1981 2014
spec 41 263 271
refl 1979
law 2017
subst 2015 1977 263 2016 2018
subst 1982 1983 846 2013 2019
* 850 1
+ 797 2005
= 2021 2022
spec 814 845 815
spec 2023 39 2024
subst 1976 1979 846 2020 2025
refl 1973
law 2027
subst 1975 1968 846 2026 2028
+ 1 1970
= 1971 2030
spec 44 39 271
refl 1969
law 2033
subst 2031 1967 39 2032 2034
subst 1972 1973 847 2029 2035
* 851 1
+ 43 2021
= 2037 2038
spec 836 846 837
spec 2039 39 2040
subst 1966 1969 847 2036 2041
= 1919 40
refl 1953
law 2044
subst 2043 265 847 1168 2045
subst 1963 1964 847 2042 2046
subst 1962 1953 847 2047 2045
subst 1958 847 1953 2048 1168
mp 1957 1961 2049
mp 1928 1956 2050
+ 1828 1
= 2052 1828
imp 2053 77
all 2054
imp 2055 77
= 1934 1839
imp 2057 77
all 2058
imp 2059 77
+ 1839 1
= 2061 5
imp 2062 77
all 2063
imp 2064 77
imp 2065 1938
imp 2060 2066
* 243 39
+ 2068 1
= 2069 17
imp 2070 77
all 2071
imp 2072 77
= 2069 5
imp 2074 77
all 2075
imp 2076 77
imp 86 2077
imp 2073 2078
all 2079
spec 103 1953 271
spec 2080 1852 2081
spec 2067 1852 2082
= 1856 189
imp 2084 77
all 2085
imp 2086 77
= 1871 213
imp 2088 77
all 2089
imp 2090 77
* 213 5
= 1934 2092
imp 2093 77
all 2094
imp 2095 77
imp 173 2096
imp 2091 2097
= 1941 243
imp 2099 77
all 2100
imp 2101 77
* 243 17
+ 2103 1
* 243 5
= 2104 2105
imp 2106 77
all 2107
imp 2108 77
imp 86 2109
imp 2102 2110
all 2111
+ 1708 1
= 2113 90
imp 2114 77
all 2115
imp 2116 77
* 1708 17
+ 2118 1
= 2119 126
imp 2120 77
all 2121
imp 2122 77
imp 86 2123
imp 2117 2124
all 2125
all 2126
spec 135 265 271
spec 2127 265 2128
spec 2112 39 2129
spec 2098 5 2130
spec 80 265 271
mp 2087 2131 2132
mp 156 2133 271
mp 1924 2083 2134
= 1852 1852
= 1828 1
imp 2137 2065
spec 88 1852 271
spec 2138 1852 2139
refl 1852
law 2141
mp 2136 2140 2142
mp 2056 2135 2143
mp 1924 2051 2144
mp 1860 1918 2145
mp 1838 1855 2146
= 1853 1774
= 1829 1
imp 2149 1849
spec 88 1853 271
spec 2150 1774 2151
+ 490 5
+ 490 2153
+ 1404 2154
+ 1404 2155
+ 1506 2156
= 1 1733
= 1733 1
+ 489 1175
+ 489 2160
+ 263 2161
+ 39 2162
* 2163 5
+ 498 1177
+ 498 2165
+ 187 2166
+ 39 2167
* 2168 17
= 2169 1
+ 1404 491
+ 1404 2171
+ 1506 2172
+ 5 2173
+ 1406 500
+ 1406 2175
+ 283 2176
+ 17 2177
= 2178 1
+ 5 2172
+ 1506 2180
+ 17 2176
+ 283 2182
+ 283 1
= 2183 2184
= 2182 1
+ 5 2171
+ 1404 2187
+ 17 2175
+ 1406 2189
+ 1406 1
= 2190 2191
= 2189 1
+ 5 491
+ 1404 2194
+ 17 500
+ 1406 2196
= 2197 2191
= 2196 1
+ 5 490
+ 490 2200
+ 17 499
+ 499 2202
= 2203 885
+ 1 17
= 25 2205
spec 15 5 271
spec 2206 490 2207
refl 2201
law 2209
subst 2204 2200 2153 2208 2210
+ 17 885
+ 499 25
= 2212 2213
+ 90 8
+ 5 91
= 2215 2216
all 2217
spec 34 5 271
spec 2218 490 2219
spec 2214 490 2220
subst 2199 2201 2154 2211 2221
refl 2195
law 2223
subst 2198 2194 2154 2222 2224
+ 17 2191
+ 1406 25
= 2226 2227
spec 2218 1404 2219
spec 2228 491 2229
subst 2193 2195 2155 2225 2230
refl 2188
law 2232
subst 2192 2187 2155 2231 2233
spec 2228 2171 2229
subst 2186 2188 2156 2234 2235
refl 2181
law 2237
subst 2185 2180 2156 2236 2238
+ 17 2184
+ 283 25
= 2240 2241
spec 2218 1506 2219
spec 2242 2172 2243
subst 2179 2181 2157 2239 2244
* 39 5
* 2162 5
+ 2246 2247
* 2167 17
+ 1113 2249
= 2250 1
+ 5 2247
+ 17 2249
= 2253 25
= 2249 1
* 263 5
* 2161 5
+ 2256 2257
* 187 17
* 2166 17
+ 2259 2260
= 2261 1
+ 1506 2257
+ 283 2260
= 2264 2184
= 2260 1
* 489 5
* 2160 5
+ 2267 2268
* 498 17
* 2165 17
+ 2270 2271
= 2272 1
+ 1404 2268
+ 1406 2271
= 2275 2191
= 2271 1
+ 2267 1176
+ 2270 1178
= 2279 1
+ 1404 1176
+ 1406 1178
= 2282 2191
refl 2281
law 2284
subst 2283 1176 491 1218 2285
+ 1 1178
= 2279 2287
= 2270 1
* 1 1180
* 5 1182
= 2291 47
refl 2290
law 2293
subst 2292 1180 490 1196 2294
spec 754 5 755
subst 2289 2290 1404 2295 2296
refl 2278
law 2298
subst 2288 2267 1404 2297 2299
subst 2280 2281 2171 2286 2300
* 2165 1
+ 752 1206
= 2302 2303
spec 772 1175 773
spec 2304 5 2305
subst 2277 2278 2171 2301 2306
refl 2274
law 2308
subst 2276 2268 2171 2307 2309
+ 1 2271
= 2272 2311
refl 2269
law 2313
subst 2312 2267 1404 2297 2314
subst 2273 2274 2172 2310 2315
* 2166 1
+ 752 2302
= 2317 2318
spec 772 2160 773
spec 2319 5 2320
subst 2266 2269 2172 2316 2321
refl 2263
law 2323
subst 2265 2257 2172 2322 2324
+ 1 2260
= 2261 2326
spec 799 5 800
refl 2258
law 2329
subst 2327 2256 1506 2328 2330
subst 2262 2263 2173 2325 2331
* 2167 1
+ 797 2317
= 2333 2334
spec 814 2161 815
spec 2335 5 2336
subst 2255 2258 2173 2332 2337
refl 2252
law 2339
subst 2254 2247 2173 2338 2340
+ 1 2249
= 2250 2342
spec 44 5 271
refl 2248
law 2345
subst 2343 2246 5 2344 2346
subst 2251 2252 2174 2341 2347
* 2168 1
+ 43 2333
= 2349 2350
spec 836 2162 837
spec 2351 5 2352
subst 2170 2248 2174 2348 2353
subst 2170 2174 2157 2245 2354
= 1733 488
= 1732 1
+ 1175 847
+ 1177 851
= 2359 1
+ 489 488
+ 489 2361
+ 263 2362
+ 39 2363
+ 488 2364
+ 498 497
+ 498 2366
+ 187 2367
+ 39 2368
+ 497 2369
= 2370 1
+ 488 2363
+ 39 2372
+ 497 2368
+ 39 2374
= 2375 152
= 2374 1
+ 488 2362
+ 263 2378
+ 497 2367
+ 187 2380
= 2381 875
= 2380 1
+ 488 2361
+ 489 2384
+ 497 2366
+ 498 2386
= 2387 882
+ 497 882
+ 498 1229
= 2389 2390
+ 765 8
+ 765 1
+ 5 2393
= 2392 2394
all 2395
spec 34 488 271
spec 2396 489 2397
spec 2391 488 2398
refl 2385
law 2400
subst 2388 2384 2160 2399 2401
spec 2391 2361 2398
subst 2383 2385 2161 2402 2403
refl 2379
law 2405
subst 2382 2378 2161 2404 2406
+ 497 875
+ 187 1229
= 2408 2409
spec 2396 263 2397
spec 2410 2362 2411
subst 2377 2379 2162 2407 2412
refl 2373
law 2414
subst 2376 2372 2162 2413 2415
+ 497 152
+ 39 1229
= 2417 2418
spec 2396 39 2397
spec 2419 2363 2420
subst 2371 2373 2163 2416 2421
+ 488 847
+ 488 2423
+ 497 851
+ 497 2425
= 2426 1229
= 2425 1
+ 488 846
+ 39 2429
+ 497 850
+ 39 2431
= 2432 152
= 2431 1
+ 488 845
+ 263 2435
+ 497 849
+ 187 2437
= 2438 875
= 2437 1
+ 488 489
+ 489 2441
+ 497 498
+ 498 2443
= 2444 882
+ 1 497
= 1229 2446
spec 15 488 271
spec 2447 489 2448
refl 2442
law 2450
subst 2445 2441 2361 2449 2451
spec 2391 489 2398
subst 2440 2442 2362 2452 2453
refl 2436
law 2455
subst 2439 2435 2362 2454 2456
spec 2410 845 2411
subst 2434 2436 2363 2457 2458
refl 2430
law 2460
subst 2433 2429 2363 2459 2461
spec 2419 846 2420
subst 2428 2430 2364 2462 2463
refl 2424
law 2465
subst 2427 2423 2364 2464 2466
+ 1177 1
+ 497 1229
= 2468 2469
+ 1209 1
= 2471 2392
all 2472
spec 23 488 271
spec 2473 488 2474
spec 2470 847 2475
subst 2360 2424 2365 2467 2476
subst 2360 2365 2163 2422 2477
+ 1175 265
+ 1177 189
= 2480 2468
refl 2479
law 2482
subst 2481 265 847 1168 2483
= 1732 1172
refl 1773
law 2486
subst 2485 260 1175 1246 2487
subst 2357 2479 2358 2484 2488
subst 2357 2358 2163 2478 2489
refl 1774
law 2491
subst 2356 1773 2163 2490 2492
subst 2159 2164 2157 2355 2493
subst 2158 1774 2157 2494 2492
+ 1404 5
+ 1404 2496
+ 1506 2497
+ 491 2498
+ 1406 17
+ 1406 2500
+ 283 2501
+ 500 2502
= 2503 1
+ 1404 2153
+ 1404 2505
+ 1506 2506
+ 490 2507
+ 499 17
+ 1406 2509
+ 1406 2510
+ 283 2511
+ 499 2512
= 2513 1
+ 490 2506
+ 1506 2515
+ 499 2511
+ 283 2517
= 2518 2184
= 2517 1
+ 490 2505
+ 1404 2521
+ 499 2510
+ 1406 2523
= 2524 2191
+ 499 2191
+ 1406 885
= 2526 2527
spec 892 1404 893
spec 2528 2153 2529
refl 2522
law 2531
subst 2525 2521 2155 2530 2532
spec 2528 2505 2529
subst 2520 2522 2156 2533 2534
refl 2516
law 2536
subst 2519 2515 2156 2535 2537
+ 499 2184
+ 283 885
= 2539 2540
spec 892 1506 893
spec 2541 2506 2542
subst 2514 2516 2157 2538 2543
+ 490 2498
+ 490 2545
+ 499 2502
+ 499 2547
= 2548 885
= 2547 1
+ 490 2497
+ 1506 2551
+ 499 2501
+ 283 2553
= 2554 2184
= 2553 1
+ 490 2496
+ 1404 2557
+ 499 2500
+ 1406 2559
= 2560 2191
spec 2528 5 2529
refl 2558
law 2563
subst 2561 2557 2505 2562 2564
spec 2528 2496 2529
subst 2556 2558 2506 2565 2566
refl 2552
law 2568
subst 2555 2551 2506 2567 2569
spec 2541 2497 2542
subst 2550 2552 2507 2570 2571
refl 2546
law 2573
subst 2549 2545 2507 2572 2574
spec 966 2498 971
subst 2504 2546 2508 2575 2576
subst 2504 2508 2157 2544 2577
+ 491 1852
+ 500 1828
= 2580 964
* 847 5
* 851 17
= 2583 1
+ 1404 1404
+ 1506 2585
+ 5 2586
+ 1406 1406
+ 283 2588
+ 17 2589
= 2590 1
+ 5 2585
+ 1506 2592
+ 17 2588
+ 283 2594
= 2595 2184
= 2594 1
+ 5 1404
+ 1404 2598
+ 17 1406
+ 1406 2600
= 2601 2191
spec 2206 1404 2207
refl 2599
law 2604
subst 2602 2598 2496 2603 2605
spec 2228 1404 2229
subst 2597 2599 2497 2606 2607
refl 2593
law 2609
subst 2596 2592 2497 2608 2610
spec 2242 2585 2243
subst 2591 2593 2498 2611 2612
* 846 5
+ 2246 2614
* 850 17
+ 1113 2616
= 2617 1
+ 5 2614
+ 17 2616
= 2620 25
= 2616 1
* 845 5
+ 2256 2623
* 849 17
+ 2259 2625
= 2626 1
+ 1506 2623
+ 283 2625
= 2629 2184
= 2625 1
+ 2267 2267
+ 2270 2270
= 2633 1
+ 1404 2267
+ 1406 2270
= 2636 2191
refl 2635
law 2638
subst 2637 2267 1404 2297 2639
+ 1 2270
= 2633 2641
refl 2632
law 2643
subst 2642 2267 1404 2297 2644
subst 2634 2635 2585 2640 2645
spec 2007 5 2008
subst 2631 2632 2585 2646 2647
refl 2628
law 2649
subst 2630 2623 2585 2648 2650
+ 1 2625
= 2626 2652
refl 2624
law 2654
subst 2653 2256 1506 2328 2655
subst 2627 2628 2586 2651 2656
spec 2023 5 2024
subst 2622 2624 2586 2657 2658
refl 2619
law 2660
subst 2621 2614 2586 2659 2661
+ 1 2616
= 2617 2663
refl 2615
law 2665
subst 2664 2246 5 2344 2666
subst 2618 2619 2587 2662 2667
spec 2039 5 2040
subst 2584 2615 2587 2668 2669
subst 2584 2587 2498 2613 2670
= 1828 488
subst 2672 265 847 1168 2142
subst 2137 2582 2498 2671 2673
refl 2579
law 2675
subst 2581 1852 2498 2674 2676
+ 1 1828
= 1829 2678
refl 1853
law 2680
subst 2679 261 491 1250 2681
subst 2149 2579 2499 2677 2682
subst 2149 2499 2157 2578 2683
subst 2149 2157 1774 2495 2684
mp 2148 2152 2685
mp 1834 2147 2686
mp 1784 1827 2687
mp 1784 1796 2688
mp 1743 1779 2689
= 25 17
imp 2691 77
all 2692
imp 2693 77
s 1732
+ 2695 1
= 2696 17
imp 2697 77
all 2698
imp 2699 77
s 1744
+ 2701 1
= 2702 90
imp 2703 77
all 2704
imp 2705 77
= 152 90
imp 2707 77
all 2708
imp 2709 77
= 1751 126
imp 2711 77
all 2712
imp 2713 77
imp 99 2714
imp 2710 2715
imp 2706 2716
+ 239 243
s 2718
+ 2719 1
= 2720 105
imp 2721 77
all 2722
imp 2723 77
* 2718 17
s 2725
+ 2726 1
= 2727 675
imp 2728 77
all 2729
imp 2730 77
imp 86 2731
imp 156 2732
imp 2724 2733
all 2734
+ 1704 1708
s 2736
+ 2737 1
= 2738 90
imp 2739 77
all 2740
imp 2741 77
* 2736 17
s 2743
+ 2744 1
= 2745 126
imp 2746 77
all 2747
imp 2748 77
imp 86 2749
imp 156 2750
imp 2742 2751
all 2752
all 2753
spec 168 1773 271
spec 2754 5 2755
spec 2735 5 2756
spec 2717 5 2757
mp 2700 2758 271
mp 156 2759 271
spec 80 5 271
mp 2694 2760 2761
mp 1739 2690 2762
mp 1662 1731 2763
= 152 126
imp 2765 77
all 2766
imp 2767 77
imp 173 2768
imp 2710 2769
spec 180 5 271
spec 2770 5 2771
mp 156 2772 271
mp 156 2773 271
mp 1656 2764 2774
spec 80 187 271
mp 1652 2775 2776
mp 199 1648 2777
= 235 235
= 195 1
imp 2780 1629
spec 88 235 271
spec 2781 235 2782
refl 235
law 2784
mp 2779 2783 2785
mp 1619 2778 2786
mp 199 1614 2787
intro 2788
intro 2789
gen 2790
gen 2791
gen 2792
intro 2793
+ 1967 1
= 2795 57
imp 2796 77
all 2797
imp 2798 77
= 152 1967
imp 2800 77
all 2801
imp 2802 77
= 2795 5
imp 2804 77
all 2805
imp 2806 77
imp 2807 173
imp 2803 2808
imp 86 173
imp 156 2810
all 2811
spec 103 39 271
spec 2812 1967 2813
spec 2809 47 2814
= 39 1967
= 39 1
imp 2817 173
spec 88 39 271
spec 2818 1967 2819
= 1 1967
refl 1967
law 2822
subst 2821 1967 39 2032 2823
mp 2816 2820 2824
mp 2803 2815 2825
= 2795 126
imp 2827 77
all 2828
imp 2829 77
imp 173 2830
imp 2710 2831
= 152 105
imp 2833 77
all 2834
imp 2835 77
+ 1113 1
= 2837 675
imp 2838 77
all 2839
imp 2840 77
imp 86 2841
imp 2836 2842
all 2843
= 2837 126
imp 2845 77
all 2846
imp 2847 77
imp 86 2848
imp 2710 2849
all 2850
all 2851
spec 135 39 271
spec 2852 5 2853
spec 2844 39 2854
spec 2832 1 2855
mp 156 2856 271
mp 173 2857 271
mp 2799 2826 2858
intro 2859
intro 2860
gen 2861
gen 2862
mp 181 2794 2863
intro 2864
* 146 17
+ 2866 1
= 2867 126
imp 2868 77
all 2869
imp 2870 77
= 158 2866
imp 2872 77
all 2873
imp 2874 77
* 237 90
s 2876
+ 2877 1
s 237
* 2879 90
= 2878 2880
imp 2881 77
all 2882
imp 2883 77
+ 2880 1
= 2885 5
imp 2886 77
all 2887
imp 2888 77
= 2878 5
imp 2890 77
all 2891
imp 2892 77
imp 2889 2893
imp 2884 2894
* 1702 105
s 2896
+ 2897 1
= 2898 17
imp 2899 77
all 2900
imp 2901 77
= 2898 5
imp 2903 77
all 2904
imp 2905 77
imp 86 2906
imp 2902 2907
all 2908
s 90
* 2910 5
s 126
spec 103 2912 271
spec 2909 2911 2913
spec 2895 58 2914
+ 124 39
+ 2916 1
= 2917 2866
imp 2918 77
all 2919
imp 2920 77
= 158 2916
imp 2922 77
all 2923
imp 2924 77
+ 2876 39
= 2878 2926
imp 2927 77
all 2928
imp 2929 77
+ 2926 1
= 2931 5
imp 2932 77
all 2933
imp 2934 77
imp 2935 2893
imp 2930 2936
+ 126 39
spec 2909 2938 2913
spec 2937 2911 2939
= 2912 2938
= 157 1
imp 2942 2893
spec 88 2912 271
spec 2943 2938 2944
+ 39 497
= 1 2916
= 2916 1
+ 497 39
+ 1 765
= 2393 2950
spec 15 497 271
spec 2951 39 2952
= 2916 1106
* 1 105
= 1042 2955
spec 54 90 271
spec 2956 5 2957
refl 2938
law 2959
subst 2954 126 497 2958 2960
subst 2948 2949 2946 2953 2961
subst 2947 2938 2946 2962 2960
s 497
+ 765 39
= 1 2965
= 2965 1
+ 497 0
s 2968
+ 765 0
s 2970
= 2971 473
add0 497
law 2973
refl 2969
law 2975
subst 2972 2968 497 2974 2976
addS 497 0
law 2978
subst 2967 2969 2964 2977 2979
refl 2949
law 2981
subst 2966 2949 2964 2980 2982
= 157 473
refl 2912
law 2985
subst 2984 126 497 2958 2986
subst 2942 2964 2949 2983 2987
subst 2942 2949 2946 2953 2988
subst 2942 2946 2938 2963 2989
mp 2941 2945 2990
mp 2925 2940 2991
+ 124 17
+ 2993 1
= 2994 2866
imp 2995 77
all 2996
imp 2997 77
= 2917 2993
imp 2999 77
all 3000
imp 3001 77
+ 2876 90
= 2931 3003
imp 3004 77
all 3005
imp 3006 77
+ 3003 1
= 3008 5
imp 3009 77
all 3010
imp 3011 77
imp 3012 2935
imp 3007 3013
+ 2896 39
+ 3015 1
= 3016 17
imp 3017 77
all 3018
imp 3019 77
= 3016 5
imp 3021 77
all 3022
imp 3023 77
imp 86 3024
imp 3020 3025
all 3026
+ 126 5
spec 103 2938 271
spec 3027 3028 3029
spec 3014 2911 3030
= 125 124
imp 3032 77
all 3033
imp 3034 77
+ 2876 1
= 3036 2876
imp 3037 77
all 3038
imp 3039 77
+ 2876 5
= 2931 3041
imp 3042 77
all 3043
imp 3044 77
imp 173 3045
imp 3040 3046
+ 2896 1
= 3048 2896
imp 3049 77
all 3050
imp 3051 77
+ 2896 17
+ 3053 1
+ 2896 5
= 3054 3055
imp 3056 77
all 3057
imp 3058 77
imp 86 3059
imp 3052 3060
all 3061
v n7
* 3063 237
+ 3064 1
= 3065 90
imp 3066 77
all 3067
imp 3068 77
+ 3064 17
+ 3070 1
= 3071 113
imp 3072 77
all 3073
imp 3074 77
imp 86 3075
imp 3069 3076
all 3077
all 3078
spec 122 126 271
spec 3079 126 3080
spec 3062 39 3081
spec 3047 5 3082
spec 80 126 271
mp 3035 3083 3084
mp 156 3085 271
mp 3002 3031 3086
= 3028 2911
= 2993 1
imp 3089 3012
spec 88 3028 271
spec 3090 2911 3091
+ 5 497
= 1 2866
= 2866 1
+ 39 90
* 3096 5
+ 39 105
* 3098 17
= 3099 1
+ 2246 126
+ 1113 124
= 3102 1
+ 5 126
+ 17 124
= 3105 25
refl 3104
law 3107
subst 3106 126 497 2958 3108
+ 1 124
= 3102 3110
refl 3101
law 3112
subst 3111 2246 5 2344 3113
subst 3103 3104 3093 3109 3114
* 3098 1
+ 43 1042
= 3116 3117
spec 836 90 837
spec 3118 5 3119
subst 3100 3101 3093 3115 3120
= 2866 488
= 146 1
+ 1 105
= 106 3124
spec 15 90 271
spec 3125 39 3126
+ 105 39
= 1 3128
= 3128 1
+ 90 0
s 3131
+ 105 0
s 3133
= 3134 473
add0 90
law 3136
refl 3132
law 3138
subst 3135 3131 90 3137 3139
addS 90 0
law 3141
subst 3130 3132 2910 3140 3142
refl 1085
law 3144
subst 3129 1085 2910 3143 3145
subst 3123 1085 3096 3127 3146
refl 2911
law 3148
subst 3122 2910 3096 3147 3149
subst 3095 3097 3093 3121 3150
subst 3094 2911 3093 3151 3149
+ 497 5
spec 2951 5 2952
= 2993 2205
refl 3028
law 3156
subst 3155 126 497 2958 3157
subst 3089 3153 3093 3154 3158
subst 3089 3093 2911 3152 3159
mp 3088 3092 3160
mp 2998 3087 3161
mp 2921 2992 3162
mp 2875 2915 3163
+ 2879 1
= 3165 105
imp 3166 77
all 3167
imp 3168 77
= 2885 675
imp 3170 77
all 3171
imp 3172 77
imp 99 3173
imp 3169 3174
s 1702
+ 3176 1
= 3177 237
imp 3178 77
all 3179
imp 3180 77
* 3176 17
+ 3182 1
* 237 5
= 3183 3184
imp 3185 77
all 3186
imp 3187 77
imp 86 3188
imp 3181 3189
all 3190
s 3063
+ 3192 1
= 3193 90
imp 3194 77
all 3195
imp 3196 77
* 3192 17
+ 3198 1
= 3199 126
imp 3200 77
all 3201
imp 3202 77
imp 86 3203
imp 3197 3204
all 3205
all 3206
spec 135 2910 271
spec 3207 17 3208
spec 3191 5 3209
spec 3175 1 3210
mp 151 3211 271
mp 86 3212 271
mp 2871 3164 3213
intro 3214
intro 3215
intro 3216
gen 3217
gen 3218
gen 3219
gen 3220
mp 169 2865 3221
intro 3222
+ 2910 1
= 3224 137
imp 3225 77
all 3226
imp 3227 77
spec 3226 1 271
+ 2910 5
= 3230 473
= 1 17
= 1 113
refl 25
law 3234
subst 3233 25 5 271 3235
refl 5
law 3237
subst 3232 5 25 3236 3238
= 3230 1
+ 39 2205
s 25
s 113
= 1 3243
= 3243 1
+ 2205 39
+ 5 90
+ 3247 39
= 3248 1
+ 1 1071
+ 5 152
+ 39 8
= 3251 3252
spec 34 1 271
spec 33 39 3254
spec 3253 17 3255
+ 1 1083
+ 5 1085
= 3258 8
refl 3257
law 3260
subst 3259 1083 1071 1091 3261
+ 3247 1
= 3263 2216
spec 23 1 271
spec 22 17 3265
spec 3264 39 3266
subst 3249 3257 3250 3262 3267
subst 3249 3250 3241 3256 3268
s 2205
= 1 3248
+ 2205 0
s 3272
+ 3247 0
s 3274
= 3275 473
add0 2205
law 3277
refl 3273
law 3279
subst 3276 3272 2205 3278 3280
addS 2205 0
law 3282
subst 3249 3273 3270 3281 3283
refl 3246
law 3285
subst 3271 3246 3270 3284 3286
= 3243 473
spec 1089 1 1090
refl 3242
law 3290
subst 3288 25 2205 3289 3291
subst 3245 3270 3246 3287 3292
subst 3245 3246 3241 3269 3293
subst 3244 3242 3241 3294 3291
+ 1071 1
+ 3096 5
= 3297 1
+ 39 25
+ 39 113
= 3300 152
refl 3299
law 3302
subst 3301 25 2205 3289 3303
+ 3096 1
= 3305 1074
+ 832 1
= 3307 3252
all 3308
spec 23 39 271
spec 3309 17 3310
spec 3306 1 3311
subst 3298 3299 3241 3304 3312
= 3230 13
= 2910 1
= 1 1085
= 1085 1
+ 17 0
s 3318
= 3132 473
add0 17
law 3321
refl 3319
law 3323
subst 3320 3318 17 3322 3324
addS 17 0
law 3326
subst 3317 3319 137 3325 3327
refl 1083
law 3329
subst 3316 1083 137 3328 3330
subst 3315 1083 1071 1091 3331
refl 138
law 3333
subst 3314 137 1071 3332 3334
subst 3240 3296 3241 3313 3335
subst 3240 3241 3242 3295 3336
subst 3231 25 5 3239 3337
mp 139 3229 3338
intro 3339
mp 3228 271 3340
intro 3341
gen 3342
mp 85 271 3343
intro 3344
dne 3345
intro 3346
gen 3347
gen 3348
mp 145 3223 3349
intro 3350
= 3036 124
imp 3352 77
all 3353
imp 3354 77
= 3048 2876
imp 3356 77
all 3357
imp 3358 77
+ 497 1042
+ 2876 3360
= 3361 124
spec 3357 3360 271
+ 765 52
+ 2896 3364
= 3365 647
+ 237 5
= 1 237
+ 1702 17
= 1 3369
refl 3367
law 3371
subst 3370 3367 105 271 3372
refl 105
law 3374
subst 3368 105 3367 3373 3375
* 3369 5
+ 765 3377
+ 2896 3378
* 3369 1
= 3379 3380
= 1 90
= 1 1040
refl 91
law 3384
subst 3383 91 17 271 3385
refl 17
law 3387
subst 3382 17 91 3386 3388
= 3379 1
* 1 237
* 90 237
+ 497 3392
+ 3391 3393
+ 52 3394
* 3367 91
* 3369 1040
= 1 3397
= 3397 1
+ 5 237
* 3400 1088
+ 17 1702
+ 5 105
* 3402 3403
= 3404 1
+ 52 497
+ 3391 3392
+ 3406 3407
+ 282 765
* 5 1702
* 105 1702
+ 3410 3411
+ 3409 3412
= 3413 1
+ 497 3407
+ 52 3415
+ 765 3412
+ 282 3417
+ 282 1
= 3418 3419
+ 3410 1
+ 765 3421
+ 3410 2393
= 3422 3423
+ 3392 8
+ 3392 1
+ 5 3426
= 3425 3427
all 3428
spec 34 497 271
spec 3429 3391 3430
spec 3424 3392 3431
refl 3416
law 3433
subst 3420 3415 3394 3432 3434
+ 3409 1
+ 282 2393
= 3436 3437
+ 299 5
+ 3439 1
+ 299 8
= 3440 3441
all 3442
spec 23 52 271
spec 3443 497 3444
spec 3438 3407 3445
subst 3414 3416 3395 3435 3446
* 5 1088
* 237 1088
+ 3448 3449
* 17 3403
* 1702 3403
+ 3451 3452
= 3453 1
+ 3406 3449
+ 3409 3452
= 3456 3436
= 3452 1
* 237 1
+ 3459 2876
* 1702 5
+ 3461 2896
= 3462 1
+ 3391 2876
+ 3410 2896
= 3465 3421
* 1702 1
* 1 1702
= 3467 3468
spec 54 237 271
spec 3469 90 3470
refl 3464
law 3472
subst 3466 2876 3392 3471 3473
+ 1 2896
= 3462 3475
spec 3469 1 3470
refl 3460
law 3478
subst 3476 3459 3391 3477 3479
subst 3463 3464 3407 3474 3480
* 1702 8
+ 3461 3467
= 3482 3483
* 3063 8
* 3063 5
* 3063 1
+ 3486 3487
= 3485 3488
all 3489
spec 62 237 271
spec 3490 1 3491
spec 3484 90 3492
subst 3458 3460 3407 3481 3493
refl 3455
law 3495
subst 3457 3449 3407 3494 3496
+ 1 3452
= 3453 3498
= 3451 1
+ 47 497
+ 57 765
= 3502 2950
refl 3501
law 3504
subst 3503 47 52 1337 3505
* 90 8
+ 126 646
= 3507 3508
all 3509
spec 62 5 271
spec 3510 1 3511
spec 60 90 3512
subst 3500 3501 3406 3506 3513
refl 3450
law 3515
subst 3499 3448 3406 3514 3516
subst 3454 3455 3408 3497 3517
* 3402 1
+ 58 3467
= 3519 3520
* 113 1
+ 646 47
= 3522 3523
all 3524
spec 68 5 271
spec 3525 237 3526
spec 3521 1088 3527
subst 3405 3450 3408 3518 3528
subst 3405 3408 3395 3447 3529
* 3400 91
* 3402 1040
= 3532 3519
spec 3125 1 3126
refl 3531
law 3535
subst 3533 91 1088 3534 3536
* 1 1040
= 3397 3538
+ 1702 1
+ 1 1702
= 3540 3541
spec 15 237 271
spec 3542 5 3543
refl 3396
law 3545
subst 3539 3367 3400 3544 3546
subst 3399 3531 3401 3537 3547
subst 3399 3401 3395 3530 3548
subst 3398 3396 3395 3549 3546
+ 3391 497
+ 52 3551
+ 3392 3552
+ 3410 765
+ 282 3554
+ 3411 3555
= 3556 1
+ 3392 3551
+ 52 3558
+ 3411 3554
+ 282 3560
= 3561 3419
= 3560 1
+ 3392 497
+ 3391 3564
+ 3411 765
+ 3410 3566
= 3567 3421
+ 3411 1
+ 1 3411
= 3569 3570
spec 15 3392 271
spec 3571 497 3572
refl 3565
law 3574
subst 3568 3564 3393 3573 3575
+ 3411 3421
+ 3410 3569
= 3577 3578
* 237 3063
+ 3580 8
+ 3580 1
+ 5 3582
= 3581 3583
all 3584
spec 34 3392 271
spec 3585 3391 3586
spec 3579 497 3587
subst 3563 3565 3394 3576 3588
refl 3559
law 3590
subst 3562 3558 3394 3589 3591
+ 3411 3419
+ 282 3569
= 3593 3594
spec 3585 52 3586
spec 3595 3551 3596
subst 3557 3559 3395 3592 3597
* 3367 1
+ 497 3599
+ 3392 3600
+ 3411 3378
= 3602 3569
= 3378 1
+ 52 3391
+ 497 3605
+ 282 3410
+ 765 3607
= 3608 1
+ 497 3391
+ 52 3610
+ 765 3410
+ 282 3612
= 3613 3419
spec 2951 3391 2952
refl 3611
law 3616
subst 3614 3610 3551 3615 3617
+ 765 3419
= 3619 3437
spec 3429 52 3430
spec 3620 3391 3621
subst 3609 3611 3552 3618 3622
= 3378 2393
= 3377 1
* 3400 1
* 3402 5
= 3627 1
+ 47 3459
+ 57 3461
= 3630 1
+ 52 3459
+ 282 3461
= 3633 3419
refl 3632
law 3635
subst 3634 3459 3391 3477 3636
+ 1 3461
= 3630 3638
refl 3629
law 3640
subst 3639 47 52 1337 3641
subst 3631 3632 3605 3637 3642
spec 3521 1 3527
subst 3628 3629 3605 3643 3644
= 3377 52
refl 3599
law 3647
subst 3646 3367 3400 3544 3648
subst 3625 3626 3605 3645 3649
refl 3600
law 3651
subst 3624 3599 3605 3650 3652
subst 3604 3606 3552 3623 3653
refl 3601
law 3655
subst 3603 3600 3552 3654 3656
+ 1 3378
= 3379 3658
+ 2876 3600
refl 3660
law 3661
subst 3659 2876 3392 3471 3662
subst 3390 3601 3553 3657 3663
subst 3390 3553 3395 3598 3664
subst 3390 3395 3396 3550 3665
subst 3381 91 17 3389 3666
subst 3366 3367 105 3376 3667
mp 3362 3363 3668
intro 3669
mp 3359 271 3670
intro 3671
gen 3672
mp 94 271 3673
intro 3674
dne 3675
mp 3355 271 3676
intro 3677
gen 3678
mp 109 271 3679
intro 3680
dne 3681
intro 3682
intro 3683
gen 3684
gen 3685
gen 3686
gen 3687
mp 136 3351 3688
intro 3689
+ 237 90
+ 3691 1
= 3692 111
imp 3693 77
all 3694
imp 3695 77
+ 1702 105
+ 3697 1
= 3698 3691
imp 3699 77
all 3700
imp 3701 77
+ 3691 8
= 3703 111
spec 3700 8 271
+ 3697 18
= 3706 1088
+ 3369 1
= 3706 3708
= 3706 1
+ 90 237
+ 5 3711
+ 1 3712
+ 3367 91
+ 3369 1040
= 1 3715
= 3715 1
+ 3400 1088
+ 3402 3403
= 3719 1
+ 1 3711
+ 5 3721
spec 2218 1 2219
spec 32 3711 3723
+ 237 1088
+ 5 3725
+ 1702 3403
+ 17 3727
= 3728 25
= 3727 1
+ 1 3691
+ 5 3697
= 3732 8
spec 3542 90 3543
refl 3731
law 3735
subst 3733 3691 3711 3734 3736
+ 1702 8
+ 5 3540
= 3738 3739
+ 3063 8
+ 3063 1
+ 5 3742
= 3741 3743
all 3744
spec 34 237 271
spec 3745 1 3746
spec 3740 90 3747
subst 3730 3731 3721 3737 3748
refl 3726
law 3750
subst 3729 3725 3721 3749 3751
+ 3402 1
+ 17 3540
= 3753 3754
+ 113 1
= 3756 2215
all 3757
spec 23 5 271
spec 3758 237 3759
spec 3755 1088 3760
subst 3720 3726 3722 3752 3761
subst 3720 3722 3713 3724 3762
+ 3400 91
+ 3402 1040
= 3765 3753
refl 3764
law 3767
subst 3766 91 1088 3534 3768
+ 1 1040
= 3715 3770
refl 3714
law 3772
subst 3771 3367 3400 3544 3773
subst 3717 3764 3718 3769 3774
subst 3717 3718 3713 3763 3775
subst 3716 3714 3713 3776 3773
+ 3711 13
+ 105 1702
+ 5 17
+ 3779 3780
= 3781 1
+ 1 3400
+ 90 3783
+ 5 3402
+ 105 3785
= 3786 1
+ 90 3400
+ 1 3788
+ 105 3402
+ 5 3790
= 3791 8
+ 105 25
+ 17 106
= 3793 3794
+ 237 8
+ 237 1
+ 5 3797
= 3796 3798
all 3799
spec 34 90 271
spec 3800 5 3801
spec 3795 237 3802
refl 3789
law 3804
subst 3792 3788 3712 3803 3805
spec 3800 1 3801
spec 1078 3400 3807
subst 3787 3789 3713 3806 3808
+ 237 13
+ 90 3810
+ 1702 3780
+ 105 3812
= 3813 106
= 3812 1
+ 1 3367
+ 5 3369
= 3817 8
refl 3816
law 3819
subst 3818 3367 3400 3544 3820
spec 3740 5 3747
subst 3815 3816 3783 3821 3822
refl 3811
law 3824
subst 3814 3810 3783 3823 3825
+ 3779 1
+ 105 3540
= 3827 3828
+ 3367 1
= 3830 3796
all 3831
spec 23 90 271
spec 3832 237 3833
spec 3829 13 3834
subst 3782 3811 3784 3826 3835
subst 3782 3784 3713 3809 3836
+ 3711 8
+ 3779 18
= 3839 3827
spec 2206 1 2207
refl 3838
law 3842
subst 3840 8 13 3841 3843
+ 1 18
= 3706 3845
refl 3703
law 3847
subst 3846 3691 3711 3734 3848
subst 3710 3838 3778 3844 3849
subst 3710 3778 3713 3837 3850
subst 3710 3713 3714 3777 3851
subst 3709 91 17 3389 3852
subst 3707 3367 105 3376 3853
mp 3704 3705 3854
intro 3855
mp 3702 271 3856
intro 3857
gen 3858
mp 94 271 3859
intro 3860
dne 3861
mp 3696 271 3862
intro 3863
gen 3864
mp 109 271 3865
intro 3866
dne 3867
intro 3868
intro 3869
gen 3870
gen 3871
gen 3872
gen 3873
mp 123 3690 3874
intro 3875
= 106 17
imp 3877 77
all 3878
imp 3879 77
= 3797 90
imp 3881 77
all 3882
imp 3883 77
= 1076 17
spec 3882 8 271
+ 237 18
= 3887 1
= 3887 13
= 1 105
+ 237 17
= 1 3891
refl 1040
law 3893
subst 3892 1040 90 271 3894
refl 90
law 3896
subst 3890 90 1040 3895 3897
+ 1 3403
+ 3891 5
= 1 3900
= 3900 1
+ 3403 1
+ 17 237
+ 3904 5
= 3905 1
+ 5 3124
spec 32 105 3723
+ 17 3367
= 3909 25
+ 1 237
= 3797 3911
spec 15 105 271
spec 3912 1 3913
refl 1077
law 3915
subst 3910 106 3124 3914 3916
+ 3904 1
+ 17 3797
= 3918 3919
spec 3758 105 3759
spec 3920 1 3921
subst 3906 1077 3907 3917 3922
subst 3906 3907 3899 3908 3923
= 3900 13
spec 3912 5 3913
refl 1098
law 3927
subst 3925 1040 3403 3926 3928
subst 3902 3903 3899 3924 3929
subst 3901 1098 3899 3930 3928
+ 105 13
+ 237 3780
= 3933 1
+ 5 3891
= 3935 8
refl 3770
law 3937
subst 3936 1040 3403 3926 3938
all 3740
spec 34 105 271
spec 3940 1 3941
spec 3799 5 3942
subst 3934 3770 3899 3939 3943
= 3887 3797
refl 1076
law 3946
subst 3945 8 13 3841 3947
subst 3888 3932 3899 3944 3948
subst 3888 3899 1098 3931 3949
subst 3889 1040 90 3898 3950
subst 3888 91 17 3389 3951
mp 3885 3886 3952
intro 3953
mp 3884 271 3954
intro 3955
gen 3956
mp 94 271 3957
intro 3958
dne 3959
mp 3880 271 3960
intro 3961
gen 3962
mp 94 271 3963
intro 3964
dne 3965
intro 3966
intro 3967
gen 3968
gen 3969
gen 3970
mp 104 3876 3971
intro 3972
+ 5 0
= 3974 1
spec 84 0 271
= 3318 1
add0 5
law 3978
subst 3977 5 1 271 3979
mp 3975 3976 3980
intro 3981
intro 3982
gen 3983
gen 3984
mp 89 3973 3985
intro 3986
+ 1 0
= 3988 1
spec 78 0 271
add0 1
law 3991
mp 3989 3990 3992
intro 3993
gen 3994
mp 81 3987 3995
intro 3996
* 57 473
* 5 473
* 17 3999
= 3998 4000
imp 72 4001
all 4002
* 47 0
* 1 0
* 5 4005
= 4004 4006
ind 72
* 57 0
= 4009 1
= 0 1
* 5 0
* 17 0
= 4013 58
= 1 4012
mul0 1
law 4016
refl 4005
law 4018
subst 4015 4005 0 4017 4019
refl 4012
law 4021
subst 4014 0 4005 4020 4022
= 1 4013
mul0 5
law 4025
subst 4024 4012 0 4026 4022
subst 4011 4012 4006 4023 4027
mul0 47
law 4029
subst 4010 0 4006 4028 4030
mp 4007 4008 4031
* 643 6
= 4033 1
+ 70 57
* 643 5
+ 4036 643
= 4037 1
+ 71 57
* 90 57
+ 4040 643
= 4041 1
+ 47 5
* 17 4043
+ 57 17
* 90 4045
= 4046 646
* 17 6
= 1 4048
mulS 5 1
law 4050
refl 3999
law 4052
subst 4049 3999 4043 4051 4053
refl 4044
law 4055
subst 4047 4043 3999 4054 4056
= 1 4046
+ 57 1
* 90 4059
+ 4040 646
= 4060 4061
* 105 8
+ 675 1042
= 4063 4064
all 4065
spec 62 17 271
spec 4066 47 4067
spec 4062 5 4068
subst 4058 4044 4039 4069 4056
subst 4042 4044 4000 4057 4070
+ 1 643
= 4037 4072
refl 4035
law 4074
subst 4073 70 71 271 4075
subst 4038 4039 4000 4071 4076
mulS 57 1
law 4078
subst 4034 4035 4000 4077 4079
intro 4080
gen 4081
mp 4003 4032 4082
gen 4083
gen 4084
mp 75 3997 4085
intro 4086
+ 90 17
* 4088 5
= 4089 1
* 1 18
* 5 4088
= 4092 1
+ 488 52
+ 497 282
= 4095 1
+ 58 52
+ 126 282
+ 126 1
= 4098 4099
spec 54 1 271
spec 53 5 4101
refl 4097
law 4103
subst 4100 52 47 4102 4104
+ 1 282
= 4095 4106
spec 53 17 4101
refl 4094
law 4109
subst 4107 488 58 4108 4110
subst 4096 4097 65 4105 4111
* 5 91
+ 497 47
= 4113 4114
spec 62 1 271
spec 61 17 4116
spec 4115 5 4117
subst 4093 4094 65 4112 4118
* 4088 1
* 1 4088
= 4120 4121
spec 54 18 271
spec 4122 1 4123
subst 4090 4091 65 4119 4124
gen 4125
gen 4126
gen 4127
mp 69 4087 4128
intro 4129
+ 5 473
* 17 4131
* 17 473
+ 57 4133
= 4132 4134
imp 60 4135
all 4136
* 5 3988
+ 47 4012
= 4138 4139
ind 60
* 17 3974
= 4142 1
= 57 1
+ 47 0
+ 57 0
= 4146 4059
refl 4145
law 4148
subst 4147 0 4012 4027 4149
= 1 4146
add0 47
law 4152
subst 4151 4145 47 4153 4149
subst 4144 4145 4139 4150 4154
= 4142 58
refl 4138
law 4157
subst 4156 3988 1 3992 4158
subst 4143 47 4139 4155 4159
mp 4140 4141 4160
+ 17 6
* 90 4162
= 4163 1
* 17 9
s 18
* 90 4166
= 4167 1
+ 56 17
* 90 18
+ 4170 90
= 4171 1
+ 59 17
+ 643 126
+ 4174 90
= 4175 1
+ 58 17
+ 57 4177
+ 126 90
+ 643 4179
+ 643 1
= 4180 4181
* 90 6
= 1 4183
mulS 17 1
law 4185
refl 4133
law 4187
subst 4184 4133 4177 4186 4188
refl 4178
law 4190
subst 4182 4177 4133 4189 4191
+ 4174 1
+ 643 4099
= 4193 4194
* 105 90
+ 4196 5
+ 4197 1
+ 4196 8
= 4198 4199
all 4200
spec 23 57 271
spec 4201 58 4202
spec 4195 17 4203
subst 4176 4178 4134 4192 4204
= 4171 1088
refl 4169
law 4207
subst 4206 56 59 271 4208
subst 4172 4173 4134 4205 4209
mulS 17 8
law 4211
subst 4168 4169 4134 4210 4212
= 4163 646
addS 5 1
law 4215
refl 4132
law 4217
subst 4214 4131 9 4216 4218
subst 4164 4165 4134 4213 4219
intro 4220
gen 4221
mp 4137 4161 4222
gen 4223
gen 4224
mp 63 4130 4225
intro 4226
* 473 5
= 3999 4228
imp 53 4229
all 4230
= 4005 36
ind 53
= 4012 1
* 0 5
= 1 4235
spec 37 1 271
refl 36
law 4238
subst 4236 36 0 4237 4239
subst 4234 0 36 4240 4017
mp 4232 4233 4241
= 4048 1
= 4045 1
+ 52 5
* 6 17
= 1 4246
spec 50 1 271
spec 49 5 4248
refl 4228
law 4250
subst 4247 4228 4245 4249 4251
= 4045 2205
refl 4043
law 4254
subst 4253 47 52 271 4255
subst 4244 4245 4228 4252 4256
subst 4243 4043 4228 4257 4051
intro 4258
gen 4259
mp 4231 4242 4260
gen 4261
mp 55 4227 4262
intro 4263
* 6 473
+ 3999 473
= 4265 4266
imp 49 4267
all 4268
* 473 0
+ 4005 0
= 4270 4271
ind 49
* 6 0
= 4274 1
+ 4012 0
= 1 4276
add0 4005
law 4278
refl 4271
law 4280
subst 4277 4271 4005 4279 4281
subst 4011 4005 4271 4282 4020
mul0 473
law 4284
subst 4275 0 4271 4283 4285
mp 4272 4273 4286
* 137 6
= 4288 1
+ 46 6
* 137 5
+ 4291 137
= 4292 1
+ 48 6
+ 57 5
+ 4295 137
= 4296 1
+ 48 5
s 4298
+ 4295 17
s 4300
= 4301 1
+ 4043 1
s 4303
+ 4045 5
s 4305
= 4306 1
+ 4043 473
+ 4045 6
+ 1 6
= 4309 4310
refl 4308
law 4312
subst 4311 4043 3999 4054 4313
= 1 4309
addS 4043 1
law 4316
subst 4315 4308 4304 4317 4313
subst 4307 4308 4266 4314 4318
= 4301 473
+ 4295 1
+ 4059 5
= 4321 4322
+ 643 5
+ 4324 1
+ 4181 5
= 4325 4326
all 4327
spec 29 47 271
spec 4328 1 4329
spec 4323 5 4330
refl 4299
law 4332
subst 4320 4298 4303 4331 4333
subst 4302 4304 4266 4319 4334
addS 48 5
law 4336
subst 4297 4299 4266 4335 4337
+ 1 137
= 4292 4339
refl 4290
law 4341
subst 4340 46 48 271 4342
subst 4293 4294 4266 4338 4343
mulS 6 1
law 4345
subst 4289 4290 4266 4344 4346
intro 4347
gen 4348
mp 4269 4287 4349
gen 4350
mp 51 4264 4351
intro 4352
* 39 473
= 4354 473
imp 44 4355
all 4356
* 39 0
= 4358 0
ind 44
mul0 39
law 4361
mp 4359 4360 4362
* 39 6
= 4364 1
+ 43 39
+ 2246 39
= 4367 1
+ 43 0
s 4369
+ 2246 0
s 4371
= 4372 1
s 43
s 2246
= 4375 473
refl 4374
law 4377
subst 4376 43 1 271 4378
= 4372 473
add0 43
law 4381
refl 4370
law 4383
subst 4380 4369 43 4382 4384
subst 4373 4374 473 4379 4385
addS 43 0
law 4387
subst 4368 4370 473 4386 4388
mulS 39 1
law 4390
subst 4365 4366 473 4389 4391
intro 4392
gen 4393
mp 4357 4363 4394
mp 45 4353 4395
intro 4396
* 5 39
= 4398 1
+ 4005 1
+ 4012 5
= 4401 1
spec 3 1 271
= 4401 13
refl 4400
law 4405
subst 4404 4005 0 4017 4406
subst 4402 2 1 4403 4407
mulS 1 0
law 4409
subst 4399 4400 1 4408 4410
gen 4411
mp 42 4397 4412
intro 4413
* 0 473
= 4415 0
imp 37 4416
all 4417
* 0 0
= 4419 0
ind 37
mul0 0
law 4422
mp 4420 4421 4423
* 0 6
= 4425 1
+ 36 0
+ 4235 0
= 4428 1
add0 36
law 4430
subst 4429 36 0 271 4431
mulS 0 1
law 4433
subst 4426 4427 0 4432 4434
intro 4435
gen 4436
mp 4418 4424 4437
mp 38 4414 4438
intro 4439
+ 90 18
= 4441 1
+ 4088 5
= 4443 1
+ 3780 1
+ 17 90
+ 4446 1
+ 17 91
= 4447 4448
spec 3758 17 3759
spec 4449 1 4450
= 4443 13
spec 1089 5 1090
refl 19
law 4454
subst 4452 18 3780 4453 4455
subst 4444 4445 31 4451 4456
= 1 4443
+ 4088 1
+ 90 25
= 4459 4460
spec 1100 5 1101
spec 4461 1 4462
subst 4458 19 20 4463 4455
subst 4442 19 31 4457 4464
gen 4465
gen 4466
gen 4467
mp 35 4440 4468
intro 4469
+ 17 13
+ 113 17
= 1 4472
spec 1100 1 1101
spec 3757 5 4474
refl 26
law 4476
subst 4473 26 4471 4475 4477
= 4441 91
refl 20
law 4480
subst 4479 8 13 3841 4481
subst 4442 4471 26 4478 4482
subst 4444 20 26 4483 4463
gen 4484
gen 4485
gen 4486
mp 30 4470 4487
intro 4488
+ 18 473
+ 17 4131
= 4490 4491
imp 21 4492
all 4493
+ 8 0
+ 5 3988
= 4495 4496
ind 21
+ 18 0
= 4499 1
= 18 25
= 1 3974
refl 3988
law 4503
subst 4502 3988 1 3992 4504
refl 8
law 4506
subst 4501 1 3988 4505 4507
add0 8
law 4509
subst 4500 8 4496 4508 4510
mp 4497 4498 4511
+ 4088 6
= 4513 1
s 19
s 4443
= 4516 1
s 20
s 4441
= 4519 1
+ 17 9
+ 90 4166
= 4522 91
= 1 4162
refl 4131
law 4525
subst 4524 4131 9 4216 4526
refl 4521
law 4528
subst 4523 9 4131 4527 4529
= 1 4522
addS 17 8
law 4532
subst 4531 4521 4518 4533 4529
subst 4520 4521 4491 4530 4534
= 4516 473
refl 4515
law 4537
subst 4536 19 20 271 4538
subst 4517 4518 4491 4535 4539
addS 18 1
law 4541
subst 4514 4515 4491 4540 4542
intro 4543
gen 4544
mp 4494 4512 4545
gen 4546
gen 4547
mp 24 4489 4548
intro 4549
+ 473 5
= 4131 4551
imp 14 4552
all 4553
= 3988 2
ind 14
+ 0 5
= 1 4557
refl 2
law 4559
subst 4558 2 1 4403 4560
subst 3975 1 2 4561 3992
mp 4555 4556 4562
= 4162 1
= 4166 1
s 13
+ 6 17
= 1 4567
spec 11 1 271
spec 10 5 4569
refl 4551
law 4571
subst 4568 4551 4566 4570 4572
= 4166 473
refl 9
law 4575
subst 4574 8 13 271 4576
subst 4565 4566 4551 4573 4577
subst 4564 9 4551 4578 4216
intro 4579
gen 4580
mp 4554 4563 4581
gen 4582
mp 16 4550 4583
intro 4584
+ 6 473
s 4131
= 4586 4587
imp 10 4588
all 4589
+ 473 0
s 3988
= 4591 4592
ind 10
+ 6 0
= 4595 1
= 6 473
refl 473
law 4598
subst 4597 1 3988 4505 4599
add0 473
law 4601
subst 4596 473 4592 4600 4602
mp 4593 4594 4603
+ 137 6
= 4605 1
s 7
+ 137 5
s 4608
= 4609 1
s 9
s 4166
= 4612 473
refl 4611
law 4614
subst 4613 9 4131 4527 4615
= 4609 473
refl 4607
law 4618
subst 4617 7 9 271 4619
subst 4610 4611 4587 4616 4620
addS 6 1
law 4622
subst 4606 4607 4587 4621 4623
intro 4624
gen 4625
mp 4590 4604 4626
gen 4627
mp 12 4585 4628
intro 4629
+ 0 473
= 4631 473
imp 3 4632
all 4633
+ 0 0
= 4635 0
ind 3
add0 0
law 4638
mp 4636 4637 4639
+ 0 6
= 4641 1
s 2
s 4557
= 4644 473
refl 4643
law 4646
subst 4645 2 1 271 4647
addS 0 1
law 4649
subst 4642 4643 473 4648 4650
intro 4651
gen 4652
mp 4634 4640 4653
mp 4 4630 4654"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n2) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2))))) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n2) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2)))))) + n3) = ((n1 * n1) * (n1 * n1))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n2) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2))))) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n2) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2)))))) + n3) = ((n1 * n1) * (n1 * n1))))))))) :=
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
