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
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 3 10
imp 11 6
all 12
imp 13 6
+ 10 2
= 15 4
imp 16 6
all 17
imp 18 6
v n2
s 20
+ 21 2
= 22 4
imp 23 6
all 24
imp 25 6
v n1
s 27
+ 28 2
= 29 4
imp 30 6
all 31
imp 32 6
v n5
* 34 34
* 35 10
+ 36 27
v n4
* 38 20
+ 39 2
= 37 40
* 4 4
* 42 38
s 43
+ 44 2
* 34 10
+ 46 4
= 45 47
imp 48 6
all 49
imp 50 6
s 46
+ 52 2
+ 43 4
= 53 54
imp 55 6
all 56
imp 57 6
imp 58 6
imp 51 59
imp 60 6
imp 41 61
imp 33 62
imp 26 63
imp 19 64
imp 14 65
imp 9 66
all 67
all 68
all 69
all 70
all 71
all 72"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 50 1
* 17 40
= 57 58
all 59
all 60
all 61
= 8 5
bot
imp 63 64
all 65
imp 66 64
all 67
= 5 1
= 25 5
imp 70 64
all 71
imp 72 64
imp 69 73
all 74
all 75
v n3
+ 77 1
= 78 17
imp 79 64
all 80
imp 81 64
= 78 5
imp 83 64
all 84
imp 85 64
imp 73 86
imp 82 87
all 88
all 89
all 90
v n4
+ 92 1
= 93 77
imp 94 64
all 95
imp 96 64
+ 92 17
+ 98 1
+ 77 5
= 99 100
imp 101 64
all 102
imp 103 64
imp 73 104
imp 97 105
all 106
all 107
all 108
all 109
s 17
+ 111 1
= 112 6
imp 113 64
all 114
imp 115 64
imp 73 116
all 117
all 118
s 92
+ 120 1
= 121 77
imp 122 64
all 123
imp 124 64
s 98
+ 126 1
= 127 100
imp 128 64
all 129
imp 130 64
imp 73 131
imp 125 132
all 133
all 134
all 135
all 136
v n5
* 138 77
s 139
+ 140 1
v n6
* 142 142
* 143 92
+ 144 142
= 141 145
imp 146 64
all 147
imp 148 64
s 144
+ 150 1
+ 139 142
= 151 152
imp 153 64
all 154
imp 155 64
hyp
+ 139 5
s 158
+ 159 1
= 160 152
imp 161 64
all 162
imp 163 64
= 151 159
imp 165 64
all 166
imp 167 64
v n7
* 169 169
* 170 138
s 171
+ 172 1
* 142 92
+ 174 17
s 175
= 173 176
imp 177 64
all 178
imp 179 64
+ 176 1
= 181 5
imp 182 64
all 183
imp 184 64
= 173 5
imp 186 64
all 187
imp 188 64
imp 185 189
imp 180 190
* 92 17
+ 192 138
v n8
* 194 194
* 195 142
s 196
+ 197 1
= 198 17
imp 199 64
all 200
imp 201 64
= 198 5
imp 203 64
all 204
imp 205 64
imp 73 206
imp 202 207
all 208
+ 192 1
s 210
* 138 138
* 212 77
s 213
spec 90 214 157
spec 209 211 215
spec 191 193 216
+ 144 1
= 218 158
imp 219 64
all 220
imp 221 64
+ 171 1
= 223 5
imp 224 64
all 225
imp 226 64
= 173 6
imp 228 64
all 229
imp 230 64
imp 227 231
spec 118 213 157
spec 232 210 233
+ 213 5
= 235 210
spec 220 5 157
mp 236 237 157
intro 238
mp 222 234 239
mp 168 217 240
+ 5 139
s 242
+ 243 1
= 244 152
imp 245 64
all 246
imp 247 64
= 160 243
imp 249 64
all 250
imp 251 64
+ 17 174
s 253
= 181 254
imp 255 64
all 256
imp 257 64
+ 254 1
= 259 5
imp 260 64
all 261
imp 262 64
imp 263 185
imp 258 264
* 169 138
+ 266 77
s 267
+ 268 1
= 269 17
imp 270 64
all 271
imp 272 64
= 269 5
imp 274 64
all 275
imp 276 64
imp 73 277
imp 273 278
all 279
+ 1 192
s 281
spec 90 211 157
spec 280 282 283
spec 265 193 284
= 211 282
= 159 1
imp 287 185
spec 75 211 157
spec 288 282 289
s 0
* 17 92
+ 1 292
+ 291 293
= 1 243
= 243 1
+ 293 291
* 77 138
+ 5 298
+ 299 291
= 300 1
+ 291 292
+ 1 302
+ 291 1
+ 5 304
+ 291 8
= 305 306
spec 34 1 157
spec 33 291 308
spec 307 292 309
+ 292 291
+ 1 311
+ 298 291
+ 5 313
= 314 8
+ 298 1
+ 1 298
= 316 317
spec 15 292 157
spec 318 291 319
refl 312
law 321
subst 315 311 302 320 322
+ 299 1
+ 5 316
= 324 325
spec 23 1 157
spec 22 292 327
spec 326 291 328
subst 301 312 303 323 329
subst 301 303 294 310 330
s 293
= 1 300
+ 293 0
s 334
+ 299 0
s 336
s 1
= 337 338
add0 293
law 340
refl 335
law 342
subst 339 334 293 341 343
addS 293 0
law 345
subst 301 335 332 344 346
refl 297
law 348
subst 333 297 332 347 349
= 243 338
= 242 8
* 138 1
* 1 138
= 353 354
spec 47 92 157
spec 355 17 356
refl 281
law 358
subst 352 192 292 357 359
refl 282
law 361
subst 351 281 293 360 362
subst 296 332 297 350 363
subst 296 297 294 331 364
subst 295 282 294 365 362
= 159 338
= 158 1
+ 292 1
spec 318 1 319
= 158 13
refl 210
law 372
subst 371 192 292 357 373
subst 368 369 293 370 374
refl 211
law 376
subst 367 210 293 375 377
subst 287 332 297 350 378
subst 287 297 294 331 379
subst 287 294 282 366 380
mp 286 290 381
mp 252 285 382
+ 142 139
+ 384 1
= 385 152
imp 386 64
all 387
imp 388 64
= 244 384
imp 390 64
all 391
imp 392 64
+ 169 174
= 259 394
imp 395 64
all 396
imp 397 64
+ 394 1
= 399 5
imp 400 64
all 401
imp 402 64
imp 403 263
imp 398 404
+ 77 266
s 406
+ 407 1
= 408 17
imp 409 64
all 410
imp 411 64
= 408 5
imp 413 64
all 414
imp 415 64
imp 73 416
imp 412 417
all 418
+ 138 192
spec 90 282 157
spec 419 420 421
spec 405 193 422
+ 139 1
= 424 139
imp 425 64
all 426
imp 427 64
= 7 142
imp 429 64
all 430
imp 431 64
= 112 169
imp 433 64
all 434
imp 435 64
+ 174 1
= 437 5
imp 438 64
all 439
imp 440 64
+ 169 5
= 259 442
imp 443 64
all 444
imp 445 64
imp 441 446
imp 436 447
s 77
+ 449 1
= 450 194
imp 451 64
all 452
imp 453 64
+ 77 17
s 455
+ 456 1
+ 194 5
= 457 458
imp 459 64
all 460
imp 461 64
imp 73 462
imp 454 463
all 464
spec 136 1 157
spec 135 138 466
spec 465 192 467
spec 448 192 468
mp 432 469 157
spec 67 192 157
mp 428 470 471
mp 393 423 472
= 420 193
= 384 1
imp 475 403
spec 75 420 157
spec 476 193 477
+ 292 138
= 1 152
+ 1 142
= 152 481
refl 193
law 483
subst 482 192 292 357 484
subst 480 193 479 485 484
+ 138 292
+ 142 1
= 488 481
spec 15 138 157
spec 489 292 490
= 384 488
refl 420
law 493
subst 492 192 292 357 494
subst 475 487 479 491 495
subst 475 479 193 486 496
mp 474 478 497
mp 389 473 498
mp 248 383 499
mp 164 241 500
mp 156 157 501
+ 144 17
s 503
+ 504 1
= 505 145
imp 506 64
all 507
imp 508 64
= 141 504
imp 510 64
all 511
imp 512 64
s 174
+ 514 1
+ 171 77
s 516
= 515 517
imp 518 64
all 519
imp 520 64
+ 517 1
= 522 5
imp 523 64
all 524
imp 525 64
= 515 5
imp 527 64
all 528
imp 529 64
imp 526 530
imp 521 531
+ 213 138
s 266
+ 534 1
= 535 17
imp 536 64
all 537
imp 538 64
= 535 5
imp 540 64
all 541
imp 542 64
imp 73 543
imp 539 544
all 545
s 235
s 192
spec 90 548 157
spec 546 547 549
spec 532 533 550
= 424 503
imp 552 64
all 553
imp 554 64
= 515 6
imp 556 64
all 557
imp 558 64
imp 441 559
spec 118 192 157
spec 560 235 561
= 210 235
spec 553 1 157
= 1 503
refl 235
law 566
subst 565 235 210 157 567
mp 563 564 568
intro 569
mp 555 562 570
mp 513 551 571
+ 17 144
s 573
+ 574 1
= 575 145
imp 576 64
all 577
imp 578 64
= 505 574
imp 580 64
all 581
imp 582 64
+ 77 171
s 584
= 522 585
imp 586 64
all 587
imp 588 64
+ 585 1
= 590 5
imp 591 64
all 592
imp 593 64
imp 594 526
imp 589 595
+ 196 92
s 597
+ 598 1
= 599 17
imp 600 64
all 601
imp 602 64
= 599 5
imp 604 64
all 605
imp 606 64
imp 73 607
imp 603 608
all 609
+ 5 213
s 611
spec 90 547 157
spec 610 612 613
spec 596 533 614
= 547 612
= 504 1
imp 617 526
spec 75 547 157
spec 618 612 619
* 77 212
+ 5 621
+ 291 622
= 1 574
= 574 1
+ 622 291
* 92 143
+ 17 627
+ 628 291
= 629 1
+ 291 621
+ 5 631
+ 17 304
+ 291 25
= 633 634
+ 77 8
+ 5 78
= 636 637
all 638
spec 34 5 157
spec 639 291 640
spec 635 621 641
+ 621 291
+ 5 643
+ 627 291
+ 17 645
= 646 25
+ 627 1
+ 1 627
= 648 649
spec 15 621 157
spec 650 291 651
refl 644
law 653
subst 647 643 631 652 654
+ 628 1
+ 17 648
= 656 657
+ 100 1
= 659 636
all 660
spec 23 5 157
spec 661 621 662
spec 658 291 663
subst 630 644 632 655 664
subst 630 632 623 642 665
s 622
= 1 629
+ 622 0
s 669
+ 628 0
s 671
= 672 338
add0 622
law 674
refl 670
law 676
subst 673 669 622 675 677
addS 622 0
law 679
subst 630 670 667 678 680
refl 626
law 682
subst 668 626 667 681 683
= 574 338
= 573 25
= 144 1
* 138 298
* 92 142
* 142 689
= 690 1
* 298 138
* 689 1
* 142 1
* 92 694
= 693 695
* 138 5
* 697 1
* 138 40
= 698 699
all 700
spec 61 77 157
spec 701 138 702
spec 696 138 703
* 139 138
* 174 142
* 1 142
= 706 707
= 694 707
spec 47 138 157
spec 709 77 710
refl 705
law 712
subst 708 139 298 711 713
= 1 706
* 174 1
* 92 1
* 142 717
= 716 718
* 169 5
* 720 1
* 169 40
= 721 722
all 723
spec 61 138 157
spec 724 77 725
spec 719 138 726
subst 715 705 688 727 713
subst 691 705 692 714 728
subst 691 692 621 704 729
* 138 139
* 142 174
= 732 694
refl 731
law 734
subst 733 139 298 711 735
* 143 1
* 142 694
= 737 738
spec 724 138 725
spec 739 77 740
subst 687 731 688 736 741
subst 687 688 621 730 742
refl 611
law 744
subst 686 213 621 743 745
refl 612
law 747
subst 685 611 622 746 748
subst 625 667 626 684 749
subst 625 626 623 666 750
subst 624 612 623 751 748
= 504 338
= 503 1
+ 621 5
spec 650 5 651
+ 1 17
= 503 757
subst 758 213 621 743 567
subst 754 755 622 756 759
refl 547
law 761
subst 753 235 622 760 762
subst 617 667 626 684 763
subst 617 626 623 666 764
subst 617 623 612 752 765
mp 616 620 766
mp 583 615 767
+ 142 144
+ 769 1
= 770 145
imp 771 64
all 772
imp 773 64
= 575 769
imp 775 64
all 776
imp 777 64
+ 169 171
= 590 779
imp 780 64
all 781
imp 782 64
+ 779 1
= 784 5
imp 785 64
all 786
imp 787 64
imp 788 594
imp 783 789
+ 92 196
s 791
+ 792 1
= 793 17
imp 794 64
all 795
imp 796 64
= 793 5
imp 798 64
all 799
imp 800 64
imp 73 801
imp 797 802
all 803
+ 138 213
spec 90 612 157
spec 804 805 806
spec 790 533 807
= 218 144
imp 809 64
all 810
imp 811 64
= 112 142
imp 813 64
all 814
imp 815 64
= 450 169
imp 817 64
all 818
imp 819 64
= 590 442
imp 821 64
all 822
imp 823 64
imp 227 824
imp 820 825
= 121 194
imp 827 64
all 828
imp 829 64
= 127 458
imp 831 64
all 832
imp 833 64
imp 73 834
imp 830 835
all 836
s 138
+ 838 1
= 839 77
imp 840 64
all 841
imp 842 64
+ 138 17
s 844
+ 845 1
= 846 100
imp 847 64
all 848
imp 849 64
imp 73 850
imp 843 851
all 852
all 853
spec 136 5 157
spec 854 138 855
spec 837 213 856
spec 826 213 857
mp 816 858 157
spec 67 213 157
mp 812 859 860
mp 778 808 861
= 805 533
= 769 1
imp 864 788
spec 75 805 157
spec 865 533 866
+ 621 138
= 1 145
= 145 481
refl 533
law 871
subst 870 213 621 743 872
subst 869 533 868 873 872
+ 138 621
spec 489 621 490
= 769 488
refl 805
law 878
subst 877 213 621 743 879
subst 864 875 868 876 880
subst 864 868 533 874 881
mp 863 867 882
mp 774 862 883
mp 579 768 884
mp 509 572 885
mp 149 502 886
intro 887
intro 888
intro 889
intro 890
intro 891
intro 892
intro 893
gen 894
gen 895
gen 896
gen 897
gen 898
gen 899
intro 900
+ 120 17
+ 902 1
= 903 100
imp 904 64
all 905
imp 906 64
= 127 902
imp 908 64
all 909
imp 910 64
+ 138 77
s 912
+ 913 1
+ 838 77
= 914 915
imp 916 64
all 917
imp 918 64
+ 915 1
= 920 5
imp 921 64
all 922
imp 923 64
= 914 5
imp 925 64
all 926
imp 927 64
imp 924 928
imp 919 929
+ 142 92
s 931
+ 932 1
= 933 17
imp 934 64
all 935
imp 936 64
= 933 5
imp 938 64
all 939
imp 940 64
imp 73 941
imp 937 942
all 943
+ 449 5
s 100
spec 90 946 157
spec 944 945 947
spec 930 25 948
= 946 945
= 126 1
imp 951 928
spec 75 946 157
spec 952 945 953
= 1 902
s 93
= 121 956
spec 11 77 157
spec 957 5 958
refl 945
law 960
subst 955 945 946 959 961
mp 950 954 962
mp 911 949 963
= 839 92
imp 965 64
all 966
imp 967 64
+ 92 5
= 920 969
imp 970 64
all 971
imp 972 64
imp 86 973
imp 968 974
s 142
+ 976 1
= 977 138
imp 978 64
all 979
imp 980 64
+ 976 17
+ 982 1
+ 138 5
= 983 984
imp 985 64
all 986
imp 987 64
imp 73 988
imp 981 989
all 990
s 169
+ 992 1
= 993 77
imp 994 64
all 995
imp 996 64
+ 992 17
+ 998 1
= 999 100
imp 1000 64
all 1001
imp 1002 64
imp 73 1003
imp 997 1004
all 1005
all 1006
spec 109 449 157
spec 1007 17 1008
spec 991 5 1009
spec 975 1 1010
mp 125 1011 157
mp 73 1012 157
mp 907 964 1013
intro 1014
intro 1015
gen 1016
gen 1017
gen 1018
gen 1019
mp 137 901 1020
intro 1021
= 450 111
imp 1023 64
all 1024
imp 1025 64
spec 1024 1 157
= 945 338
= 1 17
= 1 100
refl 25
law 1031
subst 1030 25 5 157 1032
refl 5
law 1034
subst 1029 5 25 1033 1035
= 945 1
+ 291 757
s 25
= 1 946
= 946 1
+ 757 291
+ 5 77
+ 1043 291
= 1044 1
+ 291 17
+ 1 1046
spec 307 17 309
+ 17 291
+ 1 1049
+ 77 291
+ 5 1051
= 1052 8
+ 1 77
= 78 1054
spec 15 17 157
spec 1055 291 1056
refl 1050
law 1058
subst 1053 1049 1046 1057 1059
+ 1043 1
= 1061 637
spec 22 17 327
spec 1062 291 1063
subst 1045 1050 1047 1060 1064
subst 1045 1047 1038 1048 1065
s 757
= 1 1044
+ 757 0
s 1069
+ 1043 0
s 1071
= 1072 338
add0 757
law 1074
refl 1070
law 1076
subst 1073 1069 757 1075 1077
addS 757 0
law 1079
subst 1045 1070 1067 1078 1080
refl 1042
law 1082
subst 1068 1042 1067 1081 1083
= 946 338
spec 1055 1 1056
refl 1039
law 1087
subst 1085 25 757 1086 1088
subst 1041 1067 1042 1084 1089
subst 1041 1042 1038 1066 1090
subst 1040 1039 1038 1091 1088
+ 1046 1
+ 291 77
+ 1094 5
= 1095 1
+ 291 100
= 1097 304
refl 634
law 1099
subst 1098 25 757 1086 1100
+ 1094 1
+ 291 78
= 1102 1103
+ 291 5
+ 1105 1
= 1106 306
all 1107
spec 23 291 157
spec 1108 17 1109
spec 1104 1 1110
subst 1096 634 1038 1101 1111
= 945 13
= 449 1
= 1 1051
= 1051 1
+ 17 0
s 1117
+ 77 0
s 1119
= 1120 338
add0 17
law 1122
refl 1118
law 1124
subst 1121 1117 17 1123 1125
addS 17 0
law 1127
subst 1116 1118 111 1126 1128
refl 1049
law 1130
subst 1115 1049 111 1129 1131
subst 1114 1049 1046 1057 1132
refl 112
law 1134
subst 1113 111 1046 1133 1135
subst 1037 1093 1038 1112 1136
subst 1037 1038 1039 1092 1137
subst 1028 25 5 1036 1138
mp 113 1027 1139
intro 1140
mp 1026 157 1141
intro 1142
gen 1143
mp 72 157 1144
intro 1145
dne 1146
intro 1147
gen 1148
gen 1149
mp 119 1022 1150
intro 1151
+ 912 1
= 1153 98
imp 1154 64
all 1155
imp 1156 64
+ 931 1
= 1158 912
imp 1159 64
all 1160
imp 1161 64
+ 912 8
= 1163 98
spec 1160 8 157
+ 931 18
= 1166 1054
= 1 138
+ 142 17
= 1 1169
refl 984
law 1171
subst 1170 984 92 157 1172
refl 92
law 1174
subst 1168 92 984 1173 1175
+ 1169 1
= 1166 1177
= 1 77
= 1 969
refl 78
law 1181
subst 1180 78 17 157 1182
refl 17
law 1184
subst 1179 17 78 1183 1185
= 1166 1
+ 77 138
+ 5 1188
+ 1 1189
+ 984 78
+ 1169 969
= 1 1192
= 1192 1
+ 5 138
+ 1195 1054
+ 17 142
+ 5 92
+ 1197 1198
= 1199 1
+ 1 1188
+ 5 1201
spec 639 1 640
spec 32 1188 1203
+ 138 1054
+ 5 1205
+ 142 1198
+ 17 1207
= 1208 25
= 1207 1
+ 1 912
+ 5 931
= 1212 8
spec 489 77 490
refl 1211
law 1215
subst 1213 912 1188 1214 1216
+ 142 8
+ 5 488
= 1218 1219
+ 169 8
+ 169 1
+ 5 1222
= 1221 1223
all 1224
spec 34 138 157
spec 1225 1 1226
spec 1220 77 1227
subst 1210 1211 1201 1217 1228
refl 1206
law 1230
subst 1209 1205 1201 1229 1231
+ 1197 1
+ 17 488
= 1233 1234
spec 661 138 662
spec 1235 1054 1236
subst 1200 1206 1202 1232 1237
subst 1200 1202 1190 1204 1238
+ 1195 78
+ 1197 969
= 1241 1233
+ 1 92
= 93 1243
spec 15 77 157
spec 1244 1 1245
refl 1240
law 1247
subst 1242 78 1054 1246 1248
+ 1 969
= 1192 1250
spec 489 5 490
refl 1191
law 1253
subst 1251 984 1195 1252 1254
subst 1194 1240 1196 1249 1255
subst 1194 1196 1190 1239 1256
subst 1193 1191 1190 1257 1254
+ 1188 13
+ 92 142
+ 5 17
+ 1260 1261
= 1262 1
+ 1 1195
+ 77 1264
+ 5 1197
+ 92 1266
= 1267 1
+ 77 1195
+ 1 1269
+ 92 1197
+ 5 1271
= 1272 8
+ 92 25
+ 17 93
= 1274 1275
+ 138 8
+ 138 1
+ 5 1278
= 1277 1279
all 1280
spec 34 77 157
spec 1281 5 1282
spec 1276 138 1283
refl 1270
law 1285
subst 1273 1269 1189 1284 1286
+ 92 8
+ 5 93
= 1288 1289
spec 1281 1 1282
spec 1290 1195 1291
subst 1268 1270 1190 1287 1292
+ 138 13
+ 77 1294
+ 142 1261
+ 92 1296
= 1297 93
= 1296 1
+ 1 984
+ 5 1169
= 1301 8
refl 1300
law 1303
subst 1302 984 1195 1252 1304
spec 1220 5 1227
subst 1299 1300 1264 1305 1306
refl 1295
law 1308
subst 1298 1294 1264 1307 1309
+ 1260 1
+ 92 488
= 1311 1312
+ 984 1
= 1314 1277
all 1315
spec 23 77 157
spec 1316 138 1317
spec 1313 13 1318
subst 1263 1295 1265 1310 1319
subst 1263 1265 1190 1293 1320
+ 1188 8
+ 1260 18
= 1323 1311
= 25 757
spec 15 5 157
spec 1325 1 1326
refl 1322
law 1328
subst 1324 8 13 1327 1329
+ 1 18
= 1166 1331
refl 1163
law 1333
subst 1332 912 1188 1214 1334
subst 1187 1322 1259 1330 1335
subst 1187 1259 1190 1321 1336
subst 1187 1190 1191 1258 1337
subst 1178 78 17 1186 1338
subst 1167 984 92 1176 1339
mp 1164 1165 1340
intro 1341
mp 1162 157 1342
intro 1343
gen 1344
mp 81 157 1345
intro 1346
dne 1347
mp 1157 157 1348
intro 1349
gen 1350
mp 96 157 1351
intro 1352
dne 1353
intro 1354
intro 1355
gen 1356
gen 1357
gen 1358
gen 1359
mp 110 1152 1360
intro 1361
= 93 17
imp 1363 64
all 1364
imp 1365 64
= 1278 77
imp 1367 64
all 1368
imp 1369 64
= 1288 17
spec 1368 8 157
+ 138 18
= 1373 1
= 1373 13
= 1 92
= 1 844
refl 969
law 1378
subst 1377 969 77 157 1379
refl 77
law 1381
subst 1376 77 969 1380 1382
+ 1 1198
+ 969 1
+ 844 5
= 1 1386
= 1386 1
+ 1198 1
+ 17 138
+ 1390 5
= 1391 1
+ 5 1243
spec 32 92 1203
+ 17 984
= 1395 25
+ 1 138
= 1278 1397
spec 15 92 157
spec 1398 1 1399
refl 1289
law 1401
subst 1396 93 1243 1400 1402
+ 1390 1
+ 17 1278
= 1404 1405
spec 661 92 662
spec 1406 1 1407
subst 1392 1289 1393 1403 1408
subst 1392 1393 1384 1394 1409
= 1386 13
spec 1398 5 1399
refl 1385
law 1413
subst 1411 969 1198 1412 1414
subst 1388 1389 1384 1410 1415
subst 1387 1385 1384 1416 1414
+ 92 13
+ 138 1261
= 1419 1
+ 5 844
= 1421 8
refl 1250
law 1423
subst 1422 969 1198 1412 1424
all 1220
spec 34 92 157
spec 1426 1 1427
spec 1280 5 1428
subst 1420 1250 1384 1425 1429
= 1373 1278
refl 1288
law 1432
subst 1431 8 13 1327 1433
subst 1374 1418 1384 1430 1434
subst 1374 1384 1385 1417 1435
subst 1375 969 77 1383 1436
subst 1374 78 17 1186 1437
mp 1371 1372 1438
intro 1439
mp 1370 157 1440
intro 1441
gen 1442
mp 81 157 1443
intro 1444
dne 1445
mp 1366 157 1446
intro 1447
gen 1448
mp 81 157 1449
intro 1450
dne 1451
intro 1452
intro 1453
gen 1454
gen 1455
gen 1456
mp 91 1362 1457
intro 1458
+ 5 0
= 1460 1
spec 71 0 157
= 1117 1
add0 5
law 1464
subst 1463 5 1 157 1465
mp 1461 1462 1466
intro 1467
intro 1468
gen 1469
gen 1470
mp 76 1459 1471
intro 1472
+ 1 0
= 1474 1
spec 65 0 157
add0 1
law 1477
mp 1475 1476 1478
intro 1479
gen 1480
mp 68 1473 1481
intro 1482
* 50 338
* 5 338
* 17 1485
= 1484 1486
imp 59 1487
all 1488
* 40 0
* 1 0
* 5 1491
= 1490 1492
ind 59
* 50 0
= 1495 1
= 0 1
* 5 0
* 17 0
= 1499 51
= 1 1498
mul0 1
law 1502
refl 1491
law 1504
subst 1501 1491 0 1503 1505
refl 1498
law 1507
subst 1500 0 1491 1506 1508
= 1 1499
mul0 5
law 1511
subst 1510 1498 0 1512 1508
subst 1497 1498 1492 1509 1513
mul0 40
law 1515
subst 1496 0 1492 1514 1516
mp 1493 1494 1517
* 77 17
* 1519 6
= 1520 1
+ 57 50
* 1519 5
+ 1523 1519
= 1524 1
+ 58 50
* 77 50
+ 1527 1519
= 1528 1
+ 40 5
* 17 1530
+ 50 17
* 77 1532
* 77 1
= 1533 1534
* 17 6
= 1 1536
mulS 5 1
law 1538
refl 1485
law 1540
subst 1537 1485 1530 1539 1541
refl 1531
law 1543
subst 1535 1530 1485 1542 1544
= 1 1533
+ 50 1
* 77 1547
+ 1527 1534
= 1548 1549
* 92 8
* 92 5
+ 1552 717
= 1551 1553
all 1554
spec 55 17 157
spec 1555 40 1556
spec 1550 5 1557
subst 1546 1531 1526 1558 1544
subst 1529 1531 1486 1545 1559
+ 1 1519
= 1524 1561
refl 1522
law 1563
subst 1562 57 58 157 1564
subst 1525 1526 1486 1560 1565
mulS 50 1
law 1567
subst 1521 1522 1486 1566 1568
intro 1569
gen 1570
mp 1489 1518 1571
gen 1572
gen 1573
mp 62 1483 1574
intro 1575
+ 5 338
* 17 1577
* 17 338
+ 50 1579
= 1578 1580
imp 53 1581
all 1582
* 5 1474
+ 40 1498
= 1584 1585
ind 53
* 17 1460
= 1588 1
= 50 1
+ 40 0
+ 50 0
= 1592 1547
refl 1591
law 1594
subst 1593 0 1498 1513 1595
= 1 1592
add0 40
law 1598
subst 1597 1591 40 1599 1595
subst 1590 1591 1585 1596 1600
= 1588 51
refl 1584
law 1603
subst 1602 1474 1 1478 1604
subst 1589 40 1585 1601 1605
mp 1586 1587 1606
+ 17 6
* 77 1608
= 1609 1
* 17 9
s 18
* 77 1612
= 1613 1
+ 49 17
* 77 18
+ 1616 77
= 1617 1
+ 52 17
* 77 5
+ 1519 1620
+ 1621 77
= 1622 1
+ 51 17
+ 50 1624
+ 1620 77
+ 1519 1626
+ 1519 1
= 1627 1628
* 77 6
= 1 1630
mulS 17 1
law 1632
refl 1579
law 1634
subst 1631 1579 1624 1633 1635
refl 1625
law 1637
subst 1629 1624 1579 1636 1638
+ 1621 1
+ 1620 1
+ 1519 1641
= 1640 1642
* 92 77
+ 1644 5
+ 1645 1
+ 1644 8
= 1646 1647
all 1648
spec 23 50 157
spec 1649 51 1650
spec 1643 17 1651
subst 1623 1625 1580 1639 1652
= 1617 1054
refl 1615
law 1655
subst 1654 49 52 157 1656
subst 1618 1619 1580 1653 1657
mulS 17 8
law 1659
subst 1614 1615 1580 1658 1660
= 1609 1534
addS 5 1
law 1663
refl 1578
law 1665
subst 1662 1577 9 1664 1666
subst 1610 1611 1580 1661 1667
intro 1668
gen 1669
mp 1583 1607 1670
gen 1671
gen 1672
mp 56 1576 1673
intro 1674
* 338 5
= 1485 1676
imp 46 1677
all 1678
= 1491 36
ind 46
= 1498 1
* 0 5
= 1 1683
spec 37 1 157
refl 36
law 1686
subst 1684 36 0 1685 1687
subst 1682 0 36 1688 1503
mp 1680 1681 1689
= 1536 1
= 1532 1
+ 45 5
* 6 17
= 1 1694
spec 43 1 157
spec 42 5 1696
refl 1676
law 1698
subst 1695 1676 1693 1697 1699
= 1532 757
refl 1530
law 1702
subst 1701 40 45 157 1703
subst 1692 1693 1676 1700 1704
subst 1691 1530 1676 1705 1539
intro 1706
gen 1707
mp 1679 1690 1708
gen 1709
mp 48 1675 1710
intro 1711
* 6 338
+ 1485 338
= 1713 1714
imp 42 1715
all 1716
* 338 0
+ 1491 0
= 1718 1719
ind 42
* 6 0
= 1722 1
+ 1498 0
= 1 1724
add0 1491
law 1726
refl 1719
law 1728
subst 1725 1719 1491 1727 1729
subst 1497 1491 1719 1730 1506
mul0 338
law 1732
subst 1723 0 1719 1731 1733
mp 1720 1721 1734
* 111 6
= 1736 1
+ 39 6
* 111 5
+ 1739 111
= 1740 1
+ 41 6
+ 50 5
+ 1743 111
= 1744 1
+ 41 5
s 1746
+ 1743 17
s 1748
= 1749 1
+ 1530 1
s 1751
+ 1532 5
s 1753
= 1754 1
+ 1530 338
+ 1532 6
+ 1 6
= 1757 1758
refl 1756
law 1760
subst 1759 1530 1485 1542 1761
= 1 1757
addS 1530 1
law 1764
subst 1763 1756 1752 1765 1761
subst 1755 1756 1714 1762 1766
= 1749 338
+ 1743 1
+ 1547 5
= 1769 1770
+ 1519 5
+ 1772 1
+ 1628 5
= 1773 1774
all 1775
spec 29 40 157
spec 1776 1 1777
spec 1771 5 1778
refl 1747
law 1780
subst 1768 1746 1751 1779 1781
subst 1750 1752 1714 1767 1782
addS 41 5
law 1784
subst 1745 1747 1714 1783 1785
+ 1 111
= 1740 1787
refl 1738
law 1789
subst 1788 39 41 157 1790
subst 1741 1742 1714 1786 1791
mulS 6 1
law 1793
subst 1737 1738 1714 1792 1794
intro 1795
gen 1796
mp 1717 1735 1797
gen 1798
mp 44 1712 1799
intro 1800
* 0 338
= 1802 0
imp 37 1803
all 1804
* 0 0
= 1806 0
ind 37
mul0 0
law 1809
mp 1807 1808 1810
* 0 6
= 1812 1
+ 36 0
+ 1683 0
= 1815 1
add0 36
law 1817
subst 1816 36 0 157 1818
mulS 0 1
law 1820
subst 1813 1814 0 1819 1821
intro 1822
gen 1823
mp 1805 1811 1824
mp 38 1801 1825
intro 1826
+ 77 18
= 1828 1
+ 455 5
= 1830 1
+ 1261 1
+ 17 77
+ 1833 1
+ 17 78
= 1834 1835
spec 661 17 662
spec 1836 1 1837
= 1830 13
spec 1055 5 1056
refl 19
law 1841
subst 1839 18 1261 1840 1842
subst 1831 1832 31 1838 1843
= 1 1830
+ 455 1
+ 77 25
= 1846 1847
= 1385 1288
all 1849
spec 23 17 157
spec 1850 5 1851
spec 1848 1 1852
subst 1845 19 20 1853 1842
subst 1829 19 31 1844 1854
gen 1855
gen 1856
gen 1857
mp 35 1827 1858
intro 1859
+ 17 13
+ 100 17
= 1 1862
spec 1850 1 1851
spec 660 5 1864
refl 26
law 1866
subst 1863 26 1861 1865 1867
= 1828 78
refl 20
law 1870
subst 1869 8 13 1327 1871
subst 1829 1861 26 1868 1872
subst 1831 20 26 1873 1853
gen 1874
gen 1875
gen 1876
mp 30 1860 1877
intro 1878
+ 18 338
+ 17 1577
= 1880 1881
imp 21 1882
all 1883
+ 8 0
+ 5 1474
= 1885 1886
ind 21
+ 18 0
= 1889 1
= 18 25
= 1 1460
refl 1474
law 1893
subst 1892 1474 1 1478 1894
refl 8
law 1896
subst 1891 1 1474 1895 1897
add0 8
law 1899
subst 1890 8 1886 1898 1900
mp 1887 1888 1901
+ 455 6
= 1903 1
s 19
s 1830
= 1906 1
s 20
s 1828
= 1909 1
+ 17 9
+ 77 1612
= 1912 78
= 1 1608
refl 1577
law 1915
subst 1914 1577 9 1664 1916
refl 1911
law 1918
subst 1913 9 1577 1917 1919
= 1 1912
addS 17 8
law 1922
subst 1921 1911 1908 1923 1919
subst 1910 1911 1881 1920 1924
= 1906 338
refl 1905
law 1927
subst 1926 19 20 157 1928
subst 1907 1908 1881 1925 1929
addS 18 1
law 1931
subst 1904 1905 1881 1930 1932
intro 1933
gen 1934
mp 1884 1902 1935
gen 1936
gen 1937
mp 24 1879 1938
intro 1939
+ 338 5
= 1577 1941
imp 14 1942
all 1943
= 1474 2
ind 14
+ 0 5
= 1 1947
spec 3 1 157
refl 2
law 1950
subst 1948 2 1 1949 1951
subst 1461 1 2 1952 1478
mp 1945 1946 1953
= 1608 1
= 1612 1
s 13
+ 6 17
= 1 1958
spec 11 1 157
spec 10 5 1960
refl 1941
law 1962
subst 1959 1941 1957 1961 1963
= 1612 338
refl 9
law 1966
subst 1965 8 13 157 1967
subst 1956 1957 1941 1964 1968
subst 1955 9 1941 1969 1664
intro 1970
gen 1971
mp 1944 1954 1972
gen 1973
mp 16 1940 1974
intro 1975
+ 6 338
s 1577
= 1977 1978
imp 10 1979
all 1980
+ 338 0
s 1474
= 1982 1983
ind 10
+ 6 0
= 1986 1
= 6 338
refl 338
law 1989
subst 1988 1 1474 1895 1990
add0 338
law 1992
subst 1987 338 1983 1991 1993
mp 1984 1985 1994
+ 111 6
= 1996 1
s 7
+ 111 5
s 1999
= 2000 1
s 9
s 1612
= 2003 338
refl 2002
law 2005
subst 2004 9 1577 1917 2006
= 2000 338
refl 1998
law 2009
subst 2008 7 9 157 2010
subst 2001 2002 1978 2007 2011
addS 6 1
law 2013
subst 1997 1998 1978 2012 2014
intro 2015
gen 2016
mp 1981 1995 2017
gen 2018
mp 12 1976 2019
intro 2020
+ 0 338
= 2022 338
imp 3 2023
all 2024
+ 0 0
= 2026 0
ind 3
add0 0
law 2029
mp 2027 2028 2030
+ 0 6
= 2032 1
s 2
s 1947
= 2035 338
refl 2034
law 2037
subst 2036 2 1 157 2038
addS 0 1
law 2040
subst 2033 2034 338 2039 2041
intro 2042
gen 2043
mp 2025 2031 2044
mp 4 2021 2045"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n3 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((((n0 * n0) * n2) + n4) = ((n1 * n3) + n5)) → ((((∀ n6 : Nat, ((((Nat.succ ((n0 * n0) * n2)) + n6) = ((n1 * n3) + n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n1 * n3)) + n6) = (((n0 * n0) * n2) + n0)) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, ((n3 + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) → (((((n0 * n0) * n2) + n4) = ((n1 * n3) + n5)) → ((∃ n6 : Nat, (((Nat.succ ((n0 * n0) * n2)) + n6) = ((n1 * n3) + n0))) ∧ (∃ n6 : Nat, (((Nat.succ (n1 * n3)) + n6) = (((n0 * n0) * n2) + n0)))))))))))))))) :=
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
