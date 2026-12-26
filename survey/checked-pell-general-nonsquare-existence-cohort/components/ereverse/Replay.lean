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
v n0
+ 0 1
v n5
v n4
* 4 4
* 3 5
= 2 6
bot
imp 7 8
all 9
imp 10 8
v n2
+ 12 1
v n1
* 3 14
= 13 15
imp 16 8
all 17
imp 18 8
* 5 5
* 3 20
s 21
+ 22 1
s 0
* 24 24
= 23 25
imp 26 8
all 27
imp 28 8
z
s 30
+ 31 1
= 32 14
imp 33 8
all 34
imp 35 8
* 0 14
s 37
+ 38 1
* 5 12
+ 40 4
= 39 41
imp 42 8
all 43
imp 44 8
* 14 14
* 3 46
* 20 47
s 48
+ 49 1
* 12 12
* 20 51
s 31
* 6 14
* 54 4
* 53 55
+ 56 5
* 53 6
+ 58 31
* 59 46
+ 57 60
+ 52 61
= 50 62
imp 63 8
all 64
imp 65 8
imp 45 66
imp 36 67
imp 29 68
imp 19 69
imp 11 70
all 71
all 72
all 73
all 74
all 75"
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
= 8 6
imp 82 77
all 83
imp 84 77
all 85
= 5 1
= 25 5
imp 88 77
all 89
imp 90 77
imp 87 91
all 92
all 93
v n3
+ 95 1
= 96 17
imp 97 77
all 98
imp 99 77
= 96 5
imp 101 77
all 102
imp 103 77
imp 91 104
imp 100 105
all 106
all 107
all 108
v n4
+ 110 1
= 111 95
imp 112 77
all 113
imp 114 77
+ 110 17
+ 116 1
+ 95 5
= 117 118
imp 119 77
all 120
imp 121 77
imp 91 122
imp 115 123
all 124
all 125
all 126
all 127
* 110 17
+ 129 1
* 95 5
= 130 131
imp 132 77
all 133
imp 134 77
imp 91 135
imp 115 136
all 137
all 138
all 139
all 140
s 110
+ 142 1
= 143 95
imp 144 77
all 145
imp 146 77
+ 39 1
= 148 17
imp 149 77
all 150
imp 151 77
s 129
+ 153 1
= 154 131
imp 155 77
all 156
imp 157 77
imp 91 158
imp 152 159
imp 147 160
all 161
all 162
all 163
all 164
= 148 5
imp 166 77
all 167
imp 168 77
= 148 57
imp 170 77
all 171
imp 172 77
imp 169 173
imp 152 174
all 175
all 176
* 5 5
s 178
+ 179 1
* 6 6
= 180 181
imp 182 77
all 183
imp 184 77
all 185
s 95
* 187 187
* 188 178
+ 189 1
* 110 110
* 191 191
* 17 17
* 192 193
s 39
v n5
* 196 191
* 197 5
* 198 110
* 195 199
+ 200 191
* 195 197
+ 202 39
* 203 178
+ 201 204
+ 194 205
= 190 206
imp 207 77
all 208
imp 209 77
* 196 178
* 192 211
s 212
+ 213 1
= 214 189
imp 215 77
all 216
imp 217 77
* 196 196
* 219 219
v n6
* 221 193
* 220 222
s 223
+ 224 1
* 142 142
* 226 193
= 225 227
imp 228 77
all 229
imp 230 77
+ 227 1
= 232 5
imp 233 77
all 234
imp 235 77
= 225 5
imp 237 77
all 238
imp 239 77
imp 236 240
imp 231 241
* 95 95
* 243 243
* 244 178
* 110 243
* 246 1
* 247 95
* 195 248
+ 249 243
* 195 246
+ 251 39
* 1 1
* 252 253
+ 250 254
+ 245 255
* 221 221
* 257 257
v n7
* 259 243
* 258 260
s 261
+ 262 1
= 263 17
imp 264 77
all 265
imp 266 77
= 263 5
imp 268 77
all 269
imp 270 77
imp 91 271
imp 267 272
all 273
s 17
* 275 275
* 276 253
* 110 253
* 244 278
s 279
hyp
spec 108 280 281
spec 274 277 282
spec 242 256 283
* 196 192
* 285 178
s 286
+ 287 1
= 288 189
imp 289 77
all 290
imp 291 77
= 214 287
imp 293 77
all 294
imp 295 77
* 221 220
* 297 193
s 298
= 225 299
imp 300 77
all 301
imp 302 77
+ 299 1
= 304 5
imp 305 77
all 306
imp 307 77
imp 308 240
imp 303 309
* 110 244
* 311 253
s 312
spec 274 313 282
spec 310 277 314
= 280 313
= 213 1
imp 317 240
spec 93 280 281
spec 318 313 319
* 95 110
* 95 321
* 95 322
* 95 323
* 1 324
* 1 325
+ 39 326
= 1 287
= 287 1
+ 326 39
* 110 196
* 110 331
* 110 332
* 110 333
* 5 334
* 5 335
+ 336 1
+ 1 336
= 337 338
spec 15 326 281
spec 339 39 340
s 326
+ 336 39
= 1 343
= 343 1
+ 326 0
s 346
+ 336 0
s 348
s 1
= 349 350
add0 326
law 352
refl 347
law 354
subst 351 346 326 353 355
addS 326 0
law 357
subst 345 347 342 356 358
refl 330
law 360
subst 344 330 342 359 361
= 287 350
= 286 1
* 324 253
* 334 178
= 366 1
* 1 323
* 1 368
* 95 369
* 5 333
* 5 371
* 110 372
= 373 1
* 95 368
* 1 375
* 110 371
* 5 377
= 378 47
= 377 1
* 1 95
* 381 323
* 5 110
* 383 1
* 110 1
* 5 385
= 384 386
spec 74 1 281
spec 73 95 388
spec 387 323 389
* 95 1
* 391 323
* 110 5
* 393 333
* 1 333
= 394 395
* 1 110
= 385 397
spec 54 95 281
spec 398 1 399
refl 392
law 401
subst 396 391 381 400 402
= 1 394
* 393 1
* 110 47
= 405 406
* 196 5
* 408 1
* 196 47
= 409 410
all 411
spec 74 95 281
spec 412 1 413
spec 407 323 414
subst 404 392 375 415 402
subst 380 392 382 403 416
subst 380 382 325 390 417
refl 376
law 419
subst 379 375 325 418 420
* 381 368
spec 387 368 389
* 391 368
* 393 371
* 1 371
= 425 426
refl 424
law 428
subst 427 391 381 400 429
= 1 425
spec 407 368 414
subst 431 424 370 432 429
subst 374 424 422 430 433
subst 374 422 376 423 434
subst 374 376 326 421 435
* 323 253
* 95 437
* 333 178
* 110 439
= 440 385
= 439 1
* 1 322
* 1 443
* 95 444
* 5 332
* 5 446
* 110 447
= 448 1
* 95 443
* 1 450
* 110 446
* 5 452
= 453 47
= 452 1
* 381 322
spec 387 322 389
* 391 322
* 393 332
* 1 332
= 459 460
refl 458
law 462
subst 461 391 381 400 463
= 1 459
spec 407 322 414
subst 465 458 450 466 463
subst 455 458 456 464 467
subst 455 456 368 457 468
refl 451
law 470
subst 454 450 368 469 471
* 381 443
spec 387 443 389
* 391 443
* 393 446
* 1 446
= 476 477
refl 475
law 479
subst 478 391 381 400 480
= 1 476
spec 407 443 414
subst 482 475 445 483 480
subst 449 475 473 481 484
subst 449 473 451 474 485
subst 449 451 369 472 486
* 322 253
* 95 488
* 332 178
* 110 490
= 491 385
= 490 1
* 1 321
* 1 494
* 95 495
* 5 331
* 5 497
* 110 498
= 499 1
* 95 494
* 1 501
* 110 497
* 5 503
= 504 47
= 503 1
* 381 321
spec 387 321 389
* 391 321
* 393 331
* 1 331
= 510 511
refl 509
law 513
subst 512 391 381 400 514
= 1 510
spec 407 321 414
subst 516 509 501 517 514
subst 506 509 507 515 518
subst 506 507 443 508 519
refl 502
law 521
subst 505 501 443 520 522
* 381 494
spec 387 494 389
* 391 494
* 393 497
* 1 497
= 527 528
refl 526
law 530
subst 529 391 381 400 531
= 1 527
spec 407 494 414
subst 533 526 496 534 531
subst 500 526 524 532 535
subst 500 524 502 525 536
subst 500 502 444 523 537
* 321 253
* 95 539
* 331 178
* 110 541
= 542 385
= 541 1
* 1 397
* 95 545
* 5 196
* 5 547
* 110 548
= 549 1
* 95 397
* 1 551
* 110 547
* 5 553
= 554 47
= 553 1
* 381 110
spec 387 110 389
* 391 110
* 393 196
* 1 196
= 560 561
refl 559
law 563
subst 562 391 381 400 564
= 1 560
spec 407 110 414
subst 566 559 551 567 564
subst 556 559 557 565 568
subst 556 557 494 558 569
refl 552
law 571
subst 555 551 494 570 572
* 381 397
spec 387 397 389
* 391 397
* 393 547
* 1 547
= 577 578
refl 576
law 580
subst 579 391 381 400 581
= 1 577
spec 407 397 414
subst 583 576 546 584 581
subst 550 576 574 582 585
subst 550 574 552 575 586
subst 550 552 495 573 587
* 95 278
* 110 211
= 590 385
= 211 1
* 1 385
* 5 408
= 594 47
* 196 1
= 596 561
spec 54 110 281
spec 597 1 598
refl 593
law 600
subst 595 385 397 599 601
* 397 1
* 547 1
* 5 596
= 604 605
spec 73 110 388
spec 606 1 607
* 385 1
* 408 5
= 610 52
refl 609
law 612
subst 611 385 397 599 613
= 1 610
* 221 5
* 616 1
* 221 47
= 617 618
all 619
spec 74 110 281
spec 620 1 621
spec 411 1 622
subst 615 609 278 623 613
subst 592 609 603 614 624
subst 592 603 593 608 625
subst 592 593 545 602 626
refl 589
law 628
subst 591 278 545 627 629
* 331 1
* 110 596
= 631 632
spec 412 110 413
spec 633 253 634
subst 544 589 546 630 635
subst 544 546 495 588 636
refl 540
law 638
subst 543 539 495 637 639
* 332 1
* 110 631
= 641 642
spec 412 321 413
spec 643 253 644
subst 493 540 496 640 645
subst 493 496 444 538 646
refl 489
law 648
subst 492 488 444 647 649
* 333 1
* 110 641
= 651 652
spec 412 322 413
spec 653 253 654
subst 442 489 445 650 655
subst 442 445 369 487 656
refl 438
law 658
subst 441 437 369 657 659
* 334 1
* 110 651
= 661 662
spec 412 323 413
spec 663 253 664
subst 367 438 370 660 665
subst 367 370 326 436 666
* 1 178
= 286 668
= 285 1
* 95 243
* 95 671
* 110 672
* 110 191
* 110 674
* 196 675
= 676 1
* 110 671
* 95 678
* 196 674
* 110 680
= 681 385
= 680 1
* 95 246
* 110 197
= 685 385
= 197 1
* 110 95
* 95 688
* 196 110
* 110 690
= 691 385
spec 597 95 598
refl 689
law 694
subst 692 688 321 693 695
* 321 95
spec 633 95 634
* 688 95
* 690 110
= 700 397
refl 699
law 702
subst 701 688 321 693 703
= 1 700
* 690 1
* 196 385
= 706 707
spec 620 95 621
spec 708 95 709
subst 705 699 246 710 703
subst 687 699 697 704 711
subst 687 697 689 698 712
subst 687 689 322 696 713
refl 684
law 715
subst 686 246 322 714 716
* 321 243
spec 633 243 634
* 688 243
* 690 191
* 1 191
= 721 722
refl 720
law 724
subst 723 688 321 693 725
= 1 721
spec 708 243 709
subst 727 720 678 728 725
subst 683 720 718 726 729
subst 683 718 684 719 730
subst 683 684 323 717 731
refl 679
law 733
subst 682 678 323 732 734
* 321 671
spec 633 671 634
* 688 671
* 690 674
* 1 674
= 739 740
refl 738
law 742
subst 741 688 321 693 743
= 1 739
spec 708 671 709
subst 745 738 673 746 743
subst 677 738 736 744 747
subst 677 736 679 737 748
subst 677 679 324 735 749
= 285 596
* 191 1
* 110 385
= 752 753
spec 412 95 413
spec 754 243 755
refl 311
law 757
subst 751 244 672 756 758
subst 670 673 324 750 759
refl 312
law 761
subst 669 311 324 760 762
subst 364 365 326 667 763
refl 313
law 765
subst 363 312 326 764 766
subst 329 342 330 362 767
subst 329 330 327 341 768
subst 328 313 327 769 766
= 213 350
= 212 1
* 672 545
* 675 548
= 774 1
* 671 545
* 95 776
* 674 548
* 110 778
= 779 385
= 778 1
* 243 545
* 95 782
* 191 548
* 110 784
= 785 385
= 784 1
* 95 546
* 110 549
= 789 385
refl 788
law 791
subst 790 546 495 588 792
spec 754 545 755
subst 787 788 496 793 794
subst 787 496 444 538 795
refl 783
law 797
subst 786 782 444 796 798
* 674 1
* 110 752
= 800 801
spec 412 243 413
spec 802 545 803
subst 781 783 445 799 804
subst 781 445 369 487 805
refl 777
law 807
subst 780 776 369 806 808
* 675 1
* 110 800
= 810 811
spec 412 671 413
spec 812 545 813
subst 775 777 370 809 814
subst 775 370 326 436 815
* 672 278
* 675 211
= 818 810
refl 817
law 820
subst 819 278 545 627 821
* 1 211
= 212 823
refl 279
law 825
subst 824 244 672 756 826
subst 772 817 773 822 827
subst 772 773 326 816 828
refl 280
law 830
subst 771 279 326 829 831
subst 317 342 330 362 832
subst 317 330 327 341 833
subst 317 327 313 770 834
mp 316 320 835
mp 296 315 836
= 190 189
imp 838 77
all 839
imp 840 77
= 304 227
imp 842 77
all 843
imp 844 77
imp 236 308
imp 845 846
* 259 258
* 848 243
s 849
+ 850 1
= 851 17
imp 852 77
all 853
imp 854 77
= 851 5
imp 856 77
all 857
imp 858 77
imp 91 859
imp 855 860
all 861
spec 108 313 281
spec 862 277 863
spec 847 277 864
+ 178 1
= 866 178
imp 867 77
all 868
imp 869 77
= 148 178
imp 871 77
all 872
imp 873 77
s 285
+ 875 1
= 876 188
imp 877 77
all 878
imp 879 77
s 297
+ 881 1
= 882 226
imp 883 77
all 884
imp 885 77
= 148 193
imp 887 77
all 888
imp 889 77
+ 193 1
= 891 5
imp 892 77
all 893
imp 894 77
* 226 5
= 304 896
imp 897 77
all 898
imp 899 77
imp 895 900
imp 890 901
imp 886 902
s 848
+ 904 1
s 196
* 906 906
= 905 907
imp 908 77
all 909
imp 910 77
* 848 17
s 912
+ 913 1
* 907 5
= 914 915
imp 916 77
all 917
imp 918 77
imp 91 919
imp 152 920
imp 911 921
all 922
v n8
* 259 259
* 925 925
* 924 926
s 927
+ 928 1
= 929 95
imp 930 77
all 931
imp 932 77
* 927 17
s 934
+ 935 1
= 936 131
imp 937 77
all 938
imp 939 77
imp 91 940
imp 152 941
imp 933 942
all 943
all 944
spec 164 311 281
spec 945 276 946
spec 923 253 947
spec 903 253 948
mp 880 949 281
spec 176 1 281
spec 175 1 951
mp 169 952 281
mp 169 953 281
mp 874 950 954
spec 80 253 281
mp 870 955 956
mp 292 865 957
= 277 277
= 189 1
imp 960 236
spec 93 277 281
spec 961 277 962
refl 277
law 964
mp 959 963 965
mp 841 958 966
mp 292 837 967
mp 218 284 968
* 131 131
* 195 95
+ 971 39
* 972 178
+ 970 973
+ 974 1
= 975 206
imp 976 77
all 977
imp 978 77
= 190 974
imp 980 77
all 981
imp 982 77
* 129 129
* 195 110
+ 985 39
* 986 193
+ 984 987
= 232 988
imp 989 77
all 990
imp 991 77
+ 988 1
= 993 5
imp 994 77
all 995
imp 996 77
imp 997 236
imp 992 998
* 907 243
+ 1000 1
= 1001 17
imp 1002 77
all 1003
imp 1004 77
= 1001 5
imp 1006 77
all 1007
imp 1008 77
imp 91 1009
imp 1005 1010
all 1011
* 58 58
* 195 17
+ 1014 39
* 1015 253
+ 1013 1016
spec 108 277 281
spec 1012 1017 1018
spec 999 256 1019
= 277 1017
spec 961 1017 962
* 1 17
* 1 1023
* 1 193
* 1 1025
+ 1024 1026
+ 1024 1027
+ 253 1028
= 1 974
= 974 1
+ 1024 1024
+ 253 1032
+ 1026 1033
* 5 243
* 5 1035
* 5 95
* 5 1037
+ 1038 1038
+ 178 1039
+ 1036 1040
= 1041 1
+ 1026 1032
+ 253 1043
+ 1036 1039
+ 178 1045
= 1046 866
= 1045 1
+ 1026 1024
+ 1024 1049
+ 1036 1038
+ 1038 1051
+ 1038 1
= 1052 1053
+ 1036 1
+ 1 1036
= 1055 1056
spec 15 1026 281
spec 1057 1024 1058
refl 1050
law 1060
subst 1054 1049 1027 1059 1061
+ 1036 1053
+ 1038 1055
= 1063 1064
* 17 191
* 17 1066
+ 1067 8
+ 1067 1
+ 5 1069
= 1068 1070
all 1071
spec 34 1026 281
spec 1072 1024 1073
spec 1065 1024 1074
subst 1048 1050 1028 1062 1075
refl 1044
law 1077
subst 1047 1043 1028 1076 1078
+ 1036 866
+ 178 1055
= 1080 1081
spec 1072 253 1073
spec 1082 1032 1083
subst 1042 1044 1029 1079 1084
+ 1026 1016
+ 1036 973
= 1087 1055
= 973 1
+ 17 17
+ 39 1090
* 1091 253
+ 95 95
+ 39 1093
* 1094 178
= 1095 1
* 39 253
* 1090 253
+ 1097 1098
* 39 178
* 1093 178
+ 1100 1101
= 1102 1
+ 253 1098
+ 178 1101
= 1105 866
= 1101 1
* 17 253
+ 1108 1108
* 95 178
+ 1110 1110
= 1111 1
+ 1024 1108
+ 1038 1110
= 1114 1053
= 1110 1
* 1 58
* 5 131
= 1118 47
= 391 381
spec 54 17 281
spec 1120 1 1121
refl 1117
law 1123
subst 1119 58 1023 1122 1124
* 1023 1
* 1037 1
* 5 391
= 1127 1128
spec 73 17 388
spec 1129 1 1130
* 58 1
* 131 5
= 1133 52
refl 1132
law 1135
subst 1134 58 1023 1122 1136
= 1 1133
* 131 1
* 95 47
= 1139 1140
all 407
spec 74 17 281
spec 1142 1 1143
spec 1141 1 1144
subst 1138 1132 1108 1145 1136
subst 1116 1132 1126 1137 1146
subst 1116 1126 1117 1131 1147
subst 1116 1117 1024 1125 1148
refl 1113
law 1150
subst 1115 1108 1024 1149 1151
+ 1 1110
= 1111 1153
refl 1109
law 1155
subst 1154 1108 1024 1149 1156
subst 1112 1113 1032 1152 1157
* 1093 1
+ 391 391
= 1159 1160
+ 110 5
* 1162 1
+ 385 47
= 1163 1164
all 1165
spec 68 17 281
spec 1166 17 1167
spec 1161 253 1168
subst 1107 1109 1032 1158 1169
refl 1104
law 1171
subst 1106 1098 1032 1170 1172
+ 1 1101
= 1102 1174
spec 44 253 281
refl 1099
law 1177
subst 1175 1097 253 1176 1178
subst 1103 1104 1033 1173 1179
* 1094 1
+ 43 1159
= 1181 1182
+ 39 5
* 1184 1
+ 43 47
= 1185 1186
all 1187
spec 68 39 281
spec 1188 1090 1189
spec 1183 253 1190
subst 1096 1099 1033 1180 1191
= 973 668
= 972 1
+ 1090 39
+ 1093 39
= 1196 1
+ 39 17
+ 17 1198
+ 95 148
+ 39 96
= 1200 1201
+ 110 8
+ 5 111
= 1203 1204
all 1205
spec 34 17 281
spec 1206 39 1207
spec 1202 17 1208
+ 17 39
+ 17 1210
+ 95 39
+ 95 1212
= 1213 96
+ 1 95
= 96 1215
spec 15 17 281
spec 1216 39 1217
refl 1211
law 1219
subst 1214 1210 1198 1218 1220
+ 1093 1
+ 95 96
= 1222 1223
+ 1162 1
= 1225 1203
all 1226
spec 23 17 281
spec 1227 17 1228
spec 1224 39 1229
subst 1197 1211 1199 1221 1230
subst 1197 1199 1091 1209 1231
+ 1 39
= 972 1233
= 971 1
+ 39 39
* 1236 17
* 1236 95
= 1238 1
* 39 17
+ 1240 1240
* 39 95
+ 1242 1242
= 1243 1
+ 17 1240
+ 95 1242
= 1246 96
spec 44 17 281
refl 1245
law 1249
subst 1247 1240 17 1248 1250
+ 1 1242
= 1243 1252
refl 1241
law 1254
subst 1253 1240 17 1248 1255
subst 1244 1245 1090 1251 1256
* 1236 1
+ 43 43
= 1258 1259
spec 1188 39 1189
spec 1260 17 1261
subst 1239 1241 1090 1257 1262
= 971 381
= 1 1236
= 1236 1
+ 39 0
s 1267
= 1268 350
add0 39
law 1270
refl 1268
law 1272
subst 1269 1267 39 1271 1273
addS 39 0
law 1275
subst 1266 1268 195 1274 1276
refl 1236
law 1278
subst 1265 1236 195 1277 1279
refl 1014
law 1281
subst 1264 195 1236 1280 1282
subst 1235 1237 1090 1263 1283
refl 1015
law 1285
subst 1234 1014 1090 1284 1286
subst 1194 1195 1091 1232 1287
refl 1016
law 1289
subst 1193 1015 1091 1288 1290
subst 1089 1092 1033 1192 1291
refl 1086
law 1293
subst 1088 1016 1033 1292 1294
+ 1 973
= 974 1296
= 970 1
* 1023 1023
* 1037 1037
= 1300 1
* 17 1023
* 1 1302
* 95 1037
* 5 1304
= 1305 47
= 1304 1
* 1023 17
spec 1129 17 1130
* 58 17
* 131 95
= 1311 381
refl 1310
law 1313
subst 1312 58 1023 1122 1314
= 1 1311
spec 1141 17 1144
subst 1316 1310 1302 1317 1314
subst 1307 1310 1308 1315 1318
subst 1307 1308 1025 1309 1319
refl 1303
law 1321
subst 1306 1302 1025 1320 1322
spec 1129 1023 1130
subst 1301 1303 1026 1323 1324
* 1023 58
* 1037 131
= 1327 1127
refl 1326
law 1329
subst 1328 58 1023 1122 1330
* 1 131
= 970 1332
refl 1013
law 1334
subst 1333 58 1023 1122 1335
subst 1298 1326 1299 1331 1336
subst 1298 1299 1026 1325 1337
refl 1017
law 1339
subst 1297 1013 1026 1338 1340
subst 1031 1086 1034 1295 1341
subst 1031 1034 1029 1085 1342
subst 1030 1017 1029 1343 1340
+ 17 193
+ 17 1345
+ 39 1346
* 1347 253
+ 95 243
+ 95 1349
+ 39 1350
* 1351 178
= 1352 1
* 1346 253
+ 1097 1354
* 1350 178
+ 1100 1356
= 1357 1
+ 253 1354
+ 178 1356
= 1360 866
= 1356 1
* 1345 253
+ 1108 1363
* 1349 178
+ 1110 1365
= 1366 1
+ 1024 1363
+ 1038 1365
= 1369 1053
= 1365 1
* 193 253
+ 1108 1372
* 243 178
+ 1110 1374
= 1375 1
+ 1024 1372
+ 1038 1374
= 1378 1053
= 1374 1
* 17 1024
* 95 1038
= 1382 1
* 58 1023
* 131 1037
* 1 1037
= 1385 1386
refl 1384
law 1388
subst 1387 58 1023 1122 1389
= 1 1385
spec 1141 1023 1144
subst 1391 1384 1381 1392 1389
subst 1383 1384 1299 1390 1393
subst 1383 1299 1303 1324 1394
subst 1383 1303 1026 1323 1395
* 17 1108
* 95 1110
= 1398 391
refl 1397
law 1400
subst 1399 1108 1024 1149 1401
* 243 1
* 95 391
= 1403 1404
spec 1142 17 1143
spec 1405 253 1406
subst 1380 1397 1381 1402 1407
subst 1380 1381 1026 1396 1408
refl 1377
law 1410
subst 1379 1372 1026 1409 1411
+ 1 1374
= 1375 1413
refl 1373
law 1415
subst 1414 1108 1024 1149 1416
subst 1376 1377 1027 1412 1417
* 1349 1
+ 391 1403
= 1419 1420
spec 1166 193 1167
spec 1421 253 1422
subst 1371 1373 1027 1418 1423
refl 1368
law 1425
subst 1370 1363 1027 1424 1426
+ 1 1365
= 1366 1428
refl 1364
law 1430
subst 1429 1108 1024 1149 1431
subst 1367 1368 1028 1427 1432
* 1350 1
+ 391 1419
= 1434 1435
spec 1166 1345 1167
spec 1436 253 1437
subst 1362 1364 1028 1433 1438
refl 1359
law 1440
subst 1361 1354 1028 1439 1441
+ 1 1356
= 1357 1443
refl 1355
law 1445
subst 1444 1097 253 1176 1446
subst 1358 1359 1029 1442 1447
* 1351 1
+ 43 1434
= 1449 1450
spec 1188 1346 1189
spec 1451 253 1452
subst 1353 1355 1029 1448 1453
= 189 668
= 188 1
* 1198 1198
+ 39 95
* 1458 1458
= 1459 1
+ 1198 1345
+ 1458 1
= 1462 1201
+ 1184 1
+ 39 8
= 1464 1465
all 1466
spec 23 39 281
spec 1467 17 1468
spec 1463 1345 1469
* 39 1198
* 17 1198
+ 1471 1472
* 39 1458
* 95 1458
+ 1474 1475
= 1476 1
+ 1198 1472
+ 1458 1475
= 1479 1462
= 1475 1
* 17 39
+ 1482 193
* 95 39
+ 1484 243
+ 1 243
= 1485 1486
spec 41 17 281
refl 1483
law 1489
subst 1487 1482 17 1488 1490
* 95 148
+ 1484 391
= 1492 1493
* 110 8
+ 393 385
= 1495 1496
all 1497
spec 62 17 281
spec 1498 39 1499
spec 1494 17 1500
subst 1481 1483 1345 1491 1501
refl 1478
law 1503
subst 1480 1472 1345 1502 1504
+ 1 1475
= 1476 1506
= 1474 1
* 39 39
+ 1509 1240
+ 1509 1242
= 1511 1
+ 39 1240
+ 39 1242
= 1514 148
refl 1513
law 1516
subst 1515 1240 17 1248 1517
= 1511 1252
spec 44 39 281
refl 1510
law 1521
subst 1519 1509 39 1520 1522
subst 1512 1513 1198 1518 1523
* 39 148
+ 1509 43
= 1525 1526
* 39 8
* 39 5
+ 1529 43
= 1528 1530
all 1531
spec 62 39 281
spec 1532 39 1533
spec 1527 17 1534
subst 1508 1510 1198 1524 1535
refl 1473
law 1537
subst 1507 1471 1198 1536 1538
subst 1477 1478 1461 1505 1539
* 1458 1
+ 43 391
= 1541 1542
spec 1188 17 1189
spec 1543 1198 1544
subst 1460 1473 1461 1540 1545
subst 1460 1461 1347 1470 1546
* 1198 275
* 1458 187
= 1549 1541
= 187 1
= 1 1212
= 1212 1
+ 17 0
s 1554
+ 95 0
s 1556
= 1557 350
add0 17
law 1559
refl 1555
law 1561
subst 1558 1554 17 1560 1562
addS 17 0
law 1564
subst 1553 1555 275 1563 1565
refl 1210
law 1567
subst 1552 1210 275 1566 1568
subst 1551 1210 1198 1218 1569
refl 1548
law 1571
subst 1550 275 1198 1570 1572
* 1 187
= 188 1574
refl 276
law 1576
subst 1575 275 1198 1570 1577
subst 1456 1548 1457 1573 1578
subst 1456 1457 1347 1547 1579
subst 1455 276 1347 1580 965
subst 960 1348 1029 1454 1581
subst 960 1029 1017 1344 1582
mp 1021 1022 1583
mp 983 1020 1584
+ 194 201
+ 1586 204
+ 1587 1
= 1588 206
imp 1589 77
all 1590
imp 1591 77
= 975 1587
imp 1593 77
all 1594
imp 1595 77
* 220 243
* 221 219
* 1598 17
* 1599 196
* 195 1600
+ 1601 219
+ 1597 1602
* 195 1598
+ 1604 39
* 1605 193
+ 1603 1606
= 993 1607
imp 1608 77
all 1609
imp 1610 77
+ 1607 1
= 1612 5
imp 1613 77
all 1614
imp 1615 77
imp 1616 997
imp 1611 1617
* 196 95
* 1619 1619
* 195 196
+ 1621 39
* 1622 243
+ 1620 1623
+ 1624 1
= 1625 17
imp 1626 77
all 1627
imp 1628 77
= 1625 5
imp 1630 77
all 1631
imp 1632 77
imp 91 1633
imp 1629 1634
all 1635
+ 245 250
+ 1637 254
spec 108 1017 281
spec 1636 1638 1639
spec 1618 256 1640
+ 973 1
= 1642 204
imp 1643 77
all 1644
imp 1645 77
+ 970 1
= 1647 1586
imp 1648 77
all 1649
imp 1650 77
+ 984 1
= 1652 1603
imp 1653 77
all 1654
imp 1655 77
+ 987 1
= 1657 5
imp 1658 77
all 1659
imp 1660 77
+ 1603 5
= 993 1662
imp 1663 77
all 1664
imp 1665 77
imp 1661 1666
imp 1656 1667
+ 1620 1
* 258 191
* 259 257
* 1671 95
* 1672 221
* 195 1673
+ 1674 257
+ 1670 1675
= 1669 1676
imp 1677 77
all 1678
imp 1679 77
+ 1620 17
+ 1681 1
+ 1676 5
= 1682 1683
imp 1684 77
all 1685
imp 1686 77
imp 91 1687
imp 1680 1688
all 1689
* 221 110
* 1691 1691
+ 1692 1
= 1693 95
imp 1694 77
all 1695
imp 1696 77
+ 1692 17
+ 1698 1
= 1699 118
imp 1700 77
all 1701
imp 1702 77
imp 91 1703
imp 1697 1704
all 1705
all 1706
spec 127 1013 281
spec 1707 1637 1708
spec 1690 1016 1709
spec 1668 254 1710
s 970
+ 1712 1
= 1713 1586
imp 1714 77
all 1715
imp 1716 77
= 1647 1712
imp 1718 77
all 1719
imp 1720 77
s 984
= 1652 1722
imp 1723 77
all 1724
imp 1725 77
+ 1722 1
= 1727 5
imp 1728 77
all 1729
imp 1730 77
= 1652 5
imp 1732 77
all 1733
imp 1734 77
imp 1731 1735
imp 1726 1736
= 1669 17
imp 1738 77
all 1739
imp 1740 77
= 1669 5
imp 1742 77
all 1743
imp 1744 77
imp 91 1745
imp 1741 1746
all 1747
s 1013
spec 108 1013 281
spec 1748 1749 1750
spec 1737 1637 1751
spec 85 1013 281
mp 1721 1752 1753
* 191 17
+ 1755 110
* 1756 1756
+ 1757 1
= 1758 1586
imp 1759 77
all 1760
imp 1761 77
= 1713 1757
imp 1763 77
all 1764
imp 1765 77
* 219 95
+ 1767 196
* 1768 1768
= 1727 1769
imp 1770 77
all 1771
imp 1772 77
+ 1769 1
= 1774 5
imp 1775 77
all 1776
imp 1777 77
imp 1778 1731
imp 1773 1779
s 1620
+ 1781 1
= 1782 17
imp 1783 77
all 1784
imp 1785 77
= 1782 5
imp 1787 77
all 1788
imp 1789 77
imp 91 1790
imp 1786 1791
all 1792
* 243 5
+ 1794 95
* 1795 1795
spec 108 1749 281
spec 1793 1796 1797
spec 1780 1637 1798
s 131
* 1800 1800
+ 1801 1
= 1802 1757
imp 1803 77
all 1804
imp 1805 77
= 1713 1801
imp 1807 77
all 1808
imp 1809 77
* 153 153
= 1727 1811
imp 1812 77
all 1813
imp 1814 77
+ 1811 1
= 1816 5
imp 1817 77
all 1818
imp 1819 77
imp 1820 1731
imp 1815 1821
s 58
* 1823 1823
spec 1793 1824 1797
spec 1822 1796 1825
spec 185 58 281
mp 1810 1826 1827
+ 1800 1
= 1829 1756
imp 1830 77
all 1831
imp 1832 77
= 154 1768
imp 1834 77
all 1835
imp 1836 77
= 154 5
imp 1838 77
all 1839
imp 1840 77
* 1768 5
= 1816 1842
imp 1843 77
all 1844
imp 1845 77
imp 1841 1846
imp 1837 1847
s 1619
+ 1849 1
* 257 110
+ 1851 221
= 1850 1852
imp 1853 77
all 1854
imp 1855 77
* 1849 17
+ 1857 1
* 1852 5
= 1858 1859
imp 1860 77
all 1861
imp 1862 77
imp 91 1863
imp 1856 1864
all 1865
s 1691
+ 1867 1
= 1868 95
imp 1869 77
all 1870
imp 1871 77
* 1867 17
+ 1873 1
= 1874 131
imp 1875 77
all 1876
imp 1877 77
imp 91 1878
imp 1872 1879
all 1880
all 1881
spec 140 1823 281
spec 1882 1795 1883
spec 1866 1823 1884
spec 1848 1795 1885
mp 1833 1886 281
mp 1833 1887 281
mp 1806 1828 1888
mp 1766 1799 1889
* 1755 110
* 195 1891
+ 1892 191
+ 194 1893
+ 1894 1
= 1895 1586
imp 1896 77
all 1897
imp 1898 77
= 1758 1894
imp 1900 77
all 1901
imp 1902 77
* 1767 196
* 195 1904
+ 1905 219
+ 1597 1906
= 1774 1907
imp 1908 77
all 1909
imp 1910 77
+ 1907 1
= 1912 5
imp 1913 77
all 1914
imp 1915 77
imp 1916 1778
imp 1911 1917
* 1852 1852
+ 1919 1
= 1920 17
imp 1921 77
all 1922
imp 1923 77
= 1920 5
imp 1925 77
all 1926
imp 1927 77
imp 91 1928
imp 1924 1929
all 1930
* 1794 95
* 195 1932
+ 1933 243
+ 245 1934
spec 108 1796 281
spec 1931 1935 1936
spec 1918 1637 1937
= 1796 1935
= 1757 1
imp 1940 1778
spec 93 1796 281
spec 1941 1935 1942
* 5 672
* 5 1944
* 5 671
+ 1946 243
+ 1946 1947
+ 1945 1948
= 1 1894
= 1894 1
+ 1945 1934
* 17 675
* 17 1953
+ 1954 1893
+ 1954 1
= 1955 1956
= 1893 1
+ 1946 1946
+ 1959 243
* 17 674
+ 1961 1961
+ 1962 1
+ 1961 1
+ 1961 1964
= 1963 1965
* 196 219
* 95 1967
+ 1968 5
+ 1969 1
+ 1968 8
= 1970 1971
all 1972
spec 23 1946 281
spec 1973 1946 1974
spec 1966 243 1975
+ 1 191
= 1893 1977
= 1892 1
* 1236 1946
* 1236 1961
= 1981 1
* 39 1946
+ 1983 1983
* 39 1961
+ 1985 1985
= 1986 1
+ 1946 1983
+ 1961 1985
= 1989 1964
spec 44 1946 281
refl 1988
law 1992
subst 1990 1983 1946 1991 1993
+ 1 1985
= 1986 1995
refl 1984
law 1997
subst 1996 1983 1946 1991 1998
subst 1987 1988 1959 1994 1999
spec 1260 1946 1261
subst 1982 1984 1959 2000 2001
* 1236 1932
* 1236 1891
= 2004 1258
= 1891 1
* 1035 95
* 1066 110
= 2008 1
* 243 95
* 5 2010
* 191 110
* 17 2012
= 2013 58
spec 754 95 755
refl 2011
law 2016
subst 2014 2010 671 2015 2017
* 1066 1
* 17 752
= 2019 2020
all 1141
spec 74 5 281
spec 2022 243 2023
spec 2021 95 2024
subst 2009 2011 1946 2018 2025
= 1891 397
= 1755 1
* 17 110
* 110 2029
= 2030 1
* 1037 95
* 2029 1
* 17 385
= 2033 2034
spec 2022 95 2023
spec 2035 95 2036
* 129 110
= 2038 397
spec 398 5 399
refl 1311
law 2041
subst 2039 131 1037 2040 2042
= 1 2038
* 129 1
* 110 58
= 2045 2046
spec 412 5 413
spec 2047 95 2048
subst 2044 1311 1304 2049 2042
subst 2031 1311 2032 2043 2050
subst 2031 2032 1035 2037 2051
* 95 131
* 110 129
= 2054 385
refl 2053
law 2056
subst 2055 131 1037 2040 2057
spec 754 5 755
subst 2028 2053 1304 2058 2059
subst 2028 1304 1035 2052 2060
refl 1932
law 2062
subst 2027 1794 1035 2061 2063
subst 2006 2007 1946 2026 2064
refl 2003
law 2066
subst 2005 1932 1946 2065 2067
* 1 1891
= 1892 2069
refl 1933
law 2071
subst 2070 195 1236 1280 2072
subst 1979 2003 1980 2068 2073
subst 1979 1980 1959 2002 2074
refl 1934
law 2076
subst 1978 1933 1959 2075 2077
subst 1958 1960 1948 1976 2078
refl 1952
law 2080
subst 1957 1934 1948 2079 2081
+ 1 1893
= 1894 2083
= 194 1
* 672 178
* 675 193
= 2087 1
* 5 1946
* 95 2089
* 17 1961
* 110 2091
= 2092 1
* 95 1946
* 5 2094
* 110 1961
* 17 2096
= 2097 58
= 2096 1
* 1037 671
spec 2035 671 2036
* 131 671
* 129 674
= 2103 740
refl 2102
law 2105
subst 2104 131 1037 2040 2106
= 1 2103
spec 2047 671 2048
subst 2108 2102 2094 2109 2106
subst 2099 2102 2100 2107 2110
subst 2099 2100 1944 2101 2111
refl 2095
law 2113
subst 2098 2094 1944 2112 2114
* 1037 1946
spec 2035 1946 2036
* 131 1946
* 129 1961
* 1 1961
= 2119 2120
refl 2118
law 2122
subst 2121 131 1037 2040 2123
= 1 2119
spec 2047 1946 2048
subst 2125 2118 2090 2126 2123
subst 2093 2118 2116 2124 2127
subst 2093 2116 2095 2117 2128
subst 2093 2095 1945 2115 2129
* 671 178
* 95 2131
* 674 193
* 110 2133
= 2134 385
= 2133 1
* 95 1036
* 110 1067
= 2138 1
* 95 1035
* 5 2140
* 110 1066
* 17 2142
= 2143 58
= 2142 1
* 1037 243
spec 2035 243 2036
* 131 243
* 129 191
= 2149 722
refl 2148
law 2151
subst 2150 131 1037 2040 2152
= 1 2149
spec 2047 243 2048
subst 2154 2148 2140 2155 2152
subst 2145 2148 2146 2153 2156
subst 2145 2146 1946 2147 2157
refl 2141
law 2159
subst 2144 2140 1946 2158 2160
* 1037 1035
spec 2035 1035 2036
* 131 1035
* 129 1066
* 1 1066
= 2165 2166
refl 2164
law 2168
subst 2167 131 1037 2040 2169
= 1 2165
spec 2047 1035 2048
subst 2171 2164 2137 2172 2169
subst 2139 2164 2162 2170 2173
subst 2139 2162 2141 2163 2174
subst 2139 2141 2089 2161 2175
* 95 1374
* 191 193
* 110 2178
= 2179 385
= 2178 1
* 17 2029
* 110 2182
= 2183 1
* 17 2030
= 2185 58
refl 1305
law 2187
subst 2186 1304 1035 2052 2188
spec 2035 1037 2036
* 129 2029
* 1 2029
= 2191 2192
refl 1385
law 2194
subst 2193 131 1037 2040 2195
= 1 2191
spec 2047 1037 2048
subst 2197 1385 1382 2198 2195
subst 2184 1385 1300 2196 2199
subst 2184 1300 1305 2190 2200
subst 2184 1305 1036 2189 2201
* 110 193
* 110 2203
= 2204 385
= 2203 1
* 17 129
= 2207 58
refl 1118
law 2209
subst 2208 131 1037 2040 2210
* 1037 5
spec 2035 5 2036
* 129 17
= 2214 1023
refl 1133
law 2216
subst 2215 131 1037 2040 2217
= 1 2214
spec 2047 5 2048
subst 2219 1133 1110 2220 2217
subst 2206 1133 2212 2218 2221
subst 2206 2212 1118 2213 2222
subst 2206 1118 1038 2211 2223
refl 1398
law 2225
subst 2205 1110 1038 2224 2226
spec 754 178 755
subst 2181 1398 1382 2227 2228
subst 2181 1382 1036 2202 2229
refl 2177
law 2231
subst 2180 1374 1036 2230 2232
spec 802 178 803
subst 2136 2177 2137 2233 2234
subst 2136 2137 2089 2176 2235
refl 2132
law 2237
subst 2135 2131 2089 2236 2238
spec 812 178 813
subst 2088 2132 2090 2239 2240
subst 2088 2090 1945 2130 2241
= 194 1025
refl 245
law 2244
subst 2243 244 672 756 2245
subst 2085 2086 1945 2242 2246
refl 1935
law 2248
subst 2084 245 1945 2247 2249
subst 1951 1952 1949 2082 2250
subst 1950 1935 1949 2251 2249
+ 1035 95
* 2253 2253
+ 1066 110
* 2255 2255
= 2256 1
+ 1945 1946
+ 2258 1947
+ 1954 1961
+ 2260 1
+ 1954 1964
= 2261 2262
* 196 1967
* 95 2264
* 95 2265
+ 2266 5
+ 2267 1
+ 2266 8
= 2268 2269
all 2270
spec 23 1945 281
spec 2271 1946 2272
spec 2263 1947 2273
* 1035 2253
* 95 2253
+ 2275 2276
* 1066 2255
* 110 2255
+ 2278 2279
= 2280 1
+ 2258 2276
+ 2260 2279
= 2283 2261
= 2279 1
+ 2140 243
+ 2142 191
= 2287 1977
refl 2286
law 2289
subst 2288 2140 1946 2158 2290
+ 1066 1
* 110 2292
+ 2142 385
= 2293 2294
* 196 8
+ 408 596
= 2296 2297
all 2298
spec 62 95 281
spec 2299 1035 2300
spec 2295 95 2301
subst 2285 2286 1947 2291 2302
refl 2282
law 2304
subst 2284 2276 1947 2303 2305
+ 1 2279
= 2280 2307
= 2278 1
* 1035 1035
+ 2310 2007
* 1066 1066
+ 2312 2008
= 2313 1
+ 1945 2007
+ 1954 2008
= 2316 1956
refl 2315
law 2318
subst 2317 2007 1946 2026 2319
+ 1 2008
= 2313 2321
= 2312 1
* 243 1035
* 5 2324
* 191 1066
* 17 2326
= 2327 58
= 2326 1
* 95 2140
* 110 2142
= 2331 385
refl 2330
law 2333
subst 2332 2140 1946 2158 2334
spec 754 1035 755
subst 2329 2330 2094 2335 2336
subst 2329 2094 1944 2112 2337
refl 2325
law 2339
subst 2328 2324 1944 2338 2340
spec 2021 1035 2024
subst 2323 2325 1945 2341 2342
refl 2311
law 2344
subst 2322 2310 1945 2343 2345
subst 2314 2315 2258 2320 2346
* 1066 2292
+ 2312 2019
= 2348 2349
* 95 219
* 2351 8
* 2351 5
* 2351 1
+ 2353 2354
= 2352 2355
all 2356
spec 62 1035 281
spec 2357 1035 2358
spec 2350 95 2359
subst 2309 2311 2258 2347 2360
refl 2277
law 2362
subst 2308 2275 2258 2361 2363
subst 2281 2282 2259 2306 2364
* 2255 1
+ 2019 385
= 2366 2367
+ 2351 5
* 2369 1
+ 2354 47
= 2370 2371
all 2372
spec 68 1035 281
spec 2373 95 2374
spec 2368 2253 2375
subst 2257 2277 2259 2365 2376
subst 2257 2259 1949 2274 2377
* 2253 1795
* 2255 1756
= 2380 2366
+ 1 110
= 1756 2382
refl 1795
law 2384
subst 2383 1794 1035 2061 2385
refl 2379
law 2387
subst 2381 1795 2253 2386 2388
* 1 1756
= 1757 2390
refl 1796
law 2392
subst 2391 1795 2253 2386 2393
subst 1940 2379 2254 2389 2394
subst 1940 2254 1949 2378 2395
subst 1940 1949 1935 2252 2396
mp 1939 1943 2397
mp 1903 1938 2398
+ 1586 1
= 2400 1586
imp 2401 77
all 2402
imp 2403 77
= 1912 1603
imp 2405 77
all 2406
imp 2407 77
+ 1603 1
= 2409 5
imp 2410 77
all 2411
imp 2412 77
imp 2413 1916
imp 2408 2414
* 1851 221
* 195 2416
+ 2417 257
+ 1670 2418
+ 2419 1
= 2420 17
imp 2421 77
all 2422
imp 2423 77
= 2420 5
imp 2425 77
all 2426
imp 2427 77
imp 91 2428
imp 2424 2429
all 2430
spec 108 1935 281
spec 2431 1637 2432
spec 2415 1637 2433
+ 1893 1
= 2435 201
imp 2436 77
all 2437
imp 2438 77
+ 194 1
= 2440 194
imp 2441 77
all 2442
imp 2443 77
+ 1597 1
= 2445 1597
imp 2446 77
all 2447
imp 2448 77
+ 1906 1
= 2450 5
imp 2451 77
all 2452
imp 2453 77
+ 1597 5
= 1912 2455
imp 2456 77
all 2457
imp 2458 77
imp 2454 2459
imp 2449 2460
+ 1670 1
= 2462 1670
imp 2463 77
all 2464
imp 2465 77
+ 1670 17
+ 2467 1
+ 1670 5
= 2468 2469
imp 2470 77
all 2471
imp 2472 77
imp 91 2473
imp 2466 2474
all 2475
* 926 219
+ 2477 1
= 2478 95
imp 2479 77
all 2480
imp 2481 77
+ 2477 17
+ 2483 1
= 2484 118
imp 2485 77
all 2486
imp 2487 77
imp 91 2488
imp 2482 2489
all 2490
all 2491
spec 127 245 281
spec 2492 245 2493
spec 2476 1934 2494
spec 2461 250 2495
spec 80 245 281
mp 2444 2496 2497
+ 191 1
= 2499 191
imp 2500 77
all 2501
imp 2502 77
+ 1892 1
= 2504 200
imp 2505 77
all 2506
imp 2507 77
+ 1905 1
= 2509 1601
imp 2510 77
all 2511
imp 2512 77
+ 219 1
= 2514 5
imp 2515 77
all 2516
imp 2517 77
+ 1601 5
= 2450 2519
imp 2520 77
all 2521
imp 2522 77
imp 2518 2523
imp 2513 2524
+ 2417 1
= 2526 1674
imp 2527 77
all 2528
imp 2529 77
+ 2417 17
+ 2531 1
+ 1674 5
= 2532 2533
imp 2534 77
all 2535
imp 2536 77
imp 91 2537
imp 2530 2538
all 2539
* 925 196
* 2541 259
* 195 2542
+ 2543 1
= 2544 95
imp 2545 77
all 2546
imp 2547 77
+ 2543 17
+ 2549 1
= 2550 118
imp 2551 77
all 2552
imp 2553 77
imp 91 2554
imp 2548 2555
all 2556
all 2557
spec 127 1933 281
spec 2558 249 2559
spec 2540 243 2560
spec 2525 243 2561
* 195 2012
* 17 2563
+ 2564 1
= 2565 200
imp 2566 77
all 2567
imp 2568 77
= 2504 2564
imp 2570 77
all 2571
imp 2572 77
* 219 196
* 195 2574
* 95 2575
= 2509 2576
imp 2577 77
all 2578
imp 2579 77
+ 2576 1
= 2581 5
imp 2582 77
all 2583
imp 2584 77
= 2509 5
imp 2586 77
all 2587
imp 2588 77
imp 2585 2589
imp 2580 2590
= 2526 17
imp 2592 77
all 2593
imp 2594 77
= 2526 5
imp 2596 77
all 2597
imp 2598 77
imp 91 2599
imp 2595 2600
all 2601
* 195 2010
* 5 2603
spec 108 1933 281
spec 2602 2604 2605
spec 2591 249 2606
= 1933 2604
imp 1979 2589
spec 93 1933 281
spec 2609 2604 2610
= 1 2564
= 2564 1
+ 671 671
* 5 2614
+ 674 1
* 17 2616
+ 1961 58
= 2617 2618
* 95 8
+ 131 391
= 2620 2621
all 2622
spec 62 5 281
spec 2623 671 2624
spec 2619 671 2625
= 2564 58
= 2563 1
* 1236 671
* 1236 674
= 2630 1
* 39 671
+ 2632 2632
* 39 674
+ 2634 2634
= 2635 1
+ 671 2632
+ 674 2634
= 2638 2616
spec 44 671 281
refl 2637
law 2641
subst 2639 2632 671 2640 2642
+ 1 2634
= 2635 2644
refl 2633
law 2646
subst 2645 2632 671 2640 2647
subst 2636 2637 2614 2643 2648
spec 1260 671 1261
subst 2631 2633 2614 2649 2650
* 1236 2010
* 1236 2012
= 2653 1258
refl 2652
law 2655
subst 2654 2010 671 2015 2656
* 1 2012
= 2563 2658
refl 2603
law 2660
subst 2659 195 1236 1280 2661
subst 2628 2652 2629 2657 2662
subst 2628 2629 2614 2651 2663
refl 2604
law 2665
subst 2627 2603 2614 2664 2666
subst 2613 2615 1959 2626 2667
subst 2612 2604 1959 2668 2666
subst 1979 1959 2604 2669 2075
mp 2608 2611 2670
mp 2573 2607 2671
* 408 2563
+ 2673 1
= 2674 200
imp 2675 77
all 2676
imp 2677 77
= 2565 2673
imp 2679 77
all 2680
imp 2681 77
* 221 17
* 2683 2575
= 2581 2684
imp 2685 77
all 2686
imp 2687 77
+ 2684 1
= 2689 5
imp 2690 77
all 2691
imp 2692 77
imp 2693 2585
imp 2688 2694
* 257 221
* 195 2696
* 110 2697
+ 2698 1
= 2699 17
imp 2700 77
all 2701
imp 2702 77
= 2699 5
imp 2704 77
all 2705
imp 2706 77
imp 91 2707
imp 2703 2708
all 2709
* 385 2603
spec 108 2604 281
spec 2710 2711 2712
spec 2695 249 2713
+ 2563 1
= 2715 2563
imp 2716 77
all 2717
imp 2718 77
= 25 408
imp 2720 77
all 2721
imp 2722 77
= 96 2683
imp 2724 77
all 2725
imp 2726 77
+ 2575 1
= 2728 5
imp 2729 77
all 2730
imp 2731 77
* 2683 5
= 2581 2733
imp 2734 77
all 2735
imp 2736 77
imp 2732 2737
imp 2727 2738
* 259 95
= 111 2740
imp 2741 77
all 2742
imp 2743 77
* 2740 5
= 130 2745
imp 2746 77
all 2747
imp 2748 77
imp 91 2749
imp 2744 2750
all 2751
+ 196 1
= 2753 95
imp 2754 77
all 2755
imp 2756 77
* 196 17
+ 2758 1
= 2759 131
imp 2760 77
all 2761
imp 2762 77
imp 91 2763
imp 2757 2764
all 2765
all 2766
spec 140 5 281
spec 2767 385 2768
spec 2752 2603 2769
spec 2739 2603 2770
mp 2723 2771 281
spec 80 2603 281
mp 2719 2772 2773
mp 2682 2714 2774
= 2711 249
= 2673 1
imp 2777 2693
spec 93 2711 281
spec 2778 249 2779
+ 368 368
= 1 200
= 200 1
* 1236 368
* 1236 371
= 2785 1
* 39 368
+ 2787 2787
* 39 371
+ 2789 2789
= 2790 1
+ 368 2787
+ 371 2789
+ 371 1
= 2793 2794
spec 44 368 281
refl 2792
law 2797
subst 2795 2787 368 2796 2798
+ 1 2789
= 2790 2800
refl 2788
law 2802
subst 2801 2787 368 2796 2803
subst 2791 2792 2781 2799 2804
spec 1260 368 1261
subst 2786 2788 2781 2805 2806
* 1236 248
* 1236 199
= 2809 1258
= 199 1
* 443 95
* 446 110
= 2813 1
* 322 95
* 1 2815
* 332 110
* 5 2817
= 2818 47
= 2817 1
* 95 697
* 331 110
* 110 2822
= 2823 385
= 2822 1
subst 2825 689 322 696 698
refl 2821
law 2827
subst 2824 697 322 2826 2828
spec 643 95 644
subst 2820 2821 323 2829 2830
refl 2816
law 2832
subst 2819 2815 323 2831 2833
* 446 1
* 5 641
= 2835 2836
spec 73 322 388
spec 2837 95 2838
subst 2814 2816 368 2834 2839
= 199 397
= 198 1
* 322 1
* 332 5
= 2844 1
* 321 1
* 95 2846
* 331 5
* 110 2848
= 2849 385
= 2848 1
* 95 385
* 110 408
= 2853 385
refl 2852
law 2855
subst 2854 385 397 599 2856
spec 633 1 634
subst 2851 2852 551 2857 2858
subst 2851 551 494 570 2859
refl 2847
law 2861
subst 2850 2846 494 2860 2862
spec 643 1 644
subst 2845 2847 501 2863 2864
subst 2845 501 443 520 2865
= 198 52
refl 247
law 2868
subst 2867 246 322 714 2869
subst 2842 2843 443 2866 2870
refl 248
law 2872
subst 2841 247 443 2871 2873
subst 2811 2812 368 2840 2874
refl 2808
law 2876
subst 2810 248 368 2875 2877
* 1 199
= 200 2879
refl 249
law 2881
subst 2880 195 1236 1280 2882
subst 2783 2808 2784 2878 2883
subst 2783 2784 2781 2807 2884
subst 2782 249 2781 2885 2882
* 397 2614
+ 674 674
* 547 2888
= 2889 1
* 397 671
+ 2891 2891
* 547 674
+ 2893 2893
= 2894 1
+ 368 2891
+ 371 2893
= 2897 2794
= 2893 1
* 1 678
* 5 680
= 2901 47
refl 2900
law 2903
subst 2902 678 323 732 2904
spec 606 671 607
subst 2899 2900 368 2905 2906
refl 2896
law 2908
subst 2898 2891 368 2907 2909
+ 1 2893
= 2894 2911
refl 2892
law 2913
subst 2912 2891 368 2907 2914
subst 2895 2896 2781 2910 2915
* 547 2616
+ 2893 604
= 2917 2918
* 17 221
* 2920 8
* 2920 5
* 2920 1
+ 2922 2923
= 2921 2924
all 2925
spec 62 397 281
spec 2926 671 2927
spec 2919 671 2928
subst 2890 2892 2781 2916 2929
* 397 2603
* 547 2563
= 2932 604
refl 2931
law 2934
subst 2933 2603 2614 2664 2935
* 1 2563
= 2673 2937
refl 2711
law 2939
subst 2938 385 397 599 2940
subst 2777 2931 2887 2936 2941
subst 2777 2887 2781 2930 2942
subst 2777 2781 249 2886 2943
mp 2776 2780 2944
mp 2678 2775 2945
mp 2569 2672 2946
mp 2508 2562 2947
spec 80 243 281
mp 2503 2948 2949
mp 2439 2498 2950
mp 1899 2434 2951
= 1637 1637
= 1586 1
imp 2954 2413
spec 93 1637 281
spec 2955 1637 2956
refl 1637
law 2958
mp 2953 2957 2959
mp 2404 2952 2960
mp 1899 2399 2961
mp 1762 1890 2962
mp 1717 1754 2963
mp 1651 1711 2964
+ 972 1
= 2966 203
imp 2967 77
all 2968
imp 2969 77
+ 986 1
= 2971 1605
imp 2972 77
all 2973
imp 2974 77
* 1605 5
= 1657 2976
imp 2977 77
all 2978
imp 2979 77
imp 895 2980
imp 2975 2981
+ 1622 1
* 195 1671
+ 2984 39
= 2983 2985
imp 2986 77
all 2987
imp 2988 77
* 1622 17
+ 2990 1
* 2985 5
= 2991 2992
imp 2993 77
all 2994
imp 2995 77
imp 91 2996
imp 2989 2997
all 2998
* 195 221
+ 3000 39
+ 3001 1
= 3002 95
imp 3003 77
all 3004
imp 3005 77
* 3001 17
+ 3007 1
= 3008 131
imp 3009 77
all 3010
imp 3011 77
imp 91 3012
imp 3006 3013
all 3014
all 3015
spec 140 1015 281
spec 3016 252 3017
spec 2999 253 3018
spec 2982 253 3019
= 148 39
imp 3021 77
all 3022
imp 3023 77
+ 971 1
= 3025 202
imp 3026 77
all 3027
imp 3028 77
+ 985 1
= 3030 1604
imp 3031 77
all 3032
imp 3033 77
+ 1604 5
= 2971 3035
imp 3036 77
all 3037
imp 3038 77
imp 169 3039
imp 3034 3040
+ 1621 1
= 3042 2984
imp 3043 77
all 3044
imp 3045 77
+ 1621 17
+ 3047 1
+ 2984 5
= 3048 3049
imp 3050 77
all 3051
imp 3052 77
imp 91 3053
imp 3046 3054
all 3055
+ 3000 1
= 3057 95
imp 3058 77
all 3059
imp 3060 77
+ 3000 17
+ 3062 1
= 3063 118
imp 3064 77
all 3065
imp 3066 77
imp 91 3067
imp 3061 3068
all 3069
all 3070
spec 127 1014 281
spec 3071 251 3072
spec 3056 39 3073
spec 3041 39 3074
= 96 197
imp 3076 77
all 3077
imp 3078 77
+ 195 1
= 3080 195
imp 3081 77
all 3082
imp 3083 77
= 111 5
imp 3085 77
all 3086
imp 3087 77
* 195 5
= 3030 3089
imp 3090 77
all 3091
imp 3092 77
imp 3088 3093
imp 3084 3094
+ 1014 1
= 3096 3089
imp 3097 77
all 3098
imp 3099 77
imp 91 3100
imp 3084 3101
all 3102
= 3080 95
imp 3104 77
all 3105
imp 3106 77
= 3096 131
imp 3108 77
all 3109
imp 3110 77
imp 91 3111
imp 3107 3112
all 3113
all 3114
spec 140 195 281
spec 3115 195 3116
spec 3103 17 3117
spec 3095 246 3118
spec 80 195 281
mp 3084 3119 3120
mp 3079 3121 281
mp 3029 3075 3122
spec 80 39 281
mp 3024 3123 3124
mp 2970 3020 3125
mp 870 3126 956
mp 1646 2965 3127
mp 1596 1641 3128
= 1638 256
= 1587 1
imp 3131 1616
spec 93 1638 281
spec 3132 256 3133
+ 1945 243
+ 368 3135
+ 368 3136
+ 444 3137
+ 444 3138
+ 253 3139
= 1 206
= 206 1
+ 368 243
+ 368 3143
+ 444 3144
+ 444 3145
+ 253 3146
+ 1945 3147
+ 371 191
+ 371 3149
+ 447 3150
+ 447 3151
+ 178 3152
+ 1954 3153
= 3154 1
+ 1945 3146
+ 253 3156
+ 1954 3152
+ 178 3158
= 3159 866
= 3158 1
+ 1945 3145
+ 444 3162
+ 1954 3151
+ 447 3164
+ 447 1
= 3165 3166
= 3164 1
+ 1945 3144
+ 444 3169
+ 1954 3150
+ 447 3171
= 3172 3166
= 3171 1
+ 1945 3143
+ 368 3175
+ 1954 3149
+ 371 3177
= 3178 2794
+ 1954 2794
+ 371 1956
= 3180 3181
+ 2266 1
+ 5 3183
= 2269 3184
all 3185
spec 34 1945 281
spec 3186 368 3187
spec 3182 243 3188
refl 3176
law 3190
subst 3179 3175 3136 3189 3191
spec 3182 3143 3188
subst 3174 3176 3137 3192 3193
refl 3170
law 3195
subst 3173 3169 3137 3194 3196
+ 1954 3166
+ 447 1956
= 3198 3199
spec 3186 444 3187
spec 3200 3144 3201
subst 3168 3170 3138 3197 3202
refl 3163
law 3204
subst 3167 3162 3138 3203 3205
spec 3200 3145 3201
subst 3161 3163 3139 3206 3207
refl 3157
law 3209
subst 3160 3156 3139 3208 3210
+ 1954 866
+ 178 1956
= 3212 3213
spec 3186 253 3187
spec 3214 3146 3215
subst 3155 3157 3140 3211 3216
+ 1945 255
+ 1954 205
= 3219 1956
= 205 1
+ 444 444
+ 253 3222
+ 3144 3223
+ 447 447
+ 178 3225
+ 3150 3226
= 3227 1
+ 444 3143
+ 444 3229
+ 253 3230
+ 368 3231
+ 447 3149
+ 447 3233
+ 178 3234
+ 371 3235
= 3236 1
+ 368 3230
+ 253 3238
+ 371 3234
+ 178 3240
= 3241 866
= 3240 1
+ 368 3229
+ 444 3244
+ 371 3233
+ 447 3246
= 3247 3166
+ 371 3166
+ 447 2794
= 3249 3250
* 196 221
* 196 3252
* 196 3253
* 17 3254
+ 3255 8
+ 3255 1
+ 5 3257
= 3256 3258
all 3259
spec 34 368 281
spec 3260 444 3261
spec 3251 3143 3262
refl 3245
law 3264
subst 3248 3244 3145 3263 3265
spec 3251 3229 3262
subst 3243 3245 3146 3266 3267
refl 3239
law 3269
subst 3242 3238 3146 3268 3270
+ 371 866
+ 178 2794
= 3272 3273
spec 3260 253 3261
spec 3274 3230 3275
subst 3237 3239 3147 3271 3276
+ 3143 3223
+ 368 3278
+ 3149 3226
+ 371 3280
= 3281 2794
= 3280 1
+ 444 243
+ 444 3284
+ 253 3285
+ 368 3286
+ 447 191
+ 447 3288
+ 178 3289
+ 371 3290
= 3291 1
+ 368 3285
+ 253 3293
+ 371 3289
+ 178 3295
= 3296 866
= 3295 1
+ 368 3284
+ 444 3299
+ 371 3288
+ 447 3301
= 3302 3166
spec 3251 243 3262
refl 3300
law 3305
subst 3303 3299 3229 3304 3306
spec 3251 3284 3262
subst 3298 3300 3230 3307 3308
refl 3294
law 3310
subst 3297 3293 3230 3309 3311
spec 3274 3285 3275
subst 3292 3294 3231 3312 3313
+ 243 3223
+ 368 3315
+ 191 3226
+ 371 3317
= 3318 2794
= 3317 1
+ 243 3222
+ 253 3321
+ 191 3225
+ 178 3323
= 3324 866
= 3323 1
+ 243 444
+ 444 3327
+ 191 447
+ 447 3329
= 3330 3166
= 2499 1977
spec 15 243 281
spec 3332 444 3333
refl 3328
law 3335
subst 3331 3327 3284 3334 3336
+ 191 3166
+ 447 2499
= 3338 3339
+ 219 8
+ 5 2514
= 3341 3342
all 3343
spec 34 243 281
spec 3344 444 3345
spec 3340 444 3346
subst 3326 3328 3285 3337 3347
refl 3322
law 3349
subst 3325 3321 3285 3348 3350
+ 191 866
+ 178 2499
= 3352 3353
spec 3344 253 3345
spec 3354 3222 3355
subst 3320 3322 3286 3351 3356
refl 3316
law 3358
subst 3319 3315 3286 3357 3359
+ 3149 1
+ 371 2499
= 3361 3362
+ 3255 5
+ 3364 1
= 3365 3256
all 3366
spec 23 368 281
spec 3367 243 3368
spec 3363 3223 3369
subst 3283 3316 3287 3360 3370
subst 3283 3287 3231 3314 3371
refl 3279
law 3373
subst 3282 3278 3231 3372 3374
+ 3150 1
+ 371 3361
= 3376 3377
spec 3367 3143 3368
spec 3378 3223 3379
subst 3228 3279 3232 3375 3380
subst 3228 3232 3147 3277 3381
+ 3144 254
+ 3150 204
= 3384 3376
= 204 1
+ 322 322
+ 39 3387
* 3388 253
+ 332 332
+ 39 3390
* 3391 178
= 3392 1
* 3387 253
+ 1097 3394
* 3390 178
+ 1100 3396
= 3397 1
+ 253 3394
+ 178 3396
= 3400 866
= 3396 1
+ 488 488
+ 490 490
= 3404 1
+ 444 488
+ 447 490
= 3407 3166
refl 3406
law 3409
subst 3408 488 444 647 3410
+ 1 490
= 3404 3412
refl 3403
law 3414
subst 3413 488 444 647 3415
subst 3405 3406 3222 3411 3416
* 3390 1
+ 641 641
= 3418 3419
+ 3253 5
* 3421 1
* 3253 1
+ 3423 47
= 3422 3424
all 3425
spec 68 322 281
spec 3426 322 3427
spec 3420 253 3428
subst 3402 3403 3222 3417 3429
refl 3399
law 3431
subst 3401 3394 3222 3430 3432
+ 1 3396
= 3397 3434
refl 3395
law 3436
subst 3435 1097 253 1176 3437
subst 3398 3399 3223 3433 3438
* 3391 1
+ 43 3418
= 3440 3441
spec 1188 3387 1189
spec 3442 253 3443
subst 3393 3395 3223 3439 3444
= 204 668
= 203 1
+ 3387 39
+ 3390 39
= 3449 1
+ 39 322
+ 322 3451
+ 332 148
+ 332 1
+ 39 3454
= 3453 3455
+ 3253 8
+ 3253 1
+ 5 3458
= 3457 3459
all 3460
spec 34 322 281
spec 3461 39 3462
spec 3456 322 3463
+ 322 39
+ 322 3465
+ 332 39
+ 332 3467
= 3468 3454
+ 1 332
= 3454 3470
spec 15 322 281
spec 3471 39 3472
refl 3466
law 3474
subst 3469 3465 3451 3473 3475
+ 3390 1
+ 332 3454
= 3477 3478
+ 3421 1
= 3480 3457
all 3481
spec 23 322 281
spec 3482 322 3483
spec 3479 39 3484
subst 3450 3466 3452 3476 3485
subst 3450 3452 3388 3464 3486
= 203 1233
= 202 1
* 1236 322
* 1236 332
= 3491 1
* 39 322
+ 3493 3493
* 39 332
+ 3495 3495
= 3496 1
+ 322 3493
+ 332 3495
= 3499 3454
spec 44 322 281
refl 3498
law 3502
subst 3500 3493 322 3501 3503
+ 1 3495
= 3496 3505
refl 3494
law 3507
subst 3506 3493 322 3501 3508
subst 3497 3498 3387 3504 3509
spec 1260 322 1261
subst 3492 3494 3387 3510 3511
* 1236 246
* 1236 197
= 3514 1258
refl 3513
law 3516
subst 3515 246 322 714 3517
* 1 197
= 202 3519
refl 251
law 3521
subst 3520 195 1236 1280 3522
subst 3489 3513 3490 3518 3523
subst 3489 3490 3387 3512 3524
refl 252
law 3526
subst 3488 251 3387 3525 3527
subst 3447 3448 3388 3487 3528
refl 254
law 3530
subst 3446 252 3388 3529 3531
subst 3386 3389 3223 3445 3532
refl 3383
law 3534
subst 3385 254 3223 3533 3535
+ 1 204
= 205 3537
= 201 1
+ 2781 243
+ 371 371
+ 3541 1
+ 371 2794
= 3542 3543
spec 3367 368 3368
spec 3544 243 3545
= 201 1977
refl 250
law 3548
subst 3547 249 2781 2885 3549
subst 3539 3540 3144 3546 3550
refl 255
law 3552
subst 3538 250 3144 3551 3553
subst 3221 3383 3224 3536 3554
subst 3221 3224 3147 3382 3555
refl 3218
law 3557
subst 3220 255 3147 3556 3558
+ 1 205
= 206 3560
refl 256
law 3562
subst 3561 245 1945 2247 3563
subst 3142 3218 3148 3559 3564
subst 3142 3148 3140 3217 3565
subst 3141 256 3140 3566 3563
+ 3137 3223
+ 1954 191
+ 371 3569
+ 371 3570
+ 3571 3226
= 3572 1
+ 444 3136
+ 444 3574
+ 253 3575
+ 368 3576
+ 447 3570
+ 447 3578
+ 178 3579
+ 371 3580
= 3581 1
+ 368 3575
+ 253 3583
+ 371 3579
+ 178 3585
= 3586 866
= 3585 1
+ 368 3574
+ 444 3589
+ 371 3578
+ 447 3591
= 3592 3166
spec 3251 3136 3262
refl 3590
law 3595
subst 3593 3589 3138 3594 3596
spec 3251 3574 3262
subst 3588 3590 3139 3597 3598
refl 3584
law 3600
subst 3587 3583 3139 3599 3601
spec 3274 3575 3275
subst 3582 3584 3140 3602 3603
+ 3136 3223
+ 368 3605
+ 3570 3226
+ 371 3607
= 3608 2794
= 3607 1
+ 444 3135
+ 444 3611
+ 253 3612
+ 368 3613
+ 447 3569
+ 447 3615
+ 178 3616
+ 371 3617
= 3618 1
+ 368 3612
+ 253 3620
+ 371 3616
+ 178 3622
= 3623 866
= 3622 1
+ 368 3611
+ 444 3626
+ 371 3615
+ 447 3628
= 3629 3166
spec 3251 3135 3262
refl 3627
law 3632
subst 3630 3626 3574 3631 3633
spec 3251 3611 3262
subst 3625 3627 3575 3634 3635
refl 3621
law 3637
subst 3624 3620 3575 3636 3638
spec 3274 3612 3275
subst 3619 3621 3576 3639 3640
+ 3135 3223
+ 368 3642
+ 3569 3226
+ 371 3644
= 3645 2794
= 3644 1
+ 1945 3286
+ 1954 3290
= 3649 1
+ 1945 3285
+ 253 3651
+ 1954 3289
+ 178 3653
= 3654 866
= 3653 1
+ 1945 3284
+ 444 3657
+ 1954 3288
+ 447 3659
= 3660 3166
spec 3200 243 3201
refl 3658
law 3663
subst 3661 3657 3611 3662 3664
spec 3200 3284 3201
subst 3656 3658 3612 3665 3666
refl 3652
law 3668
subst 3655 3651 3612 3667 3669
spec 3214 3285 3215
subst 3650 3652 3613 3670 3671
+ 1945 3315
+ 1954 3317
= 3674 1956
refl 3673
law 3676
subst 3675 3315 3286 3357 3677
+ 3569 1
+ 1954 2499
= 3679 3680
spec 2271 243 2272
spec 3681 3223 3682
subst 3647 3673 3648 3678 3683
subst 3647 3648 3613 3672 3684
refl 3643
law 3686
subst 3646 3642 3613 3685 3687
+ 3570 1
+ 371 3679
= 3689 3690
spec 3367 3135 3368
spec 3691 3223 3692
subst 3610 3643 3614 3688 3693
subst 3610 3614 3576 3641 3694
refl 3606
law 3696
subst 3609 3605 3576 3695 3697
+ 3571 1
+ 371 3689
= 3699 3700
spec 3367 3136 3368
spec 3701 3223 3702
subst 3573 3606 3577 3698 3703
subst 3573 3577 3140 3604 3704
+ 3137 254
+ 3571 204
= 3707 3699
refl 3706
law 3709
subst 3708 254 3223 3533 3710
= 1587 3537
+ 1945 250
+ 1954 201
= 3714 1956
refl 3713
law 3716
subst 3715 250 3144 3551 3717
+ 1 201
= 1586 3719
subst 3720 245 1945 2247 2959
subst 2954 3713 3169 3718 3721
subst 2954 3169 3137 3194 3722
refl 1638
law 3724
subst 3712 1637 3137 3723 3725
subst 3131 3706 3568 3711 3726
subst 3131 3568 3140 3705 3727
subst 3131 3140 256 3567 3728
mp 3130 3134 3729
mp 1592 3129 3730
mp 979 1585 3731
mp 210 969 3732
intro 3733
intro 3734
intro 3735
intro 3736
intro 3737
gen 3738
gen 3739
gen 3740
gen 3741
gen 3742
intro 3743
s 253
+ 1 1
+ 3745 3746
* 350 350
= 3747 3748
spec 183 3746 281
+ 5 5
+ 179 3751
= 3752 1
+ 1 253
+ 1 3754
+ 39 3755
= 1 181
= 181 1
* 148 148
* 1184 1184
= 3760 1
+ 148 3754
spec 1467 1 1468
spec 1466 3754 3763
* 1 148
+ 1525 3765
* 39 1184
* 5 1184
+ 3767 3768
= 3769 1
+ 148 3765
+ 1184 3768
= 3772 1464
= 3768 1
+ 40 253
* 5 39
+ 3776 178
+ 1 178
= 3777 3778
spec 41 1 281
refl 3775
law 3781
subst 3779 40 1 3780 3782
* 5 148
+ 3776 47
= 3784 3785
spec 62 1 281
spec 61 39 3787
spec 3786 1 3788
subst 3774 3775 3754 3783 3789
refl 3771
law 3791
subst 3773 3765 3754 3790 3792
+ 1 3768
= 3769 3794
= 3767 1
+ 1509 1529
= 3797 1
+ 39 43
+ 39 1529
= 3800 148
spec 44 1 281
refl 3799
law 3803
subst 3801 43 1 3802 3804
+ 1 1529
= 3797 3806
refl 1526
law 3808
subst 3807 1509 39 1520 3809
subst 3798 3799 148 3805 3810
spec 1527 1 1534
subst 3796 1526 148 3811 3812
refl 3766
law 3814
subst 3795 1525 148 3813 3815
subst 3770 3771 3762 3793 3816
spec 1188 1 1189
spec 1187 148 3818
subst 3761 3766 3762 3817 3819
subst 3761 3762 3756 3764 3820
* 148 350
* 1184 6
= 3823 1185
= 6 1
spec 15 1 281
spec 14 39 3826
+ 5 39
= 1 3828
= 3828 1
+ 1 0
s 3831
+ 5 0
s 3833
= 3834 350
add0 1
law 3836
refl 3832
law 3838
subst 3835 3831 1 3837 3839
addS 1 0
law 3841
subst 3830 3832 350 3840 3842
refl 1233
law 3844
subst 3829 1233 350 3843 3845
subst 3825 1233 148 3827 3846
refl 3822
law 3848
subst 3824 350 148 3847 3849
* 1 6
= 181 3851
refl 3748
law 3853
subst 3852 350 148 3847 3854
subst 3758 3822 3759 3850 3855
subst 3758 3759 3756 3821 3856
subst 3757 3748 3756 3857 3854
+ 39 253
+ 3859 3746
+ 39 178
+ 3861 3751
= 3862 1
+ 253 3746
+ 39 3864
+ 178 3751
+ 39 3866
= 3867 148
= 3866 1
+ 253 1
+ 1 3870
+ 178 5
+ 5 3872
= 3873 8
= 866 3778
spec 15 253 281
spec 3875 1 3876
refl 3871
law 3878
subst 3874 3870 3754 3877 3879
+ 178 8
+ 5 866
= 3881 3882
+ 193 8
+ 5 891
= 3884 3885
all 3886
spec 34 253 281
spec 3887 1 3888
spec 3883 1 3889
subst 3869 3871 3755 3880 3890
refl 3865
law 3892
subst 3868 3864 3755 3891 3893
+ 3861 1
+ 39 866
= 3895 3896
spec 1467 253 1468
spec 3897 3746 3898
subst 3863 3865 3756 3894 3899
+ 1 3751
= 3752 3901
= 179 1
+ 253 39
spec 3875 39 3876
+ 178 39
= 1 3906
= 3906 1
+ 253 0
s 3909
+ 178 0
s 3911
= 3912 350
add0 253
law 3914
refl 3910
law 3916
subst 3913 3909 253 3915 3917
addS 253 0
law 3919
subst 3908 3910 3745 3918 3920
refl 3904
law 3922
subst 3907 3904 3745 3921 3923
subst 3903 3904 3859 3905 3924
refl 3747
law 3926
subst 3902 3745 3859 3925 3927
subst 3753 3860 3756 3900 3928
subst 3753 3756 3748 3858 3929
mp 3749 3750 3930
intro 3931
gen 3932
mp 186 3744 3933
intro 3934
+ 1509 1
= 3936 57
imp 3937 77
all 3938
imp 3939 77
= 148 1509
imp 3941 77
all 3942
imp 3943 77
= 3936 5
imp 3945 77
all 3946
imp 3947 77
imp 3948 169
imp 3944 3949
imp 91 169
imp 152 3951
all 3952
spec 108 39 281
spec 3953 1509 3954
spec 3950 47 3955
= 39 1509
= 39 1
imp 3958 169
spec 93 39 281
spec 3959 1509 3960
= 1 1509
refl 1509
law 3963
subst 3962 1509 39 1520 3964
mp 3957 3961 3965
mp 3944 3956 3966
= 148 95
imp 3968 77
all 3969
imp 3970 77
= 3936 131
imp 3972 77
all 3973
imp 3974 77
imp 169 3975
imp 3971 3976
= 148 110
imp 3978 77
all 3979
imp 3980 77
+ 1240 1
= 3982 393
imp 3983 77
all 3984
imp 3985 77
imp 91 3986
imp 3981 3987
all 3988
= 3982 131
imp 3990 77
all 3991
imp 3992 77
imp 91 3993
imp 3971 3994
all 3995
all 3996
spec 140 39 281
spec 3997 5 3998
spec 3989 39 3999
spec 3977 1 4000
mp 152 4001 281
mp 169 4002 281
mp 3940 3967 4003
intro 4004
intro 4005
gen 4006
gen 4007
mp 177 3935 4008
intro 4009
* 142 17
+ 4011 1
= 4012 131
imp 4013 77
all 4014
imp 4015 77
= 154 4011
imp 4017 77
all 4018
imp 4019 77
* 906 95
= 1850 4021
imp 4022 77
all 4023
imp 4024 77
+ 4021 1
= 4026 5
imp 4027 77
all 4028
imp 4029 77
= 1850 5
imp 4031 77
all 4032
imp 4033 77
imp 4030 4034
imp 4025 4035
= 1868 17
imp 4037 77
all 4038
imp 4039 77
= 1868 5
imp 4041 77
all 4042
imp 4043 77
imp 91 4044
imp 4040 4045
all 4046
* 187 5
spec 108 1800 281
spec 4047 4048 4049
spec 4036 58 4050
+ 129 39
+ 4052 1
= 4053 4011
imp 4054 77
all 4055
imp 4056 77
= 154 4052
imp 4058 77
all 4059
imp 4060 77
+ 1619 39
= 1850 4062
imp 4063 77
all 4064
imp 4065 77
+ 4062 1
= 4067 5
imp 4068 77
all 4069
imp 4070 77
imp 4071 4034
imp 4066 4072
+ 131 39
spec 4047 4074 4049
spec 4073 4048 4075
= 1800 4074
= 153 1
imp 4078 4034
spec 93 1800 281
spec 4079 4074 4080
+ 39 1037
= 1 4052
= 4052 1
+ 1037 39
+ 2029 1
+ 1 2029
= 4086 4087
spec 15 1037 281
spec 4088 39 4089
= 4052 1233
refl 4074
law 4092
subst 4091 131 1037 2040 4093
subst 4084 4085 4082 4090 4094
subst 4083 4074 4082 4095 4093
s 1037
+ 2029 39
= 1 4098
= 4098 1
+ 1037 0
s 4101
+ 2029 0
s 4103
= 4104 350
add0 1037
law 4106
refl 4102
law 4108
subst 4105 4101 1037 4107 4109
addS 1037 0
law 4111
subst 4100 4102 4097 4110 4112
refl 4085
law 4114
subst 4099 4085 4097 4113 4115
= 153 350
refl 1800
law 4118
subst 4117 131 1037 2040 4119
subst 4078 4097 4085 4116 4120
subst 4078 4085 4082 4090 4121
subst 4078 4082 4074 4096 4122
mp 4077 4081 4123
mp 4061 4076 4124
+ 129 17
+ 4126 1
= 4127 4011
imp 4128 77
all 4129
imp 4130 77
= 4053 4126
imp 4132 77
all 4133
imp 4134 77
+ 1619 95
= 4067 4136
imp 4137 77
all 4138
imp 4139 77
+ 4136 1
= 4141 5
imp 4142 77
all 4143
imp 4144 77
imp 4145 4071
imp 4140 4146
+ 1691 39
+ 4148 1
= 4149 17
imp 4150 77
all 4151
imp 4152 77
= 4149 5
imp 4154 77
all 4155
imp 4156 77
imp 91 4157
imp 4153 4158
all 4159
+ 131 5
spec 108 4074 281
spec 4160 4161 4162
spec 4147 4048 4163
= 130 129
imp 4165 77
all 4166
imp 4167 77
+ 1619 1
= 4169 1619
imp 4170 77
all 4171
imp 4172 77
+ 1619 5
= 4067 4174
imp 4175 77
all 4176
imp 4177 77
imp 169 4178
imp 4173 4179
+ 1691 1
= 4181 1691
imp 4182 77
all 4183
imp 4184 77
+ 1691 17
+ 4186 1
+ 1691 5
= 4187 4188
imp 4189 77
all 4190
imp 4191 77
imp 91 4192
imp 4185 4193
all 4194
* 259 196
+ 4196 1
= 4197 95
imp 4198 77
all 4199
imp 4200 77
+ 4196 17
+ 4202 1
= 4203 118
imp 4204 77
all 4205
imp 4206 77
imp 91 4207
imp 4201 4208
all 4209
all 4210
spec 127 131 281
spec 4211 131 4212
spec 4195 39 4213
spec 4180 5 4214
spec 80 131 281
mp 4168 4215 4216
mp 152 4217 281
mp 4135 4164 4218
= 4161 4048
= 4126 1
imp 4221 4145
spec 93 4161 281
spec 4222 4048 4223
+ 5 1037
= 1 4011
= 4011 1
* 1458 5
+ 39 110
* 4229 17
= 4230 1
+ 1529 131
+ 1240 129
= 4233 1
+ 5 131
+ 17 129
= 4236 25
refl 4235
law 4238
subst 4237 131 1037 2040 4239
+ 1 129
= 4233 4241
spec 44 5 281
refl 4232
law 4244
subst 4242 1529 5 4243 4245
subst 4234 4235 4225 4240 4246
* 4229 1
+ 43 385
= 4248 4249
spec 1188 95 1189
spec 4250 5 4251
subst 4231 4232 4225 4247 4252
= 4011 1023
= 142 1
= 111 2382
spec 15 95 281
spec 4256 39 4257
+ 110 39
= 1 4259
= 4259 1
+ 110 0
s 4262
= 4263 350
add0 95
law 4265
refl 1557
law 4267
subst 4264 1556 95 4266 4268
addS 95 0
law 4270
subst 4261 1557 187 4269 4271
refl 1212
law 4273
subst 4260 1212 187 4272 4274
subst 4255 1212 1458 4258 4275
refl 4048
law 4277
subst 4254 187 1458 4276 4278
subst 4227 4228 4225 4253 4279
subst 4226 4048 4225 4280 4278
+ 1037 5
spec 4088 5 4089
+ 1 17
= 4126 4284
refl 4161
law 4286
subst 4285 131 1037 2040 4287
subst 4221 4282 4225 4283 4288
subst 4221 4225 4048 4281 4289
mp 4220 4224 4290
mp 4131 4219 4291
mp 4057 4125 4292
mp 4020 4051 4293
+ 906 1
= 4295 110
imp 4296 77
all 4297
imp 4298 77
= 4026 393
imp 4300 77
all 4301
imp 4302 77
imp 104 4303
imp 4299 4304
s 221
+ 4306 1
= 4307 196
imp 4308 77
all 4309
imp 4310 77
* 4306 17
+ 4312 1
= 4313 408
imp 4314 77
all 4315
imp 4316 77
imp 91 4317
imp 4311 4318
all 4319
s 259
+ 4321 1
= 4322 95
imp 4323 77
all 4324
imp 4325 77
* 4321 17
+ 4327 1
= 4328 131
imp 4329 77
all 4330
imp 4331 77
imp 91 4332
imp 4326 4333
all 4334
all 4335
spec 140 187 281
spec 4336 17 4337
spec 4320 5 4338
spec 4305 1 4339
mp 147 4340 281
mp 91 4341 281
mp 4016 4294 4342
intro 4343
intro 4344
intro 4345
gen 4346
gen 4347
gen 4348
gen 4349
mp 165 4010 4350
intro 4351
= 4169 129
imp 4353 77
all 4354
imp 4355 77
= 4181 1619
imp 4357 77
all 4358
imp 4359 77
+ 1037 385
+ 1619 4361
= 4362 129
spec 4358 4361 281
+ 2029 52
+ 1691 4365
= 4366 381
+ 196 5
= 1 196
+ 221 17
= 1 4370
refl 4368
law 4372
subst 4371 4368 110 281 4373
refl 110
law 4375
subst 4369 110 4368 4374 4376
* 4370 5
+ 2029 4378
+ 1691 4379
* 4370 1
= 4380 4381
= 1 95
= 1 1162
refl 96
law 4385
subst 4384 96 17 281 4386
refl 17
law 4388
subst 4383 17 96 4387 4389
= 4380 1
* 95 196
+ 1037 4392
+ 561 4393
+ 52 4394
* 4368 96
* 4370 1162
= 1 4397
= 4397 1
+ 5 196
* 4400 1215
+ 17 221
+ 5 110
* 4402 4403
= 4404 1
+ 52 1037
+ 561 4392
+ 4406 4407
* 5 17
+ 4409 2029
* 5 221
* 110 221
+ 4411 4412
+ 4410 4413
= 4414 1
+ 1037 4407
+ 52 4416
+ 2029 4413
+ 4409 4418
+ 4409 1
= 4419 4420
+ 4411 1
+ 2029 4422
+ 4411 4086
= 4423 4424
+ 4392 8
+ 4392 1
+ 5 4427
= 4426 4428
all 4429
spec 34 1037 281
spec 4430 561 4431
spec 4425 4392 4432
refl 4417
law 4434
subst 4421 4416 4394 4433 4435
+ 4410 1
+ 4409 4086
= 4437 4438
* 17 95
+ 4440 5
+ 4441 1
+ 4440 8
= 4442 4443
all 4444
spec 23 52 281
spec 4445 1037 4446
spec 4439 4407 4447
subst 4415 4417 4395 4436 4448
* 5 1215
* 196 1215
+ 4450 4451
* 17 4403
* 221 4403
+ 4453 4454
= 4455 1
+ 4406 4451
+ 4410 4454
= 4458 4437
= 4454 1
+ 596 1619
+ 616 1691
= 4462 1
+ 561 1619
+ 4411 1691
= 4465 4422
* 221 1
* 1 221
= 4467 4468
spec 54 196 281
spec 4469 95 4470
refl 4464
law 4472
subst 4466 1619 4392 4471 4473
+ 1 1691
= 4462 4475
spec 4469 1 4470
refl 4461
law 4478
subst 4476 596 561 4477 4479
subst 4463 4464 4407 4474 4480
* 221 8
+ 616 4467
= 4482 4483
* 259 8
* 259 5
* 259 1
+ 4486 4487
= 4485 4488
all 4489
spec 62 196 281
spec 4490 1 4491
spec 4484 95 4492
subst 4460 4461 4407 4481 4493
refl 4457
law 4495
subst 4459 4451 4407 4494 4496
+ 1 4454
= 4455 4498
= 4453 1
+ 47 1037
+ 57 2029
= 4502 4087
= 58 1023
spec 54 5 281
spec 4504 1 4505
refl 4501
law 4507
subst 4503 47 52 4506 4508
spec 2623 1 2624
spec 60 95 4510
subst 4500 4501 4406 4509 4511
refl 4452
law 4513
subst 4499 4450 4406 4512 4514
subst 4456 4457 4408 4497 4515
* 4402 1
+ 58 4467
= 4517 4518
* 118 1
+ 391 47
= 4520 4521
all 4522
spec 68 5 281
spec 4523 196 4524
spec 4519 1215 4525
subst 4405 4452 4408 4516 4526
subst 4405 4408 4395 4449 4527
* 4400 96
* 4402 1162
= 4530 4517
spec 4256 1 4257
refl 4529
law 4533
subst 4531 96 1215 4532 4534
* 1 1162
= 4397 4536
+ 221 1
+ 1 221
= 4538 4539
spec 15 196 281
spec 4540 5 4541
refl 4396
law 4543
subst 4537 4368 4400 4542 4544
subst 4399 4529 4401 4535 4545
subst 4399 4401 4395 4528 4546
subst 4398 4396 4395 4547 4544
+ 561 1037
+ 52 4549
+ 4392 4550
+ 4411 2029
+ 4409 4552
+ 4412 4553
= 4554 1
+ 4392 4549
+ 52 4556
+ 4412 4552
+ 4409 4558
= 4559 4420
= 4558 1
+ 4392 1037
+ 561 4562
+ 4412 2029
+ 4411 4564
= 4565 4422
+ 4412 1
+ 1 4412
= 4567 4568
spec 15 4392 281
spec 4569 1037 4570
refl 4563
law 4572
subst 4566 4562 4393 4571 4573
+ 4412 4422
+ 4411 4567
= 4575 4576
* 196 259
+ 4578 8
+ 4578 1
+ 5 4580
= 4579 4581
all 4582
spec 34 4392 281
spec 4583 561 4584
spec 4577 1037 4585
subst 4561 4563 4394 4574 4586
refl 4557
law 4588
subst 4560 4556 4394 4587 4589
+ 4412 4420
+ 4409 4567
= 4591 4592
spec 4583 52 4584
spec 4593 4549 4594
subst 4555 4557 4395 4590 4595
* 4368 1
+ 1037 4597
+ 4392 4598
+ 4412 4379
= 4600 4567
= 4379 1
+ 52 561
+ 1037 4603
+ 4409 4411
+ 2029 4605
= 4606 1
+ 1037 561
+ 52 4608
+ 2029 4411
+ 4409 4610
= 4611 4420
spec 4088 561 4089
refl 4609
law 4614
subst 4612 4608 4549 4613 4615
+ 2029 4420
= 4617 4438
spec 4430 52 4431
spec 4618 561 4619
subst 4607 4609 4550 4616 4620
= 4379 4086
= 4378 1
* 4400 1
* 4402 5
= 4625 1
+ 47 596
+ 57 616
= 4628 1
+ 52 596
+ 4409 616
= 4631 4420
refl 4630
law 4633
subst 4632 596 561 4477 4634
+ 1 616
= 4628 4636
refl 4627
law 4638
subst 4637 47 52 4506 4639
subst 4629 4630 4603 4635 4640
spec 4519 1 4525
subst 4626 4627 4603 4641 4642
= 4378 52
refl 4597
law 4645
subst 4644 4368 4400 4542 4646
subst 4623 4624 4603 4643 4647
refl 4598
law 4649
subst 4622 4597 4603 4648 4650
subst 4602 4604 4550 4621 4651
refl 4599
law 4653
subst 4601 4598 4550 4652 4654
+ 1 4379
= 4380 4656
+ 1619 4598
refl 4658
law 4659
subst 4657 1619 4392 4471 4660
subst 4391 4599 4551 4655 4661
subst 4391 4551 4395 4596 4662
subst 4391 4395 4396 4548 4663
subst 4382 96 17 4390 4664
subst 4367 4368 110 4377 4665
mp 4363 4364 4666
intro 4667
mp 4360 281 4668
intro 4669
gen 4670
mp 99 281 4671
intro 4672
dne 4673
mp 4356 281 4674
intro 4675
gen 4676
mp 114 281 4677
intro 4678
dne 4679
intro 4680
intro 4681
gen 4682
gen 4683
gen 4684
gen 4685
mp 141 4352 4686
intro 4687
+ 196 95
+ 4689 1
= 4690 116
imp 4691 77
all 4692
imp 4693 77
+ 221 110
+ 4695 1
= 4696 4689
imp 4697 77
all 4698
imp 4699 77
+ 4689 8
= 4701 116
spec 4698 8 281
+ 4695 18
= 4704 1215
+ 4370 1
= 4704 4706
= 4704 1
+ 95 196
+ 5 4709
+ 1 4710
+ 4368 96
+ 4370 1162
= 1 4713
= 4713 1
+ 4400 1215
+ 4402 4403
= 4717 1
+ 1 4709
+ 5 4719
+ 95 8
+ 5 96
= 4721 4722
all 4723
spec 34 5 281
spec 4724 1 4725
spec 32 4709 4726
+ 196 1215
+ 5 4728
+ 221 4403
+ 17 4730
= 4731 25
= 4730 1
+ 1 4689
+ 5 4695
= 4735 8
spec 4540 95 4541
refl 4734
law 4738
subst 4736 4689 4709 4737 4739
+ 221 8
+ 5 4538
= 4741 4742
+ 259 8
+ 259 1
+ 5 4745
= 4744 4746
all 4747
spec 34 196 281
spec 4748 1 4749
spec 4743 95 4750
subst 4733 4734 4719 4740 4751
refl 4729
law 4753
subst 4732 4728 4719 4752 4754
+ 4402 1
+ 17 4538
= 4756 4757
+ 118 1
= 4759 4721
all 4760
spec 23 5 281
spec 4761 196 4762
spec 4758 1215 4763
subst 4718 4729 4720 4755 4764
subst 4718 4720 4711 4727 4765
+ 4400 96
+ 4402 1162
= 4768 4756
refl 4767
law 4770
subst 4769 96 1215 4532 4771
+ 1 1162
= 4713 4773
refl 4712
law 4775
subst 4774 4368 4400 4542 4776
subst 4715 4767 4716 4772 4777
subst 4715 4716 4711 4766 4778
subst 4714 4712 4711 4779 4776
+ 4709 13
+ 110 221
+ 5 17
+ 4782 4783
= 4784 1
+ 1 4400
+ 95 4786
+ 5 4402
+ 110 4788
= 4789 1
+ 95 4400
+ 1 4791
+ 110 4402
+ 5 4793
= 4794 8
+ 110 25
+ 17 111
= 4796 4797
+ 196 8
+ 5 2753
= 4799 4800
all 4801
spec 34 95 281
spec 4802 5 4803
spec 4798 196 4804
refl 4792
law 4806
subst 4795 4791 4710 4805 4807
spec 4802 1 4803
spec 1205 4400 4809
subst 4790 4792 4711 4808 4810
+ 196 13
+ 95 4812
+ 221 4783
+ 110 4814
= 4815 111
= 4814 1
+ 1 4368
+ 5 4370
= 4819 8
refl 4818
law 4821
subst 4820 4368 4400 4542 4822
spec 4743 5 4750
subst 4817 4818 4786 4823 4824
refl 4813
law 4826
subst 4816 4812 4786 4825 4827
+ 4782 1
+ 110 4538
= 4829 4830
+ 4368 1
= 4832 4799
all 4833
spec 23 95 281
spec 4834 196 4835
spec 4831 13 4836
subst 4785 4813 4787 4828 4837
subst 4785 4787 4711 4811 4838
+ 4709 8
+ 4782 18
= 4841 4829
= 25 4284
spec 15 5 281
spec 4843 1 4844
refl 4840
law 4846
subst 4842 8 13 4845 4847
+ 1 18
= 4704 4849
refl 4701
law 4851
subst 4850 4689 4709 4737 4852
subst 4708 4840 4781 4848 4853
subst 4708 4781 4711 4839 4854
subst 4708 4711 4712 4780 4855
subst 4707 96 17 4390 4856
subst 4705 4368 110 4377 4857
mp 4702 4703 4858
intro 4859
mp 4700 281 4860
intro 4861
gen 4862
mp 99 281 4863
intro 4864
dne 4865
mp 4694 281 4866
intro 4867
gen 4868
mp 114 281 4869
intro 4870
dne 4871
intro 4872
intro 4873
gen 4874
gen 4875
gen 4876
gen 4877
mp 128 4688 4878
intro 4879
= 111 17
imp 4881 77
all 4882
imp 4883 77
= 1203 17
spec 2755 8 281
+ 196 18
= 4887 1
= 4887 13
= 1 110
+ 196 17
= 1 4891
refl 1162
law 4893
subst 4892 1162 95 281 4894
refl 95
law 4896
subst 4890 95 1162 4895 4897
+ 1 4403
+ 4891 5
= 1 4900
= 4900 1
+ 4403 1
+ 17 196
+ 4904 5
= 4905 1
+ 5 2382
spec 32 110 4726
+ 17 4368
= 4909 25
+ 1 196
= 2753 4911
spec 15 110 281
spec 4912 1 4913
refl 1204
law 4915
subst 4910 111 2382 4914 4916
+ 4904 1
+ 17 2753
= 4918 4919
spec 4761 110 4762
spec 4920 1 4921
subst 4906 1204 4907 4917 4922
subst 4906 4907 4899 4908 4923
= 4900 13
spec 4912 5 4913
refl 1225
law 4927
subst 4925 1162 4403 4926 4928
subst 4902 4903 4899 4924 4929
subst 4901 1225 4899 4930 4928
+ 110 13
+ 196 4783
= 4933 1
+ 5 4891
= 4935 8
refl 4773
law 4937
subst 4936 1162 4403 4926 4938
all 4743
spec 34 110 281
spec 4940 1 4941
spec 4801 5 4942
subst 4934 4773 4899 4939 4943
= 4887 2753
refl 1203
law 4946
subst 4945 8 13 4845 4947
subst 4888 4932 4899 4944 4948
subst 4888 4899 1225 4931 4949
subst 4889 1162 95 4898 4950
subst 4888 96 17 4390 4951
mp 4885 4886 4952
intro 4953
mp 2757 281 4954
intro 4955
gen 4956
mp 99 281 4957
intro 4958
dne 4959
mp 4884 281 4960
intro 4961
gen 4962
mp 99 281 4963
intro 4964
dne 4965
intro 4966
intro 4967
gen 4968
gen 4969
gen 4970
mp 109 4880 4971
intro 4972
= 3833 1
spec 89 0 281
= 1554 1
add0 5
law 4977
subst 4976 5 1 281 4978
mp 4974 4975 4979
intro 4980
intro 4981
gen 4982
gen 4983
mp 94 4973 4984
intro 4985
= 1233 350
spec 83 39 281
= 1 6
refl 350
law 4990
subst 4989 350 148 3847 4991
subst 3830 148 350 4992 3827
mp 4987 4988 4993
intro 4994
gen 4995
mp 86 4986 4996
intro 4997
= 3831 1
spec 78 0 281
mp 4999 5000 3837
intro 5001
gen 5002
mp 81 4998 5003
intro 5004
* 57 350
* 5 350
* 17 5007
= 5006 5008
imp 72 5009
all 5010
* 47 0
* 1 0
* 5 5013
= 5012 5014
ind 72
* 57 0
= 5017 1
= 0 1
* 5 0
* 17 0
= 5021 58
= 1 5020
mul0 1
law 5024
refl 5013
law 5026
subst 5023 5013 0 5025 5027
refl 5020
law 5029
subst 5022 0 5013 5028 5030
= 1 5021
mul0 5
law 5033
subst 5032 5020 0 5034 5030
subst 5019 5020 5014 5031 5035
mul0 47
law 5037
subst 5018 0 5014 5036 5038
mp 5015 5016 5039
* 95 17
* 5041 6
= 5042 1
+ 70 57
* 5041 5
+ 5045 5041
= 5046 1
+ 71 57
* 95 57
+ 5049 5041
= 5050 1
+ 47 5
* 17 5052
+ 57 17
* 95 5054
= 5055 391
* 17 6
= 1 5057
mulS 5 1
law 5059
refl 5007
law 5061
subst 5058 5007 5052 5060 5062
refl 5053
law 5064
subst 5056 5052 5007 5063 5065
= 1 5055
+ 57 1
* 95 5068
+ 5049 391
= 5069 5070
spec 1498 47 1499
spec 5071 5 5072
subst 5067 5053 5048 5073 5065
subst 5051 5053 5008 5066 5074
+ 1 5041
= 5046 5076
refl 5044
law 5078
subst 5077 70 71 281 5079
subst 5047 5048 5008 5075 5080
mulS 57 1
law 5082
subst 5043 5044 5008 5081 5083
intro 5084
gen 5085
mp 5011 5040 5086
gen 5087
gen 5088
mp 75 5005 5089
intro 5090
+ 95 17
* 5092 5
= 5093 1
* 1 18
* 5 5092
= 5096 1
+ 1023 52
+ 1037 4409
= 5099 1
+ 58 52
+ 131 4409
+ 131 1
= 5102 5103
spec 54 1 281
spec 53 5 5105
refl 5101
law 5107
subst 5104 52 47 5106 5108
+ 1 4409
= 5099 5110
spec 53 17 5105
refl 5098
law 5113
subst 5111 1023 58 5112 5114
subst 5100 5101 65 5109 5115
* 5 96
+ 1037 47
= 5117 5118
spec 61 17 3787
spec 5119 5 5120
subst 5097 5098 65 5116 5121
* 5092 1
* 1 5092
= 5123 5124
spec 54 18 281
spec 5125 1 5126
subst 5094 5095 65 5122 5127
gen 5128
gen 5129
gen 5130
mp 69 5091 5131
intro 5132
+ 5 350
* 17 5134
* 17 350
+ 57 5136
= 5135 5137
imp 60 5138
all 5139
* 5 3831
+ 47 5020
= 5141 5142
ind 60
* 17 3833
= 5145 1
= 57 1
+ 47 0
+ 57 0
= 5149 5068
refl 5148
law 5151
subst 5150 0 5020 5035 5152
= 1 5149
add0 47
law 5155
subst 5154 5148 47 5156 5152
subst 5147 5148 5142 5153 5157
= 5145 58
refl 5141
law 5160
subst 5159 3831 1 3837 5161
subst 5146 47 5142 5158 5162
mp 5143 5144 5163
+ 17 6
* 95 5165
= 5166 1
* 17 9
s 18
* 95 5169
= 5170 1
+ 56 17
* 95 18
+ 5173 95
= 5174 1
+ 59 17
+ 5041 131
+ 5177 95
= 5178 1
+ 58 17
+ 57 5180
+ 131 95
+ 5041 5182
+ 5041 1
= 5183 5184
* 95 6
= 1 5186
mulS 17 1
law 5188
refl 5136
law 5190
subst 5187 5136 5180 5189 5191
refl 5181
law 5193
subst 5185 5180 5136 5192 5194
+ 5177 1
+ 5041 5103
= 5196 5197
+ 688 5
+ 5199 1
+ 688 8
= 5200 5201
all 5202
spec 23 57 281
spec 5203 58 5204
spec 5198 17 5205
subst 5179 5181 5137 5195 5206
= 5174 1215
refl 5172
law 5209
subst 5208 56 59 281 5210
subst 5175 5176 5137 5207 5211
mulS 17 8
law 5213
subst 5171 5172 5137 5212 5214
= 5166 391
addS 5 1
law 5217
refl 5135
law 5219
subst 5216 5134 9 5218 5220
subst 5167 5168 5137 5215 5221
intro 5222
gen 5223
mp 5140 5164 5224
gen 5225
gen 5226
mp 63 5133 5227
intro 5228
* 350 5
= 5007 5230
imp 53 5231
all 5232
= 5013 36
ind 53
= 5020 1
* 0 5
= 1 5237
spec 37 1 281
refl 36
law 5240
subst 5238 36 0 5239 5241
subst 5236 0 36 5242 5025
mp 5234 5235 5243
= 5057 1
= 5054 1
+ 52 5
* 6 17
= 1 5248
spec 50 1 281
spec 49 5 5250
refl 5230
law 5252
subst 5249 5230 5247 5251 5253
= 5054 4284
refl 5052
law 5256
subst 5255 47 52 281 5257
subst 5246 5247 5230 5254 5258
subst 5245 5052 5230 5259 5060
intro 5260
gen 5261
mp 5233 5244 5262
gen 5263
mp 55 5229 5264
intro 5265
* 6 350
+ 5007 350
= 5267 5268
imp 49 5269
all 5270
* 350 0
+ 5013 0
= 5272 5273
ind 49
* 6 0
= 5276 1
+ 5020 0
= 1 5278
add0 5013
law 5280
refl 5273
law 5282
subst 5279 5273 5013 5281 5283
subst 5019 5013 5273 5284 5028
mul0 350
law 5286
subst 5277 0 5273 5285 5287
mp 5274 5275 5288
* 275 6
= 5290 1
+ 46 6
* 275 5
+ 5293 275
= 5294 1
+ 48 6
+ 57 5
+ 5297 275
= 5298 1
+ 48 5
s 5300
+ 5297 17
s 5302
= 5303 1
+ 5052 1
s 5305
+ 5054 5
s 5307
= 5308 1
+ 5052 350
+ 5054 6
+ 1 6
= 5311 5312
refl 5310
law 5314
subst 5313 5052 5007 5063 5315
= 1 5311
addS 5052 1
law 5318
subst 5317 5310 5306 5319 5315
subst 5309 5310 5268 5316 5320
= 5303 350
+ 5297 1
+ 5068 5
= 5323 5324
+ 5041 5
+ 5326 1
+ 5184 5
= 5327 5328
all 5329
spec 29 47 281
spec 5330 1 5331
spec 5325 5 5332
refl 5301
law 5334
subst 5322 5300 5305 5333 5335
subst 5304 5306 5268 5321 5336
addS 48 5
law 5338
subst 5299 5301 5268 5337 5339
+ 1 275
= 5294 5341
refl 5292
law 5343
subst 5342 46 48 281 5344
subst 5295 5296 5268 5340 5345
mulS 6 1
law 5347
subst 5291 5292 5268 5346 5348
intro 5349
gen 5350
mp 5271 5289 5351
gen 5352
mp 51 5266 5353
intro 5354
* 39 350
= 5356 350
imp 44 5357
all 5358
* 39 0
= 5360 0
ind 44
mul0 39
law 5363
mp 5361 5362 5364
* 39 6
= 5366 1
+ 43 39
+ 1529 39
= 5369 1
+ 43 0
s 5371
+ 1529 0
s 5373
= 5374 1
s 43
s 1529
= 5377 350
refl 5376
law 5379
subst 5378 43 1 281 5380
= 5374 350
add0 43
law 5383
refl 5372
law 5385
subst 5382 5371 43 5384 5386
subst 5375 5376 350 5381 5387
addS 43 0
law 5389
subst 5370 5372 350 5388 5390
mulS 39 1
law 5392
subst 5367 5368 350 5391 5393
intro 5394
gen 5395
mp 5359 5365 5396
mp 45 5355 5397
intro 5398
= 3776 1
+ 5013 1
+ 5020 5
= 5402 1
spec 3 1 281
= 5402 13
refl 5401
law 5406
subst 5405 5013 0 5025 5407
subst 5403 2 1 5404 5408
mulS 1 0
law 5410
subst 5400 5401 1 5409 5411
gen 5412
mp 42 5399 5413
intro 5414
* 0 350
= 5416 0
imp 37 5417
all 5418
* 0 0
= 5420 0
ind 37
mul0 0
law 5423
mp 5421 5422 5424
* 0 6
= 5426 1
+ 36 0
+ 5237 0
= 5429 1
add0 36
law 5431
subst 5430 36 0 281 5432
mulS 0 1
law 5434
subst 5427 5428 0 5433 5435
intro 5436
gen 5437
mp 5419 5425 5438
mp 38 5415 5439
intro 5440
+ 95 18
= 5442 1
+ 5092 5
= 5444 1
+ 4783 1
+ 17 95
+ 5447 1
+ 17 96
= 5448 5449
spec 4761 17 4762
spec 5450 1 5451
= 5444 13
spec 1216 5 1217
refl 19
law 5455
subst 5453 18 4783 5454 5456
subst 5445 5446 31 5452 5457
= 1 5444
+ 5092 1
+ 95 25
= 5460 5461
spec 1227 5 1228
spec 5462 1 5463
subst 5459 19 20 5464 5456
subst 5443 19 31 5458 5465
gen 5466
gen 5467
gen 5468
mp 35 5441 5469
intro 5470
+ 17 13
+ 118 17
= 1 5473
spec 1227 1 1228
spec 4760 5 5475
refl 26
law 5477
subst 5474 26 5472 5476 5478
= 5442 96
refl 20
law 5481
subst 5480 8 13 4845 5482
subst 5443 5472 26 5479 5483
subst 5445 20 26 5484 5464
gen 5485
gen 5486
gen 5487
mp 30 5471 5488
intro 5489
+ 18 350
+ 17 5134
= 5491 5492
imp 21 5493
all 5494
+ 8 0
+ 5 3831
= 5496 5497
ind 21
+ 18 0
= 5500 1
= 18 25
= 1 3833
refl 3831
law 5504
subst 5503 3831 1 3837 5505
refl 8
law 5507
subst 5502 1 3831 5506 5508
add0 8
law 5510
subst 5501 8 5497 5509 5511
mp 5498 5499 5512
+ 5092 6
= 5514 1
s 19
s 5444
= 5517 1
s 20
s 5442
= 5520 1
+ 17 9
+ 95 5169
= 5523 96
= 1 5165
refl 5134
law 5526
subst 5525 5134 9 5218 5527
refl 5522
law 5529
subst 5524 9 5134 5528 5530
= 1 5523
addS 17 8
law 5533
subst 5532 5522 5519 5534 5530
subst 5521 5522 5492 5531 5535
= 5517 350
refl 5516
law 5538
subst 5537 19 20 281 5539
subst 5518 5519 5492 5536 5540
addS 18 1
law 5542
subst 5515 5516 5492 5541 5543
intro 5544
gen 5545
mp 5495 5513 5546
gen 5547
gen 5548
mp 24 5490 5549
intro 5550
+ 350 5
= 5134 5552
imp 14 5553
all 5554
= 3831 2
ind 14
+ 0 5
= 1 5558
refl 2
law 5560
subst 5559 2 1 5404 5561
subst 4974 1 2 5562 3837
mp 5556 5557 5563
= 5165 1
= 5169 1
s 13
+ 6 17
= 1 5568
spec 11 1 281
spec 10 5 5570
refl 5552
law 5572
subst 5569 5552 5567 5571 5573
= 5169 350
refl 9
law 5576
subst 5575 8 13 281 5577
subst 5566 5567 5552 5574 5578
subst 5565 9 5552 5579 5218
intro 5580
gen 5581
mp 5555 5564 5582
gen 5583
mp 16 5551 5584
intro 5585
+ 6 350
s 5134
= 5587 5588
imp 10 5589
all 5590
+ 350 0
= 5592 3832
ind 10
+ 6 0
= 5595 1
= 6 350
subst 5597 1 3831 5506 4991
add0 350
law 5599
subst 5596 350 3832 5598 5600
mp 5593 5594 5601
+ 275 6
= 5603 1
s 7
+ 275 5
s 5606
= 5607 1
s 9
s 5169
= 5610 350
refl 5609
law 5612
subst 5611 9 5134 5528 5613
= 5607 350
refl 5605
law 5616
subst 5615 7 9 281 5617
subst 5608 5609 5588 5614 5618
addS 6 1
law 5620
subst 5604 5605 5588 5619 5621
intro 5622
gen 5623
mp 5591 5602 5624
gen 5625
mp 12 5586 5626
intro 5627
+ 0 350
= 5629 350
imp 3 5630
all 5631
+ 0 0
= 5633 0
ind 3
add0 0
law 5636
mp 5634 5635 5637
+ 0 6
= 5639 1
s 2
s 5558
= 5642 350
refl 5641
law 5644
subst 5643 2 1 281 5645
addS 0 1
law 5647
subst 5640 5641 350 5646 5648
intro 5649
gen 5650
mp 5632 5638 5651
mp 4 5628 5652"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + n5) = (n0 * (n1 * n1))) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = (n0 * n4)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n0 * ((n1 * n1) * (n1 * n1)))) + n5) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n2 * n4)) + n5) = (((n1 * n1) * n3) + n1)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n4 * n4)))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n3 * n3)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n4) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n4 * n4))))) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n2 + n5) = (n0 * (n1 * n1)))) → ((∃ n5 : Nat, ((n3 + n5) = (n0 * n4))) → ((∃ n5 : Nat, (((Nat.succ (n0 * ((n1 * n1) * (n1 * n1)))) + n5) = ((Nat.succ n2) * (Nat.succ n2)))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ (n2 * n4)) + n5) = (((n1 * n1) * n3) + n1))) → (∃ n5 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n4 * n4)))) + n5) = ((((n1 * n1) * (n1 * n1)) * (n3 * n3)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n4) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n4 * n4)))))))))))))))) :=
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
