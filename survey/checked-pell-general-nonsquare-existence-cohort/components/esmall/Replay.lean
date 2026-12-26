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
v n2
+ 10 2
v n1
= 11 12
imp 13 6
all 14
imp 15 6
s 1
v n4
* 4 4
* 18 19
* 20 10
* 21 4
* 17 22
+ 23 19
* 17 20
+ 25 1
* 10 10
* 26 27
+ 24 28
+ 29 2
* 17 18
* 31 12
* 32 4
+ 31 1
* 12 12
* 34 35
+ 1 36
+ 33 37
* 19 38
= 30 39
imp 40 6
all 41
imp 42 6
imp 16 43
imp 9 44
all 45
all 46
all 47
all 48
= 3 10
imp 50 6
all 51
imp 52 6
* 17 4
* 54 12
+ 54 1
* 56 35
+ 1 57
+ 55 58
s 59
+ 60 2
= 61 10
imp 62 6
all 63
imp 64 6
* 55 10
+ 66 58
* 27 67
s 68
+ 69 2
* 27 27
= 70 71
imp 72 6
all 73
imp 74 6
imp 65 75
imp 53 76
all 77
all 78
all 79
+ 32 37
s 81
+ 82 2
= 83 4
imp 84 6
all 85
imp 86 6
s 24
+ 88 2
* 19 19
= 89 90
imp 91 6
all 92
imp 93 6
s 29
+ 95 2
= 96 90
imp 97 6
all 98
imp 99 6
imp 100 6
imp 94 101
imp 102 6
imp 87 103
imp 16 104
imp 9 105
all 106
all 107
all 108
all 109
imp 80 110
imp 49 111"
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
v n3
+ 76 1
= 77 17
bot
imp 78 79
all 80
imp 81 79
= 25 5
imp 83 79
all 84
imp 85 79
= 77 5
imp 87 79
all 88
imp 89 79
imp 86 90
imp 82 91
all 92
all 93
all 94
s 17
+ 96 1
= 97 6
imp 98 79
all 99
imp 100 79
imp 86 101
all 102
all 103
+ 39 1
= 105 76
imp 106 79
all 107
imp 108 79
s 39
v n4
* 76 76
* 111 112
* 113 17
* 114 76
* 110 115
+ 116 112
* 110 113
+ 118 39
* 17 17
* 119 120
+ 117 121
+ 122 1
* 110 111
* 124 5
* 125 76
+ 124 39
* 5 5
* 127 128
+ 39 129
+ 126 130
* 112 131
= 123 132
imp 133 79
all 134
imp 135 79
imp 86 136
imp 109 137
all 138
all 139
all 140
all 141
imp 142 142
= 105 17
imp 144 79
all 145
imp 146 79
* 110 76
* 148 5
+ 148 39
* 150 128
+ 39 151
+ 149 152
s 153
+ 154 1
= 155 17
imp 156 79
all 157
imp 158 79
* 149 17
+ 160 152
* 120 161
s 162
+ 163 1
* 120 120
= 164 165
imp 166 79
all 167
imp 168 79
imp 159 169
imp 147 170
all 171
all 172
all 173
imp 174 174
s 122
+ 176 1
* 112 112
= 177 178
imp 179 79
all 180
imp 181 79
s 117
+ 183 1
= 184 178
imp 185 79
all 186
imp 187 79
hyp
= 184 176
imp 190 79
all 191
imp 192 79
v n5
* 111 111
* 194 195
* 196 76
* 197 111
* 110 198
+ 199 195
s 200
+ 201 1
* 110 196
+ 203 39
* 204 112
+ 200 205
s 206
= 202 207
imp 208 79
all 209
imp 210 79
+ 207 1
= 212 5
imp 213 79
all 214
imp 215 79
= 202 5
imp 217 79
all 218
imp 219 79
imp 216 220
imp 211 221
v n6
* 194 194
* 223 224
* 225 111
* 226 194
* 110 227
+ 228 224
s 229
+ 230 1
= 231 17
imp 232 79
all 233
imp 234 79
= 231 5
imp 236 79
all 237
imp 238 79
imp 86 239
imp 235 240
all 241
* 76 120
* 243 5
* 244 17
* 110 245
+ 246 120
* 110 243
+ 248 39
* 249 128
+ 247 250
s 251
s 247
spec 94 253 189
spec 242 252 254
spec 222 165 255
+ 117 1
= 257 122
imp 258 79
all 259
imp 260 79
+ 200 1
= 262 5
imp 263 79
all 264
imp 265 79
= 202 6
imp 267 79
all 268
imp 269 79
imp 266 270
spec 103 247 189
spec 271 251 272
= 251 251
spec 259 250 189
refl 251
law 276
mp 274 275 277
intro 278
mp 261 273 279
mp 193 256 280
s 132
+ 282 1
= 283 178
imp 284 79
all 285
imp 286 79
= 177 282
imp 288 79
all 289
imp 290 79
* 110 194
* 292 17
* 293 111
+ 292 39
* 295 120
+ 39 296
+ 294 297
* 195 298
s 299
= 212 300
imp 301 79
all 302
imp 303 79
+ 300 1
= 305 5
imp 306 79
all 307
imp 308 79
imp 309 216
imp 304 310
* 110 225
+ 312 39
* 313 195
+ 229 314
s 315
+ 316 1
= 317 17
imp 318 79
all 319
imp 320 79
= 317 5
imp 322 79
all 323
imp 324 79
imp 86 325
imp 321 326
all 327
* 148 1
* 329 17
* 1 1
* 150 331
+ 39 332
+ 330 333
* 120 334
s 335
spec 94 252 189
spec 328 336 337
spec 311 165 338
+ 206 1
= 340 5
imp 341 79
all 342
imp 343 79
= 212 6
imp 345 79
all 346
imp 347 79
imp 344 348
spec 103 251 189
spec 349 335 350
= 105 111
imp 352 79
all 353
imp 354 79
* 292 5
* 356 111
* 295 128
+ 39 358
+ 357 359
* 195 360
= 340 361
imp 362 79
all 363
imp 364 79
imp 90 365
imp 355 366
= 105 194
imp 368 79
all 369
imp 370 79
* 225 17
* 372 194
* 110 373
+ 374 224
* 313 120
+ 375 376
+ 377 1
* 110 223
* 379 5
* 380 194
+ 379 39
* 382 128
+ 39 383
+ 381 384
* 224 385
= 378 386
imp 387 79
all 388
imp 389 79
imp 86 390
imp 371 391
all 392
v n7
* 394 112
* 395 17
* 396 76
* 110 397
+ 398 112
* 110 395
+ 400 39
* 401 120
+ 399 402
+ 403 1
* 110 394
* 405 5
* 406 76
+ 405 39
* 408 128
+ 39 409
+ 407 410
* 112 411
= 404 412
imp 413 79
all 414
imp 415 79
imp 86 416
imp 109 417
all 418
all 419
mp 142 189 189
spec 141 76 421
spec 420 17 422
spec 393 5 423
spec 367 1 424
mp 109 425 189
mp 86 426 189
mp 136 351 427
mp 291 339 428
+ 125 130
s 430
+ 431 1
= 432 76
imp 433 79
all 434
imp 435 79
+ 356 359
s 437
+ 438 1
= 439 111
imp 440 79
all 441
imp 442 79
s 361
+ 444 1
* 195 195
= 445 446
imp 447 79
all 448
imp 449 79
imp 443 450
imp 355 451
+ 380 384
s 453
+ 454 1
= 455 17
imp 456 79
all 457
imp 458 79
* 380 17
+ 460 384
* 120 461
s 462
+ 463 1
= 464 165
imp 465 79
all 466
imp 467 79
imp 459 468
imp 147 469
all 470
mp 174 189 189
spec 173 76 472
spec 471 17 473
spec 452 1 474
mp 109 475 189
mp 436 476 189
mp 287 429 477
mp 182 281 478
mp 188 189 479
mp 182 480 478
intro 481
intro 482
intro 483
intro 484
gen 485
gen 486
gen 487
gen 488
intro 489
intro 490
intro 491
intro 189
mp 175 492 493
intro 494
mp 143 495 493
intro 496
s 76
+ 498 1
= 499 96
imp 500 79
all 501
imp 502 79
spec 501 1 189
+ 498 5
s 1
= 505 506
= 1 17
+ 76 5
= 1 509
refl 25
law 511
subst 510 25 5 189 512
refl 5
law 514
subst 508 5 25 513 515
= 505 1
+ 1 17
+ 39 518
s 25
s 509
= 1 521
= 521 1
+ 518 39
+ 5 76
+ 525 39
= 526 1
+ 39 17
+ 1 528
+ 5 105
+ 39 8
= 530 531
spec 34 1 189
spec 33 39 533
spec 532 17 534
+ 17 39
+ 1 536
+ 76 39
+ 5 538
= 539 8
+ 1 76
= 77 541
spec 15 17 189
spec 542 39 543
refl 537
law 545
subst 540 536 528 544 546
+ 525 1
+ 5 77
= 548 549
spec 23 1 189
spec 22 17 551
spec 550 39 552
subst 527 537 529 547 553
subst 527 529 519 535 554
s 518
= 1 526
+ 518 0
s 558
+ 525 0
s 560
= 561 506
add0 518
law 563
refl 559
law 565
subst 562 558 518 564 566
addS 518 0
law 568
subst 527 559 556 567 569
refl 524
law 571
subst 557 524 556 570 572
= 521 506
spec 542 1 543
refl 520
law 576
subst 574 25 518 575 577
subst 523 556 524 573 578
subst 523 524 519 555 579
subst 522 520 519 580 577
+ 528 1
+ 39 76
+ 583 5
= 584 1
+ 39 25
+ 39 509
= 587 105
refl 586
law 589
subst 588 25 518 575 590
+ 583 1
+ 39 77
= 592 593
+ 39 5
+ 595 1
= 596 531
all 597
spec 23 39 189
spec 598 17 599
spec 594 1 600
subst 585 586 519 591 601
= 505 13
= 498 1
= 1 538
= 538 1
+ 17 0
s 607
+ 76 0
s 609
= 610 506
add0 17
law 612
refl 608
law 614
subst 611 607 17 613 615
addS 17 0
law 617
subst 606 608 96 616 618
refl 536
law 620
subst 605 536 96 619 621
subst 604 536 528 544 622
refl 97
law 624
subst 603 96 528 623 625
subst 517 582 519 602 626
subst 517 519 520 581 627
subst 507 25 5 516 628
mp 98 504 629
intro 630
mp 503 189 631
intro 632
gen 633
mp 85 189 634
intro 635
dne 636
intro 637
gen 638
gen 639
mp 104 497 640
intro 641
+ 111 1
= 643 17
imp 644 79
all 645
imp 646 79
+ 194 1
= 648 76
imp 649 79
all 650
imp 651 79
+ 111 8
= 653 17
spec 650 8 189
+ 194 18
= 656 1
= 1 76
+ 111 5
= 1 659
refl 77
law 661
subst 660 77 17 189 662
refl 17
law 664
subst 658 17 77 663 665
= 656 13
= 1 111
+ 194 17
= 1 669
refl 659
law 671
subst 670 659 76 189 672
refl 76
law 674
subst 668 76 659 673 675
+ 5 111
+ 1 677
+ 659 1
+ 669 5
= 1 680
= 680 1
+ 677 1
+ 17 194
+ 684 5
= 685 1
+ 1 111
+ 5 687
+ 76 8
= 689 549
all 690
spec 34 5 189
spec 691 1 692
spec 32 111 693
+ 5 643
+ 194 5
+ 17 696
= 697 25
+ 1 194
= 648 699
spec 15 111 189
spec 700 1 701
refl 695
law 703
subst 698 643 687 702 704
+ 684 1
+ 17 648
= 706 707
+ 509 1
= 709 689
all 710
spec 23 5 189
spec 711 111 712
spec 708 1 713
subst 686 695 688 705 714
subst 686 688 678 694 715
= 680 13
spec 700 5 701
refl 679
law 719
subst 717 659 677 718 720
subst 682 683 678 716 721
subst 681 679 678 722 720
+ 111 13
+ 5 17
+ 194 725
= 726 1
+ 1 659
+ 5 669
= 729 8
refl 728
law 731
subst 730 659 677 718 732
+ 194 8
+ 5 648
= 734 735
+ 223 8
+ 223 1
+ 5 738
= 737 739
all 740
spec 34 111 189
spec 741 1 742
spec 736 5 743
subst 727 728 678 733 744
= 656 648
= 25 518
spec 15 5 189
spec 747 1 748
refl 653
law 750
subst 746 8 13 749 751
subst 657 724 678 745 752
subst 657 678 679 723 753
subst 667 659 76 676 754
subst 657 77 17 666 755
mp 654 655 756
intro 757
mp 652 189 758
intro 759
gen 760
mp 81 189 761
intro 762
dne 763
mp 647 189 764
intro 765
gen 766
mp 81 189 767
intro 768
dne 769
intro 770
intro 771
gen 772
gen 773
gen 774
mp 95 642 775
intro 776
* 57 506
* 5 506
* 17 779
= 778 780
imp 72 781
all 782
* 47 0
* 1 0
* 5 785
= 784 786
ind 72
* 57 0
= 789 1
= 0 1
* 5 0
* 17 0
= 793 58
= 1 792
mul0 1
law 796
refl 785
law 798
subst 795 785 0 797 799
refl 792
law 801
subst 794 0 785 800 802
= 1 793
mul0 5
law 805
subst 804 792 0 806 802
subst 791 792 786 803 807
mul0 47
law 809
subst 790 0 786 808 810
mp 787 788 811
* 76 17
* 813 6
= 814 1
+ 70 57
* 813 5
+ 817 813
= 818 1
+ 71 57
* 76 57
+ 821 813
= 822 1
+ 47 5
* 17 824
+ 57 17
* 76 826
* 76 1
= 827 828
* 17 6
= 1 830
mulS 5 1
law 832
refl 779
law 834
subst 831 779 824 833 835
refl 825
law 837
subst 829 824 779 836 838
= 1 827
+ 57 1
* 76 841
+ 821 828
= 842 843
* 111 8
* 111 5
* 111 1
+ 846 847
= 845 848
all 849
spec 62 17 189
spec 850 47 851
spec 844 5 852
subst 840 825 820 853 838
subst 823 825 780 839 854
+ 1 813
= 818 856
refl 816
law 858
subst 857 70 71 189 859
subst 819 820 780 855 860
mulS 57 1
law 862
subst 815 816 780 861 863
intro 864
gen 865
mp 783 812 866
gen 867
gen 868
mp 75 777 869
intro 870
+ 76 17
* 872 5
= 873 1
* 1 18
* 5 872
= 876 1
* 1 17
+ 878 52
* 5 76
* 5 17
+ 880 881
= 882 1
+ 58 52
* 76 5
+ 885 881
+ 885 1
= 886 887
spec 54 1 189
spec 53 5 889
refl 884
law 891
subst 888 52 47 890 892
+ 1 881
= 882 894
spec 53 17 889
refl 879
law 897
subst 895 878 58 896 898
subst 883 884 65 893 899
* 5 77
+ 880 47
= 901 902
spec 62 1 189
spec 61 17 904
spec 903 5 905
subst 877 879 65 900 906
* 872 1
* 1 872
= 908 909
spec 54 18 189
spec 910 1 911
subst 874 875 65 907 912
gen 913
gen 914
gen 915
mp 69 871 916
intro 917
+ 5 506
* 17 919
* 17 506
+ 57 921
= 920 922
imp 60 923
all 924
+ 1 0
* 5 926
+ 47 792
= 927 928
ind 60
+ 5 0
* 17 931
= 932 1
= 57 1
+ 47 0
+ 57 0
= 936 841
refl 935
law 938
subst 937 0 792 807 939
= 1 936
add0 47
law 942
subst 941 935 47 943 939
subst 934 935 928 940 944
= 932 58
add0 1
law 947
refl 927
law 949
subst 946 926 1 948 950
subst 933 47 928 945 951
mp 929 930 952
+ 17 6
* 76 954
= 955 1
* 17 9
s 18
* 76 958
= 959 1
+ 56 17
* 76 18
+ 962 76
= 963 1
+ 59 17
+ 813 885
+ 966 76
= 967 1
+ 58 17
+ 57 969
+ 885 76
+ 813 971
+ 813 1
= 972 973
* 76 6
= 1 975
mulS 17 1
law 977
refl 921
law 979
subst 976 921 969 978 980
refl 970
law 982
subst 974 969 921 981 983
+ 966 1
+ 813 887
= 985 986
* 111 76
+ 988 5
+ 989 1
+ 988 8
= 990 991
all 992
spec 23 57 189
spec 993 58 994
spec 987 17 995
subst 968 970 922 984 996
= 963 541
refl 961
law 999
subst 998 56 59 189 1000
subst 964 965 922 997 1001
mulS 17 8
law 1003
subst 960 961 922 1002 1004
= 955 828
addS 5 1
law 1007
refl 920
law 1009
subst 1006 919 9 1008 1010
subst 956 957 922 1005 1011
intro 1012
gen 1013
mp 925 953 1014
gen 1015
gen 1016
mp 63 918 1017
intro 1018
* 506 5
= 779 1020
imp 53 1021
all 1022
= 785 36
ind 53
= 792 1
* 0 5
= 1 1027
spec 37 1 189
refl 36
law 1030
subst 1028 36 0 1029 1031
subst 1026 0 36 1032 797
mp 1024 1025 1033
= 830 1
= 826 1
+ 52 5
* 6 17
= 1 1038
spec 50 1 189
spec 49 5 1040
refl 1020
law 1042
subst 1039 1020 1037 1041 1043
= 826 518
refl 824
law 1046
subst 1045 47 52 189 1047
subst 1036 1037 1020 1044 1048
subst 1035 824 1020 1049 833
intro 1050
gen 1051
mp 1023 1034 1052
gen 1053
mp 55 1019 1054
intro 1055
* 6 506
+ 779 506
= 1057 1058
imp 49 1059
all 1060
* 506 0
+ 785 0
= 1062 1063
ind 49
* 6 0
= 1066 1
+ 792 0
= 1 1068
add0 785
law 1070
refl 1063
law 1072
subst 1069 1063 785 1071 1073
subst 791 785 1063 1074 800
mul0 506
law 1076
subst 1067 0 1063 1075 1077
mp 1064 1065 1078
* 96 6
= 1080 1
+ 46 6
* 96 5
+ 1083 96
= 1084 1
+ 48 6
+ 57 5
+ 1087 96
= 1088 1
+ 48 5
s 1090
+ 1087 17
s 1092
= 1093 1
+ 824 1
s 1095
+ 826 5
s 1097
= 1098 1
+ 824 506
+ 826 6
+ 1 6
= 1101 1102
refl 1100
law 1104
subst 1103 824 779 836 1105
= 1 1101
addS 824 1
law 1108
subst 1107 1100 1096 1109 1105
subst 1099 1100 1058 1106 1110
= 1093 506
+ 1087 1
+ 841 5
= 1113 1114
+ 813 5
+ 1116 1
+ 973 5
= 1117 1118
all 1119
spec 29 47 189
spec 1120 1 1121
spec 1115 5 1122
refl 1091
law 1124
subst 1112 1090 1095 1123 1125
subst 1094 1096 1058 1111 1126
addS 48 5
law 1128
subst 1089 1091 1058 1127 1129
+ 1 96
= 1084 1131
refl 1082
law 1133
subst 1132 46 48 189 1134
subst 1085 1086 1058 1130 1135
mulS 6 1
law 1137
subst 1081 1082 1058 1136 1138
intro 1139
gen 1140
mp 1061 1079 1141
gen 1142
mp 51 1056 1143
intro 1144
* 39 506
= 1146 506
imp 44 1147
all 1148
* 39 0
= 1150 0
ind 44
mul0 39
law 1153
mp 1151 1152 1154
* 39 6
= 1156 1
+ 43 39
* 39 5
+ 1159 39
= 1160 1
+ 43 0
s 1162
+ 1159 0
s 1164
= 1165 1
s 43
s 1159
= 1168 506
refl 1167
law 1170
subst 1169 43 1 189 1171
= 1165 506
add0 43
law 1174
refl 1163
law 1176
subst 1173 1162 43 1175 1177
subst 1166 1167 506 1172 1178
addS 43 0
law 1180
subst 1161 1163 506 1179 1181
mulS 39 1
law 1183
subst 1157 1158 506 1182 1184
intro 1185
gen 1186
mp 1149 1155 1187
mp 45 1145 1188
intro 1189
* 5 39
= 1191 1
+ 785 1
+ 792 5
= 1194 1
spec 3 1 189
= 1194 13
refl 1193
law 1198
subst 1197 785 0 797 1199
subst 1195 2 1 1196 1200
mulS 1 0
law 1202
subst 1192 1193 1 1201 1203
gen 1204
mp 42 1190 1205
intro 1206
* 0 506
= 1208 0
imp 37 1209
all 1210
* 0 0
= 1212 0
ind 37
mul0 0
law 1215
mp 1213 1214 1216
* 0 6
= 1218 1
+ 36 0
+ 1027 0
= 1221 1
add0 36
law 1223
subst 1222 36 0 189 1224
mulS 0 1
law 1226
subst 1219 1220 0 1225 1227
intro 1228
gen 1229
mp 1211 1217 1230
mp 38 1207 1231
intro 1232
+ 76 18
= 1234 1
+ 872 5
= 1236 1
+ 725 1
+ 17 76
+ 1239 1
+ 17 77
= 1240 1241
spec 711 17 712
spec 1242 1 1243
= 1236 13
spec 542 5 543
refl 19
law 1247
subst 1245 18 725 1246 1248
subst 1237 1238 31 1244 1249
= 1 1236
+ 872 1
+ 76 25
= 1252 1253
= 679 653
all 1255
spec 23 17 189
spec 1256 5 1257
spec 1254 1 1258
subst 1251 19 20 1259 1248
subst 1235 19 31 1250 1260
gen 1261
gen 1262
gen 1263
mp 35 1233 1264
intro 1265
+ 17 13
+ 509 17
= 1 1268
spec 1256 1 1257
spec 710 5 1270
refl 26
law 1272
subst 1269 26 1267 1271 1273
= 1234 77
refl 20
law 1276
subst 1275 8 13 749 1277
subst 1235 1267 26 1274 1278
subst 1237 20 26 1279 1259
gen 1280
gen 1281
gen 1282
mp 30 1266 1283
intro 1284
+ 18 506
+ 17 919
= 1286 1287
imp 21 1288
all 1289
+ 8 0
+ 5 926
= 1291 1292
ind 21
+ 18 0
= 1295 1
= 18 25
= 1 931
refl 926
law 1299
subst 1298 926 1 948 1300
refl 8
law 1302
subst 1297 1 926 1301 1303
add0 8
law 1305
subst 1296 8 1292 1304 1306
mp 1293 1294 1307
+ 872 6
= 1309 1
s 19
s 1236
= 1312 1
s 20
s 1234
= 1315 1
+ 17 9
+ 76 958
= 1318 77
= 1 954
refl 919
law 1321
subst 1320 919 9 1008 1322
refl 1317
law 1324
subst 1319 9 919 1323 1325
= 1 1318
addS 17 8
law 1328
subst 1327 1317 1314 1329 1325
subst 1316 1317 1287 1326 1330
= 1312 506
refl 1311
law 1333
subst 1332 19 20 189 1334
subst 1313 1314 1287 1331 1335
addS 18 1
law 1337
subst 1310 1311 1287 1336 1338
intro 1339
gen 1340
mp 1290 1308 1341
gen 1342
gen 1343
mp 24 1285 1344
intro 1345
+ 506 5
= 919 1347
imp 14 1348
all 1349
= 926 2
ind 14
= 931 1
+ 0 5
= 1 1354
refl 2
law 1356
subst 1355 2 1 1196 1357
subst 1353 1 2 1358 948
mp 1351 1352 1359
= 954 1
= 958 1
s 13
+ 6 17
= 1 1364
spec 11 1 189
spec 10 5 1366
refl 1347
law 1368
subst 1365 1347 1363 1367 1369
= 958 506
refl 9
law 1372
subst 1371 8 13 189 1373
subst 1362 1363 1347 1370 1374
subst 1361 9 1347 1375 1008
intro 1376
gen 1377
mp 1350 1360 1378
gen 1379
mp 16 1346 1380
intro 1381
+ 6 506
s 919
= 1383 1384
imp 10 1385
all 1386
+ 506 0
s 926
= 1388 1389
ind 10
+ 6 0
= 1392 1
= 6 506
refl 506
law 1395
subst 1394 1 926 1301 1396
add0 506
law 1398
subst 1393 506 1389 1397 1399
mp 1390 1391 1400
+ 96 6
= 1402 1
s 7
+ 96 5
s 1405
= 1406 1
s 9
s 958
= 1409 506
refl 1408
law 1411
subst 1410 9 919 1323 1412
= 1406 506
refl 1404
law 1415
subst 1414 7 9 189 1416
subst 1407 1408 1384 1413 1417
addS 6 1
law 1419
subst 1403 1404 1384 1418 1420
intro 1421
gen 1422
mp 1387 1401 1423
gen 1424
mp 12 1382 1425
intro 1426
+ 0 506
= 1428 506
imp 3 1429
all 1430
+ 0 0
= 1432 0
ind 3
add0 0
law 1435
mp 1433 1434 1436
+ 0 6
= 1438 1
s 2
s 1354
= 1441 506
refl 1440
law 1443
subst 1442 2 1 189 1444
addS 0 1
law 1446
subst 1439 1440 506 1445 1447
intro 1448
gen 1449
mp 1431 1437 1450
mp 4 1427 1451"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2))) + n4) = ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n3) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3)))))) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n2) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2))))) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n2) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2)))))) + n3) = ((n1 * n1) * (n1 * n1))) → False)) → False)))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n3) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1))) + n4) = ((n1 * n1) * (n1 * n1))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2)))) + n4) = ((n1 * n1) * (n1 * n1))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2))) + n4) = ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n3) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n2) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2))))) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ ((n1 * n1) * (((((Nat.succ (Nat.succ 0)) * n0) * n2) * n1) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n2 * n2)))))) + n3) = ((n1 * n1) * (n1 * n1))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * n0) * n3) + ((Nat.succ 0) + ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (n3 * n3))))) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1))) + n4) = ((n1 * n1) * (n1 * n1)))) ∧ (∃ n4 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n2) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n2 * n2)))) + n4) = ((n1 * n1) * (n1 * n1)))))))))))))) :=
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
