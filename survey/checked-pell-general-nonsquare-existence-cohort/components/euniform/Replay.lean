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
+ 10 2
= 11 4
imp 12 6
all 13
imp 14 6
* 4 4
* 16 16
v n2
* 18 18
* 17 19
s 20
+ 21 2
v n4
* 10 10
* 23 24
* 17 25
s 1
* 23 16
* 28 10
* 29 4
* 27 30
+ 31 16
+ 26 32
= 22 33
imp 34 6
all 35
imp 36 6
s 26
+ 38 2
* 27 28
+ 40 1
* 41 24
+ 32 42
+ 20 43
= 39 44
imp 45 6
all 46
imp 47 6
s 19
+ 49 2
s 27
s 51
* 52 23
+ 53 27
+ 25 54
= 50 55
imp 56 6
all 57
imp 58 6
s 25
+ 60 2
+ 19 54
= 61 62
imp 63 6
all 64
imp 65 6
imp 66 6
imp 59 67
imp 68 6
imp 48 69
imp 37 70
imp 15 71
imp 9 72
all 73
all 74
all 75
all 76"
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
+ 119 17
+ 125 1
+ 104 5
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
* 119 17
+ 138 1
* 104 5
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 17
+ 151 1
= 152 6
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 7 5
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 1 0
imp 166 86
s 1
= 5 168
imp 169 86
all 170
imp 171 86
imp 167 172
all 173
imp 100 86
= 8 17
imp 176 86
all 177
imp 178 86
imp 175 179
all 180
all 181
imp 96 86
= 152 5
imp 184 86
all 185
imp 186 86
imp 183 187
imp 100 188
all 189
all 190
= 7 17
imp 192 86
all 193
imp 194 86
imp 175 195
all 196
all 197
s 140
+ 199 1
= 200 66
imp 201 86
all 202
imp 203 86
s 104
+ 205 1
= 206 17
imp 207 86
all 208
imp 209 86
imp 204 210
all 211
all 212
all 213
+ 51 1
= 215 17
imp 216 86
all 217
imp 218 86
= 215 5
imp 220 86
all 221
imp 222 86
= 215 66
imp 224 86
all 225
imp 226 86
imp 223 227
imp 219 228
all 229
all 230
* 5 5
* 119 232
s 233
+ 234 1
* 17 17
s 51
s 237
s 238
* 239 119
+ 240 237
+ 236 241
= 235 242
imp 243 86
all 244
imp 245 86
s 236
+ 247 1
+ 233 241
= 248 249
imp 250 86
all 251
imp 252 86
hyp
* 104 104
* 255 255
* 236 256
s 257
+ 258 1
* 249 256
= 259 260
imp 261 86
all 262
imp 263 86
* 255 5
s 265
+ 266 1
v n5
* 268 236
* 239 268
+ 270 237
+ 269 271
* 272 5
= 267 273
imp 274 86
all 275
imp 276 86
s 255
+ 278 1
= 279 272
imp 280 86
all 281
imp 282 86
imp 277 283
* 236 236
* 119 119
* 286 5
s 287
+ 288 1
= 289 66
imp 290 86
all 291
imp 292 86
s 286
+ 294 1
= 295 17
imp 296 86
all 297
imp 298 86
imp 293 299
all 300
* 1 1
* 104 302
* 239 104
+ 304 237
+ 303 305
spec 213 232 254
spec 301 306 307
spec 284 285 308
* 256 236
s 310
+ 311 1
= 312 260
imp 313 86
all 314
imp 315 86
= 259 311
imp 317 86
all 318
imp 319 86
* 286 286
* 255 321
s 322
+ 323 1
* 321 255
s 325
= 324 326
imp 327 86
all 328
imp 329 86
+ 326 1
= 331 5
imp 332 86
all 333
imp 334 86
= 324 5
imp 336 86
all 337
imp 338 86
imp 335 339
imp 330 340
* 306 285
* 268 268
* 343 343
* 286 344
s 345
+ 346 1
= 347 17
imp 348 86
all 349
imp 350 86
= 347 5
imp 352 86
all 353
imp 354 86
imp 100 355
imp 351 356
all 357
* 285 232
s 359
* 232 285
s 361
spec 117 362 254
spec 358 360 363
spec 341 342 364
= 362 360
= 258 1
imp 367 339
spec 102 362 254
spec 368 360 369
* 17 236
* 17 371
* 5 372
* 5 373
+ 51 374
= 1 311
= 311 1
+ 374 51
* 104 255
* 104 379
* 17 380
* 17 381
+ 382 1
+ 1 382
= 383 384
spec 15 374 254
spec 385 51 386
s 374
+ 382 51
= 1 389
= 389 1
+ 374 0
s 392
+ 382 0
s 394
= 395 168
add0 374
law 397
refl 393
law 399
subst 396 392 374 398 400
addS 374 0
law 402
subst 391 393 388 401 403
refl 378
law 405
subst 390 378 388 404 406
= 311 168
= 310 1
* 372 232
* 380 236
= 411 1
* 5 371
* 5 413
* 17 414
* 17 379
* 17 416
* 104 417
= 418 1
* 17 413
* 5 420
* 104 416
* 17 422
= 423 67
= 422 1
* 5 17
* 426 371
* 17 104
* 428 1
* 104 1
* 17 430
= 429 431
* 140 1
* 104 56
= 433 434
all 435
spec 83 5 254
spec 436 17 437
spec 432 371 438
* 66 371
* 104 17
* 441 379
* 1 379
= 442 443
* 1 104
= 430 445
spec 63 17 254
spec 446 5 447
refl 440
law 449
subst 444 66 426 448 450
= 1 442
* 441 1
* 104 67
= 453 454
* 119 5
* 456 1
* 119 56
= 457 458
all 459
spec 83 17 254
spec 460 5 461
spec 455 371 462
subst 452 440 420 463 450
subst 425 440 427 451 464
subst 425 427 373 439 465
refl 421
law 467
subst 424 420 373 466 468
* 426 413
spec 432 413 438
* 66 413
* 441 416
* 1 416
= 473 474
refl 472
law 476
subst 475 66 426 448 477
= 1 473
spec 455 413 462
subst 479 472 415 480 477
subst 419 472 470 478 481
subst 419 470 421 471 482
subst 419 421 374 469 483
* 371 232
* 17 485
* 379 236
* 104 487
= 488 430
= 487 1
* 5 236
* 5 491
* 17 492
* 17 255
* 17 494
* 104 495
= 496 1
* 17 491
* 5 498
* 104 494
* 17 500
= 501 67
= 500 1
* 426 236
spec 432 236 438
* 66 236
* 441 255
* 1 255
= 507 508
refl 506
law 510
subst 509 66 426 448 511
= 1 507
spec 455 236 462
subst 513 506 498 514 511
subst 503 506 504 512 515
subst 503 504 413 505 516
refl 499
law 518
subst 502 498 413 517 519
* 426 491
spec 432 491 438
* 66 491
* 441 494
* 1 494
= 524 525
refl 523
law 527
subst 526 66 426 448 528
= 1 524
spec 455 491 462
subst 530 523 493 531 528
subst 497 523 521 529 532
subst 497 521 499 522 533
subst 497 499 414 520 534
* 236 232
* 17 536
* 255 236
* 104 538
= 539 430
= 538 1
* 5 426
* 17 542
* 17 428
* 104 544
= 545 1
* 17 426
* 5 547
* 104 428
* 17 549
= 550 67
= 549 1
* 426 17
spec 432 17 438
* 66 17
* 441 104
= 556 445
refl 555
law 558
subst 557 66 426 448 559
= 1 556
spec 455 17 462
subst 561 555 547 562 559
subst 552 555 553 560 563
subst 552 553 491 554 564
refl 548
law 566
subst 551 547 491 565 567
* 426 426
spec 432 426 438
* 66 426
* 441 428
* 1 428
= 572 573
refl 571
law 575
subst 574 66 426 448 576
= 1 572
spec 455 426 462
subst 578 571 543 579 576
subst 546 571 569 577 580
subst 546 569 548 570 581
subst 546 548 492 568 582
* 17 232
* 17 584
* 104 236
* 104 586
= 587 430
= 586 1
* 5 66
* 17 441
= 591 67
refl 590
law 593
subst 592 66 426 448 594
* 426 5
spec 432 5 438
* 66 5
* 441 17
* 1 17
= 599 600
refl 598
law 602
subst 601 66 426 448 603
= 1 599
spec 455 5 462
subst 605 598 584 606 603
subst 589 598 596 604 607
subst 589 596 590 597 608
subst 589 590 542 595 609
refl 585
law 611
subst 588 584 542 610 612
* 255 1
* 104 430
= 614 615
spec 460 17 461
spec 616 232 617
subst 541 585 543 613 618
subst 541 543 492 583 619
refl 537
law 621
subst 540 536 492 620 622
* 379 1
* 104 614
= 624 625
spec 460 236 461
spec 626 232 627
subst 490 537 493 623 628
subst 490 493 414 535 629
refl 486
law 631
subst 489 485 414 630 632
* 380 1
* 104 624
= 634 635
spec 460 371 461
spec 636 232 637
subst 412 486 415 633 638
subst 412 415 374 484 639
* 1 236
= 310 641
spec 616 236 617
refl 359
law 644
subst 642 285 372 643 645
subst 409 410 374 640 646
refl 360
law 648
subst 408 359 374 647 649
subst 377 388 378 407 650
subst 377 378 375 387 651
subst 376 360 375 652 649
= 258 168
= 257 1
* 232 372
* 236 1
* 17 67
= 657 658
spec 436 5 437
spec 659 372 660
= 257 657
refl 361
law 663
subst 662 285 372 643 664
subst 655 656 374 661 665
refl 362
law 667
subst 654 361 374 666 668
subst 367 388 378 407 669
subst 367 378 375 387 670
subst 367 375 360 653 671
mp 366 370 672
mp 320 365 673
* 256 233
* 241 256
+ 675 676
+ 677 1
= 678 260
imp 679 86
all 680
imp 681 86
= 312 677
imp 683 86
all 684
imp 685 86
* 321 269
* 271 321
+ 687 688
= 331 689
imp 690 86
all 691
imp 692 86
+ 689 1
= 694 5
imp 695 86
all 696
imp 697 86
imp 698 335
imp 693 699
* 344 286
s 701
+ 702 1
= 703 17
imp 704 86
all 705
imp 706 86
= 703 5
imp 708 86
all 709
imp 710 86
imp 100 711
imp 707 712
all 713
* 285 303
* 305 285
+ 715 716
spec 117 360 254
spec 714 717 718
spec 700 342 719
* 119 255
* 721 5
* 722 104
* 237 723
+ 724 255
+ 675 725
+ 726 1
= 727 677
imp 728 86
all 729
imp 730 86
= 312 726
imp 732 86
all 733
imp 734 86
* 268 286
* 736 17
* 737 119
* 237 738
+ 739 286
+ 687 740
= 331 741
imp 742 86
all 743
imp 744 86
+ 741 1
= 746 5
imp 747 86
all 748
imp 749 86
imp 750 335
imp 745 751
* 586 1
* 753 17
* 237 754
+ 755 236
+ 715 756
spec 714 757 718
spec 752 717 758
mp 735 759 254
+ 725 1
= 761 676
imp 762 86
all 763
imp 764 86
+ 675 1
= 766 675
imp 767 86
all 768
imp 769 86
+ 687 1
= 771 687
imp 772 86
all 773
imp 774 86
+ 740 1
= 776 5
imp 777 86
all 778
imp 779 86
+ 687 5
= 746 781
imp 782 86
all 783
imp 784 86
imp 780 785
imp 775 786
v n6
* 788 255
* 344 789
+ 790 1
= 791 790
imp 792 86
all 793
imp 794 86
+ 790 17
+ 796 1
+ 790 5
= 797 798
imp 799 86
all 800
imp 801 86
imp 100 802
imp 795 803
all 804
* 788 788
* 806 806
v n7
* 808 286
* 807 809
+ 810 1
= 811 104
imp 812 86
all 813
imp 814 86
+ 810 17
+ 816 1
= 817 127
imp 818 86
all 819
imp 820 86
imp 100 821
imp 815 822
all 823
all 824
spec 136 715 254
spec 825 715 826
spec 805 756 827
spec 787 716 828
spec 89 715 254
mp 770 829 830
* 237 119
+ 832 51
* 833 256
+ 834 1
= 835 676
imp 836 86
all 837
imp 838 86
= 761 834
imp 840 86
all 841
imp 842 86
* 237 268
+ 844 51
* 845 321
= 776 846
imp 847 86
all 848
imp 849 86
+ 846 1
= 851 5
imp 852 86
all 853
imp 854 86
imp 855 780
imp 850 856
* 788 343
* 858 104
* 859 268
* 237 860
+ 861 343
+ 862 1
= 863 17
imp 864 86
all 865
imp 866 86
= 863 5
imp 868 86
all 869
imp 870 86
imp 100 871
imp 867 872
all 873
* 237 104
+ 875 51
* 876 285
spec 117 756 254
spec 874 877 878
spec 857 716 879
= 761 725
imp 881 86
all 882
imp 883 86
= 776 740
imp 885 86
all 886
imp 887 86
imp 780 780
imp 888 889
spec 874 756 878
spec 890 877 891
= 756 756
= 725 1
imp 894 780
spec 102 756 254
spec 895 756 896
refl 756
law 898
mp 893 897 899
mp 884 892 900
* 832 256
+ 902 256
+ 903 1
= 904 834
imp 905 86
all 906
imp 907 86
= 761 903
imp 909 86
all 910
imp 911 86
* 844 321
+ 913 321
= 776 914
imp 915 86
all 916
imp 917 86
+ 914 1
= 919 5
imp 920 86
all 921
imp 922 86
imp 923 780
imp 918 924
* 875 285
+ 926 285
spec 874 927 878
spec 925 877 928
+ 255 1
= 930 256
imp 931 86
all 932
imp 933 86
+ 724 1
= 935 902
imp 936 86
all 937
imp 938 86
+ 739 1
= 940 913
imp 941 86
all 942
imp 943 86
+ 286 1
= 945 5
imp 946 86
all 947
imp 948 86
+ 913 5
= 776 950
imp 951 86
all 952
imp 953 86
imp 949 954
imp 944 955
+ 861 1
* 237 788
* 958 344
= 957 959
imp 960 86
all 961
imp 962 86
+ 861 17
+ 964 1
+ 959 5
= 965 966
imp 967 86
all 968
imp 969 86
imp 100 970
imp 963 971
all 972
* 808 806
* 974 119
* 975 788
* 237 976
+ 977 1
= 978 104
imp 979 86
all 980
imp 981 86
+ 977 17
+ 983 1
= 984 127
imp 985 86
all 986
imp 987 86
imp 100 988
imp 982 989
all 990
all 991
spec 136 755 254
spec 992 926 993
spec 973 236 994
spec 956 285 995
* 721 104
* 237 997
* 5 998
+ 999 1
= 1000 902
imp 1001 86
all 1002
imp 1003 86
= 935 999
imp 1005 86
all 1006
imp 1007 86
* 736 119
* 237 1009
* 17 1010
= 940 1011
imp 1012 86
all 1013
imp 1014 86
+ 1011 1
= 1016 5
imp 1017 86
all 1018
imp 1019 86
= 940 5
imp 1021 86
all 1022
imp 1023 86
imp 1020 1024
imp 1015 1025
= 957 17
imp 1027 86
all 1028
imp 1029 86
= 957 5
imp 1031 86
all 1032
imp 1033 86
imp 100 1034
imp 1030 1035
all 1036
* 586 17
* 237 1038
* 1 1039
spec 117 755 254
spec 1037 1040 1041
spec 1026 926 1042
= 755 1040
= 724 1
imp 1045 1024
spec 102 755 254
spec 1046 1040 1047
* 17 544
* 1 1049
+ 1050 1050
= 1 999
= 999 1
+ 1049 1049
* 1 1054
* 104 119
* 104 1056
* 104 1057
+ 1058 1
* 5 1059
* 5 1058
+ 1061 56
= 1060 1062
spec 71 1 254
spec 70 1049 1064
spec 1063 1049 1065
= 999 56
= 998 1
+ 51 51
* 1069 1049
* 1069 1058
= 1071 1
* 51 1049
+ 1073 1073
* 51 1058
+ 1075 1075
= 1076 1
+ 1049 1073
+ 1058 1075
= 1079 1059
spec 53 1049 254
refl 1078
law 1082
subst 1080 1073 1049 1081 1083
+ 1 1075
= 1076 1085
refl 1074
law 1087
subst 1086 1073 1049 1081 1088
subst 1077 1078 1054 1084 1089
* 1069 1
+ 52 52
= 1091 1092
+ 51 5
* 1094 1
+ 52 56
= 1095 1096
all 1097
spec 77 51 254
spec 1098 51 1099
spec 1093 1049 1100
subst 1072 1074 1054 1090 1101
* 1069 1038
* 1069 997
= 1104 1091
= 997 1
* 544 17
* 1057 104
= 1108 1
* 428 17
* 17 1110
* 1056 104
* 104 1112
= 1113 430
= 1112 1
* 119 104
* 104 1116
= 1117 430
* 119 1
* 1 119
= 1119 1120
spec 63 104 254
spec 1121 17 1122
refl 591
law 1124
subst 1118 441 428 1123 1125
* 1056 1
* 104 1119
= 1127 1128
spec 460 104 461
spec 1129 17 1130
subst 1115 591 544 1126 1131
refl 1111
law 1133
subst 1114 1110 544 1132 1134
* 1057 1
* 104 1127
= 1136 1137
spec 460 428 461
spec 1138 17 1139
subst 1109 1111 1049 1135 1140
= 997 445
= 721 1
* 1116 104
= 1144 445
refl 599
law 1146
subst 1145 441 428 1123 1147
= 1 1144
* 1116 1
* 119 430
= 1150 1151
* 268 5
* 1153 1
* 268 56
= 1154 1155
all 1156
spec 83 104 254
spec 1157 17 1158
spec 1152 17 1159
subst 1149 599 586 1160 1147
subst 1143 599 1110 1148 1161
subst 1143 1110 591 1131 1162
subst 1143 591 544 1126 1163
refl 1038
law 1165
subst 1142 586 544 1164 1166
subst 1106 1107 1049 1141 1167
refl 1103
law 1169
subst 1105 1038 1049 1168 1170
* 1 997
= 998 1172
= 1 1069
= 1069 1
+ 51 0
s 1176
= 1177 168
add0 51
law 1179
refl 1177
law 1181
subst 1178 1176 51 1180 1182
addS 51 0
law 1184
subst 1175 1177 237 1183 1185
refl 1069
law 1187
subst 1174 1069 237 1186 1188
refl 1039
law 1190
subst 1173 237 1069 1189 1191
subst 1068 1103 1070 1171 1192
subst 1068 1070 1054 1102 1193
refl 1040
law 1195
subst 1067 1039 1054 1194 1196
subst 1053 1055 1051 1066 1197
subst 1052 1040 1051 1198 1196
* 1069 1050
* 1069 1061
= 1201 1
* 51 1050
+ 1203 1203
* 51 1061
+ 1205 1205
= 1206 1
+ 1050 1203
+ 1061 1205
+ 1061 1
= 1209 1210
spec 53 1050 254
refl 1208
law 1213
subst 1211 1203 1050 1212 1214
+ 1 1205
= 1206 1216
refl 1204
law 1218
subst 1217 1203 1050 1212 1219
subst 1207 1208 1051 1215 1220
spec 1093 1050 1100
subst 1202 1204 1051 1221 1222
* 1069 754
* 1069 723
= 1225 1091
= 723 1
* 1 544
* 1228 17
* 5 1057
* 1230 104
= 1231 1
* 1 1107
* 5 1108
= 1234 56
refl 1233
law 1236
subst 1235 1107 1049 1141 1237
* 1230 1
* 5 1136
= 1239 1240
spec 83 1 254
spec 82 544 1242
spec 1241 17 1243
subst 1232 1233 1050 1238 1244
= 723 445
= 722 1
* 544 1
* 1057 5
= 1249 1
* 17 573
* 5 1056
* 104 1252
= 1253 1
* 600 428
* 5 104
* 1256 1
* 5 430
= 1257 1258
spec 82 17 1242
spec 1259 428 1260
* 67 428
* 140 1056
* 1 1056
= 1263 1264
spec 446 1 447
refl 1262
law 1267
subst 1265 67 600 1266 1268
= 1 1263
spec 460 1 461
spec 435 428 1271
subst 1270 1262 1251 1272 1268
subst 1254 1262 1255 1269 1273
subst 1254 1255 1228 1261 1274
* 17 429
* 1056 5
* 104 1277
= 1278 430
= 1277 1
* 17 445
* 5 119
* 104 1282
= 1283 1
* 600 104
spec 1259 104 1260
* 67 104
* 140 119
= 1288 1120
refl 1287
law 1290
subst 1289 67 600 1266 1291
= 1 1288
spec 435 104 1271
subst 1293 1287 1281 1294 1291
subst 1284 1287 1285 1292 1295
subst 1284 1285 573 1286 1296
* 104 456
= 1298 430
spec 1121 1 1122
refl 431
law 1301
subst 1299 430 445 1300 1302
spec 1129 1 1130
subst 1280 431 1281 1303 1304
subst 1280 1281 573 1297 1305
refl 1276
law 1307
subst 1279 429 573 1306 1308
spec 1138 1 1139
subst 1250 1276 1251 1309 1310
subst 1250 1251 1228 1275 1311
= 722 61
refl 753
law 1314
subst 1313 586 544 1164 1315
subst 1247 1248 1228 1312 1316
refl 754
law 1318
subst 1246 753 1228 1317 1319
subst 1227 1229 1050 1245 1320
refl 1224
law 1322
subst 1226 754 1050 1321 1323
* 1 723
= 724 1325
refl 755
law 1327
subst 1326 237 1069 1189 1328
subst 1045 1224 1200 1324 1329
subst 1045 1200 1051 1223 1330
subst 1045 1051 1040 1199 1331
mp 1044 1048 1332
mp 1008 1043 1333
* 104 998
+ 1335 1
= 1336 902
imp 1337 86
all 1338
imp 1339 86
= 1000 1335
imp 1341 86
all 1342
imp 1343 86
* 119 1010
= 1016 1345
imp 1346 86
all 1347
imp 1348 86
+ 1345 1
= 1350 5
imp 1351 86
all 1352
imp 1353 86
imp 1354 1020
imp 1349 1355
* 858 268
* 237 1357
* 104 1358
+ 1359 1
= 1360 17
imp 1361 86
all 1362
imp 1363 86
= 1360 5
imp 1365 86
all 1366
imp 1367 86
imp 100 1368
imp 1364 1369
all 1370
* 17 1039
spec 117 1040 254
spec 1371 1372 1373
spec 1356 926 1374
+ 998 1
= 1376 998
imp 1377 86
all 1378
imp 1379 86
= 8 104
imp 1381 86
all 1382
imp 1383 86
= 25 119
imp 1385 86
all 1386
imp 1387 86
+ 1010 1
= 1389 5
imp 1390 86
all 1391
imp 1392 86
= 1016 456
imp 1394 86
all 1395
imp 1396 86
imp 1393 1397
imp 1388 1398
= 105 268
imp 1400 86
all 1401
imp 1402 86
+ 441 1
= 1404 1153
imp 1405 86
all 1406
imp 1407 86
imp 100 1408
imp 1403 1409
all 1410
spec 149 1 254
spec 148 17 1412
spec 1411 1039 1413
spec 1399 1039 1414
mp 1384 1415 254
spec 89 1039 254
mp 1380 1416 1417
mp 1344 1375 1418
= 1372 926
= 1335 1
imp 1421 1354
spec 102 1372 254
spec 1422 926 1423
* 17 1049
+ 1425 1425
= 1 902
= 902 1
+ 104 104
* 1429 372
+ 119 119
* 1431 380
= 1432 1
* 104 372
+ 1434 1434
* 119 380
+ 1436 1436
= 1437 1
+ 1425 1434
* 104 1058
+ 1440 1436
+ 1440 1
= 1441 1442
= 1436 1
* 104 371
* 17 1445
* 119 379
* 104 1447
= 1448 430
= 1447 1
* 17 586
* 104 721
= 1452 430
refl 1451
law 1454
subst 1453 586 544 1164 1455
* 428 236
spec 1129 236 1130
* 441 236
* 1116 255
= 1460 508
refl 1459
law 1462
subst 1461 441 428 1123 1463
= 1 1460
spec 1152 236 1159
subst 1465 1459 1445 1466 1463
subst 1450 1459 1457 1464 1467
subst 1450 1457 1451 1458 1468
subst 1450 1451 1049 1456 1469
refl 1446
law 1471
subst 1449 1445 1049 1470 1472
* 428 371
spec 1129 371 1130
* 441 371
* 1116 379
= 1477 443
refl 1476
law 1479
subst 1478 441 428 1123 1480
= 1 1477
spec 1152 371 1159
subst 1482 1476 1434 1483 1480
subst 1444 1476 1474 1481 1484
subst 1444 1474 1446 1475 1485
subst 1444 1446 1425 1473 1486
refl 1439
law 1488
subst 1443 1434 1425 1487 1489
+ 1 1436
= 1437 1491
refl 1435
law 1493
subst 1492 1434 1425 1487 1494
subst 1438 1439 1426 1490 1495
* 1431 1
+ 1119 1119
= 1497 1498
+ 268 5
* 1500 1
* 268 1
+ 1502 56
= 1501 1503
all 1504
spec 77 104 254
spec 1505 104 1506
spec 1499 372 1507
subst 1433 1435 1426 1496 1508
* 1429 285
* 1431 256
= 1511 1497
refl 1510
law 1513
subst 1512 285 372 643 1514
* 1 256
= 902 1516
= 832 1
* 1069 104
* 1069 119
= 1520 1
* 51 104
+ 1522 1522
* 51 119
+ 1524 1524
= 1525 1
+ 104 1522
+ 119 1524
= 1528 120
spec 53 104 254
refl 1527
law 1531
subst 1529 1522 104 1530 1532
+ 1 1524
= 1525 1534
refl 1523
law 1536
subst 1535 1522 104 1530 1537
subst 1526 1527 1429 1533 1538
spec 1093 104 1100
subst 1521 1523 1429 1539 1540
= 832 1120
refl 875
law 1543
subst 1542 237 1069 1189 1544
subst 1518 1519 1429 1541 1545
refl 926
law 1547
subst 1517 875 1429 1546 1548
subst 1428 1510 1430 1515 1549
subst 1428 1430 1426 1509 1550
subst 1427 926 1426 1551 1548
* 17 1054
* 104 1059
+ 1440 430
= 1554 1555
* 119 8
+ 456 1119
= 1557 1558
all 1559
spec 71 17 254
spec 1560 1049 1561
spec 1556 1049 1562
= 1335 430
refl 1372
law 1565
subst 1564 1039 1054 1194 1566
subst 1421 1553 1426 1563 1567
subst 1421 1426 926 1552 1568
mp 1420 1424 1569
mp 1340 1419 1570
mp 1004 1334 1571
mp 939 996 1572
* 51 255
+ 1574 1
= 1575 256
imp 1576 86
all 1577
imp 1578 86
= 930 1574
imp 1580 86
all 1581
imp 1582 86
* 51 286
= 945 1584
imp 1585 86
all 1586
imp 1587 86
+ 1584 1
= 1589 5
imp 1590 86
all 1591
imp 1592 86
imp 1593 949
imp 1588 1594
+ 343 1
= 1596 17
imp 1597 86
all 1598
imp 1599 86
= 1596 5
imp 1601 86
all 1602
imp 1603 86
imp 100 1604
imp 1600 1605
all 1606
* 51 236
spec 117 236 254
spec 1607 1608 1609
spec 1595 285 1610
= 236 1608
= 255 1
imp 1613 949
spec 102 236 254
spec 1614 1608 1615
= 1 1574
spec 53 236 254
refl 1608
law 1619
subst 1617 1608 236 1618 1620
mp 1612 1616 1621
mp 1583 1611 1622
+ 256 1
= 1624 256
imp 1625 86
all 1626
imp 1627 86
= 1589 321
imp 1629 86
all 1630
imp 1631 86
+ 321 1
= 1633 5
imp 1634 86
all 1635
imp 1636 86
imp 1637 1593
imp 1632 1638
* 51 343
+ 1640 1
= 1641 17
imp 1642 86
all 1643
imp 1644 86
= 1641 5
imp 1646 86
all 1647
imp 1648 86
imp 100 1649
imp 1645 1650
all 1651
spec 117 1608 254
spec 1652 285 1653
spec 1639 285 1654
= 930 255
imp 1656 86
all 1657
imp 1658 86
= 215 255
imp 1660 86
all 1661
imp 1662 86
= 215 286
imp 1664 86
all 1665
imp 1666 86
= 1589 287
imp 1668 86
all 1669
imp 1670 86
imp 949 1671
imp 1667 1672
= 215 343
imp 1674 86
all 1675
imp 1676 86
* 51 17
+ 1678 1
* 343 5
= 1679 1680
imp 1681 86
all 1682
imp 1683 86
imp 100 1684
imp 1677 1685
all 1686
= 215 104
imp 1688 86
all 1689
imp 1690 86
= 1679 140
imp 1692 86
all 1693
imp 1694 86
imp 100 1695
imp 1691 1696
all 1697
all 1698
spec 149 51 254
spec 1699 236 1700
spec 1687 236 1701
spec 1673 236 1702
= 215 119
imp 1704 86
all 1705
imp 1706 86
= 215 456
imp 1708 86
all 1709
imp 1710 86
imp 223 1711
imp 1707 1712
spec 230 17 254
spec 1713 17 1714
mp 1691 1715 254
mp 1691 1716 254
mp 1663 1703 1717
spec 89 236 254
mp 1659 1718 1719
mp 1579 1655 1720
= 285 285
= 256 1
imp 1723 1637
spec 102 285 254
spec 1724 285 1725
refl 285
law 1727
mp 1722 1726 1728
mp 1628 1721 1729
mp 1579 1623 1730
mp 934 1573 1731
mp 912 929 1732
= 927 877
= 903 1
imp 1735 923
spec 102 927 254
spec 1736 877 1737
+ 372 1426
= 1 834
= 834 1
+ 51 1429
* 1742 372
+ 51 1431
* 1744 380
= 1745 1
* 51 372
+ 1747 1430
* 51 380
+ 1749 1432
= 1750 1
+ 372 1430
+ 380 1432
+ 380 1
= 1753 1754
refl 1752
law 1756
subst 1755 1430 1426 1509 1757
+ 1 1432
= 1750 1759
spec 53 372 254
refl 1748
law 1762
subst 1760 1747 372 1761 1763
subst 1751 1752 1739 1758 1764
* 1744 1
+ 52 1497
= 1766 1767
spec 1098 1429 1099
spec 1768 372 1769
subst 1746 1748 1739 1765 1770
* 1742 285
* 1744 256
= 1773 1766
refl 1772
law 1775
subst 1774 285 372 643 1776
= 834 1516
= 833 1
+ 1429 51
+ 1431 51
= 1781 1
+ 51 104
+ 104 1783
+ 119 215
+ 51 120
= 1785 1786
+ 268 8
+ 268 1
+ 5 1789
= 1788 1790
all 1791
spec 34 104 254
spec 1792 51 1793
spec 1787 104 1794
+ 104 51
+ 104 1796
+ 119 51
+ 119 1798
= 1799 120
+ 1 119
= 120 1801
spec 15 104 254
spec 1802 51 1803
refl 1797
law 1805
subst 1800 1796 1783 1804 1806
+ 1431 1
+ 119 120
= 1808 1809
+ 1500 1
= 1811 1788
all 1812
spec 23 104 254
spec 1813 104 1814
spec 1810 51 1815
subst 1782 1797 1784 1807 1816
subst 1782 1784 1742 1795 1817
+ 1 51
= 833 1819
refl 876
law 1821
subst 1820 875 1429 1546 1822
subst 1779 1780 1742 1818 1823
refl 877
law 1825
subst 1778 876 1742 1824 1826
subst 1741 1772 1743 1777 1827
subst 1741 1743 1739 1771 1828
subst 1740 877 1739 1829 1826
+ 1426 372
+ 1440 1440
+ 1832 380
= 1833 1
+ 372 1425
+ 1425 1835
+ 1440 1754
+ 380 1442
= 1837 1838
* 119 268
* 119 1840
* 119 1841
* 119 1842
+ 1843 8
+ 1843 1
+ 5 1845
= 1844 1846
all 1847
spec 34 1425 254
spec 1848 372 1849
spec 1839 1425 1850
+ 1425 372
+ 1425 1852
+ 1440 380
+ 1440 1854
= 1855 1442
+ 1 1440
= 1442 1857
spec 15 1425 254
spec 1858 372 1859
refl 1853
law 1861
subst 1856 1852 1835 1860 1862
+ 1832 1
+ 1440 1442
= 1864 1865
+ 1843 5
+ 1867 1
= 1868 1844
all 1869
spec 23 1425 254
spec 1870 1425 1871
spec 1866 372 1872
subst 1834 1853 1836 1863 1873
subst 1834 1836 1739 1851 1874
+ 1426 285
+ 1832 256
= 1877 1864
refl 1876
law 1879
subst 1878 285 372 643 1880
+ 1 256
= 903 1882
refl 927
law 1884
subst 1883 926 1426 1551 1885
subst 1735 1876 1831 1881 1886
subst 1735 1831 1739 1875 1887
subst 1735 1739 877 1830 1888
mp 1734 1738 1889
mp 908 1733 1890
mp 843 901 1891
mp 843 880 1892
+ 877 877
= 1894 716
spec 837 877 254
+ 834 834
= 1897 1
+ 1425 1426
+ 1425 1899
+ 372 1900
+ 372 1901
= 1 676
= 676 1
+ 104 1429
+ 104 1905
+ 51 1906
+ 51 1907
* 1908 372
+ 119 1431
+ 119 1910
+ 51 1911
+ 51 1912
* 1913 380
= 1914 1
* 1907 372
+ 1747 1916
* 1912 380
+ 1749 1918
= 1919 1
+ 372 1916
+ 380 1918
= 1922 1754
= 1918 1
* 1906 372
+ 1747 1925
* 1911 380
+ 1749 1927
= 1928 1
+ 372 1925
+ 380 1927
= 1931 1754
= 1927 1
* 1905 372
+ 1434 1934
* 1910 380
+ 1436 1936
= 1937 1
+ 1425 1934
+ 1440 1936
= 1940 1442
= 1936 1
+ 1434 1430
+ 1436 1432
= 1944 1
+ 1425 1430
+ 1440 1432
= 1947 1442
refl 1946
law 1949
subst 1948 1430 1426 1509 1950
= 1944 1759
refl 1943
law 1953
subst 1952 1434 1425 1487 1954
subst 1945 1946 1899 1951 1955
* 1910 1
+ 1119 1497
= 1957 1958
spec 1505 1429 1506
spec 1959 372 1960
subst 1942 1943 1899 1956 1961
refl 1939
law 1963
subst 1941 1934 1899 1962 1964
+ 1 1936
= 1937 1966
refl 1935
law 1968
subst 1967 1434 1425 1487 1969
subst 1938 1939 1900 1965 1970
* 1911 1
+ 1119 1957
= 1972 1973
spec 1505 1905 1506
spec 1974 372 1975
subst 1933 1935 1900 1971 1976
refl 1930
law 1978
subst 1932 1925 1900 1977 1979
+ 1 1927
= 1928 1981
refl 1926
law 1983
subst 1982 1747 372 1761 1984
subst 1929 1930 1901 1980 1985
* 1912 1
+ 52 1972
= 1987 1988
spec 1098 1906 1099
spec 1989 372 1990
subst 1924 1926 1901 1986 1991
refl 1921
law 1993
subst 1923 1916 1901 1992 1994
+ 1 1918
= 1919 1996
refl 1917
law 1998
subst 1997 1747 372 1761 1999
subst 1920 1921 1902 1995 2000
* 1913 1
+ 52 1987
= 2002 2003
spec 1098 1907 1099
spec 2004 372 2005
subst 1915 1917 1902 2001 2006
* 1908 285
* 1913 256
= 2009 2002
refl 2008
law 2011
subst 2010 285 372 643 2012
= 676 1516
= 241 1
+ 1906 1069
+ 1911 1069
= 2017 1
+ 51 1905
+ 51 2019
+ 104 2020
+ 51 1910
+ 51 2022
+ 119 2023
= 2024 1
+ 104 2019
+ 51 2026
+ 119 2022
+ 51 2028
= 2029 215
spec 1787 1905 1794
refl 2027
law 2032
subst 2030 2026 1907 2031 2033
spec 1787 2019 1794
subst 2025 2027 1908 2034 2035
+ 1905 1069
+ 104 2037
+ 1910 1069
+ 119 2039
= 2040 120
= 2039 1
+ 51 1742
+ 104 2043
+ 51 1744
+ 119 2045
= 2046 1
+ 104 1742
+ 51 2048
+ 119 1744
+ 51 2050
= 2051 215
spec 1787 1429 1794
refl 2049
law 2054
subst 2052 2048 2019 2053 2055
spec 1787 1742 1794
subst 2047 2049 2020 2056 2057
+ 1429 1069
+ 104 2059
+ 1431 1069
+ 119 2061
= 2062 120
= 2061 1
+ 51 1783
+ 104 2065
+ 51 119
+ 51 2067
+ 119 2068
= 2069 1
+ 51 1784
+ 119 2067
+ 51 2072
= 2073 215
refl 2071
law 2075
subst 2074 1784 1742 1795 2076
spec 1787 1783 1794
subst 2070 2071 2043 2077 2078
+ 104 1069
+ 104 2080
+ 119 1069
+ 119 2082
= 2083 120
= 2082 1
+ 51 1796
+ 51 1798
= 2087 215
refl 2086
law 2089
subst 2088 1796 1783 1804 2090
spec 1787 51 1794
subst 2085 2086 2065 2091 2092
refl 2081
law 2094
subst 2084 2080 2065 2093 2095
spec 1810 1069 1815
subst 2064 2081 2066 2096 2097
subst 2064 2066 2043 2079 2098
refl 2060
law 2100
subst 2063 2059 2043 2099 2101
+ 1910 1
+ 119 1808
= 2103 2104
spec 1813 1429 1814
spec 2105 1069 2106
subst 2042 2060 2044 2102 2107
subst 2042 2044 2020 2058 2108
refl 2038
law 2110
subst 2041 2037 2020 2109 2111
+ 1911 1
+ 119 2103
= 2113 2114
spec 1813 1905 1814
spec 2115 1069 2116
subst 2018 2038 2021 2112 2117
subst 2018 2021 1908 2036 2118
+ 1906 237
+ 1911 237
= 2121 2113
refl 2120
law 2123
subst 2122 237 1069 1189 2124
+ 1 237
= 241 2126
= 240 1
+ 51 1069
+ 51 2129
* 2130 104
* 2130 119
= 2132 1
* 2129 104
+ 1522 2134
* 2129 119
+ 1524 2136
= 2137 1
+ 104 2134
+ 119 2136
= 2140 120
= 2136 1
+ 1522 1519
+ 1524 1520
= 2144 1
+ 104 1519
+ 119 1520
= 2147 120
refl 2146
law 2149
subst 2148 1519 1429 1541 2150
+ 1 1520
= 2144 2152
refl 2143
law 2154
subst 2153 1522 104 1530 2155
subst 2145 2146 1905 2151 2156
* 2129 1
+ 52 1091
= 2158 2159
spec 1098 1069 1099
spec 2160 104 2161
subst 2142 2143 1905 2157 2162
refl 2139
law 2164
subst 2141 2134 1905 2163 2165
+ 1 2136
= 2137 2167
refl 2135
law 2169
subst 2168 1522 104 1530 2170
subst 2138 2139 1906 2166 2171
* 2130 1
+ 52 2158
= 2173 2174
spec 1098 2129 1099
spec 2175 104 2176
subst 2133 2135 1906 2172 2177
= 240 1120
= 239 1
+ 2129 51
= 2181 1
+ 1069 51
+ 51 2183
= 2184 215
+ 1069 1
+ 51 215
= 2186 2187
+ 1094 1
+ 51 8
= 2189 2190
all 2191
spec 23 51 254
spec 2192 51 2193
spec 2188 51 2194
refl 2184
law 2196
subst 2185 2183 2129 2195 2197
+ 2129 1
+ 51 2186
= 2199 2200
spec 2192 1069 2193
spec 2201 51 2202
subst 2182 2184 2130 2198 2203
s 2129
= 1 2181
+ 2129 0
s 2207
= 2208 168
add0 2129
law 2210
refl 2208
law 2212
subst 2209 2207 2129 2211 2213
addS 2129 0
law 2215
subst 2182 2208 2205 2214 2216
refl 2181
law 2218
subst 2206 2181 2205 2217 2219
= 239 168
= 238 1
s 1069
= 1 2183
= 2183 1
+ 1069 0
s 2226
= 2227 168
add0 1069
law 2229
refl 2227
law 2231
subst 2228 2226 1069 2230 2232
addS 1069 0
law 2234
subst 2225 2227 2223 2233 2235
refl 2183
law 2237
subst 2224 2183 2223 2236 2238
= 238 168
refl 238
law 2241
subst 2240 237 1069 1189 2242
subst 2222 2223 2183 2239 2243
subst 2222 2183 2129 2195 2244
refl 239
law 2246
subst 2221 238 2129 2245 2247
subst 2180 2205 2181 2220 2248
subst 2180 2181 2130 2204 2249
refl 304
law 2251
subst 2179 239 2130 2250 2252
subst 2128 2131 1906 2178 2253
refl 305
law 2255
subst 2127 304 1906 2254 2256
subst 2015 2120 2016 2125 2257
subst 2015 2016 1908 2119 2258
refl 716
law 2260
subst 2014 305 1908 2259 2261
subst 1904 2008 1909 2013 2262
subst 1904 1909 1902 2007 2263
subst 1903 716 1902 2264 2261
+ 1739 1739
+ 380 1832
+ 2267 2267
= 2268 1
+ 1426 1739
+ 372 2270
+ 1832 2267
+ 380 2272
= 2273 1754
= 2272 1
+ 372 1899
+ 1425 2276
spec 1839 1899 1850
+ 1425 1739
+ 1425 2279
+ 1440 2267
+ 1440 2281
= 2282 1442
spec 1839 1426 1850
refl 2280
law 2285
subst 2283 2279 2276 2284 2286
spec 1866 1739 1872
subst 2275 2280 2277 2287 2288
subst 2275 2277 1901 2278 2289
refl 2271
law 2291
subst 2274 2270 1901 2290 2292
+ 2267 1
+ 380 1864
= 2294 2295
* 119 286
* 119 2297
+ 2298 5
+ 2299 1
+ 2298 8
= 2300 2301
all 2302
spec 23 372 254
spec 2303 1426 2304
spec 2296 1739 2305
subst 2269 2271 1902 2293 2306
+ 1739 877
+ 2267 834
= 2309 2294
refl 2308
law 2311
subst 2310 877 1739 1829 2312
+ 1 834
= 1897 2314
refl 1894
law 2316
subst 2315 877 1739 1829 2317
subst 1898 2308 2266 2313 2318
subst 1898 2266 1902 2307 2319
subst 1898 1902 716 2265 2320
mp 1895 1896 2321
intro 2322
mp 839 1893 2323
mp 765 831 2324
mp 731 760 2325
mp 686 720 2326
= 717 342
= 677 1
imp 2329 698
spec 102 717 254
spec 2330 342 2331
* 1 1425
* 1 2333
+ 2334 1902
= 1 260
= 260 1
* 1 445
+ 2338 1906
+ 51 2339
+ 51 2340
* 2341 372
* 5 1282
+ 2343 1911
+ 51 2344
+ 51 2345
* 2346 380
= 2347 1
+ 2334 1901
+ 372 2349
* 5 1440
* 5 2351
+ 2352 1
+ 380 2353
+ 2352 1754
= 2354 2355
+ 2298 1
+ 5 2357
= 2301 2358
all 2359
spec 34 372 254
spec 2360 2334 2361
spec 2356 1901 2362
* 2340 372
+ 1747 2364
* 2345 380
+ 1749 2366
= 2367 1
+ 372 2364
+ 380 2366
= 2370 1754
= 2366 1
+ 2334 1900
+ 372 2373
spec 2356 1900 2362
* 2339 372
+ 1747 2376
* 2344 380
+ 1749 2378
= 2379 1
+ 372 2376
+ 380 2378
= 2382 1754
= 2378 1
* 2338 372
+ 2385 1925
* 2343 380
+ 2387 1927
= 2388 1
+ 2334 1925
+ 2352 1927
= 2391 2353
refl 2390
law 2393
subst 2392 1925 1900 1977 2394
= 2388 1981
= 2387 1
* 445 372
* 1 2398
* 1282 380
* 5 2400
= 2401 56
= 2400 1
* 1 1434
* 5 1436
= 2405 56
refl 2404
law 2407
subst 2406 1434 1425 1487 2408
* 1282 1
* 5 1119
= 2410 2411
spec 82 104 1242
spec 2412 372 2413
subst 2403 2404 2333 2409 2414
refl 2399
law 2416
subst 2402 2398 2333 2415 2417
* 2343 1
* 5 2410
= 2419 2420
spec 82 445 1242
spec 2421 372 2422
subst 2397 2399 2334 2418 2423
refl 2386
law 2425
subst 2396 2385 2334 2424 2426
subst 2389 2390 2373 2395 2427
* 2344 1
+ 2419 1972
= 2429 2430
* 17 268
* 17 2432
+ 2433 5
* 2434 1
* 2433 1
+ 2436 56
= 2435 2437
all 2438
spec 77 2338 254
spec 2439 1906 2440
spec 2431 372 2441
subst 2384 2386 2373 2428 2442
refl 2381
law 2444
subst 2383 2376 2373 2443 2445
+ 1 2378
= 2379 2447
refl 2377
law 2449
subst 2448 1747 372 1761 2450
subst 2380 2381 2374 2446 2451
* 2345 1
+ 52 2429
= 2453 2454
spec 1098 2339 1099
spec 2455 372 2456
subst 2372 2377 2374 2452 2457
subst 2372 2374 2349 2375 2458
refl 2369
law 2460
subst 2371 2364 2349 2459 2461
+ 1 2366
= 2367 2463
refl 2365
law 2465
subst 2464 1747 372 1761 2466
subst 2368 2369 2350 2462 2467
* 2346 1
+ 52 2453
= 2469 2470
spec 1098 2340 1099
spec 2471 372 2472
subst 2348 2365 2350 2468 2473
subst 2348 2350 2335 2363 2474
* 2341 285
* 2346 256
= 2477 2469
refl 2476
law 2479
subst 2478 285 372 643 2480
= 260 1516
= 249 1
+ 2338 1908
+ 2343 1913
= 2485 1
+ 2338 1907
+ 51 2487
+ 2343 1912
+ 51 2489
= 2490 215
+ 2343 215
+ 2343 1
+ 51 2493
= 2492 2494
+ 2433 8
+ 2433 1
+ 5 2497
= 2496 2498
all 2499
spec 34 2338 254
spec 2500 51 2501
spec 2495 1906 2502
refl 2488
law 2504
subst 2491 2487 2340 2503 2505
spec 2495 1907 2502
subst 2486 2488 2341 2506 2507
+ 2338 305
+ 2343 241
= 2510 2493
refl 2509
law 2512
subst 2511 305 1908 2259 2513
+ 1 241
= 249 2515
= 233 1
* 1 430
* 5 456
= 2519 56
refl 2518
law 2521
subst 2520 430 445 1300 2522
* 445 1
spec 2412 1 2413
* 430 1
* 456 5
= 2527 61
refl 2526
law 2529
subst 2528 430 445 1300 2530
= 1 2527
spec 1157 1 1158
spec 459 1 2533
subst 2532 2526 303 2534 2530
subst 2517 2526 2524 2531 2535
subst 2517 2524 2518 2525 2536
subst 2517 2518 2338 2523 2537
refl 306
law 2539
subst 2516 303 2338 2538 2540
subst 2483 2509 2484 2514 2541
subst 2483 2484 2341 2508 2542
refl 342
law 2544
subst 2482 306 2341 2543 2545
subst 2337 2476 2342 2481 2546
subst 2337 2342 2335 2475 2547
subst 2336 342 2335 2548 2545
+ 2334 716
+ 2352 676
= 2551 2353
refl 2550
law 2553
subst 2552 716 1902 2264 2554
+ 1 676
= 677 2556
= 675 1
* 372 2338
* 380 2343
= 2560 1
* 1 1050
* 17 2562
* 5 1061
* 104 2564
= 2565 1
* 17 1050
* 1 2567
* 104 1061
* 5 2569
= 2570 56
= 2569 1
* 600 1049
spec 1259 1049 1260
* 67 1049
* 140 1058
* 1 1058
= 2576 2577
refl 2575
law 2579
subst 2578 67 600 1266 2580
= 1 2576
spec 435 1049 1271
subst 2582 2575 2567 2583 2580
subst 2572 2575 2573 2581 2584
subst 2572 2573 2333 2574 2585
refl 2568
law 2587
subst 2571 2567 2333 2586 2588
* 600 1050
spec 1259 1050 1260
* 67 1050
* 140 1061
* 1 1061
= 2593 2594
refl 2592
law 2596
subst 2595 67 600 1266 2597
= 1 2593
spec 435 1050 1271
subst 2599 2592 2563 2600 2597
subst 2566 2592 2590 2598 2601
subst 2566 2590 2568 2591 2602
subst 2566 2568 2334 2589 2603
* 371 2338
* 17 2605
* 379 2343
* 104 2607
= 2608 430
= 2607 1
* 1 1228
* 17 2611
* 5 1230
* 104 2613
= 2614 1
* 17 1228
* 1 2616
* 104 1230
* 5 2618
= 2619 56
= 2618 1
* 600 544
spec 1259 544 1260
* 67 544
* 140 1057
* 1 1057
= 2625 2626
refl 2624
law 2628
subst 2627 67 600 1266 2629
= 1 2625
spec 435 544 1271
subst 2631 2624 2616 2632 2629
subst 2621 2624 2622 2630 2633
subst 2621 2622 1050 2623 2634
refl 2617
law 2636
subst 2620 2616 1050 2635 2637
* 600 1228
spec 1259 1228 1260
* 67 1228
* 140 1230
* 1 1230
= 2642 2643
refl 2641
law 2645
subst 2644 67 600 1266 2646
= 1 2642
spec 435 1228 1271
subst 2648 2641 2612 2649 2646
subst 2615 2641 2639 2647 2650
subst 2615 2639 2617 2640 2651
subst 2615 2617 2562 2638 2652
* 236 2338
* 17 2654
* 255 2343
* 104 2656
= 2657 430
= 2656 1
* 1 573
* 17 2660
* 5 1252
* 104 2662
= 2663 1
* 1 1251
* 5 1253
= 2666 56
refl 2665
law 2668
subst 2667 1251 1228 1275 2669
* 600 573
spec 1259 573 1260
* 67 573
* 140 1252
* 1 1252
= 2674 2675
refl 2673
law 2677
subst 2676 67 600 1266 2678
= 1 2674
spec 435 573 1271
subst 2680 2673 2661 2681 2678
subst 2664 2673 2671 2679 2682
subst 2664 2671 2665 2672 2683
subst 2664 2665 2611 2670 2684
* 17 2338
* 17 2686
* 104 2343
* 104 2688
= 2689 430
= 2688 1
* 1 1281
* 5 1283
= 2693 56
refl 2692
law 2695
subst 2694 1281 573 1297 2696
* 600 445
spec 1259 445 1260
* 67 445
* 140 1282
* 1 1282
= 2701 2702
refl 2700
law 2704
subst 2703 67 600 1266 2705
= 1 2701
spec 435 445 1271
subst 2707 2700 2686 2708 2705
subst 2691 2700 2698 2706 2709
subst 2691 2698 2692 2699 2710
subst 2691 2692 2660 2697 2711
refl 2687
law 2713
subst 2690 2686 2660 2712 2714
spec 616 2338 617
subst 2659 2687 2661 2715 2716
subst 2659 2661 2611 2685 2717
refl 2655
law 2719
subst 2658 2654 2611 2718 2720
spec 626 2338 627
subst 2610 2655 2612 2721 2722
subst 2610 2612 2562 2653 2723
refl 2606
law 2725
subst 2609 2605 2562 2724 2726
spec 636 2338 637
subst 2561 2606 2563 2727 2728
subst 2561 2563 2334 2604 2729
* 372 303
* 380 233
= 2732 634
refl 2731
law 2734
subst 2733 303 2338 2538 2735
* 1 233
= 675 2737
refl 715
law 2739
subst 2738 285 372 643 2740
subst 2558 2731 2559 2736 2741
subst 2558 2559 2334 2730 2742
refl 717
law 2744
subst 2557 715 2334 2743 2745
subst 2329 2550 2335 2555 2746
subst 2329 2335 342 2549 2747
mp 2328 2332 2748
mp 682 2327 2749
mp 316 674 2750
mp 264 309 2751
mp 253 254 2752
* 233 256
s 2754
+ 2755 1
* 242 256
= 2756 2757
imp 2758 86
all 2759
imp 2760 86
* 269 5
s 2762
+ 2763 1
+ 255 271
* 2765 5
= 2764 2766
imp 2767 86
all 2768
imp 2769 86
s 269
+ 2771 1
= 2772 2765
imp 2773 86
all 2774
imp 2775 86
imp 2770 2776
* 789 5
s 2778
+ 2779 1
= 2780 66
imp 2781 86
all 2782
imp 2783 86
s 789
+ 2785 1
= 2786 17
imp 2787 86
all 2788
imp 2789 86
imp 2784 2790
all 2791
+ 232 305
spec 213 303 254
spec 2792 2793 2794
spec 2777 285 2795
s 675
+ 2797 1
= 2798 2757
imp 2799 86
all 2800
imp 2801 86
= 2756 2797
imp 2803 86
all 2804
imp 2805 86
* 269 321
s 2807
+ 2808 1
s 687
= 2809 2810
imp 2811 86
all 2812
imp 2813 86
+ 2810 1
= 2815 5
imp 2816 86
all 2817
imp 2818 86
= 2809 5
imp 2820 86
all 2821
imp 2822 86
imp 2819 2823
imp 2814 2824
* 2793 285
* 789 344
s 2827
+ 2828 1
= 2829 17
imp 2830 86
all 2831
imp 2832 86
= 2829 5
imp 2834 86
all 2835
imp 2836 86
imp 100 2837
imp 2833 2838
all 2839
s 715
* 303 285
s 2842
spec 117 2843 254
spec 2840 2841 2844
spec 2825 2826 2845
= 2843 2841
= 2755 1
imp 2848 2823
spec 102 2843 254
spec 2849 2841 2850
+ 51 2334
= 1 2797
= 2797 1
+ 2334 51
+ 1 2352
= 2353 2856
spec 15 2334 254
spec 2857 51 2858
s 2334
+ 2352 51
= 1 2861
= 2861 1
+ 2334 0
s 2864
+ 2352 0
s 2866
= 2867 168
add0 2334
law 2869
refl 2865
law 2871
subst 2868 2864 2334 2870 2872
addS 2334 0
law 2874
subst 2863 2865 2860 2873 2875
refl 2855
law 2877
subst 2862 2855 2860 2876 2878
= 2797 168
refl 2841
law 2881
subst 2880 715 2334 2743 2882
subst 2854 2860 2855 2879 2883
subst 2854 2855 2852 2859 2884
subst 2853 2841 2852 2885 2882
= 2755 168
= 2754 1
* 2338 285
* 2343 256
= 2890 2419
refl 2889
law 2892
subst 2891 285 372 643 2893
= 2754 1516
refl 2842
law 2896
subst 2895 303 2338 2538 2897
subst 2888 2889 2385 2894 2898
subst 2888 2385 2334 2424 2899
refl 2843
law 2901
subst 2887 2842 2334 2900 2902
subst 2848 2860 2855 2879 2903
subst 2848 2855 2852 2859 2904
subst 2848 2852 2841 2886 2905
mp 2847 2851 2906
mp 2806 2846 2907
+ 310 676
+ 2909 1
= 2910 2757
imp 2911 86
all 2912
imp 2913 86
= 2798 2909
imp 2915 86
all 2916
imp 2917 86
+ 325 688
= 2815 2919
imp 2920 86
all 2921
imp 2922 86
+ 2919 1
= 2924 5
imp 2925 86
all 2926
imp 2927 86
imp 2928 2819
imp 2923 2929
s 790
+ 2931 1
= 2932 17
imp 2933 86
all 2934
imp 2935 86
= 2932 5
imp 2937 86
all 2938
imp 2939 86
imp 100 2940
imp 2936 2941
all 2942
+ 359 716
spec 117 2841 254
spec 2943 2944 2945
spec 2930 2826 2946
* 237 721
+ 2948 51
* 2949 232
+ 725 2950
+ 310 2951
+ 2952 1
= 2953 2909
imp 2954 86
all 2955
imp 2956 86
= 2798 2952
imp 2958 86
all 2959
imp 2960 86
* 237 736
+ 2962 51
* 2963 236
+ 740 2964
+ 325 2965
= 2815 2966
imp 2967 86
all 2968
imp 2969 86
+ 2966 1
= 2971 5
imp 2972 86
all 2973
imp 2974 86
imp 2975 2819
imp 2970 2976
* 237 586
+ 2978 51
* 2979 302
+ 756 2980
+ 359 2981
spec 2943 2982 2945
spec 2977 2944 2983
mp 2961 2984 254
+ 2951 1
= 2986 676
imp 2987 86
all 2988
imp 2989 86
+ 310 1
= 2991 310
imp 2992 86
all 2993
imp 2994 86
+ 325 1
= 2996 325
imp 2997 86
all 2998
imp 2999 86
+ 2965 1
= 3001 5
imp 3002 86
all 3003
imp 3004 86
+ 325 5
= 2971 3006
imp 3007 86
all 3008
imp 3009 86
imp 3005 3010
imp 3000 3011
+ 701 1
= 3013 701
imp 3014 86
all 3015
imp 3016 86
+ 701 17
+ 3018 1
+ 701 5
= 3019 3020
imp 3021 86
all 3022
imp 3023 86
imp 100 3024
imp 3017 3025
all 3026
* 807 343
+ 3028 1
= 3029 104
imp 3030 86
all 3031
imp 3032 86
+ 3028 17
+ 3034 1
= 3035 127
imp 3036 86
all 3037
imp 3038 86
imp 100 3039
imp 3033 3040
all 3041
all 3042
spec 136 359 254
spec 3043 359 3044
spec 3027 2981 3045
spec 3012 716 3046
spec 89 359 254
mp 2995 3047 3048
= 2986 2951
imp 3050 86
all 3051
imp 3052 86
= 3001 2965
imp 3054 86
all 3055
imp 3056 86
imp 3005 3005
imp 3057 3058
* 237 858
+ 3060 51
* 3061 255
+ 862 3062
+ 3063 1
= 3064 17
imp 3065 86
all 3066
imp 3067 86
= 3064 5
imp 3069 86
all 3070
imp 3071 86
imp 100 3072
imp 3068 3073
all 3074
spec 117 2981 254
spec 3075 2981 3076
spec 3059 716 3077
= 2981 2981
= 2951 1
imp 3080 3005
spec 102 2981 254
spec 3081 2981 3082
refl 2981
law 3084
mp 3079 3083 3085
mp 3053 3078 3086
+ 1897 1
= 3088 676
imp 3089 86
all 3090
imp 3091 86
= 2986 1897
imp 3093 86
all 3094
imp 3095 86
+ 846 846
= 3001 3097
imp 3098 86
all 3099
imp 3100 86
+ 3097 1
= 3102 5
imp 3103 86
all 3104
imp 3105 86
imp 3106 3005
imp 3101 3107
spec 3075 1894 3076
spec 3108 716 3109
+ 2950 1
= 3111 834
imp 3112 86
all 3113
imp 3114 86
+ 2964 1
= 3116 5
imp 3117 86
all 3118
imp 3119 86
+ 846 5
= 3001 3121
imp 3122 86
all 3123
imp 3124 86
imp 3120 3125
imp 850 3126
+ 958 51
* 3128 344
= 863 3129
imp 3130 86
all 3131
imp 3132 86
+ 862 17
+ 3134 1
+ 3129 5
= 3135 3136
imp 3137 86
all 3138
imp 3139 86
imp 100 3140
imp 3133 3141
all 3142
+ 977 806
+ 3144 1
= 3145 104
imp 3146 86
all 3147
imp 3148 86
+ 3144 17
+ 3150 1
= 3151 127
imp 3152 86
all 3153
imp 3154 86
imp 100 3155
imp 3149 3156
all 3157
all 3158
spec 136 756 254
spec 3159 877 3160
spec 3143 2980 3161
spec 3127 877 3162
mp 843 3163 1892
= 3111 2950
imp 3165 86
all 3166
imp 3167 86
= 3116 2964
imp 3169 86
all 3170
imp 3171 86
imp 3120 3120
imp 3172 3173
+ 3062 1
= 3175 17
imp 3176 86
all 3177
imp 3178 86
= 3175 5
imp 3180 86
all 3181
imp 3182 86
imp 100 3183
imp 3179 3184
all 3185
spec 117 2980 254
spec 3186 2980 3187
spec 3174 877 3188
= 2980 2980
= 2950 1
imp 3191 3120
spec 102 2980 254
spec 3192 2980 3193
refl 2980
law 3195
mp 3190 3194 3196
mp 3168 3189 3197
= 3111 903
imp 3199 86
all 3200
imp 3201 86
= 3116 914
imp 3203 86
all 3204
imp 3205 86
imp 923 3120
imp 3206 3207
spec 3186 927 3187
spec 3208 877 3209
* 2949 255
+ 3211 1
= 3212 903
imp 3213 86
all 3214
imp 3215 86
= 3111 3211
imp 3217 86
all 3218
imp 3219 86
* 2963 286
= 3116 3221
imp 3222 86
all 3223
imp 3224 86
+ 3221 1
= 3226 5
imp 3227 86
all 3228
imp 3229 86
imp 3230 3120
imp 3225 3231
* 2979 236
spec 3186 3233 3187
spec 3232 927 3234
+ 232 1
= 3236 255
imp 3237 86
all 3238
imp 3239 86
+ 2949 1
= 3241 2949
imp 3242 86
all 3243
imp 3244 86
+ 2963 1
= 3246 2963
imp 3247 86
all 3248
imp 3249 86
+ 236 1
= 3251 5
imp 3252 86
all 3253
imp 3254 86
* 2963 5
= 3116 3256
imp 3257 86
all 3258
imp 3259 86
imp 3255 3260
imp 3250 3261
+ 3061 1
= 3263 3061
imp 3264 86
all 3265
imp 3266 86
* 3061 17
+ 3268 1
* 3061 5
= 3269 3270
imp 3271 86
all 3272
imp 3273 86
imp 100 3274
imp 3267 3275
all 3276
* 237 974
+ 3278 51
+ 3279 1
= 3280 104
imp 3281 86
all 3282
imp 3283 86
* 3279 17
+ 3285 1
= 3286 140
imp 3287 86
all 3288
imp 3289 86
imp 100 3290
imp 3284 3291
all 3292
all 3293
spec 149 2979 254
spec 3294 2979 3295
spec 3277 302 3296
spec 3262 236 3297
spec 89 2979 254
mp 3245 3298 3299
= 3251 456
imp 3301 86
all 3302
imp 3303 86
imp 100 3304
imp 1388 3305
spec 1411 1 1413
spec 3306 17 3307
mp 1384 3308 254
mp 1384 3309 254
mp 3240 3300 3310
mp 3220 3235 3311
+ 902 255
+ 3313 1
= 3314 903
imp 3315 86
all 3316
imp 3317 86
= 3212 3313
imp 3319 86
all 3320
imp 3321 86
+ 913 286
= 3226 3323
imp 3324 86
all 3325
imp 3326 86
+ 3323 1
= 3328 5
imp 3329 86
all 3330
imp 3331 86
imp 3332 3230
imp 3327 3333
* 3061 343
+ 3335 1
= 3336 17
imp 3337 86
all 3338
imp 3339 86
= 3336 5
imp 3341 86
all 3342
imp 3343 86
imp 100 3344
imp 3340 3345
all 3346
+ 926 236
spec 117 3233 254
spec 3347 3348 3349
spec 3334 927 3350
= 3233 3348
= 3211 1
imp 3353 3230
spec 102 3233 254
spec 3354 3348 3355
+ 236 1426
= 1 3313
= 3313 1
+ 1426 236
+ 1832 255
= 3361 1
+ 236 1425
+ 1425 3363
+ 1440 930
+ 255 1442
= 3365 3366
spec 1848 236 1849
spec 3367 1425 3368
+ 1425 236
+ 1425 3370
+ 1440 255
+ 1440 3372
= 3373 1442
spec 1858 236 1859
refl 3371
law 3376
subst 3374 3370 3363 3375 3377
spec 1866 236 1872
subst 3362 3371 3364 3378 3379
subst 3362 3364 3357 3369 3380
+ 1 255
= 3313 3382
refl 3348
law 3384
subst 3383 926 1426 1551 3385
subst 3359 3360 3357 3381 3386
subst 3358 3348 3357 3387 3385
+ 544 544
+ 51 3389
* 3390 236
+ 1057 1057
+ 51 3392
* 3393 255
= 3394 1
* 3389 236
+ 1608 3396
* 3392 255
+ 1574 3398
= 3399 1
+ 236 3396
+ 255 3398
= 3402 930
= 3398 1
* 544 236
+ 3405 3405
* 1057 255
+ 3407 3407
= 3408 1
+ 1425 3405
+ 1440 3407
= 3411 1442
= 3407 1
* 17 1457
* 1056 255
* 104 3415
= 3416 430
= 3415 1
subst 3418 1451 1049 1456 1458
refl 3414
law 3420
subst 3417 1457 1049 3419 3421
spec 1138 236 1139
subst 3413 3414 1425 3422 3423
refl 3410
law 3425
subst 3412 3405 1425 3424 3426
+ 1 3407
= 3408 3428
refl 3406
law 3430
subst 3429 3405 1425 3424 3431
subst 3409 3410 1426 3427 3432
* 3392 1
+ 1136 1136
= 3434 3435
+ 1841 5
* 3437 1
* 1841 1
+ 3439 56
= 3438 3440
all 3441
spec 77 544 254
spec 3442 544 3443
spec 3436 236 3444
subst 3404 3406 1426 3433 3445
refl 3401
law 3447
subst 3403 3396 1426 3446 3448
+ 1 3398
= 3399 3450
refl 3397
law 3452
subst 3451 1608 236 1618 3453
subst 3400 3401 3357 3449 3454
* 3393 1
+ 52 3434
= 3456 3457
spec 1098 3389 1099
spec 3458 236 3459
subst 3395 3397 3357 3455 3460
= 3211 508
= 2949 1
+ 3389 51
+ 3392 51
= 3465 1
+ 51 544
+ 544 3467
+ 1057 215
+ 1057 1
+ 51 3470
= 3469 3471
+ 1841 8
+ 1841 1
+ 5 3474
= 3473 3475
all 3476
spec 34 544 254
spec 3477 51 3478
spec 3472 544 3479
+ 544 51
+ 544 3481
+ 1057 51
+ 1057 3483
= 3484 3470
+ 1 1057
= 3470 3486
spec 15 544 254
spec 3487 51 3488
refl 3482
law 3490
subst 3485 3481 3467 3489 3491
+ 3392 1
+ 1057 3470
= 3493 3494
+ 3437 1
= 3496 3473
all 3497
spec 23 544 254
spec 3498 544 3499
spec 3495 51 3500
subst 3466 3482 3468 3492 3501
subst 3466 3468 3390 3480 3502
= 2949 1819
= 2948 1
* 1069 544
* 1069 1057
= 3507 1
* 51 544
+ 3509 3509
* 51 1057
+ 3511 3511
= 3512 1
+ 544 3509
+ 1057 3511
= 3515 3470
spec 53 544 254
refl 3514
law 3518
subst 3516 3509 544 3517 3519
+ 1 3511
= 3512 3521
refl 3510
law 3523
subst 3522 3509 544 3517 3524
subst 3513 3514 3389 3520 3525
spec 1093 544 1100
subst 3508 3510 3389 3526 3527
* 1069 586
* 1069 721
= 3530 1091
refl 3529
law 3532
subst 3531 586 544 1164 3533
* 1 721
= 2948 3535
refl 2978
law 3537
subst 3536 237 1069 1189 3538
subst 3505 3529 3506 3534 3539
subst 3505 3506 3389 3528 3540
refl 2979
law 3542
subst 3504 2978 3389 3541 3543
subst 3463 3464 3390 3503 3544
refl 3233
law 3546
subst 3462 2979 3390 3545 3547
subst 3353 3391 3357 3461 3548
subst 3353 3357 3348 3388 3549
mp 3352 3356 3550
mp 3322 3351 3551
= 904 903
imp 3553 86
all 3554
imp 3555 86
= 3328 914
imp 3557 86
all 3558
imp 3559 86
imp 923 3332
imp 3560 3561
+ 959 343
+ 3563 1
= 3564 17
imp 3565 86
all 3566
imp 3567 86
= 3564 5
imp 3569 86
all 3570
imp 3571 86
imp 100 3572
imp 3568 3573
all 3574
spec 117 3348 254
spec 3575 927 3576
spec 3562 927 3577
+ 902 1
= 3579 902
imp 3580 86
all 3581
imp 3582 86
+ 913 1
= 3584 913
imp 3585 86
all 3586
imp 3587 86
= 3328 950
imp 3589 86
all 3590
imp 3591 86
imp 949 3592
imp 3588 3593
+ 959 1
= 3595 959
imp 3596 86
all 3597
imp 3598 86
+ 959 17
+ 3600 1
= 3601 966
imp 3602 86
all 3603
imp 3604 86
imp 100 3605
imp 3599 3606
all 3607
* 237 808
* 3609 807
+ 3610 1
= 3611 104
imp 3612 86
all 3613
imp 3614 86
+ 3610 17
+ 3616 1
= 3617 127
imp 3618 86
all 3619
imp 3620 86
imp 100 3621
imp 3615 3622
all 3623
all 3624
spec 136 926 254
spec 3625 926 3626
spec 3608 236 3627
spec 3594 285 3628
spec 89 926 254
mp 3583 3629 3630
mp 934 3631 1731
mp 3318 3578 3632
= 927 927
spec 1736 927 1737
mp 3634 3635 1885
mp 3556 3633 3636
mp 3318 3552 3637
mp 3216 3312 3638
mp 3202 3210 3639
mp 908 3640 1890
mp 3115 3198 3641
mp 3115 3164 3642
mp 3096 3110 3643
imp 1898 3106
spec 102 1894 254
spec 3645 716 3646
mp 1895 3647 2321
mp 3092 3644 3648
mp 2990 3087 3649
mp 2990 3049 3650
mp 2957 2985 3651
mp 2918 2947 3652
= 2944 2826
= 2909 1
imp 3655 2928
spec 102 2944 254
spec 3656 2826 3657
+ 374 1902
= 1 2757
= 2757 1
+ 232 1906
+ 51 3662
+ 51 3663
* 3664 372
+ 236 1911
+ 51 3666
+ 51 3667
* 3668 380
= 3669 1
+ 374 1901
+ 372 3671
+ 380 383
+ 382 1754
= 3673 3674
spec 2360 374 2361
spec 3675 1901 3676
* 3663 372
+ 1747 3678
* 3667 380
+ 1749 3680
= 3681 1
+ 372 3678
+ 380 3680
= 3684 1754
= 3680 1
+ 374 1900
+ 372 3687
spec 3675 1900 3676
* 3662 372
+ 1747 3690
* 3666 380
+ 1749 3692
= 3693 1
+ 372 3690
+ 380 3692
= 3696 1754
= 3692 1
+ 656 1925
* 236 380
+ 3700 1927
= 3701 1
+ 374 1925
+ 382 1927
= 3704 383
refl 3703
law 3706
subst 3705 1925 1900 1977 3707
= 3701 1981
refl 3699
law 3710
subst 3709 656 374 661 3711
subst 3702 3703 3687 3708 3712
* 3666 1
+ 657 1972
= 3714 3715
+ 255 5
* 3717 1
+ 614 56
= 3718 3719
all 3720
spec 77 232 254
spec 3721 1906 3722
spec 3716 372 3723
subst 3698 3699 3687 3713 3724
refl 3695
law 3726
subst 3697 3690 3687 3725 3727
+ 1 3692
= 3693 3729
refl 3691
law 3731
subst 3730 1747 372 1761 3732
subst 3694 3695 3688 3728 3733
* 3667 1
+ 52 3714
= 3735 3736
spec 1098 3662 1099
spec 3737 372 3738
subst 3686 3691 3688 3734 3739
subst 3686 3688 3671 3689 3740
refl 3683
law 3742
subst 3685 3678 3671 3741 3743
+ 1 3680
= 3681 3745
refl 3679
law 3747
subst 3746 1747 372 1761 3748
subst 3682 3683 3672 3744 3749
* 3668 1
+ 52 3735
= 3751 3752
spec 1098 3663 1099
spec 3753 372 3754
subst 3670 3679 3672 3750 3755
subst 3670 3672 3659 3677 3756
* 3664 285
* 3668 256
= 3759 3751
refl 3758
law 3761
subst 3760 285 372 643 3762
= 2757 1516
= 242 1
+ 232 1908
+ 236 1913
= 3767 1
+ 232 1907
+ 51 3769
+ 236 1912
+ 51 3771
= 3772 215
+ 236 215
+ 51 3251
= 3774 3775
+ 255 8
+ 5 930
= 3777 3778
all 3779
spec 34 232 254
spec 3780 51 3781
spec 3776 1906 3782
refl 3770
law 3784
subst 3773 3769 3663 3783 3785
spec 3776 1907 3782
subst 3768 3770 3664 3786 3787
= 242 3251
refl 2793
law 3790
subst 3789 305 1908 2259 3791
subst 3765 3766 3664 3788 3792
refl 2826
law 3794
subst 3764 2793 3664 3793 3795
subst 3661 3758 3665 3763 3796
subst 3661 3665 3659 3757 3797
subst 3660 2826 3659 3798 3795
+ 374 716
+ 382 676
= 3801 383
refl 3800
law 3803
subst 3802 716 1902 2264 3804
= 2909 2556
refl 2944
law 3807
subst 3806 359 374 647 3808
subst 3655 3800 3659 3805 3809
subst 3655 3659 2826 3799 3810
mp 3654 3658 3811
mp 2914 3653 3812
mp 2802 2908 3813
mp 2761 2796 3814
mp 246 2753 3815
intro 3816
intro 3817
intro 3818
intro 3819
intro 3820
gen 3821
gen 3822
gen 3823
gen 3824
intro 3825
* 51 51
+ 3827 1
= 3828 66
imp 3829 86
all 3830
imp 3831 86
= 215 3827
imp 3833 86
all 3834
imp 3835 86
= 3828 5
imp 3837 86
all 3838
imp 3839 86
imp 3840 223
imp 3836 3841
imp 100 223
imp 219 3843
all 3844
spec 117 51 254
spec 3845 3827 3846
spec 3842 56 3847
= 51 3827
= 51 1
imp 3850 223
spec 102 51 254
spec 3851 3827 3852
= 1 3827
spec 53 51 254
refl 3827
law 3856
subst 3854 3827 51 3855 3857
mp 3849 3853 3858
mp 3836 3848 3859
= 3828 140
imp 3861 86
all 3862
imp 3863 86
imp 223 3864
imp 1691 3865
= 1679 456
imp 3867 86
all 3868
imp 3869 86
imp 100 3870
imp 1707 3871
all 3872
spec 1699 5 1700
spec 3873 51 3874
spec 3866 1 3875
mp 219 3876 254
mp 223 3877 254
mp 3832 3860 3878
intro 3879
intro 3880
gen 3881
gen 3882
mp 231 3826 3883
intro 3884
= 25 104
imp 3886 86
all 3887
imp 3888 86
imp 3889 86
imp 113 86
= 7 104
imp 3892 86
all 3893
imp 3894 86
imp 3891 3895
spec 197 5 254
spec 3896 17 3897
= 200 140
imp 3899 86
all 3900
imp 3901 86
spec 164 67 254
+ 66 1
= 3904 140
imp 3905 86
all 3906
imp 3907 86
s 138
+ 3909 1
= 3910 441
imp 3911 86
all 3912
imp 3913 86
= 1404 5
imp 3915 86
all 3916
imp 3917 86
= 3910 5
imp 3919 86
all 3920
imp 3921 86
imp 3918 3922
imp 3914 3923
* 268 104
s 3925
+ 3926 1
= 3927 17
imp 3928 86
all 3929
imp 3930 86
= 3927 5
imp 3932 86
all 3933
imp 3934 86
imp 100 3935
imp 3931 3936
all 3937
s 67
spec 117 3939 254
spec 3938 56 3940
spec 3924 67 3941
mp 204 3942 254
= 105 119
imp 3944 86
all 3945
imp 3946 86
= 1404 456
imp 3948 86
all 3949
imp 3950 86
imp 100 3951
imp 3947 3952
= 120 268
imp 3954 86
all 3955
imp 3956 86
= 139 1153
imp 3958 86
all 3959
imp 3960 86
imp 100 3961
imp 3957 3962
all 3963
= 1789 104
imp 3965 86
all 3966
imp 3967 86
* 268 17
+ 3969 1
= 3970 140
imp 3971 86
all 3972
imp 3973 86
imp 100 3974
imp 3968 3975
all 3976
all 3977
spec 149 5 254
spec 3978 17 3979
spec 3964 1 3980
spec 3953 1 3981
mp 3889 3982 254
spec 89 1 254
mp 89 3983 3984
mp 3908 3943 3985
mp 3902 3903 3986
intro 3987
mp 3890 3898 3988
intro 3989
gen 3990
gen 3991
gen 3992
mp 214 3885 3993
intro 3994
= 1 5
imp 3996 86
spec 190 1 254
spec 189 5 3998
imp 3891 1384
spec 181 5 254
spec 4000 1 4001
mp 175 4002 254
mp 179 3999 4003
= 17 1
imp 4005 113
spec 102 5 254
spec 4006 1 4007
refl 1
law 4009
subst 3996 1 5 254 4010
mp 96 4008 4011
mp 100 254 4012
intro 4013
mp 3997 4004 4014
intro 4015
gen 4016
gen 4017
mp 198 3995 4018
intro 4019
spec 173 1 254
mp 167 4021 254
s 119
+ 4023 1
= 4024 104
imp 4025 86
all 4026
imp 4027 86
spec 4026 1 254
+ 4023 5
= 4030 1
= 1 104
= 1 125
refl 127
law 4034
subst 4033 127 17 254 4035
refl 17
law 4037
subst 4032 17 127 4036 4038
= 4030 120
= 1 17
refl 5
law 4042
subst 4041 5 168 254 4043
+ 1 104
+ 51 4045
+ 104 168
+ 119 6
= 1 4048
= 4048 1
+ 104 215
+ 119 1094
= 4052 1
+ 51 105
+ 119 5
+ 51 4055
= 4056 215
spec 1802 1 1803
refl 4054
law 4059
subst 4057 105 4045 4058 4060
spec 1787 1 1794
subst 4053 4054 4046 4061 4062
= 4048 120
= 6 1
spec 15 1 254
spec 14 51 4066
+ 5 51
= 1 4068
= 4068 1
+ 1 0
s 4071
+ 5 0
s 4073
= 4074 168
add0 1
law 4076
refl 4072
law 4078
subst 4075 4071 1 4077 4079
addS 1 0
law 4081
subst 4070 4072 168 4080 4082
refl 1819
law 4084
subst 4069 1819 168 4083 4085
subst 4065 1819 215 4067 4086
refl 4047
law 4088
subst 4064 168 215 4087 4089
subst 4050 4051 4046 4063 4090
subst 4049 4047 4046 4091 4089
+ 1783 1
+ 2067 5
= 4094 1
+ 2067 1
= 4096 1786
spec 2192 104 2193
spec 4097 1 4098
subst 4095 4054 4046 4061 4099
= 4030 13
= 4023 1
= 1 1798
= 1798 1
+ 104 0
s 4105
+ 119 0
s 4107
= 4108 168
add0 104
law 4110
refl 4106
law 4112
subst 4109 4105 104 4111 4113
addS 104 0
law 4115
subst 4104 4106 205 4114 4116
refl 1796
law 4118
subst 4103 1796 205 4117 4119
subst 4102 1796 1783 1804 4120
refl 206
law 4122
subst 4101 205 1783 4121 4123
subst 4031 4093 4046 4100 4124
subst 4031 4046 4047 4092 4125
subst 4040 168 5 4044 4126
subst 4031 127 17 4039 4127
mp 207 4029 4128
intro 4129
mp 4028 254 4130
intro 4131
gen 4132
mp 171 4022 4133
intro 4134
dne 4135
mp 210 254 4136
intro 4137
= 104 1
= 104 105
subst 3996 1 0 254 4010
= 1 4105
+ 17 0
add0 17
law 4144
refl 4143
law 4146
subst 4142 4143 17 4145 4147
subst 4140 0 1 4141 4148
subst 4139 25 5 254 4149
mp 37 254 4150
intro 4151
dne 4152
mp 210 254 4153
intro 4154
mp 167 4138 4155
intro 4156
dne 4157
mp 210 254 4158
intro 4159
gen 4160
mp 99 254 4161
intro 4162
dne 4163
intro 4164
intro 4165
gen 4166
gen 4167
mp 191 4020 4168
intro 4169
imp 187 86
= 8 151
imp 4172 86
all 4173
imp 4174 86
imp 4171 4175
all 4176
imp 181 4177
all 4178
imp 94 86
= 8 0
imp 4181 86
all 4182
imp 4183 86
imp 4180 4184
all 4185
ind 181
spec 94 1 254
mp 94 254 4188
intro 4189
dne 4190
intro 4191
gen 4192
mp 4186 4187 4193
= 25 205
imp 4195 86
all 4196
imp 4197 86
= 8 4023
imp 4199 86
all 4200
imp 4201 86
spec 158 1 254
spec 157 17 4203
= 120 5
imp 4205 86
all 4206
imp 4207 86
imp 4208 86
= 8 119
imp 4210 86
all 4211
imp 4212 86
imp 4209 4213
spec 4214 1 254
= 4024 5
imp 4216 86
all 4217
imp 4218 86
= 4024 6
imp 4220 86
all 4221
imp 4222 86
imp 4208 4223
spec 158 17 254
spec 4224 1 4225
mp 113 4226 254
subst 4219 168 5 4044 4227
mp 210 254 4228
intro 4229
mp 3891 4215 4230
mp 1384 4204 4231
subst 4202 168 5 4044 4232
mp 4198 254 4233
intro 4234
gen 4235
mp 171 4022 4236
intro 4237
dne 4238
mp 4175 254 4239
intro 4240
= 8 205
imp 4242 86
all 4243
imp 4244 86
spec 94 6 254
subst 4245 0 1 4141 4246
mp 4175 254 4247
intro 4248
mp 167 4241 4249
intro 4250
dne 4251
intro 4252
gen 4253
intro 4254
gen 4255
mp 4179 4194 4256
mp 182 4170 4257
intro 4258
= 168 0
imp 4260 86
= 6 168
imp 4262 86
all 4263
imp 4264 86
imp 4261 4265
imp 173 4266
all 4267
= 0 0
imp 4269 86
= 0 168
imp 4271 86
all 4272
imp 4273 86
imp 4270 4274
ind 173
refl 0
law 4277
mp 4269 254 4278
intro 4279
dne 4280
intro 4281
mp 4275 4276 4282
= 168 168
spec 4263 1 254
refl 168
law 4286
mp 4284 4285 4287
intro 4288
intro 4289
intro 4290
gen 4291
mp 4268 4283 4292
mp 174 4259 4293
intro 4294
nz 1
law 4296
+ 5 168
= 4298 4073
+ 1 6
= 4300 4071
= 6 0
imp 4301 4302
+ 1 151
= 4304 13
= 151 5
imp 4305 4306
all 4307
spec 46 168 254
spec 4308 0 4309
spec 4303 5 4310
+ 17 6
= 4312 1
+ 151 5
= 4314 1
= 1 4143
add0 5
law 4317
refl 4073
law 4319
subst 4316 4073 5 4318 4320
subst 4315 5 4073 4321 254
+ 51 13
= 1 4314
+ 51 17
+ 4325 5
= 4326 1
+ 51 18
= 4328 215
= 25 42
spec 15 5 254
spec 4330 1 4331
refl 2190
law 4333
subst 4329 8 13 4332 4334
+ 4325 1
+ 51 25
= 4336 4337
spec 2192 5 2193
spec 4338 1 4339
subst 4327 2190 4323 4335 4340
= 4314 13
= 151 1
spec 4330 51 4331
+ 17 51
= 1 4345
= 4345 1
s 4143
= 4348 168
refl 4074
law 4350
subst 4349 4073 5 4318 4351
addS 5 0
law 4353
subst 4347 4074 6 4352 4354
refl 4068
law 4356
subst 4346 4068 6 4355 4357
subst 4343 4068 1094 4344 4358
refl 7
law 4360
subst 4342 6 1094 4359 4361
subst 4315 2189 4323 4341 4362
subst 4324 7 4323 4363 4361
+ 5 215
+ 17 1094
= 4366 1
+ 17 215
= 4368 4337
+ 104 8
+ 5 105
= 4370 4371
all 4372
spec 34 5 254
spec 4373 51 4374
spec 4369 1 4375
subst 4367 2190 4323 4335 4376
= 4312 25
refl 4298
law 4379
subst 4378 168 215 4087 4380
subst 4313 4365 4323 4377 4381
subst 4313 4323 7 4364 4382
subst 4313 7 4073 4322 4383
mp 4299 4311 4384
mp 4260 4297 4385
mp 86 254 4386
intro 4387
gen 4388
mp 162 254 4389
intro 4390
dne 4391
intro 4392
gen 4393
mp 165 4295 4394
intro 4395
= 206 151
imp 4397 86
all 4398
imp 4399 86
spec 4398 1 254
+ 205 5
= 4402 168
= 1 127
refl 25
law 4405
subst 4404 25 5 254 4406
subst 4041 5 25 4407 4043
= 4402 1
+ 51 42
s 25
s 127
= 1 4412
= 4412 1
+ 42 51
+ 5 104
+ 4416 51
= 4417 1
+ 1 4325
= 4365 2190
spec 34 1 254
spec 33 51 4421
spec 4420 17 4422
+ 1 4345
+ 5 1796
= 4425 8
= 105 4045
spec 15 17 254
spec 4427 51 4428
refl 4424
law 4430
subst 4426 4345 4325 4429 4431
+ 4416 1
= 4433 4371
spec 23 1 254
spec 22 17 4435
spec 4434 51 4436
subst 4418 4424 4419 4432 4437
subst 4418 4419 4410 4423 4438
s 42
= 1 4417
+ 42 0
s 4442
+ 4416 0
s 4444
= 4445 168
add0 42
law 4447
refl 4443
law 4449
subst 4446 4442 42 4448 4450
addS 42 0
law 4452
subst 4418 4443 4440 4451 4453
refl 4415
law 4455
subst 4441 4415 4440 4454 4456
= 4412 168
spec 4427 1 4428
refl 4411
law 4460
subst 4458 25 42 4459 4461
subst 4414 4440 4415 4457 4462
subst 4414 4415 4410 4439 4463
subst 4413 4411 4410 4464 4461
+ 1783 5
= 4466 1
+ 51 127
= 4468 215
refl 4337
law 4470
subst 4469 25 42 4459 4471
= 4093 4054
spec 2192 17 2193
spec 4473 1 4474
subst 4467 4337 4410 4472 4475
= 4402 13
= 205 1
= 1 1796
= 1796 1
= 4106 168
refl 4348
law 4482
subst 4481 4143 17 4145 4483
addS 17 0
law 4485
subst 4480 4348 151 4484 4486
refl 4345
law 4488
subst 4479 4345 151 4487 4489
subst 4478 4345 4325 4429 4490
refl 152
law 4492
subst 4477 151 4325 4491 4493
subst 4409 4336 4410 4476 4494
subst 4409 4410 4411 4465 4495
subst 4403 25 5 4408 4496
mp 153 4401 4497
intro 4498
mp 4400 254 4499
intro 4500
gen 4501
mp 99 254 4502
intro 4503
dne 4504
intro 4505
gen 4506
gen 4507
mp 159 4396 4508
intro 4509
+ 3925 1
= 4511 138
imp 4512 86
all 4513
imp 4514 86
* 788 119
+ 4516 1
= 4517 3925
imp 4518 86
all 4519
imp 4520 86
+ 1256 1119
+ 3925 4522
= 4523 138
spec 4519 4522 254
* 17 119
+ 4526 61
+ 4516 4527
= 4528 445
= 1 268
+ 788 17
= 1 4531
refl 1500
law 4533
subst 4532 1500 119 254 4534
refl 119
law 4536
subst 4530 119 1500 4535 4537
* 4531 5
+ 4526 4539
+ 4516 4540
* 4531 1
= 4541 4542
= 1 4055
refl 105
law 4545
subst 4544 105 17 254 4546
subst 4032 17 105 4547 4038
= 4541 1
* 1 268
* 104 268
+ 1256 4551
+ 4550 4552
+ 61 4553
* 1500 105
* 4531 4055
= 1 4556
= 4556 1
+ 5 268
* 4559 4045
+ 17 788
+ 5 119
* 4561 4562
= 4563 1
+ 61 1256
+ 4550 4551
+ 4565 4566
+ 426 4526
* 5 788
* 119 788
+ 4569 4570
+ 4568 4571
= 4572 1
+ 1256 4566
+ 61 4574
+ 4526 4571
+ 426 4576
+ 426 1
= 4577 4578
+ 4569 1
+ 4526 4580
+ 4526 1
+ 4569 4582
= 4581 4583
+ 4551 8
+ 4551 1
+ 5 4586
= 4585 4587
all 4588
spec 34 1256 254
spec 4589 4550 4590
spec 4584 4551 4591
refl 4575
law 4593
subst 4579 4574 4553 4592 4594
+ 4568 1
+ 426 4582
= 4596 4597
+ 428 5
+ 4599 1
+ 428 8
= 4600 4601
all 4602
spec 23 61 254
spec 4603 1256 4604
spec 4598 4566 4605
subst 4573 4575 4554 4595 4606
* 5 4045
* 268 4045
+ 4608 4609
* 17 4562
* 788 4562
+ 4611 4612
= 4613 1
+ 4565 4609
+ 4568 4612
= 4616 4596
= 4612 1
+ 1502 3925
* 788 5
+ 4620 4516
= 4621 1
+ 4550 3925
+ 4569 4516
= 4624 4580
* 788 1
* 1 788
= 4626 4627
spec 63 268 254
spec 4628 104 4629
refl 4623
law 4631
subst 4625 3925 4551 4630 4632
+ 1 4516
= 4621 4634
spec 4628 1 4629
refl 4619
law 4637
subst 4635 1502 4550 4636 4638
subst 4622 4623 4566 4633 4639
* 788 8
+ 4620 4626
= 4641 4642
* 808 8
* 808 5
* 808 1
+ 4645 4646
= 4644 4647
all 4648
spec 71 268 254
spec 4649 1 4650
spec 4643 104 4651
subst 4618 4619 4566 4640 4652
refl 4615
law 4654
subst 4617 4609 4566 4653 4655
+ 1 4612
= 4613 4657
= 4611 1
+ 56 1256
+ 66 4526
+ 1 4526
= 4661 4662
= 67 600
spec 63 5 254
spec 4664 1 4665
refl 4660
law 4667
subst 4663 56 61 4666 4668
* 104 8
+ 140 430
= 4670 4671
all 4672
spec 71 5 254
spec 4673 1 4674
spec 69 104 4675
subst 4659 4660 4565 4669 4676
refl 4610
law 4678
subst 4658 4608 4565 4677 4679
subst 4614 4615 4567 4656 4680
* 4561 1
+ 67 4626
= 4682 4683
* 127 1
+ 430 56
= 4685 4686
all 4687
spec 77 5 254
spec 4688 268 4689
spec 4684 4045 4690
subst 4564 4610 4567 4681 4691
subst 4564 4567 4554 4607 4692
* 4559 105
* 4561 4055
= 4695 4682
refl 4694
law 4697
subst 4696 105 4045 4058 4698
* 1 4055
= 4556 4700
+ 788 1
+ 1 788
= 4702 4703
spec 15 268 254
spec 4704 5 4705
refl 4555
law 4707
subst 4701 1500 4559 4706 4708
subst 4558 4694 4560 4699 4709
subst 4558 4560 4554 4693 4710
subst 4557 4555 4554 4711 4708
+ 4550 1256
+ 61 4713
+ 4551 4714
+ 4569 4526
+ 426 4716
+ 4570 4717
= 4718 1
+ 4551 4713
+ 61 4720
+ 4570 4716
+ 426 4722
= 4723 4578
= 4722 1
+ 4551 1256
+ 4550 4726
+ 4570 4526
+ 4569 4728
= 4729 4580
+ 4570 1
+ 1 4570
= 4731 4732
spec 15 4551 254
spec 4733 1256 4734
refl 4727
law 4736
subst 4730 4726 4552 4735 4737
+ 4570 4580
+ 4569 4731
= 4739 4740
* 268 808
+ 4742 8
+ 4742 1
+ 5 4744
= 4743 4745
all 4746
spec 34 4551 254
spec 4747 4550 4748
spec 4741 1256 4749
subst 4725 4727 4553 4738 4750
refl 4721
law 4752
subst 4724 4720 4553 4751 4753
+ 4570 4578
+ 426 4731
= 4755 4756
spec 4747 61 4748
spec 4757 4713 4758
subst 4719 4721 4554 4754 4759
+ 1256 1501
+ 4551 4761
+ 4570 4540
= 4763 4731
= 4540 1
+ 61 4550
+ 1256 4766
+ 426 4569
+ 4526 4768
= 4769 1
+ 1256 4550
+ 61 4771
+ 4526 4569
+ 426 4773
= 4774 4578
= 4582 4662
spec 15 1256 254
spec 4776 4550 4777
refl 4772
law 4779
subst 4775 4771 4713 4778 4780
+ 4526 4578
= 4782 4597
spec 4589 61 4590
spec 4783 4550 4784
subst 4770 4772 4714 4781 4785
= 4540 4582
= 4539 1
* 4559 1
* 4561 5
= 4790 1
+ 56 1502
+ 66 4620
= 4793 1
+ 61 1502
+ 426 4620
= 4796 4578
refl 4795
law 4798
subst 4797 1502 4550 4636 4799
+ 1 4620
= 4793 4801
refl 4792
law 4803
subst 4802 56 61 4666 4804
subst 4794 4795 4766 4800 4805
spec 4684 1 4690
subst 4791 4792 4766 4806 4807
= 4539 61
refl 1501
law 4810
subst 4809 1500 4559 4706 4811
subst 4788 4789 4766 4808 4812
refl 4761
law 4814
subst 4787 1501 4766 4813 4815
subst 4765 4767 4714 4786 4816
refl 4762
law 4818
subst 4764 4761 4714 4817 4819
+ 1 4540
= 4541 4821
+ 3925 4761
refl 4823
law 4824
subst 4822 3925 4551 4630 4825
subst 4549 4762 4715 4820 4826
subst 4549 4715 4554 4760 4827
subst 4549 4554 4555 4712 4828
subst 4543 105 17 4548 4829
subst 4529 1500 119 4538 4830
mp 4524 4525 4831
intro 4832
mp 4521 254 4833
intro 4834
gen 4835
mp 108 254 4836
intro 4837
dne 4838
mp 4515 254 4839
intro 4840
gen 4841
mp 123 254 4842
intro 4843
dne 4844
intro 4845
intro 4846
gen 4847
gen 4848
gen 4849
gen 4850
mp 150 4510 4851
intro 4852
+ 268 104
+ 4854 1
= 4855 125
imp 4856 86
all 4857
imp 4858 86
+ 788 119
+ 4860 1
= 4861 4854
imp 4862 86
all 4863
imp 4864 86
+ 4854 8
= 4866 125
spec 4863 8 254
+ 4860 18
= 4869 4045
+ 4531 1
= 4869 4871
= 4869 1
+ 104 268
+ 5 4874
+ 1 4875
+ 1500 105
+ 4531 4055
= 1 4878
= 4878 1
+ 4559 4045
+ 4561 4562
= 4882 1
+ 1 4874
+ 5 4884
spec 4373 1 4374
spec 32 4874 4886
+ 268 4045
+ 5 4888
+ 788 4562
+ 17 4890
= 4891 25
= 4890 1
+ 1 4854
+ 5 4860
= 4895 8
spec 4704 104 4705
refl 4894
law 4898
subst 4896 4854 4874 4897 4899
+ 788 8
+ 5 4702
= 4901 4902
+ 808 8
+ 808 1
+ 5 4905
= 4904 4906
all 4907
spec 34 268 254
spec 4908 1 4909
spec 4903 104 4910
subst 4893 4894 4884 4900 4911
refl 4889
law 4913
subst 4892 4888 4884 4912 4914
+ 4561 1
+ 17 4702
= 4916 4917
+ 127 1
= 4919 4370
all 4920
spec 23 5 254
spec 4921 268 4922
spec 4918 4045 4923
subst 4883 4889 4885 4915 4924
subst 4883 4885 4876 4887 4925
+ 4559 105
+ 4561 4055
= 4928 4916
refl 4927
law 4930
subst 4929 105 4045 4058 4931
+ 1 4055
= 4878 4933
refl 4877
law 4935
subst 4934 1500 4559 4706 4936
subst 4880 4927 4881 4932 4937
subst 4880 4881 4876 4926 4938
subst 4879 4877 4876 4939 4936
+ 4874 13
+ 119 788
+ 5 17
+ 4942 4943
= 4944 1
+ 1 4559
+ 104 4946
+ 5 4561
+ 119 4948
= 4949 1
+ 104 4559
+ 1 4951
+ 119 4561
+ 5 4953
= 4954 8
+ 119 25
+ 17 120
= 4956 4957
spec 1792 5 1793
spec 4958 268 4959
refl 4952
law 4961
subst 4955 4951 4875 4960 4962
+ 119 8
+ 5 120
= 4964 4965
spec 1792 1 1793
spec 4966 4559 4967
subst 4950 4952 4876 4963 4968
+ 268 13
+ 104 4970
+ 788 4943
+ 119 4972
= 4973 120
= 4972 1
+ 1 1500
+ 5 4531
= 4977 8
refl 4976
law 4979
subst 4978 1500 4559 4706 4980
spec 4903 5 4910
subst 4975 4976 4946 4981 4982
refl 4971
law 4984
subst 4974 4970 4946 4983 4985
+ 4942 1
+ 119 4702
= 4987 4988
spec 1813 268 1814
spec 4989 13 4990
subst 4945 4971 4947 4986 4991
subst 4945 4947 4876 4969 4992
+ 4874 8
+ 4942 18
= 4995 4987
refl 4994
law 4997
subst 4996 8 13 4332 4998
+ 1 18
= 4869 5000
refl 4866
law 5002
subst 5001 4854 4874 4897 5003
subst 4873 4994 4941 4999 5004
subst 4873 4941 4876 4993 5005
subst 4873 4876 4877 4940 5006
subst 4872 105 17 4548 5007
subst 4870 1500 119 4538 5008
mp 4867 4868 5009
intro 5010
mp 4865 254 5011
intro 5012
gen 5013
mp 108 254 5014
intro 5015
dne 5016
mp 4859 254 5017
intro 5018
gen 5019
mp 123 254 5020
intro 5021
dne 5022
intro 5023
intro 5024
gen 5025
gen 5026
gen 5027
gen 5028
mp 137 4853 5029
intro 5030
= 120 17
imp 5032 86
all 5033
imp 5034 86
= 4964 17
spec 3966 8 254
+ 268 18
= 5038 1
= 5038 13
= 1 119
+ 268 17
= 1 5042
refl 4055
law 5044
subst 5043 4055 104 254 5045
refl 104
law 5047
subst 5041 104 4055 5046 5048
+ 1 4562
+ 4055 1
+ 5042 5
= 1 5052
= 5052 1
+ 4562 1
+ 17 268
+ 5056 5
= 5057 1
+ 5 1801
spec 32 119 4886
+ 17 1500
= 5061 25
+ 1 268
= 1789 5063
spec 15 119 254
spec 5064 1 5065
refl 4965
law 5067
subst 5062 120 1801 5066 5068
+ 5056 1
+ 17 1789
= 5070 5071
spec 4921 119 4922
spec 5072 1 5073
subst 5058 4965 5059 5069 5074
subst 5058 5059 5050 5060 5075
= 5052 13
spec 5064 5 5065
refl 5051
law 5079
subst 5077 4055 4562 5078 5080
subst 5054 5055 5050 5076 5081
subst 5053 5051 5050 5082 5080
+ 119 13
+ 268 4943
= 5085 1
+ 5 5042
= 5087 8
refl 4933
law 5089
subst 5088 4055 4562 5078 5090
all 4903
spec 34 119 254
spec 5092 1 5093
spec 1791 5 5094
subst 5086 4933 5050 5091 5095
= 5038 1789
refl 4964
law 5098
subst 5097 8 13 4332 5099
subst 5039 5084 5050 5096 5100
subst 5039 5050 5051 5083 5101
subst 5040 4055 104 5049 5102
subst 5039 105 17 4548 5103
mp 5036 5037 5104
intro 5105
mp 3968 254 5106
intro 5107
gen 5108
mp 108 254 5109
intro 5110
dne 5111
mp 5035 254 5112
intro 5113
gen 5114
mp 108 254 5115
intro 5116
dne 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
mp 118 5031 5123
intro 5124
= 4073 1
spec 98 0 254
= 4143 1
subst 5128 5 1 254 4318
mp 5126 5127 5129
intro 5130
intro 5131
gen 5132
gen 5133
mp 103 5125 5134
intro 5135
spec 92 1 254
spec 3 1 254
mp 3 5137 5138
intro 5139
gen 5140
mp 95 5136 5141
intro 5142
= 4071 1
spec 87 0 254
mp 5144 5145 4077
intro 5146
gen 5147
mp 90 5143 5148
intro 5149
* 66 168
* 5 168
* 17 5152
= 5151 5153
imp 81 5154
all 5155
* 56 0
* 1 0
* 5 5158
= 5157 5159
ind 81
* 66 0
= 5162 1
= 0 1
* 5 0
* 17 0
= 5166 67
= 1 5165
mul0 1
law 5169
refl 5158
law 5171
subst 5168 5158 0 5170 5172
refl 5165
law 5174
subst 5167 0 5158 5173 5175
= 1 5166
mul0 5
law 5178
subst 5177 5165 0 5179 5175
subst 5164 5165 5159 5176 5180
mul0 56
law 5182
subst 5163 0 5159 5181 5183
mp 5160 5161 5184
* 441 6
= 5186 1
+ 79 66
* 441 5
+ 5189 441
= 5190 1
+ 80 66
* 104 66
+ 5193 441
= 5194 1
+ 56 5
* 17 5196
+ 66 17
* 104 5198
= 5199 430
* 17 6
= 1 5201
mulS 5 1
law 5203
refl 5152
law 5205
subst 5202 5152 5196 5204 5206
refl 5197
law 5208
subst 5200 5196 5152 5207 5209
= 1 5199
* 104 3904
+ 5193 430
= 5212 5213
spec 1560 56 1561
spec 5214 5 5215
subst 5211 5197 5192 5216 5209
subst 5195 5197 5153 5210 5217
+ 1 441
= 5190 5219
refl 5188
law 5221
subst 5220 79 80 254 5222
subst 5191 5192 5153 5218 5223
mulS 66 1
law 5225
subst 5187 5188 5153 5224 5226
intro 5227
gen 5228
mp 5156 5185 5229
gen 5230
gen 5231
mp 84 5150 5232
intro 5233
+ 104 17
* 5235 5
= 5236 1
* 1 18
* 5 5235
= 5239 1
+ 600 61
+ 1256 426
= 5242 1
+ 67 61
+ 140 426
+ 140 1
= 5245 5246
spec 63 1 254
spec 62 5 5248
refl 5244
law 5250
subst 5247 61 56 5249 5251
+ 1 426
= 5242 5253
spec 62 17 5248
refl 5241
law 5256
subst 5254 600 67 5255 5257
subst 5243 5244 74 5252 5258
* 5 105
+ 1256 56
= 5260 5261
spec 70 17 1064
spec 5262 5 5263
subst 5240 5241 74 5259 5264
* 5235 1
* 1 5235
= 5266 5267
spec 63 18 254
spec 5268 1 5269
subst 5237 5238 74 5265 5270
gen 5271
gen 5272
gen 5273
mp 78 5234 5274
intro 5275
* 17 4298
* 17 168
+ 66 5278
= 5277 5279
imp 69 5280
all 5281
* 5 4071
+ 56 5165
= 5283 5284
ind 69
* 17 4073
= 5287 1
= 66 1
+ 56 0
+ 66 0
= 5291 3904
refl 5290
law 5293
subst 5292 0 5165 5180 5294
= 1 5291
add0 56
law 5297
subst 5296 5290 56 5298 5294
subst 5289 5290 5284 5295 5299
= 5287 67
refl 5283
law 5302
subst 5301 4071 1 4077 5303
subst 5288 56 5284 5300 5304
mp 5285 5286 5305
* 104 4312
= 5307 1
* 17 9
s 18
* 104 5310
= 5311 1
+ 65 17
* 104 18
+ 5314 104
= 5315 1
+ 68 17
+ 441 140
+ 5318 104
= 5319 1
+ 67 17
+ 66 5321
+ 140 104
+ 441 5323
= 5324 1404
* 104 6
= 1 5326
mulS 17 1
law 5328
refl 5278
law 5330
subst 5327 5278 5321 5329 5331
refl 5322
law 5333
subst 5325 5321 5278 5332 5334
+ 5318 1
+ 441 5246
= 5336 5337
+ 1116 5
+ 5339 1
+ 1116 8
= 5340 5341
all 5342
spec 23 66 254
spec 5343 67 5344
spec 5338 17 5345
subst 5320 5322 5279 5335 5346
= 5315 4045
refl 5313
law 5349
subst 5348 65 68 254 5350
subst 5316 5317 5279 5347 5351
mulS 17 8
law 5353
subst 5312 5313 5279 5352 5354
= 5307 430
addS 5 1
law 5357
refl 5277
law 5359
subst 5356 4298 9 5358 5360
subst 5308 5309 5279 5355 5361
intro 5362
gen 5363
mp 5282 5306 5364
gen 5365
gen 5366
mp 72 5276 5367
intro 5368
* 168 5
= 5152 5370
imp 62 5371
all 5372
= 5158 48
ind 62
= 5165 1
* 0 5
= 1 5377
spec 49 1 254
refl 48
law 5380
subst 5378 48 0 5379 5381
subst 5376 0 48 5382 5170
mp 5374 5375 5383
= 5201 1
= 5198 1
+ 61 5
* 6 17
= 1 5388
spec 59 1 254
spec 58 5 5390
refl 5370
law 5392
subst 5389 5370 5387 5391 5393
= 5198 42
refl 5196
law 5396
subst 5395 56 61 254 5397
subst 5386 5387 5370 5394 5398
subst 5385 5196 5370 5399 5204
intro 5400
gen 5401
mp 5373 5384 5402
gen 5403
mp 64 5369 5404
intro 5405
* 6 168
+ 5152 168
= 5407 5408
imp 58 5409
all 5410
* 168 0
+ 5158 0
= 5412 5413
ind 58
* 6 0
= 5416 1
+ 5165 0
= 1 5418
add0 5158
law 5420
refl 5413
law 5422
subst 5419 5413 5158 5421 5423
subst 5164 5158 5413 5424 5173
mul0 168
law 5426
subst 5417 0 5413 5425 5427
mp 5414 5415 5428
* 151 6
= 5430 1
+ 55 6
* 151 5
+ 5433 151
= 5434 1
+ 57 6
+ 66 5
+ 5437 151
= 5438 1
+ 57 5
s 5440
+ 5437 17
s 5442
= 5443 1
+ 5196 1
s 5445
+ 5198 5
s 5447
= 5448 1
+ 5196 168
+ 5198 6
= 5451 4300
refl 5450
law 5453
subst 5452 5196 5152 5207 5454
= 1 5451
addS 5196 1
law 5457
subst 5456 5450 5446 5458 5454
subst 5449 5450 5408 5455 5459
= 5443 168
+ 5437 1
+ 3904 5
= 5462 5463
+ 441 5
+ 5465 1
+ 1404 5
= 5466 5467
all 5468
spec 29 56 254
spec 5469 1 5470
spec 5464 5 5471
refl 5441
law 5473
subst 5461 5440 5445 5472 5474
subst 5444 5446 5408 5460 5475
addS 57 5
law 5477
subst 5439 5441 5408 5476 5478
= 5434 4304
refl 5432
law 5481
subst 5480 55 57 254 5482
subst 5435 5436 5408 5479 5483
mulS 6 1
law 5485
subst 5431 5432 5408 5484 5486
intro 5487
gen 5488
mp 5411 5429 5489
gen 5490
mp 60 5406 5491
intro 5492
* 51 168
= 5494 168
imp 53 5495
all 5496
* 51 0
= 5498 0
ind 53
mul0 51
law 5501
mp 5499 5500 5502
* 51 6
= 5504 1
+ 52 51
* 51 5
+ 5507 51
= 5508 1
+ 52 0
s 5510
+ 5507 0
s 5512
= 5513 1
s 52
s 5507
= 5516 168
refl 5515
law 5518
subst 5517 52 1 254 5519
= 5513 168
add0 52
law 5522
refl 5511
law 5524
subst 5521 5510 52 5523 5525
subst 5514 5515 168 5520 5526
addS 52 0
law 5528
subst 5509 5511 168 5527 5529
mulS 51 1
law 5531
subst 5505 5506 168 5530 5532
intro 5533
gen 5534
mp 5497 5503 5535
mp 54 5493 5536
intro 5537
* 0 168
= 5539 0
imp 49 5540
all 5541
* 0 0
= 5543 0
ind 49
mul0 0
law 5546
mp 5544 5545 5547
* 0 6
= 5549 1
+ 48 0
+ 5377 0
= 5552 1
add0 48
law 5554
subst 5553 48 0 254 5555
mulS 0 1
law 5557
subst 5550 5551 0 5556 5558
intro 5559
gen 5560
mp 5542 5548 5561
mp 50 5538 5562
intro 5563
= 105 25
= 104 17
imp 5565 5566
= 120 8
= 119 5
imp 5568 5569
all 5570
spec 40 17 254
spec 5571 5 5572
spec 5567 1 5573
= 127 1
= 4416 1
spec 14 5 4066
subst 5576 13 8 5577 254
subst 5575 42 8 5578 4459
mp 36 5574 5579
intro 5580
gen 5581
gen 5582
gen 5583
mp 47 5564 5584
intro 5585
+ 17 168
= 5587 4298
imp 5588 37
imp 38 5589
all 5590
= 4073 4071
imp 5592 96
ind 38
subst 5128 4071 1 4077 254
subst 4005 4073 1 5595 4321
intro 5596
mp 5593 5594 5597
= 4411 9
inj 25 8
law 5600
+ 104 6
= 5602 1
subst 5603 4298 9 5358 254
= 1 5602
addS 17 1
law 5606
refl 5587
law 5608
subst 5605 5587 4411 5607 5609
subst 4414 5587 9 5604 5610
mp 5599 5601 5611
mp 36 254 5612
intro 5613
intro 5614
gen 5615
mp 5591 5598 5616
gen 5617
gen 5618
mp 41 5586 5619
intro 5620
+ 104 18
= 5622 1
+ 5235 5
= 5624 1
+ 4943 1
+ 17 104
+ 5627 1
+ 17 105
= 5628 5629
spec 4921 17 4922
spec 5630 1 5631
= 5624 13
spec 4427 5 4428
refl 19
law 5635
subst 5633 18 4943 5634 5636
subst 5625 5626 31 5632 5637
= 1 5624
+ 5235 1
+ 104 25
= 5640 5641
= 5051 4964
all 5643
spec 23 17 254
spec 5644 5 5645
spec 5642 1 5646
subst 5639 19 20 5647 5636
subst 5623 19 31 5638 5648
gen 5649
gen 5650
gen 5651
mp 35 5621 5652
intro 5653
+ 17 13
+ 127 17
= 1 5656
spec 5644 1 5645
spec 4920 5 5658
refl 26
law 5660
subst 5657 26 5655 5659 5661
= 5622 105
refl 20
law 5664
subst 5663 8 13 4332 5665
subst 5623 5655 26 5662 5666
subst 5625 20 26 5667 5647
gen 5668
gen 5669
gen 5670
mp 30 5654 5671
intro 5672
+ 18 168
+ 17 4298
= 5674 5675
imp 21 5676
all 5677
+ 8 0
+ 5 4071
= 5679 5680
ind 21
+ 18 0
= 5683 1
= 18 25
= 1 4073
refl 4071
law 5687
subst 5686 4071 1 4077 5688
refl 8
law 5690
subst 5685 1 4071 5689 5691
add0 8
law 5693
subst 5684 8 5680 5692 5694
mp 5681 5682 5695
+ 5235 6
= 5697 1
s 19
s 5624
= 5700 1
s 20
s 5622
= 5703 1
+ 17 9
+ 104 5310
= 5706 105
= 1 4312
subst 5708 4298 9 5358 4380
refl 5705
law 5710
subst 5707 9 4298 5709 5711
= 1 5706
addS 17 8
law 5714
subst 5713 5705 5702 5715 5711
subst 5704 5705 5675 5712 5716
= 5700 168
refl 5699
law 5719
subst 5718 19 20 254 5720
subst 5701 5702 5675 5717 5721
addS 18 1
law 5723
subst 5698 5699 5675 5722 5724
intro 5725
gen 5726
mp 5678 5696 5727
gen 5728
gen 5729
mp 24 5673 5730
intro 5731
+ 168 5
= 4298 5733
imp 14 5734
all 5735
= 4071 2
ind 14
+ 0 5
= 1 5739
refl 2
law 5741
subst 5740 2 1 5138 5742
subst 5126 1 2 5743 4077
mp 5737 5738 5744
= 5310 1
s 13
+ 6 17
= 1 5748
spec 11 1 254
spec 10 5 5750
refl 5733
law 5752
subst 5749 5733 5747 5751 5753
= 5310 168
refl 9
law 5756
subst 5755 8 13 254 5757
subst 5746 5747 5733 5754 5758
subst 4313 9 5733 5759 5358
intro 5760
gen 5761
mp 5736 5745 5762
gen 5763
mp 16 5732 5764
intro 5765
+ 6 168
s 4298
= 5767 5768
imp 10 5769
all 5770
+ 168 0
= 5772 4072
ind 10
+ 6 0
= 5775 1
subst 4262 1 4071 5689 4287
add0 168
law 5778
subst 5776 168 4072 5777 5779
mp 5773 5774 5780
+ 151 6
= 5782 1
s 7
s 4314
= 5785 1
s 9
s 5310
= 5788 168
refl 5787
law 5790
subst 5789 9 4298 5709 5791
= 5785 168
refl 5784
law 5794
subst 5793 7 9 254 5795
subst 5786 5787 5768 5792 5796
addS 6 1
law 5798
subst 5783 5784 5768 5797 5799
intro 5800
gen 5801
mp 5771 5781 5802
gen 5803
mp 12 5766 5804
intro 5805
+ 0 168
= 5807 168
imp 3 5808
all 5809
+ 0 0
= 5811 0
ind 3
add0 0
law 5814
mp 5812 5813 5815
+ 0 6
= 5817 1
s 2
s 5739
= 5820 168
refl 5819
law 5822
subst 5821 2 1 254 5823
addS 0 1
law 5825
subst 5818 5819 168 5824 5826
intro 5827
gen 5828
mp 5810 5816 5829
mp 4 5806 5830"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n2 * n2))) + n4) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3)))) + n4) = ((((n1 * n1) * (n1 * n1)) * (n2 * n2)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n3 * n3))))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (n2 * n2)) + n4) = ((n0 * (n3 * n3)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (n0 * (n3 * n3))) + n4) = ((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n3 + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n2 * n2))) + n4) = ((((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3))) + (((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1))))) → ((∃ n4 : Nat, (((Nat.succ (((n1 * n1) * (n1 * n1)) * (n0 * (n3 * n3)))) + n4) = ((((n1 * n1) * (n1 * n1)) * (n2 * n2)) + ((((Nat.succ (Nat.succ 0)) * (((n0 * (n1 * n1)) * n3) * n1)) + (n1 * n1)) + ((((Nat.succ (Nat.succ 0)) * (n0 * (n1 * n1))) + (Nat.succ 0)) * (n3 * n3)))))) → ((∃ n4 : Nat, (((Nat.succ (n2 * n2)) + n4) = ((n0 * (n3 * n3)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))) ∧ (∃ n4 : Nat, (((Nat.succ (n0 * (n3 * n3))) + n4) = ((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))))))))) :=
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
