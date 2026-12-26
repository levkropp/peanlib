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
* 2 2
= 4 10
imp 11 6
all 12
s 1
+ 14 2
v n1
* 1 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
* 2 18
+ 23 1
= 4 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 22 29
imp 30 6
s 4
+ 32 2
s 14
s 34
v n7
* 35 36
+ 37 14
* 38 38
* 38 39
* 38 40
s 41
= 33 42
imp 43 6
all 44
imp 45 6
s 16
+ 47 2
v n3
* 32 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 16
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 16 34
s 66
+ 67 2
s 32
* 69 49
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 46 85
all 86
all 87
s 49
+ 89 2
v n5
* 35 91
+ 92 14
* 93 93
* 93 94
* 93 95
s 96
s 97
* 98 16
s 99
= 90 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 49
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 88 114
imp 115 6
imp 116 6
imp 31 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 33 91
imp 126 6
all 127
imp 128 6
s 35
+ 37 130
* 16 131
s 132
+ 133 2
= 134 71
imp 135 6
all 136
imp 137 6
+ 76 132
= 56 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 138 144
imp 145 6
imp 65 146
imp 129 147
all 148
all 149
s 56
+ 151 2
* 89 16
s 153
= 152 154
imp 155 6
all 156
imp 157 6
* 2 154
+ 159 56
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 158 165
imp 166 6
imp 167 6
imp 150 168
imp 169 6
imp 170 6
imp 31 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
imp 125 180
imp 181 6
imp 182 6
all 183
imp 184 6
v n11
s 186
+ 187 2
v n9
= 188 189
imp 190 6
all 191
imp 192 6
+ 186 2
v n13
= 194 195
imp 196 6
all 197
imp 198 6
+ 189 2
= 200 195
imp 201 6
all 202
imp 203 6
v n12
+ 205 2
v n14
* 207 186
= 206 208
imp 209 6
all 210
imp 211 6
v n10
+ 213 2
* 207 189
= 214 215
imp 216 6
all 217
imp 218 6
v n6
* 36 220
= 221 0
* 186 186
+ 223 220
* 213 213
* 195 225
+ 226 36
= 224 227
v n8
+ 229 36
= 3 230
imp 231 6
all 232
imp 233 6
s 230
+ 235 2
* 35 207
+ 237 14
= 236 238
imp 239 6
all 240
imp 241 6
imp 242 6
imp 234 243
imp 244 6
imp 245 6
imp 228 246
imp 247 6
imp 248 6
imp 222 249
imp 250 6
* 189 189
+ 252 220
* 229 229
* 195 254
+ 255 36
= 253 256
imp 257 246
imp 258 6
imp 259 6
imp 222 260
imp 261 6
s 220
+ 263 2
= 264 230
imp 265 6
all 266
imp 267 6
+ 36 220
* 269 49
+ 270 91
= 271 186
imp 272 6
imp 268 273
imp 274 6
s 91
+ 276 2
= 277 230
imp 278 6
all 279
imp 280 6
* 269 4
+ 282 56
= 283 213
imp 284 6
imp 281 285
imp 286 6
* 269 16
+ 288 91
= 289 189
imp 290 6
imp 268 291
imp 292 6
* 269 2
+ 294 56
= 295 229
imp 296 6
imp 281 297
imp 298 6
imp 299 6
imp 293 300
imp 301 6
imp 302 6
imp 287 303
imp 304 6
imp 305 6
imp 275 306
imp 307 6
imp 308 6
imp 262 309
imp 310 6
imp 311 6
imp 251 312
imp 313 6
imp 314 6
imp 219 315
imp 316 6
imp 317 6
imp 212 318
imp 319 6
imp 320 6
imp 204 321
imp 322 6
imp 323 6
imp 199 324
imp 325 6
imp 326 6
imp 193 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 332 6
all 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 6
all 345
imp 346 6
imp 347 6
all 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 353 6
all 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
imp 362 6
all 363
imp 364 6
imp 185 365
imp 13 366
imp 9 367
all 368
all 369
+ 4 2
v n16
* 372 372
* 14 372
+ 373 374
+ 375 14
v n15
* 377 377
* 376 378
= 371 379
imp 380 6
all 381
imp 382 6
+ 16 2
= 384 379
imp 385 6
all 386
imp 387 6
= 3 16
imp 389 6
all 390
imp 391 6
* 16 16
* 377 10
+ 394 1
= 393 395
imp 396 6
imp 392 397
imp 398 6
imp 399 6
imp 388 400
imp 401 6
imp 402 6
imp 383 403
imp 404 6
imp 405 6
all 406
imp 407 6
imp 408 6
all 409
imp 410 6
imp 299 411
imp 293 412
imp 287 413
imp 275 414
imp 262 415
imp 251 416
imp 219 417
imp 212 418
imp 204 419
imp 199 420
imp 193 421
all 422
all 423
all 424
all 425
all 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433
all 434
all 435
* 56 56
* 14 56
+ 437 438
+ 439 14
* 49 49
* 440 441
= 371 442
imp 443 6
all 444
imp 445 6
= 384 442
imp 447 6
all 448
imp 449 6
* 49 10
+ 451 1
= 393 452
imp 453 6
imp 392 454
imp 455 6
imp 456 6
imp 450 457
imp 458 6
imp 459 6
imp 446 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 465 6
all 466
imp 467 6
imp 185 468
imp 13 469
imp 9 470
all 471
all 472
imp 436 473
imp 370 474"
noncomputable def certificate : Peanis.Proof :=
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
* 2 2
= 4 10
imp 11 6
all 12
s 1
+ 14 2
v n1
* 1 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
* 2 18
+ 23 1
= 4 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 22 29
imp 30 6
s 4
+ 32 2
s 14
s 34
v n7
* 35 36
+ 37 14
* 38 38
* 38 39
* 38 40
s 41
= 33 42
imp 43 6
all 44
imp 45 6
s 16
+ 47 2
v n3
* 32 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 16
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 16 34
s 66
+ 67 2
s 32
* 69 49
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 46 85
all 86
all 87
s 49
+ 89 2
v n5
* 35 91
+ 92 14
* 93 93
* 93 94
* 93 95
s 96
s 97
* 98 16
s 99
= 90 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 49
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 88 114
imp 115 6
imp 116 6
imp 31 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 33 91
imp 126 6
all 127
imp 128 6
s 35
+ 37 130
* 16 131
s 132
+ 133 2
= 134 71
imp 135 6
all 136
imp 137 6
+ 76 132
= 56 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 138 144
imp 145 6
imp 65 146
imp 129 147
all 148
all 149
s 56
+ 151 2
* 89 16
s 153
= 152 154
imp 155 6
all 156
imp 157 6
* 2 154
+ 159 56
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 158 165
imp 166 6
imp 167 6
imp 150 168
imp 169 6
imp 170 6
imp 31 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
imp 125 180
imp 181 6
imp 182 6
all 183
imp 184 6
v n11
s 186
+ 187 2
v n9
= 188 189
imp 190 6
all 191
imp 192 6
+ 186 2
v n13
= 194 195
imp 196 6
all 197
imp 198 6
+ 189 2
= 200 195
imp 201 6
all 202
imp 203 6
v n12
+ 205 2
v n14
* 207 186
= 206 208
imp 209 6
all 210
imp 211 6
v n10
+ 213 2
* 207 189
= 214 215
imp 216 6
all 217
imp 218 6
v n6
* 36 220
= 221 0
* 186 186
+ 223 220
* 213 213
* 195 225
+ 226 36
= 224 227
v n8
+ 229 36
= 3 230
imp 231 6
all 232
imp 233 6
s 230
+ 235 2
* 35 207
+ 237 14
= 236 238
imp 239 6
all 240
imp 241 6
imp 242 6
imp 234 243
imp 244 6
imp 245 6
imp 228 246
imp 247 6
imp 248 6
imp 222 249
imp 250 6
* 189 189
+ 252 220
* 229 229
* 195 254
+ 255 36
= 253 256
imp 257 246
imp 258 6
imp 259 6
imp 222 260
imp 261 6
s 220
+ 263 2
= 264 230
imp 265 6
all 266
imp 267 6
+ 36 220
* 269 49
+ 270 91
= 271 186
imp 272 6
imp 268 273
imp 274 6
s 91
+ 276 2
= 277 230
imp 278 6
all 279
imp 280 6
* 269 4
+ 282 56
= 283 213
imp 284 6
imp 281 285
imp 286 6
* 269 16
+ 288 91
= 289 189
imp 290 6
imp 268 291
imp 292 6
* 269 2
+ 294 56
= 295 229
imp 296 6
imp 281 297
imp 298 6
imp 299 6
imp 293 300
imp 301 6
imp 302 6
imp 287 303
imp 304 6
imp 305 6
imp 275 306
imp 307 6
imp 308 6
imp 262 309
imp 310 6
imp 311 6
imp 251 312
imp 313 6
imp 314 6
imp 219 315
imp 316 6
imp 317 6
imp 212 318
imp 319 6
imp 320 6
imp 204 321
imp 322 6
imp 323 6
imp 199 324
imp 325 6
imp 326 6
imp 193 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 332 6
all 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 6
all 345
imp 346 6
imp 347 6
all 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 353 6
all 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
imp 362 6
all 363
imp 364 6
imp 185 365
imp 13 366
imp 9 367
all 368
all 369
imp 370 370
+ 4 2
v n16
* 373 373
* 14 373
+ 374 375
+ 376 14
v n15
* 378 378
* 377 379
= 372 380
imp 381 6
all 382
imp 383 6
+ 16 2
= 385 380
imp 386 6
all 387
imp 388 6
= 3 16
imp 390 6
all 391
imp 392 6
* 16 16
* 378 10
+ 395 1
= 394 396
imp 397 6
imp 393 398
imp 399 6
imp 400 6
imp 389 401
imp 402 6
imp 403 6
imp 384 404
imp 405 6
imp 406 6
all 407
imp 408 6
imp 409 6
all 410
imp 411 6
imp 299 412
imp 293 413
imp 287 414
imp 275 415
imp 262 416
imp 251 417
imp 219 418
imp 212 419
imp 204 420
imp 199 421
imp 193 422
all 423
all 424
all 425
all 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433
all 434
all 435
all 436
imp 437 437
= 3 49
imp 439 6
all 440
imp 441 6
= 49 10
imp 443 6
all 444
* 35 229
+ 446 14
* 447 447
* 447 448
* 447 449
s 450
= 33 451
imp 452 6
all 453
imp 454 6
imp 455 85
all 456
all 457
* 35 220
+ 459 14
* 460 460
* 460 461
* 460 462
s 463
s 464
* 465 16
s 466
= 90 467
imp 468 6
all 469
imp 470 6
* 2 467
+ 472 49
= 4 473
imp 474 6
all 475
imp 476 6
imp 477 6
imp 471 478
imp 479 6
imp 480 6
imp 458 481
imp 482 6
imp 483 6
imp 31 484
imp 485 6
imp 486 6
all 487
imp 488 6
imp 489 6
all 490
imp 491 6
+ 446 130
* 16 493
s 494
+ 495 2
= 496 71
imp 497 6
all 498
imp 499 6
+ 76 494
= 56 501
imp 502 6
all 503
imp 504 6
imp 505 6
imp 500 506
imp 507 6
imp 65 508
imp 129 509
all 510
all 511
imp 512 168
imp 513 6
imp 514 6
imp 31 515
imp 516 6
imp 517 6
all 518
imp 519 6
imp 520 6
all 521
imp 522 6
imp 523 6
imp 492 524
imp 525 6
imp 526 6
all 527
imp 528 6
* 378 186
= 206 530
imp 531 6
all 532
imp 533 6
* 378 189
= 214 535
imp 536 6
all 537
imp 538 6
* 207 225
+ 540 36
= 224 541
* 35 378
+ 543 14
= 236 544
imp 545 6
all 546
imp 547 6
imp 548 6
imp 234 549
imp 550 6
imp 551 6
imp 542 552
imp 553 6
imp 554 6
imp 222 555
imp 556 6
* 207 254
+ 558 36
= 253 559
imp 560 552
imp 561 6
imp 562 6
imp 222 563
imp 564 6
imp 565 309
imp 566 6
imp 567 6
imp 557 568
imp 569 6
imp 570 6
imp 539 571
imp 572 6
imp 573 6
imp 534 574
imp 575 6
imp 576 6
imp 204 577
imp 578 6
imp 579 6
imp 199 580
imp 581 6
imp 582 6
imp 193 583
imp 584 6
imp 585 6
all 586
imp 587 6
imp 588 6
all 589
imp 590 6
imp 591 6
all 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 600 6
all 601
imp 602 6
imp 603 6
all 604
imp 605 6
imp 606 6
all 607
imp 608 6
imp 609 6
all 610
imp 611 6
imp 612 6
all 613
imp 614 6
imp 615 6
all 616
imp 617 6
imp 618 6
all 619
imp 620 6
imp 529 621
imp 445 622
imp 442 623
hyp
mp 370 625 625
spec 369 16 626
spec 624 2 627
mp 9 628 625
mp 13 629 625
mp 185 630 625
* 91 91
* 14 91
+ 632 633
+ 634 14
* 56 56
* 635 636
= 372 637
imp 638 6
all 639
imp 640 6
= 385 637
imp 642 6
all 643
imp 644 6
* 56 10
+ 646 1
= 394 647
imp 648 6
imp 393 649
imp 650 6
imp 651 6
imp 645 652
imp 653 6
imp 654 6
imp 641 655
imp 656 6
imp 657 6
all 658
imp 659 6
imp 660 6
all 661
imp 662 6
* 220 220
* 14 220
+ 664 665
+ 666 14
* 667 632
= 372 668
imp 669 6
all 670
imp 671 6
= 385 668
imp 673 6
all 674
imp 675 6
* 91 10
+ 677 1
= 394 678
imp 679 6
imp 393 680
imp 681 6
imp 682 6
imp 676 683
imp 684 6
imp 685 6
imp 672 686
imp 687 6
imp 688 6
all 689
imp 690 6
imp 691 6
all 692
imp 693 6
* 36 36
* 14 36
+ 695 696
+ 697 14
* 698 664
= 372 699
imp 700 6
all 701
imp 702 6
= 385 699
imp 704 6
all 705
imp 706 6
* 220 10
+ 708 1
= 394 709
imp 710 6
imp 393 711
imp 712 6
imp 713 6
imp 707 714
imp 715 6
imp 716 6
imp 703 717
imp 718 6
imp 719 6
all 720
imp 721 6
imp 722 6
all 723
imp 724 6
* 14 229
+ 254 726
+ 727 14
* 728 695
= 372 729
imp 730 6
all 731
imp 732 6
= 385 729
imp 734 6
all 735
imp 736 6
* 36 10
+ 738 1
= 394 739
imp 740 6
imp 393 741
imp 742 6
imp 743 6
imp 737 744
imp 745 6
imp 746 6
imp 733 747
imp 748 6
imp 749 6
all 750
imp 751 6
imp 752 6
all 753
imp 754 6
* 14 189
+ 252 756
+ 757 14
* 758 254
= 372 759
imp 760 6
all 761
imp 762 6
= 385 759
imp 764 6
all 765
imp 766 6
* 229 10
+ 768 1
= 394 769
imp 770 6
imp 393 771
imp 772 6
imp 773 6
imp 767 774
imp 775 6
imp 776 6
imp 763 777
imp 778 6
imp 779 6
all 780
imp 781 6
imp 782 6
all 783
imp 784 6
* 14 213
+ 225 786
+ 787 14
* 788 252
= 372 789
imp 790 6
all 791
imp 792 6
= 385 789
imp 794 6
all 795
imp 796 6
* 189 10
+ 798 1
= 394 799
imp 800 6
imp 393 801
imp 802 6
imp 803 6
imp 797 804
imp 805 6
imp 806 6
imp 793 807
imp 808 6
imp 809 6
all 810
imp 811 6
imp 812 6
all 813
imp 814 6
* 14 186
+ 223 816
+ 817 14
* 818 225
= 372 819
imp 820 6
all 821
imp 822 6
= 385 819
imp 824 6
all 825
imp 826 6
* 213 10
+ 828 1
= 394 829
imp 830 6
imp 393 831
imp 832 6
imp 833 6
imp 827 834
imp 835 6
imp 836 6
imp 823 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
* 205 205
* 14 205
+ 846 847
+ 848 14
* 849 223
= 372 850
imp 851 6
all 852
imp 853 6
= 385 850
imp 855 6
all 856
imp 857 6
* 186 10
+ 859 1
= 394 860
imp 861 6
imp 393 862
imp 863 6
imp 864 6
imp 858 865
imp 866 6
imp 867 6
imp 854 868
imp 869 6
imp 870 6
all 871
imp 872 6
imp 873 6
all 874
imp 875 6
* 195 195
* 14 195
+ 877 878
+ 879 14
* 880 846
= 372 881
imp 882 6
all 883
imp 884 6
= 385 881
imp 886 6
all 887
imp 888 6
* 205 10
+ 890 1
= 394 891
imp 892 6
imp 393 893
imp 894 6
imp 895 6
imp 889 896
imp 897 6
imp 898 6
imp 885 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
* 207 207
* 14 207
+ 908 909
+ 910 14
* 911 877
= 372 912
imp 913 6
all 914
imp 915 6
= 385 912
imp 917 6
all 918
imp 919 6
* 195 10
+ 921 1
= 394 922
imp 923 6
imp 393 924
imp 925 6
imp 926 6
imp 920 927
imp 928 6
imp 929 6
imp 916 930
imp 931 6
imp 932 6
all 933
imp 934 6
imp 935 6
all 936
imp 937 6
* 14 378
+ 379 939
+ 940 14
* 941 908
= 372 942
imp 943 6
all 944
imp 945 6
= 385 942
imp 947 6
all 948
imp 949 6
* 207 10
+ 951 1
= 394 952
imp 953 6
imp 393 954
imp 955 6
imp 956 6
imp 950 957
imp 958 6
imp 959 6
imp 946 960
imp 961 6
imp 962 6
all 963
imp 964 6
imp 965 6
all 966
imp 967 6
s 205
+ 969 2
= 970 213
imp 971 6
all 972
imp 973 6
= 206 207
imp 975 6
all 976
imp 977 6
= 214 207
imp 979 6
all 980
imp 981 6
+ 195 2
* 378 205
= 983 984
imp 985 6
all 986
imp 987 6
* 378 213
= 194 989
imp 990 6
all 991
imp 992 6
* 229 36
= 994 0
+ 846 36
* 207 223
+ 997 229
= 996 998
+ 189 229
= 3 1000
imp 1001 6
all 1002
imp 1003 6
s 1000
+ 1005 2
= 1006 544
imp 1007 6
all 1008
imp 1009 6
imp 1010 6
imp 1004 1011
imp 1012 6
imp 1013 6
imp 999 1014
imp 1015 6
imp 1016 6
imp 995 1017
imp 1018 6
+ 225 36
* 207 252
+ 1021 229
= 1020 1022
imp 1023 1014
imp 1024 6
imp 1025 6
imp 995 1026
imp 1027 6
s 36
+ 1029 2
= 1030 1000
imp 1031 6
all 1032
imp 1033 6
* 230 56
+ 1035 220
= 1036 205
imp 1037 6
imp 1034 1038
imp 1039 6
= 264 1000
imp 1041 6
all 1042
imp 1043 6
* 230 49
+ 1045 91
= 1046 186
imp 1047 6
imp 1044 1048
imp 1049 6
* 230 4
+ 1051 220
= 1052 213
imp 1053 6
imp 1034 1054
imp 1055 6
* 230 2
+ 1057 91
= 1058 189
imp 1059 6
imp 1044 1060
imp 1061 6
v n17
* 1063 1063
* 14 1063
+ 1064 1065
+ 1066 14
* 1067 374
= 372 1068
imp 1069 6
all 1070
imp 1071 6
= 385 1068
imp 1073 6
all 1074
imp 1075 6
* 373 10
+ 1077 1
= 394 1078
imp 1079 6
imp 393 1080
imp 1081 6
imp 1082 6
imp 1076 1083
imp 1084 6
imp 1085 6
imp 1072 1086
imp 1087 6
imp 1088 6
all 1089
imp 1090 6
imp 1091 6
all 1092
imp 1093 6
imp 1062 1094
imp 1056 1095
imp 1050 1096
imp 1040 1097
imp 1028 1098
imp 1019 1099
imp 993 1100
imp 988 1101
imp 982 1102
imp 978 1103
imp 974 1104
s 195
+ 1106 2
= 1107 186
imp 1108 6
all 1109
imp 1110 6
= 983 378
imp 1112 6
all 1113
imp 1114 6
= 194 378
imp 1116 6
all 1117
imp 1118 6
+ 207 2
* 373 195
= 1120 1121
imp 1122 6
all 1123
imp 1124 6
* 373 186
= 206 1126
imp 1127 6
all 1128
imp 1129 6
* 189 229
= 1131 0
+ 877 229
* 378 846
+ 1134 189
= 1133 1135
+ 213 189
= 3 1137
imp 1138 6
all 1139
imp 1140 6
s 1137
+ 1142 2
* 35 373
+ 1144 14
= 1143 1145
imp 1146 6
all 1147
imp 1148 6
imp 1149 6
imp 1141 1150
imp 1151 6
imp 1152 6
imp 1136 1153
imp 1154 6
imp 1155 6
imp 1132 1156
imp 1157 6
+ 223 229
* 378 225
+ 1160 189
= 1159 1161
imp 1162 1153
imp 1163 6
imp 1164 6
imp 1132 1165
imp 1166 6
s 229
+ 1168 2
= 1169 1137
imp 1170 6
all 1171
imp 1172 6
* 1000 91
+ 1174 36
= 1175 195
imp 1176 6
imp 1173 1177
imp 1178 6
= 1030 1137
imp 1180 6
all 1181
imp 1182 6
* 1000 56
+ 1184 220
= 1185 205
imp 1186 6
imp 1183 1187
imp 1188 6
* 1000 16
+ 1190 36
= 1191 186
imp 1192 6
imp 1173 1193
imp 1194 6
* 1000 2
+ 1196 220
= 1197 213
imp 1198 6
imp 1183 1199
imp 1200 6
v n18
* 1202 1202
* 14 1202
+ 1203 1204
+ 1205 14
* 1206 1064
= 372 1207
imp 1208 6
all 1209
imp 1210 6
= 385 1207
imp 1212 6
all 1213
imp 1214 6
* 1063 10
+ 1216 1
= 394 1217
imp 1218 6
imp 393 1219
imp 1220 6
imp 1221 6
imp 1215 1222
imp 1223 6
imp 1224 6
imp 1211 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1230 6
all 1231
imp 1232 6
imp 1201 1233
imp 1195 1234
imp 1189 1235
imp 1179 1236
imp 1167 1237
imp 1158 1238
imp 1130 1239
imp 1125 1240
imp 1119 1241
imp 1115 1242
imp 1111 1243
all 1244
s 207
+ 1246 2
= 1247 205
imp 1248 6
all 1249
imp 1250 6
= 1120 373
imp 1252 6
all 1253
imp 1254 6
= 206 373
imp 1256 6
all 1257
imp 1258 6
+ 378 2
* 1063 207
= 1260 1261
imp 1262 6
all 1263
imp 1264 6
* 1063 205
= 983 1266
imp 1267 6
all 1268
imp 1269 6
* 213 189
= 1271 0
+ 908 189
* 373 877
+ 1274 213
= 1273 1275
+ 186 213
= 3 1277
imp 1278 6
all 1279
imp 1280 6
s 1277
+ 1282 2
* 35 1063
+ 1284 14
= 1283 1285
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
imp 1281 1290
imp 1291 6
imp 1292 6
imp 1276 1293
imp 1294 6
imp 1295 6
imp 1272 1296
imp 1297 6
+ 846 189
* 373 223
+ 1300 213
= 1299 1301
imp 1302 1293
imp 1303 6
imp 1304 6
imp 1272 1305
imp 1306 6
s 189
+ 1308 2
= 1309 1277
imp 1310 6
all 1311
imp 1312 6
* 1137 220
+ 1314 229
= 1315 207
imp 1316 6
imp 1313 1317
imp 1318 6
= 1169 1277
imp 1320 6
all 1321
imp 1322 6
* 1137 4
+ 1324 36
= 1325 195
imp 1326 6
imp 1323 1327
imp 1328 6
* 1137 16
+ 1330 229
= 1331 205
imp 1332 6
imp 1313 1333
imp 1334 6
* 1137 2
+ 1336 36
= 1337 186
imp 1338 6
imp 1323 1339
imp 1340 6
v n19
* 1342 1342
* 14 1342
+ 1343 1344
+ 1345 14
* 1346 1203
= 372 1347
imp 1348 6
all 1349
imp 1350 6
= 385 1347
imp 1352 6
all 1353
imp 1354 6
* 1202 10
+ 1356 1
= 394 1357
imp 1358 6
imp 393 1359
imp 1360 6
imp 1361 6
imp 1355 1362
imp 1363 6
imp 1364 6
imp 1351 1365
imp 1366 6
imp 1367 6
all 1368
imp 1369 6
imp 1370 6
all 1371
imp 1372 6
imp 1341 1373
imp 1335 1374
imp 1329 1375
imp 1319 1376
imp 1307 1377
imp 1298 1378
imp 1270 1379
imp 1265 1380
imp 1259 1381
imp 1255 1382
imp 1251 1383
all 1384
all 1385
s 378
+ 1387 2
= 1388 195
imp 1389 6
all 1390
imp 1391 6
= 1260 1063
imp 1393 6
all 1394
imp 1395 6
= 983 1063
imp 1397 6
all 1398
imp 1399 6
+ 373 2
* 1202 378
= 1401 1402
imp 1403 6
all 1404
imp 1405 6
* 1202 195
= 1120 1407
imp 1408 6
all 1409
imp 1410 6
* 186 213
= 1412 0
+ 379 213
* 1063 908
+ 1415 186
= 1414 1416
+ 205 186
= 3 1418
imp 1419 6
all 1420
imp 1421 6
s 1418
+ 1423 2
* 35 1202
+ 1425 14
= 1424 1426
imp 1427 6
all 1428
imp 1429 6
imp 1430 6
imp 1422 1431
imp 1432 6
imp 1433 6
imp 1417 1434
imp 1435 6
imp 1436 6
imp 1413 1437
imp 1438 6
+ 877 213
* 1063 846
+ 1441 186
= 1440 1442
imp 1443 1434
imp 1444 6
imp 1445 6
imp 1413 1446
imp 1447 6
s 213
+ 1449 2
= 1450 1418
imp 1451 6
all 1452
imp 1453 6
* 1277 49
+ 1455 189
= 1456 378
imp 1457 6
imp 1454 1458
imp 1459 6
= 1309 1418
imp 1461 6
all 1462
imp 1463 6
* 1277 4
+ 1465 229
= 1466 207
imp 1467 6
imp 1464 1468
imp 1469 6
* 1277 16
+ 1471 189
= 1472 195
imp 1473 6
imp 1454 1474
imp 1475 6
* 1277 2
+ 1477 229
= 1478 205
imp 1479 6
imp 1464 1480
imp 1481 6
v n20
* 1483 1483
* 14 1483
+ 1484 1485
+ 1486 14
* 1487 1343
= 372 1488
imp 1489 6
all 1490
imp 1491 6
= 385 1488
imp 1493 6
all 1494
imp 1495 6
* 1342 10
+ 1497 1
= 394 1498
imp 1499 6
imp 393 1500
imp 1501 6
imp 1502 6
imp 1496 1503
imp 1504 6
imp 1505 6
imp 1492 1506
imp 1507 6
imp 1508 6
all 1509
imp 1510 6
imp 1511 6
all 1512
imp 1513 6
imp 1482 1514
imp 1476 1515
imp 1470 1516
imp 1460 1517
imp 1448 1518
imp 1439 1519
imp 1411 1520
imp 1406 1521
imp 1400 1522
imp 1396 1523
imp 1392 1524
all 1525
all 1526
all 1527
s 373
+ 1529 2
= 1530 207
imp 1531 6
all 1532
imp 1533 6
= 1401 1202
imp 1535 6
all 1536
imp 1537 6
= 1120 1202
imp 1539 6
all 1540
imp 1541 6
+ 1063 2
* 1342 373
= 1543 1544
imp 1545 6
all 1546
imp 1547 6
* 1342 207
= 1260 1549
imp 1550 6
all 1551
imp 1552 6
* 205 186
= 1554 0
+ 374 186
* 1202 379
+ 1557 205
= 1556 1558
+ 195 205
= 3 1560
imp 1561 6
all 1562
imp 1563 6
s 1560
+ 1565 2
* 35 1342
+ 1567 14
= 1566 1568
imp 1569 6
all 1570
imp 1571 6
imp 1572 6
imp 1564 1573
imp 1574 6
imp 1575 6
imp 1559 1576
imp 1577 6
imp 1578 6
imp 1555 1579
imp 1580 6
+ 908 186
* 1202 877
+ 1583 205
= 1582 1584
imp 1585 1576
imp 1586 6
imp 1587 6
imp 1555 1588
imp 1589 6
= 188 1560
imp 1591 6
all 1592
imp 1593 6
* 1418 49
+ 1595 213
= 1596 373
imp 1597 6
imp 1594 1598
imp 1599 6
= 277 1560
imp 1601 6
all 1602
imp 1603 6
* 1418 4
+ 1605 56
= 1606 378
imp 1607 6
imp 1604 1608
imp 1609 6
* 1418 16
+ 1611 213
= 1612 207
imp 1613 6
imp 1594 1614
imp 1615 6
* 1418 2
+ 1617 56
= 1618 195
imp 1619 6
imp 1604 1620
imp 1621 6
v n21
* 1623 1623
* 14 1623
+ 1624 1625
+ 1626 14
* 1627 1484
= 372 1628
imp 1629 6
all 1630
imp 1631 6
= 385 1628
imp 1633 6
all 1634
imp 1635 6
* 1483 10
+ 1637 1
= 394 1638
imp 1639 6
imp 393 1640
imp 1641 6
imp 1642 6
imp 1636 1643
imp 1644 6
imp 1645 6
imp 1632 1646
imp 1647 6
imp 1648 6
all 1649
imp 1650 6
imp 1651 6
all 1652
imp 1653 6
imp 1622 1654
imp 1616 1655
imp 1610 1656
imp 1600 1657
imp 1590 1658
imp 1581 1659
imp 1553 1660
imp 1548 1661
imp 1542 1662
imp 1538 1663
imp 1534 1664
all 1665
all 1666
all 1667
all 1668
s 1063
+ 1670 2
= 1671 378
imp 1672 6
all 1673
imp 1674 6
= 1543 1342
imp 1676 6
all 1677
imp 1678 6
= 1260 1342
imp 1680 6
all 1681
imp 1682 6
+ 1202 2
* 1483 1063
= 1684 1685
imp 1686 6
all 1687
imp 1688 6
* 1483 378
= 1401 1690
imp 1691 6
all 1692
imp 1693 6
* 195 205
= 1695 0
+ 1064 205
* 1342 374
+ 1698 195
= 1697 1699
+ 207 195
= 3 1701
imp 1702 6
all 1703
imp 1704 6
s 1701
+ 1706 2
* 35 1483
+ 1708 14
= 1707 1709
imp 1710 6
all 1711
imp 1712 6
imp 1713 6
imp 1705 1714
imp 1715 6
imp 1716 6
imp 1700 1717
imp 1718 6
imp 1719 6
imp 1696 1720
imp 1721 6
+ 379 205
* 1342 908
+ 1724 195
= 1723 1725
imp 1726 1717
imp 1727 6
imp 1728 6
imp 1696 1729
imp 1730 6
= 264 1701
imp 1732 6
all 1733
imp 1734 6
* 1560 49
+ 1736 91
= 1737 1063
imp 1738 6
imp 1735 1739
imp 1740 6
= 277 1701
imp 1742 6
all 1743
imp 1744 6
* 1560 4
+ 1746 56
= 1747 373
imp 1748 6
imp 1745 1749
imp 1750 6
* 1560 16
+ 1752 91
= 1753 378
imp 1754 6
imp 1735 1755
imp 1756 6
* 1560 2
+ 1758 56
= 1759 207
imp 1760 6
imp 1745 1761
imp 1762 6
v n22
* 1764 1764
* 14 1764
+ 1765 1766
+ 1767 14
* 1768 1624
= 372 1769
imp 1770 6
all 1771
imp 1772 6
= 385 1769
imp 1774 6
all 1775
imp 1776 6
* 1623 10
+ 1778 1
= 394 1779
imp 1780 6
imp 393 1781
imp 1782 6
imp 1783 6
imp 1777 1784
imp 1785 6
imp 1786 6
imp 1773 1787
imp 1788 6
imp 1789 6
all 1790
imp 1791 6
imp 1792 6
all 1793
imp 1794 6
imp 1763 1795
imp 1757 1796
imp 1751 1797
imp 1741 1798
imp 1731 1799
imp 1722 1800
imp 1694 1801
imp 1689 1802
imp 1683 1803
imp 1679 1804
imp 1675 1805
all 1806
all 1807
all 1808
all 1809
all 1810
s 1202
+ 1812 2
= 1813 373
imp 1814 6
all 1815
imp 1816 6
= 1684 1483
imp 1818 6
all 1819
imp 1820 6
= 1401 1483
imp 1822 6
all 1823
imp 1824 6
+ 1342 2
* 1623 1202
= 1826 1827
imp 1828 6
all 1829
imp 1830 6
* 1623 373
= 1543 1832
imp 1833 6
all 1834
imp 1835 6
* 207 220
= 1837 0
+ 1203 220
* 1483 1064
+ 1840 207
= 1839 1841
+ 378 36
= 3 1843
imp 1844 6
all 1845
imp 1846 6
s 1843
+ 1848 2
* 35 1623
+ 1850 14
= 1849 1851
imp 1852 6
all 1853
imp 1854 6
imp 1855 6
imp 1847 1856
imp 1857 6
imp 1858 6
imp 1842 1859
imp 1860 6
imp 1861 6
imp 1838 1862
imp 1863 6
+ 374 220
* 1483 379
+ 1866 207
= 1865 1867
imp 1868 1859
imp 1869 6
imp 1870 6
imp 1838 1871
imp 1872 6
= 264 1843
imp 1874 6
all 1875
imp 1876 6
+ 207 220
* 1878 49
+ 1879 91
= 1880 1202
imp 1881 6
imp 1877 1882
imp 1883 6
= 277 1843
imp 1885 6
all 1886
imp 1887 6
* 1878 4
+ 1889 56
= 1890 1063
imp 1891 6
imp 1888 1892
imp 1893 6
* 1878 16
+ 1895 91
= 1896 373
imp 1897 6
imp 1877 1898
imp 1899 6
* 1878 2
+ 1901 56
= 1902 378
imp 1903 6
imp 1888 1904
imp 1905 6
v n23
* 1907 1907
* 14 1907
+ 1908 1909
+ 1910 14
* 1911 1765
= 372 1912
imp 1913 6
all 1914
imp 1915 6
= 385 1912
imp 1917 6
all 1918
imp 1919 6
* 1764 10
+ 1921 1
= 394 1922
imp 1923 6
imp 393 1924
imp 1925 6
imp 1926 6
imp 1920 1927
imp 1928 6
imp 1929 6
imp 1916 1930
imp 1931 6
imp 1932 6
all 1933
imp 1934 6
imp 1935 6
all 1936
imp 1937 6
imp 1906 1938
imp 1900 1939
imp 1894 1940
imp 1884 1941
imp 1873 1942
imp 1864 1943
imp 1836 1944
imp 1831 1945
imp 1825 1946
imp 1821 1947
imp 1817 1948
all 1949
all 1950
all 1951
all 1952
all 1953
all 1954
s 1342
+ 1956 2
= 1957 1063
imp 1958 6
all 1959
imp 1960 6
= 1826 1623
imp 1962 6
all 1963
imp 1964 6
= 1543 1623
imp 1966 6
all 1967
imp 1968 6
+ 1483 2
* 1764 1342
= 1970 1971
imp 1972 6
all 1973
imp 1974 6
* 1764 1063
= 1684 1976
imp 1977 6
all 1978
imp 1979 6
+ 1343 220
* 1623 1203
+ 1982 36
= 1981 1983
* 35 1764
+ 1985 14
= 236 1986
imp 1987 6
all 1988
imp 1989 6
imp 1990 6
imp 234 1991
imp 1992 6
imp 1993 6
imp 1984 1994
imp 1995 6
imp 1996 6
imp 222 1997
imp 1998 6
+ 1064 220
* 1623 374
+ 2001 36
= 2000 2002
imp 2003 1994
imp 2004 6
imp 2005 6
imp 222 2006
imp 2007 6
= 271 1342
imp 2009 6
imp 268 2010
imp 2011 6
= 283 1202
imp 2013 6
imp 281 2014
imp 2015 6
= 289 1063
imp 2017 6
imp 268 2018
imp 2019 6
= 295 373
imp 2021 6
imp 281 2022
imp 2023 6
v n24
* 2025 2025
* 14 2025
+ 2026 2027
+ 2028 14
* 2029 1908
= 372 2030
imp 2031 6
all 2032
imp 2033 6
= 385 2030
imp 2035 6
all 2036
imp 2037 6
* 1907 10
+ 2039 1
= 394 2040
imp 2041 6
imp 393 2042
imp 2043 6
imp 2044 6
imp 2038 2045
imp 2046 6
imp 2047 6
imp 2034 2048
imp 2049 6
imp 2050 6
all 2051
imp 2052 6
imp 2053 6
all 2054
imp 2055 6
imp 2024 2056
imp 2020 2057
imp 2016 2058
imp 2012 2059
imp 2008 2060
imp 1999 2061
imp 1980 2062
imp 1975 2063
imp 1969 2064
imp 1965 2065
imp 1961 2066
all 2067
all 2068
all 2069
all 2070
all 2071
all 2072
all 2073
s 1483
+ 2075 2
= 2076 189
imp 2077 6
all 2078
imp 2079 6
= 1970 1764
imp 2081 6
all 2082
imp 2083 6
= 200 1764
imp 2085 6
all 2086
imp 2087 6
+ 1623 2
* 1907 1483
= 2089 2090
imp 2091 6
all 2092
imp 2093 6
* 1907 189
= 1826 2095
imp 2096 6
all 2097
imp 2098 6
+ 1484 220
* 1764 1343
+ 2101 36
= 2100 2102
* 35 1907
+ 2104 14
= 236 2105
imp 2106 6
all 2107
imp 2108 6
imp 2109 6
imp 234 2110
imp 2111 6
imp 2112 6
imp 2103 2113
imp 2114 6
imp 2115 6
imp 222 2116
imp 2117 6
* 1764 254
+ 2119 36
= 1839 2120
imp 2121 2113
imp 2122 6
imp 2123 6
imp 222 2124
imp 2125 6
= 271 1483
imp 2127 6
imp 268 2128
imp 2129 6
= 283 1342
imp 2131 6
imp 281 2132
imp 2133 6
= 289 1202
imp 2135 6
imp 268 2136
imp 2137 6
v n25
* 2139 2139
* 14 2139
+ 2140 2141
+ 2142 14
* 2143 2026
= 372 2144
imp 2145 6
all 2146
imp 2147 6
= 385 2144
imp 2149 6
all 2150
imp 2151 6
* 2025 10
+ 2153 1
= 394 2154
imp 2155 6
imp 393 2156
imp 2157 6
imp 2158 6
imp 2152 2159
imp 2160 6
imp 2161 6
imp 2148 2162
imp 2163 6
imp 2164 6
all 2165
imp 2166 6
imp 2167 6
all 2168
imp 2169 6
imp 299 2170
imp 2138 2171
imp 2134 2172
imp 2130 2173
imp 2126 2174
imp 2118 2175
imp 2099 2176
imp 2094 2177
imp 2088 2178
imp 2084 2179
imp 2080 2180
all 2181
all 2182
all 2183
all 2184
all 2185
all 2186
all 2187
all 2188
s 1623
+ 2190 2
= 2191 189
imp 2192 6
all 2193
imp 2194 6
= 2089 1907
imp 2196 6
all 2197
imp 2198 6
= 200 1907
imp 2200 6
all 2201
imp 2202 6
+ 1764 2
* 2025 1623
= 2204 2205
imp 2206 6
all 2207
imp 2208 6
* 2025 189
= 214 2210
imp 2211 6
all 2212
imp 2213 6
+ 1624 220
* 1907 1484
+ 2216 36
= 2215 2217
* 35 2025
+ 2219 14
= 236 2220
imp 2221 6
all 2222
imp 2223 6
imp 2224 6
imp 234 2225
imp 2226 6
imp 2227 6
imp 2218 2228
imp 2229 6
imp 2230 6
imp 222 2231
imp 2232 6
* 1907 254
+ 2234 36
= 253 2235
imp 2236 2228
imp 2237 6
imp 2238 6
imp 222 2239
imp 2240 6
= 271 1623
imp 2242 6
imp 268 2243
imp 2244 6
= 283 1483
imp 2246 6
imp 281 2247
imp 2248 6
v n26
* 2250 2250
* 14 2250
+ 2251 2252
+ 2253 14
* 2254 2140
= 372 2255
imp 2256 6
all 2257
imp 2258 6
= 385 2255
imp 2260 6
all 2261
imp 2262 6
* 2139 10
+ 2264 1
= 394 2265
imp 2266 6
imp 393 2267
imp 2268 6
imp 2269 6
imp 2263 2270
imp 2271 6
imp 2272 6
imp 2259 2273
imp 2274 6
imp 2275 6
all 2276
imp 2277 6
imp 2278 6
all 2279
imp 2280 6
imp 299 2281
imp 293 2282
imp 2249 2283
imp 2245 2284
imp 2241 2285
imp 2233 2286
imp 2214 2287
imp 2209 2288
imp 2203 2289
imp 2199 2290
imp 2195 2291
all 2292
all 2293
all 2294
all 2295
all 2296
all 2297
all 2298
all 2299
all 2300
= 194 2025
imp 2302 6
all 2303
imp 2304 6
= 200 2025
imp 2306 6
all 2307
imp 2308 6
+ 1907 2
* 2139 186
= 2310 2311
imp 2312 6
all 2313
imp 2314 6
* 2139 189
= 214 2316
imp 2317 6
all 2318
imp 2319 6
+ 1765 220
* 2025 225
+ 2322 36
= 2321 2323
* 35 2139
+ 2325 14
= 236 2326
imp 2327 6
all 2328
imp 2329 6
imp 2330 6
imp 234 2331
imp 2332 6
imp 2333 6
imp 2324 2334
imp 2335 6
imp 2336 6
imp 222 2337
imp 2338 6
* 2025 254
+ 2340 36
= 253 2341
imp 2342 2334
imp 2343 6
imp 2344 6
imp 222 2345
imp 2346 6
= 271 1764
imp 2348 6
imp 268 2349
imp 2350 6
v n27
* 2352 2352
* 14 2352
+ 2353 2354
+ 2355 14
* 2356 2251
= 372 2357
imp 2358 6
all 2359
imp 2360 6
= 385 2357
imp 2362 6
all 2363
imp 2364 6
* 2250 10
+ 2366 1
= 394 2367
imp 2368 6
imp 393 2369
imp 2370 6
imp 2371 6
imp 2365 2372
imp 2373 6
imp 2374 6
imp 2361 2375
imp 2376 6
imp 2377 6
all 2378
imp 2379 6
imp 2380 6
all 2381
imp 2382 6
imp 299 2383
imp 293 2384
imp 287 2385
imp 2351 2386
imp 2347 2387
imp 2339 2388
imp 2320 2389
imp 2315 2390
imp 2309 2391
imp 2305 2392
imp 193 2393
all 2394
all 2395
all 2396
all 2397
all 2398
all 2399
all 2400
all 2401
all 2402
all 2403
= 194 2139
imp 2405 6
all 2406
imp 2407 6
= 200 2139
imp 2409 6
all 2410
imp 2411 6
* 2250 186
= 206 2413
imp 2414 6
all 2415
imp 2416 6
* 2250 189
= 214 2418
imp 2419 6
all 2420
imp 2421 6
* 2139 225
+ 2423 36
= 224 2424
* 35 2250
+ 2426 14
= 236 2427
imp 2428 6
all 2429
imp 2430 6
imp 2431 6
imp 234 2432
imp 2433 6
imp 2434 6
imp 2425 2435
imp 2436 6
imp 2437 6
imp 222 2438
imp 2439 6
* 2139 254
+ 2441 36
= 253 2442
imp 2443 2435
imp 2444 6
imp 2445 6
imp 222 2446
imp 2447 6
v n28
* 2449 2449
* 14 2449
+ 2450 2451
+ 2452 14
* 2453 2353
= 372 2454
imp 2455 6
all 2456
imp 2457 6
= 385 2454
imp 2459 6
all 2460
imp 2461 6
* 2352 10
+ 2463 1
= 394 2464
imp 2465 6
imp 393 2466
imp 2467 6
imp 2468 6
imp 2462 2469
imp 2470 6
imp 2471 6
imp 2458 2472
imp 2473 6
imp 2474 6
all 2475
imp 2476 6
imp 2477 6
all 2478
imp 2479 6
imp 299 2480
imp 293 2481
imp 287 2482
imp 275 2483
imp 2448 2484
imp 2440 2485
imp 2422 2486
imp 2417 2487
imp 2412 2488
imp 2408 2489
imp 193 2490
all 2491
all 2492
all 2493
all 2494
all 2495
all 2496
all 2497
all 2498
all 2499
all 2500
all 2501
* 2352 186
= 206 2503
imp 2504 6
all 2505
imp 2506 6
* 2352 189
= 214 2508
imp 2509 6
all 2510
imp 2511 6
* 2250 225
+ 2513 36
= 224 2514
* 35 2352
+ 2516 14
= 236 2517
imp 2518 6
all 2519
imp 2520 6
imp 2521 6
imp 234 2522
imp 2523 6
imp 2524 6
imp 2515 2525
imp 2526 6
imp 2527 6
imp 222 2528
imp 2529 6
* 2250 254
+ 2531 36
= 253 2532
imp 2533 2525
imp 2534 6
imp 2535 6
imp 222 2536
imp 2537 6
v n29
* 2539 2539
* 14 2539
+ 2540 2541
+ 2542 14
* 2543 379
= 372 2544
imp 2545 6
all 2546
imp 2547 6
= 385 2544
imp 2549 6
all 2550
imp 2551 6
* 2449 10
+ 2553 1
= 394 2554
imp 2555 6
imp 393 2556
imp 2557 6
imp 2558 6
imp 2552 2559
imp 2560 6
imp 2561 6
imp 2548 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
imp 2567 6
all 2568
imp 2569 6
imp 299 2570
imp 293 2571
imp 287 2572
imp 275 2573
imp 2538 2574
imp 2530 2575
imp 2512 2576
imp 2507 2577
imp 204 2578
imp 199 2579
imp 193 2580
all 2581
all 2582
all 2583
all 2584
all 2585
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
all 2592
mp 437 625 625
spec 436 195 2594
spec 2593 205 2595
spec 2502 186 2596
spec 2404 213 2597
spec 2301 189 2598
spec 2189 229 2599
spec 2074 36 2600
spec 1955 220 2601
spec 1811 91 2602
spec 1669 56 2603
spec 1528 49 2604
spec 1386 4 2605
spec 1245 16 2606
spec 1105 2 2607
mp 193 2608 625
mp 199 2609 625
mp 204 2610 625
mp 212 2611 625
mp 219 2612 625
mp 251 2613 625
mp 262 2614 625
mp 275 2615 625
mp 287 2616 625
mp 293 2617 625
mp 299 2618 625
intro 2619
mp 299 625 625
intro 2621
intro 2622
mp 301 625 2623
intro 2624
dne 2625
mp 299 2620 2626
intro 2627
mp 293 625 625
intro 2629
intro 2630
mp 301 625 2631
intro 2632
dne 2633
mp 293 2628 2634
intro 2635
mp 302 625 625
intro 2637
intro 2638
mp 304 625 2639
intro 2640
dne 2641
mp 302 2636 2642
intro 2643
mp 287 625 625
intro 2645
intro 2646
mp 304 625 2647
intro 2648
dne 2649
mp 287 2644 2650
intro 2651
mp 305 625 625
intro 2653
intro 2654
mp 307 625 2655
intro 2656
dne 2657
mp 305 2652 2658
intro 2659
mp 275 625 625
intro 2661
intro 2662
mp 307 625 2663
intro 2664
dne 2665
mp 275 2660 2666
intro 2667
mp 308 625 625
intro 2669
intro 2670
mp 310 625 2671
intro 2672
dne 2673
mp 308 2668 2674
intro 2675
mp 262 625 625
intro 2677
intro 2678
mp 310 625 2679
intro 2680
dne 2681
mp 262 2676 2682
intro 2683
mp 311 625 625
intro 2685
intro 2686
mp 313 625 2687
intro 2688
dne 2689
mp 311 2684 2690
intro 2691
mp 251 625 625
intro 2693
intro 2694
mp 313 625 2695
intro 2696
dne 2697
mp 251 2692 2698
intro 2699
mp 314 625 625
intro 2701
intro 2702
mp 316 625 2703
intro 2704
dne 2705
mp 314 2700 2706
intro 2707
mp 219 625 625
intro 2709
intro 2710
mp 316 625 2711
intro 2712
dne 2713
mp 219 2708 2714
intro 2715
mp 317 625 625
intro 2717
intro 2718
mp 319 625 2719
intro 2720
dne 2721
mp 317 2716 2722
intro 2723
mp 212 625 625
intro 2725
intro 2726
mp 319 625 2727
intro 2728
dne 2729
mp 212 2724 2730
intro 2731
mp 320 625 625
intro 2733
intro 2734
mp 322 625 2735
intro 2736
dne 2737
mp 320 2732 2738
intro 2739
mp 204 625 625
intro 2741
intro 2742
mp 322 625 2743
intro 2744
dne 2745
mp 204 2740 2746
intro 2747
mp 323 625 625
intro 2749
intro 2750
mp 325 625 2751
intro 2752
dne 2753
mp 323 2748 2754
intro 2755
mp 199 625 625
intro 2757
intro 2758
mp 325 625 2759
intro 2760
dne 2761
mp 199 2756 2762
intro 2763
mp 326 625 625
intro 2765
intro 2766
mp 328 625 2767
intro 2768
dne 2769
mp 326 2764 2770
intro 2771
mp 193 625 625
intro 2773
intro 2774
mp 328 625 2775
intro 2776
dne 2777
mp 193 2772 2778
intro 2779
mp 329 2780 625
mp 412 625 2781
intro 2782
gen 2783
mp 331 625 2784
intro 2785
dne 2786
mp 968 625 2787
intro 2788
gen 2789
mp 334 625 2790
intro 2791
dne 2792
mp 938 625 2793
intro 2794
gen 2795
mp 337 625 2796
intro 2797
dne 2798
mp 907 625 2799
intro 2800
gen 2801
mp 340 625 2802
intro 2803
dne 2804
mp 876 625 2805
intro 2806
gen 2807
mp 343 625 2808
intro 2809
dne 2810
mp 845 625 2811
intro 2812
gen 2813
mp 346 625 2814
intro 2815
dne 2816
mp 815 625 2817
intro 2818
gen 2819
mp 349 625 2820
intro 2821
dne 2822
mp 785 625 2823
intro 2824
gen 2825
mp 352 625 2826
intro 2827
dne 2828
mp 755 625 2829
intro 2830
gen 2831
mp 355 625 2832
intro 2833
dne 2834
mp 725 625 2835
intro 2836
gen 2837
mp 358 625 2838
intro 2839
dne 2840
mp 694 625 2841
intro 2842
gen 2843
mp 361 625 2844
intro 2845
dne 2846
mp 663 625 2847
intro 2848
gen 2849
mp 364 631 2850
intro 2851
dne 2852
intro 2853
intro 2854
intro 2855
gen 2856
gen 2857
intro 2858
intro 2859
intro 2860
intro 625
mp 438 2861 2862
intro 2863
mp 371 2864 2862"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n3) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, (((n3 + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, (((n5 + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, (((n2 + n14) = (n0 * n3)) → False)) → False) → (((((∀ n14 : Nat, (((n4 + n14) = (n0 * n5)) → False)) → False) → (((((((n6 * n7) = 0) → ((((((n2 * n2) + n7) = ((n0 * (n3 * n3)) + n6)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n6 + n7)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n6 * n7) = 0) → ((((((n4 * n4) + n7) = ((n0 * (n5 * n5)) + n6)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n6 + n7)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n10) + n8) = n2) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n11) + n9) = n3) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n12) + n8) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n13) + n9) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n3) + n14) = n5) → False)) → False) → (((∀ n14 : Nat, (((n3 + n14) = n1) → False)) → False) → (((∀ n14 : Nat, (((n5 + n14) = n1) → False)) → False) → (((∀ n14 : Nat, (((n2 + n14) = (n0 * n3)) → False)) → False) → (((∀ n14 : Nat, (((n4 + n14) = (n0 * n5)) → False)) → False) → (((((n6 * n7) = 0) → ((((((n2 * n2) + n7) = ((n0 * (n3 * n3)) + n6)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n6 + n7)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 * n7) = 0) → ((((((n4 * n4) + n7) = ((n0 * (n5 * n5)) + n6)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n6 + n7)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n10) + n8) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n11) + n9) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n12) + n8) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (n6 + n7)) → False)) → False) → (((((n6 + n7) * n13) + n9) = n5) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((n14 + n16) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n16 : Nat, (((n15 + n16) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n15) → False)) → False) → (((n14 * n14) = ((n0 * (n15 * n15)) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n3) + n14) = n5)) ∧ ((∃ n14 : Nat, ((n3 + n14) = n1)) ∧ ((∃ n14 : Nat, ((n5 + n14) = n1)) ∧ ((∃ n14 : Nat, ((n2 + n14) = (n0 * n3))) ∧ ((∃ n14 : Nat, ((n4 + n14) = (n0 * n5))) ∧ ((((n6 * n7) = 0) ∧ ((((n2 * n2) + n7) = ((n0 * (n3 * n3)) + n6)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n6 + n7))) ∧ (∃ n14 : Nat, (((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ ((((n6 * n7) = 0) ∧ ((((n4 * n4) + n7) = ((n0 * (n5 * n5)) + n6)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n6 + n7))) ∧ (∃ n14 : Nat, (((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n10) + n8) = n2)) ∧ (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n11) + n9) = n3)) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n12) + n8) = n4)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n13) + n9) = n5))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n3) + n14) = n5)) → ((∃ n14 : Nat, ((n3 + n14) = n1)) → ((∃ n14 : Nat, ((n5 + n14) = n1)) → ((∃ n14 : Nat, ((n2 + n14) = (n0 * n3))) → ((∃ n14 : Nat, ((n4 + n14) = (n0 * n5))) → ((((n6 * n7) = 0) ∧ ((((n2 * n2) + n7) = ((n0 * (n3 * n3)) + n6)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n6 + n7))) ∧ (∃ n14 : Nat, (((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → ((((n6 * n7) = 0) ∧ ((((n4 * n4) + n7) = ((n0 * (n5 * n5)) + n6)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n6 + n7))) ∧ (∃ n14 : Nat, (((Nat.succ (n6 + n7)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n10) + n8) = n2)) → (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n11) + n9) = n3)) → (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n12) + n8) = n4)) → (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (n6 + n7))) ∧ ((((n6 + n7) * n13) + n9) = n5)) → (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, ((n14 + n16) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n16 : Nat, ((n15 + n16) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n15)) ∧ ((n14 * n14) = ((n0 * (n15 * n15)) + (Nat.succ 0))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n1)))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, ((n3 + n4) = ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n0)) + (Nat.succ (Nat.succ 0))) * (n1 * n1)))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((n2 * n2) = ((n0 * (n3 * n3)) + (Nat.succ 0))))))))))))))) :=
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
