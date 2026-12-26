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
v n8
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
v n6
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
v n5
= 24 104
imp 105 9
all 106
imp 107 9
s 49
v n9
* 109 110
s 109
+ 111 112
* 5 113
s 114
+ 115 3
= 116 55
imp 117 9
all 118
imp 119 9
+ 60 114
= 39 121
imp 122 9
all 123
imp 124 9
imp 125 9
imp 120 126
imp 127 9
imp 48 128
imp 108 129
all 130
all 131
s 104
+ 133 3
* 73 5
s 135
= 134 136
imp 137 9
all 138
imp 139 9
* 3 136
+ 141 104
= 13 142
imp 143 9
all 144
imp 145 9
imp 146 9
imp 140 147
imp 148 9
imp 149 9
imp 132 150
imp 151 9
imp 152 9
imp 22 153
imp 154 9
imp 155 9
all 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
imp 103 162
imp 163 9
imp 164 9
all 165
imp 166 9
s 25
= 24 168
imp 169 9
all 170
imp 171 9
imp 172 69
all 173
all 174
s 76
* 176 5
s 177
= 74 178
imp 179 9
all 180
imp 181 9
* 3 178
+ 183 32
= 13 184
imp 185 9
all 186
imp 187 9
imp 188 9
imp 182 189
imp 190 9
imp 191 9
imp 175 192
imp 193 9
imp 194 9
imp 22 195
imp 196 9
imp 197 9
all 198
imp 199 9
imp 200 9
all 201
imp 202 9
s 39
+ 204 3
= 205 136
imp 206 9
all 207
imp 208 9
+ 141 39
= 13 210
imp 211 9
all 212
imp 213 9
imp 214 9
imp 209 215
imp 216 9
imp 217 9
imp 132 218
imp 219 9
imp 220 9
imp 22 221
imp 222 9
imp 223 9
all 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
imp 203 230
imp 231 9
imp 232 9
all 233
imp 234 9
* 5 5
* 236 5
= 3 237
imp 235 238
imp 167 239
all 240
all 241
all 242
all 243"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
s 449
= 169 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 517
all 1025
all 1026
s 226
* 1028 5
s 1029
= 386 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 112
= 17 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
imp 1043 89
imp 1027 1044
imp 1045 89
imp 1046 89
imp 357 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
* 5 112
= 1 1056
imp 1055 1057
imp 583 1058
all 1059
all 1060
all 1061
all 1062
* 5 225
s 1064
+ 1065 1
= 1066 368
imp 1067 89
all 1068
imp 1069 89
+ 373 1064
= 127 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1070 1076
imp 1077 89
imp 292 1078
imp 361 1079
all 1080
all 1081
imp 357 89
imp 1082 1083
imp 1084 89
imp 1085 89
imp 357 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
all 1094
* 5 939
s 1096
+ 1097 1
= 1098 368
imp 1099 89
all 1100
imp 1101 89
+ 373 1096
= 127 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1102 1108
imp 1109 89
imp 292 1110
imp 900 1111
all 1112
all 1113
imp 1114 977
imp 1115 89
imp 1116 89
imp 357 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
+ 501 362
= 169 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 1111
all 1131
all 1132
* 225 112
s 1134
+ 1135 1
+ 362 127
s 1137
* 1138 5
s 1139
= 1136 1140
imp 1141 89
all 1142
imp 1143 89
* 1 1140
+ 1145 1134
= 17 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1144 1151
imp 1152 89
imp 1153 89
imp 1133 1154
imp 1155 89
imp 1156 89
imp 357 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1125 1165
all 1166
all 1167
imp 988 1168
all 1169
all 1170
all 1171
* 501 362
= 169 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 1111
all 1178
all 1179
* 362 127
s 1181
* 1182 5
s 1183
= 386 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 112
= 17 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
imp 1197 89
imp 1180 1198
imp 1199 89
imp 1200 89
imp 357 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 988 1209
all 1210
all 1211
imp 988 1212
all 1213
all 1214
all 1215
= 169 51
imp 1217 89
all 1218
imp 1219 89
imp 1220 1079
all 1221
all 1222
* 341 5
s 1224
= 386 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 112
= 17 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 89
imp 1223 1239
imp 1240 89
imp 1241 89
imp 357 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
all 1250
= 169 341
imp 1252 89
all 1253
imp 1254 89
imp 1255 1079
all 1256
all 1257
* 112 112
s 1259
+ 1260 1
s 341
* 1262 5
s 1263
= 1261 1264
imp 1265 89
all 1266
imp 1267 89
* 1 1264
+ 1269 1259
= 17 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1268 1275
imp 1276 89
imp 1277 89
imp 1258 1278
imp 1279 89
imp 1280 89
imp 357 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
= 169 501
imp 1291 89
all 1292
imp 1293 89
* 5 1262
s 1295
+ 1296 1
= 1297 368
imp 1298 89
all 1299
imp 1300 89
+ 373 1295
= 127 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
imp 292 1309
imp 1294 1310
all 1311
all 1312
* 444 5
s 1314
= 386 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 112
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
imp 1328 89
imp 1313 1329
imp 1330 89
imp 1331 89
imp 357 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
s 1262
* 1341 939
s 1341
+ 1342 1343
* 5 1344
s 1345
+ 1346 1
= 1347 368
imp 1348 89
all 1349
imp 1350 89
+ 373 1345
= 127 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1351 1357
imp 1358 89
imp 292 1359
imp 805 1360
all 1361
all 1362
+ 226 1
* 246 5
s 1365
= 1364 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 225
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
imp 1379 89
imp 1363 1380
imp 1381 89
imp 1382 89
imp 357 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1340 1392
imp 1393 89
imp 1394 89
all 1395
hyp
* 17 17
* 1398 17
= 5 1399
s 939
= 169 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 1310
all 1406
all 1407
s 1020
* 1409 5
s 1410
= 386 1411
imp 1412 89
all 1413
imp 1414 89
* 1 1411
+ 1416 112
= 17 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1415 1422
imp 1423 89
imp 1424 89
imp 1408 1425
imp 1426 89
imp 1427 89
imp 357 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
v n10
* 1341 1437
+ 1438 1343
* 5 1439
s 1440
+ 1441 1
= 1442 368
imp 1443 89
all 1444
imp 1445 89
+ 373 1440
= 127 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1446 1452
imp 1453 89
imp 292 1454
imp 805 1455
all 1456
all 1457
imp 1458 1380
imp 1459 89
imp 1460 89
imp 357 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1436 1470
imp 1471 89
imp 1472 89
all 1473
* 1259 112
= 17 1475
* 362 362
* 1477 362
s 1478
+ 1479 1
= 1480 1366
imp 1481 89
all 1482
imp 1483 89
+ 1371 1478
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1484 1490
imp 1491 89
imp 1492 89
imp 1458 1493
imp 1494 89
imp 1495 89
imp 357 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
v n11
* 1341 1505
+ 1506 1343
* 5 1507
s 1508
+ 1509 1
= 1510 368
imp 1511 89
all 1512
imp 1513 89
+ 373 1508
= 127 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 292 1522
imp 900 1523
all 1524
all 1525
+ 444 1
= 1527 883
imp 1528 89
all 1529
imp 1530 89
+ 888 362
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1539 89
imp 1526 1540
imp 1541 89
imp 1542 89
imp 357 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1526 977
imp 1552 89
imp 1553 89
imp 357 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 112 1
imp 1562 1563
imp 1551 1564
v n12
* 1341 1566
+ 1567 1343
* 5 1568
s 1569
+ 1570 1
= 1571 368
imp 1572 89
all 1573
imp 1574 89
+ 373 1569
= 127 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
imp 292 1583
imp 500 1584
all 1585
all 1586
imp 1587 572
imp 1588 89
imp 1589 89
imp 357 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1587 536
imp 1599 89
imp 1600 89
imp 357 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 104
imp 1598 1610
all 1611
v n13
* 1341 1613
+ 1614 1343
* 5 1615
s 1616
+ 1617 1
= 1618 368
imp 1619 89
all 1620
imp 1621 89
+ 373 1616
= 127 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1622 1628
imp 1629 89
imp 292 1630
imp 500 1631
all 1632
all 1633
imp 1634 572
imp 1635 89
imp 1636 89
imp 357 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1634 536
imp 1646 89
imp 1647 89
imp 357 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 104
imp 1645 1657
all 1658
all 1659
* 1341 225
+ 1661 1343
spec 588 1662 1397
spec 1660 1 1663
spec 1612 17 1664
spec 1565 1475 1665
mp 1469 1666 1397
imp 805 1523
all 1668
all 1669
* 449 449
* 1671 449
s 1672
+ 1673 1
= 1674 1366
imp 1675 89
all 1676
imp 1677 89
+ 1371 1672
= 17 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
imp 1686 89
imp 1670 1687
imp 1688 89
imp 1689 89
imp 357 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
= 1 5
= 169 939
imp 1700 89
all 1701
imp 1702 89
imp 1703 1310
all 1704
all 1705
* 1020 5
s 1707
= 224 1708
imp 1709 89
all 1710
imp 1711 89
* 1 1708
+ 1713 127
= 17 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1712 1719
imp 1720 89
imp 1721 89
imp 1706 1722
imp 1723 89
imp 1724 89
imp 357 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
= 169 1437
imp 1734 89
all 1735
imp 1736 89
imp 1737 1310
all 1738
all 1739
s 501
* 1741 5
s 1742
= 1364 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 225
= 17 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
imp 1756 89
imp 1740 1757
imp 1758 89
imp 1759 89
imp 357 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
s 1437
= 169 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 1310
all 1774
all 1775
s 1741
* 1777 5
s 1778
= 386 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 112
= 17 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
imp 1792 89
imp 1776 1793
imp 1794 89
imp 1795 89
imp 357 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
* 17 1262
= 1 1805
imp 1804 1806
imp 1768 1807
= 169 1505
imp 1809 89
all 1810
imp 1811 89
imp 1812 1310
all 1813
all 1814
* 1401 5
s 1816
= 224 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 127
= 17 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
imp 1830 89
imp 1815 1831
imp 1832 89
imp 1833 89
imp 357 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
s 1505
= 169 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 1310
all 1848
all 1849
s 1401
* 1851 5
s 1852
= 386 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 112
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
imp 1866 89
imp 1850 1867
imp 1868 89
imp 1869 89
imp 357 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 1 1295
imp 1878 1879
imp 1842 1880
all 1881
imp 500 1310
all 1883
all 1884
imp 1885 572
imp 1886 89
imp 1887 89
imp 357 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1024 1310
all 1897
all 1898
imp 1899 1044
imp 1900 89
imp 1901 89
imp 357 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 1879
imp 1896 1911
all 1912
all 1913
spec 1062 1262 1397
spec 1914 127 1915
spec 1882 5 1916
spec 1808 1 1917
mp 1733 1918 1397
mp 1436 1919 1397
refl 1
law 1921
subst 1699 1 1295 1920 1922
= 169 1262
imp 1924 89
all 1925
imp 1926 89
imp 1927 517
all 1928
all 1929
* 1341 5
s 1931
= 1480 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 1478
= 17 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1936 1943
imp 1944 89
imp 1945 89
imp 1930 1946
imp 1947 89
imp 1948 89
imp 357 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1927 1111
all 1958
all 1959
= 386 1932
imp 1961 89
all 1962
imp 1963 89
+ 1937 112
= 17 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1964 1970
imp 1971 89
imp 1972 89
imp 1960 1973
imp 1974 89
imp 1975 89
imp 357 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
* 449 1262
= 169 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 1523
all 1990
all 1991
* 225 1262
s 1993
* 1994 5
s 1995
= 386 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 112
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 89
imp 1992 2010
imp 2011 89
imp 2012 89
imp 357 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 1984 2021
* 5 1437
s 2023
+ 2024 1
= 2025 368
imp 2026 89
all 2027
imp 2028 89
+ 373 2023
= 127 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2029 2035
imp 2036 89
imp 292 2037
imp 900 2038
all 2039
all 2040
imp 2041 977
imp 2042 89
imp 2043 89
imp 357 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1177 1584
all 2053
all 2054
imp 2055 1198
imp 2056 89
imp 2057 89
imp 357 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2052 2066
all 2067
imp 900 1455
all 2069
all 2070
imp 2071 1540
imp 2072 89
imp 2073 89
imp 357 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 500 1523
all 2083
all 2084
imp 2085 536
imp 2086 89
imp 2087 89
imp 357 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
* 939 362
= 169 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 1631
all 2102
all 2103
* 449 127
s 2105
* 2106 5
s 2107
= 386 2108
imp 2109 89
all 2110
imp 2111 89
* 1 2108
+ 2113 112
= 17 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2112 2119
imp 2120 89
imp 2121 89
imp 2104 2122
imp 2123 89
imp 2124 89
imp 357 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 988 2133
all 2134
all 2135
imp 2096 2136
imp 900 1584
all 2138
all 2139
imp 2140 977
imp 2141 89
imp 2142 89
imp 357 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
v n14
* 1341 2152
+ 2153 1343
* 5 2154
s 2155
+ 2156 1
= 2157 368
imp 2158 89
all 2159
imp 2160 89
+ 373 2155
= 127 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2161 2167
imp 2168 89
imp 292 2169
imp 1177 2170
all 2171
all 2172
imp 2173 1198
imp 2174 89
imp 2175 89
imp 357 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 988 2184
all 2185
all 2186
imp 2151 2187
all 2188
spec 1215 1662 1397
spec 2189 5 2190
spec 2137 112 2191
mp 2082 2192 1397
spec 2068 1262 2193
spec 2022 1475 2194
imp 1255 517
all 2196
all 2197
s 1477
+ 2199 1
= 2200 1264
imp 2201 89
all 2202
imp 2203 89
+ 1269 1477
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2204 2210
imp 2211 89
imp 2212 89
imp 2198 2213
imp 2214 89
imp 2215 89
imp 357 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 1255 1111
all 2225
all 2226
= 386 1264
imp 2228 89
all 2229
imp 2230 89
+ 1269 112
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2231 2237
imp 2238 89
imp 2239 89
imp 2227 2240
imp 2241 89
imp 2242 89
imp 357 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
* 112 449
s 2252
+ 2253 1
= 2254 1932
imp 2255 89
all 2256
imp 2257 89
+ 1937 2252
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 89
imp 1960 2267
imp 2268 89
imp 2269 89
imp 357 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2251 2278
imp 448 2038
all 2280
all 2281
* 112 501
s 2283
+ 2284 1
= 2285 471
imp 2286 89
all 2287
imp 2288 89
+ 476 2283
= 17 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 2297 89
imp 2282 2298
imp 2299 89
imp 2300 89
imp 357 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2052 2309
all 2310
spec 1018 112 1397
spec 2311 341 2312
spec 2279 1259 2313
spec 1289 112 1397
mp 2224 2314 2315
mp 1957 2195 2316
subst 1698 1295 1 1923 2317
mp 1504 1667 2318
intro 2319
mp 1469 1397 1397
intro 2321
intro 2322
mp 1471 1397 2323
intro 2324
dne 2325
mp 1469 2320 2326
intro 2327
mp 1436 1397 1397
intro 2329
intro 2330
mp 1471 1397 2331
intro 2332
dne 2333
mp 1436 2328 2334
intro 2335
mp 1472 2336 1397
mp 1476 1397 2337
intro 2338
gen 2339
mp 1474 1397 2340
intro 2341
dne 2342
intro 2343
mp 1391 1397 1397
intro 2345
intro 2346
mp 1393 1397 2347
intro 2348
dne 2349
mp 1391 2344 2350
intro 2351
mp 1340 1397 1397
intro 2353
intro 2354
mp 1393 1397 2355
intro 2356
dne 2357
mp 1340 2352 2358
intro 2359
mp 1394 2360 1397
mp 1400 1397 2361
intro 2362
gen 2363
mp 1396 1397 2364
intro 2365
dne 2366
intro 2367
intro 2368
gen 2369
gen 2370
gen 2371
gen 2372
intro 2373
imp 1220 382
all 2375
all 2376
imp 2377 1239
imp 2378 89
imp 2379 89
imp 357 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 1255 382
all 2389
all 2390
* 112 127
s 2392
+ 2393 1
= 2394 1264
imp 2395 89
all 2396
imp 2397 89
+ 1269 2392
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2398 2404
imp 2405 89
imp 2406 89
imp 2391 2407
imp 2408 89
imp 2409 89
imp 357 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2388 2418
spec 1018 1 1397
spec 1017 51 2420
spec 2419 1 2421
spec 1250 1 1397
mp 1250 2422 2423
gen 2424
mp 1290 2374 2425
intro 2426
spec 56 1 1397
= 2394 1225
imp 2429 89
all 2430
imp 2431 89
+ 1230 2392
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
imp 2440 89
imp 2377 2441
imp 2442 89
imp 2443 89
imp 357 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 410 2452
spec 1017 0 2420
spec 2453 51 2454
spec 1094 1 1397
mp 1094 2455 2456
subst 2388 55 1 2428 2457
gen 2458
mp 1251 2427 2459
intro 2460
* 501 444
= 169 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 1111
all 2467
all 2468
* 362 223
s 2470
* 2471 5
s 2472
= 386 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 112
= 17 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
imp 2486 89
imp 2469 2487
imp 2488 89
imp 2489 89
imp 357 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 496 2498
all 2499
imp 1211 2500
all 2501
* 449 0
= 169 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 517
all 2508
all 2509
* 225 0
s 2511
* 2512 5
s 2513
= 386 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 112
= 17 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 89
imp 2510 2528
imp 2529 89
imp 2530 89
imp 357 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 410 2539
all 2540
ind 1211
* 501 0
= 169 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 1111
all 2548
all 2549
* 362 0
s 2551
* 2552 5
s 2553
= 386 2554
imp 2555 89
all 2556
imp 2557 89
* 1 2554
+ 2559 112
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
imp 2567 89
imp 2550 2568
imp 2569 89
imp 2570 89
imp 357 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 361 465
all 2580
all 2581
imp 2582 399
imp 2583 89
imp 2584 89
imp 357 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 411
spec 413 5 1397
spec 2594 1 2595
mp 410 2596 1397
subst 1699 1 51 2597 1922
imp 805 1111
all 2599
all 2600
= 342 1366
imp 2602 89
all 2603
imp 2604 89
+ 1371 51
= 17 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2605 2611
imp 2612 89
imp 2613 89
imp 2601 2614
imp 2615 89
imp 2616 89
imp 357 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
* 17 0
* 112 0
= 1 2627
mul0 17
law 2629
refl 2626
law 2631
subst 2628 2626 0 2630 2632
spec 1094 112 1397
subst 2625 0 2626 2633 2634
subst 2579 51 1 2598 2635
intro 2636
gen 2637
mp 2541 2542 2638
imp 1294 1111
all 2640
all 2641
imp 2642 1329
imp 2643 89
imp 2644 89
imp 357 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
* 1 127
= 5 2654
imp 2655 89
imp 2653 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 1055 2661
imp 448 1111
all 2663
all 2664
imp 2665 485
imp 2666 89
imp 2667 89
imp 357 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 500 2038
all 2677
all 2678
imp 2679 536
imp 2680 89
imp 2681 89
imp 357 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
* 1 225
= 5 2691
imp 2692 89
imp 2690 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2676 2698
all 2699
spec 558 17 1397
spec 2700 5 2701
spec 2662 1 2702
mp 496 2703 1397
* 939 1020
= 169 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 2038
all 2710
all 2711
* 449 226
s 2713
* 2714 5
s 2715
= 224 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 127
= 17 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 2729 89
imp 2712 2730
imp 2731 89
imp 2732 89
imp 357 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
* 1437 1741
= 169 2742
imp 2743 89
all 2744
imp 2745 89
* 5 1505
s 2747
+ 2748 1
= 2749 368
imp 2750 89
all 2751
imp 2752 89
+ 373 2747
= 127 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2753 2759
imp 2760 89
imp 292 2761
imp 2746 2762
all 2763
all 2764
s 2462
* 2766 5
s 2767
= 386 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 112
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
imp 2781 89
imp 2765 2782
imp 2783 89
imp 2784 89
imp 357 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
= 1 17
refl 5
law 2795
subst 2794 5 548 1397 2796
imp 805 2762
all 2798
all 2799
* 127 449
s 2801
+ 2802 1
= 2803 1366
imp 2804 89
all 2805
imp 2806 89
+ 1371 2801
= 17 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
imp 2815 89
imp 2800 2816
imp 2817 89
imp 2818 89
imp 357 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
+ 146 127
* 127 168
+ 1134 225
= 2830 1
* 17 127
+ 2832 127
* 225 246
= 1 2834
= 2834 1
+ 51 17
* 127 2837
+ 51 112
* 225 2839
= 2840 1
+ 127 2832
+ 225 1
+ 1 225
= 2843 2844
spec 15 127 1397
spec 2845 2832 2846
* 127 51
+ 2848 146
* 225 51
+ 2850 1134
= 2851 1
+ 127 146
+ 225 1134
= 2854 2843
* 225 1
= 2856 2691
spec 66 127 1397
spec 2857 17 2858
refl 2853
law 2860
subst 2855 146 2832 2859 2861
+ 1 1134
= 2851 2863
spec 53 127 1397
refl 2849
law 2866
subst 2864 2848 127 2865 2867
subst 2852 2853 2842 2862 2868
* 225 415
+ 2850 2856
= 2870 2871
* 362 8
* 362 5
* 362 1
+ 2874 2875
= 2873 2876
all 2877
spec 74 127 1397
spec 2878 51 2879
spec 2872 17 2880
subst 2841 2849 2842 2869 2881
subst 2841 2842 2833 2847 2882
= 2834 2856
= 246 1
+ 17 51
+ 1 112
= 113 2887
spec 15 17 1397
spec 2888 51 2889
+ 112 51
= 1 2891
= 2891 1
+ 17 0
s 2894
+ 112 0
s 2896
= 2897 193
add0 17
law 2899
refl 2895
law 2901
subst 2898 2894 17 2900 2902
addS 17 0
law 2904
subst 2893 2895 168 2903 2905
refl 2886
law 2907
subst 2892 2886 168 2906 2908
subst 2885 2886 2837 2890 2909
refl 2829
law 2911
subst 2884 168 2837 2910 2912
subst 2836 2838 2833 2883 2913
subst 2835 2829 2833 2914 2912
= 2830 2844
refl 2828
law 2917
subst 2916 146 2832 2859 2918
subst 2831 2833 2829 2915 2919
imp 1703 2038
all 2921
all 2922
= 1527 1708
imp 2924 89
all 2925
imp 2926 89
+ 1713 362
= 17 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2927 2933
imp 2934 89
imp 2935 89
imp 2923 2936
imp 2937 89
imp 2938 89
imp 357 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 1737 2762
all 2948
all 2949
= 386 1743
imp 2951 89
all 2952
imp 2953 89
+ 1748 112
= 17 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2962 89
imp 2950 2963
imp 2964 89
imp 2965 89
imp 357 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
* 1437 501
+ 2975 1437
= 169 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 2762
all 2981
all 2982
* 127 112
s 2984
+ 2985 1
+ 1173 501
s 2987
* 2988 5
s 2989
= 2986 2990
imp 2991 89
all 2992
imp 2993 89
* 1 2990
+ 2995 2984
= 17 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2994 3001
imp 3002 89
imp 3003 89
imp 2983 3004
imp 3005 89
imp 3006 89
imp 357 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 2974 3015
* 5 1566
s 3017
+ 3018 1
= 3019 368
imp 3020 89
all 3021
imp 3022 89
+ 373 3017
= 127 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 292 3031
imp 900 3032
all 3033
all 3034
imp 3035 977
imp 3036 89
imp 3037 89
imp 357 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
* 1505 939
+ 3047 362
= 169 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 3032
all 3053
all 3054
* 939 449
+ 3056 127
s 3057
* 3058 5
s 3059
= 1136 3060
imp 3061 89
all 3062
imp 3063 89
* 1 3060
+ 3065 1134
= 17 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3064 3071
imp 3072 89
imp 3073 89
imp 3055 3074
imp 3075 89
imp 3076 89
imp 357 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3046 3085
all 3086
= 169 3056
imp 3088 89
all 3089
imp 3090 89
imp 3091 2038
all 3092
all 3093
* 449 225
s 3095
* 3096 5
s 3097
= 386 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 112
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
imp 3111 89
imp 3094 3112
imp 3113 89
imp 3114 89
imp 357 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
= 169 2975
imp 3124 89
all 3125
imp 3126 89
imp 3127 2762
all 3128
all 3129
s 1173
* 3131 5
s 3132
= 386 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 112
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 89
imp 3130 3147
imp 3148 89
imp 3149 89
imp 357 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
* 5 1613
s 3159
+ 3160 1
= 3161 368
imp 3162 89
all 3163
imp 3164 89
+ 373 3159
= 127 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
imp 292 3173
imp 900 3174
all 3175
all 3176
imp 3177 977
imp 3178 89
imp 3179 89
imp 357 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
* 1566 1437
+ 3189 362
= 169 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 3174
all 3195
all 3196
+ 2975 127
s 3198
* 3199 5
s 3200
= 1136 3201
imp 3202 89
all 3203
imp 3204 89
* 1 3201
+ 3206 1134
= 17 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3205 3212
imp 3213 89
imp 3214 89
imp 3197 3215
imp 3216 89
imp 3217 89
imp 357 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3188 3226
all 3227
all 3228
imp 3158 3229
* 5 2152
s 3231
+ 3232 1
= 3233 368
imp 3234 89
all 3235
imp 3236 89
+ 373 3231
= 127 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3237 3243
imp 3244 89
imp 292 3245
imp 900 3246
all 3247
all 3248
imp 3249 977
imp 3250 89
imp 3251 89
imp 357 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 1130 3246
all 3261
all 3262
imp 3263 1154
imp 3264 89
imp 3265 89
imp 357 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3260 3274
all 3275
all 3276
imp 3046 3277
all 3278
spec 1171 225 1397
spec 3279 146 3280
spec 3230 1 3281
imp 2653 3158
spec 3283 1 1397
mp 547 3284 1397
mp 3123 3282 3285
spec 3087 127 3286
spec 3016 112 3287
mp 2947 3288 1397
subst 2827 2828 2829 2920 3289
subst 2793 548 5 2797 3290
intro 3291
mp 549 1397 1397
intro 3293
intro 3294
mp 551 1397 3295
intro 3296
dne 3297
mp 549 3292 3298
intro 3299
mp 547 1397 1397
intro 3301
intro 3302
mp 551 1397 3303
intro 3304
dne 3305
mp 547 3300 3306
intro 3307
mp 552 3308 1397
mp 2741 1397 3309
intro 3310
gen 3311
mp 554 2704 3312
intro 3313
dne 3314
intro 3315
gen 3316
intro 3317
gen 3318
mp 2502 2639 3319
intro 3320
gen 3321
gen 3322
gen 3323
mp 1216 2461 3324
intro 3325
+ 501 444
= 169 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 1111
all 3332
all 3333
+ 362 223
s 3335
* 3336 5
s 3337
= 1136 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 1134
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
imp 3351 89
imp 3334 3352
imp 3353 89
imp 3354 89
imp 357 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 2676 3363
all 3364
imp 1167 3365
all 3366
imp 361 517
all 3368
all 3369
imp 3370 399
imp 3371 89
imp 3372 89
imp 357 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
+ 449 0
= 169 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 517
all 3387
all 3388
+ 225 0
s 3390
* 3391 5
s 3392
= 2986 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 2984
= 17 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
imp 3406 89
imp 3389 3407
imp 3408 89
imp 3409 89
imp 357 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3381 3418
all 3419
ind 1167
+ 501 0
= 169 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 1111
all 3427
all 3428
+ 362 0
s 3430
* 3431 5
s 3432
= 386 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 112
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
imp 3446 89
imp 3429 3447
imp 3448 89
imp 3449 89
imp 357 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 1 69
= 70 17
imp 361 1111
all 3461
all 3462
imp 3463 399
imp 3464 89
imp 3465 89
imp 357 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 411
spec 413 112 1397
spec 3475 1 3476
mp 3381 3477 1397
subst 1699 1 51 3478 1922
spec 53 5 1397
subst 3460 51 1 3479 3480
refl 59
law 3482
subst 3459 59 5 3481 3483
imp 2601 1380
imp 3485 89
imp 3486 89
imp 357 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 1 2896
refl 2894
law 3497
subst 3496 2894 17 2900 3498
subst 3495 17 2894 3499 1397
subst 3458 5 59 3484 3500
intro 3501
gen 3502
mp 3420 3421 3503
imp 1024 2038
all 3505
all 3506
imp 3507 1044
imp 3508 89
imp 3509 89
imp 357 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 1294 2762
all 3519
all 3520
imp 3521 1329
imp 3522 89
imp 3523 89
imp 357 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
* 1 362
= 5 3533
imp 3534 89
imp 3532 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3518 3540
imp 448 2762
all 3542
all 3543
imp 3544 485
imp 3545 89
imp 3546 89
imp 357 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 500 3032
all 3556
all 3557
imp 3558 536
imp 3559 89
imp 3560 89
imp 357 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
* 1 449
= 5 3570
imp 3571 89
imp 3569 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3555 3577
all 3578
spec 558 127 1397
spec 3579 5 3580
spec 3541 1 3581
mp 2676 3582 1397
+ 939 1020
= 169 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 2038
all 3589
all 3590
+ 1182 1
+ 449 226
s 3593
* 3594 5
s 3595
= 3592 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 1181
= 17 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
imp 3609 89
imp 3591 3610
imp 3611 89
imp 3612 89
imp 357 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
+ 1437 1741
= 169 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 2762
all 3627
all 3628
s 3327
* 3630 5
s 3631
= 386 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 112
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
imp 3645 89
imp 3629 3646
imp 3647 89
imp 3648 89
imp 357 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
* 606 225
* 127 5
* 3659 362
= 3660 1
* 112 2691
* 127 363
* 127 1
= 3663 3664
subst 2794 5 2691 1397 2796
refl 3662
law 3667
subst 3665 2691 5 3666 3668
* 1 989
= 1 3663
= 3663 1
* 548 225
* 5 127
* 3674 1
* 5 3664
= 3675 3676
spec 86 1 1397
spec 85 112 3678
spec 3677 225 3679
= 3660 3533
= 3664 2654
spec 66 112 1397
spec 3682 1 3683
refl 3658
law 3685
subst 3681 606 548 3684 3686
= 1 3660
* 3659 1
* 127 59
= 3689 3690
* 225 5
* 3692 1
* 225 59
= 3693 3694
all 3695
spec 86 112 1397
spec 3696 1 3697
spec 3691 225 3698
subst 3688 3658 3662 3699 3686
subst 3672 3658 3673 3687 3700
subst 3672 3673 3670 3680 3701
subst 3671 3662 3670 3702 3668
subst 3661 3673 3670 3680 3687
subst 3661 3670 3662 3703 3704
subst 3661 3662 148 3669 3705
* 2105 939
s 3707
+ 3708 1
= 3709 1366
imp 3710 89
all 3711
imp 3712 89
+ 1371 3707
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3721 89
imp 2800 3722
imp 3723 89
imp 3724 89
imp 357 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
s 133
+ 127 168
+ 225 112
s 3736
= 3737 1
+ 17 127
+ 51 3739
+ 225 246
= 1 3741
= 3741 1
+ 127 2837
+ 225 2839
= 3745 1
+ 51 133
+ 51 3736
= 3748 415
spec 2845 17 2846
refl 3747
law 3751
subst 3749 133 3739 3750 3752
+ 225 415
+ 51 2843
= 3754 3755
+ 362 8
+ 362 1
+ 5 3758
= 3757 3759
all 3760
spec 34 127 1397
spec 3761 51 3762
spec 3756 17 3763
subst 3746 3747 3740 3753 3764
= 3741 2843
refl 3735
law 3767
subst 3766 168 2837 2910 3768
subst 3743 3744 3740 3765 3769
subst 3742 3735 3740 3770 3768
+ 3739 51
+ 112 225
+ 3773 51
= 3774 1
+ 51 127
+ 17 3776
+ 112 415
+ 51 113
= 3778 3779
+ 127 8
+ 5 128
= 3781 3782
all 3783
spec 34 17 1397
spec 3784 51 3785
spec 3780 127 3786
+ 127 51
+ 17 3788
+ 225 51
+ 112 3790
= 3791 113
spec 2845 51 2846
refl 3789
law 3794
subst 3792 3788 3776 3793 3795
+ 3773 1
+ 112 2843
= 3797 3798
+ 127 5
+ 3800 1
= 3801 3781
all 3802
spec 23 17 1397
spec 3803 127 3804
spec 3799 51 3805
subst 3775 3789 3777 3796 3806
subst 3775 3777 3740 3787 3807
s 3739
= 1 3774
+ 3739 0
s 3811
+ 3773 0
s 3813
= 3814 193
add0 3739
law 3816
refl 3812
law 3818
subst 3815 3811 3739 3817 3819
addS 3739 0
law 3821
subst 3775 3812 3809 3820 3822
refl 3772
law 3824
subst 3810 3772 3809 3823 3825
= 3737 193
refl 3734
law 3828
subst 3827 133 3739 3750 3829
subst 3738 3809 3772 3826 3830
subst 3738 3772 3740 3808 3831
subst 3738 3740 3735 3771 3832
+ 939 449
= 169 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 2038
all 3839
all 3840
* 362 112
s 3842
+ 3843 1
+ 449 225
s 3845
* 3846 5
s 3847
= 3844 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 3842
= 17 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
imp 3861 89
imp 3841 3862
imp 3863 89
imp 3864 89
imp 357 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
+ 1437 501
= 169 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 2762
all 3879
all 3880
s 1126
* 3882 5
s 3883
= 386 3884
imp 3885 89
all 3886
imp 3887 89
* 1 3884
+ 3889 112
= 17 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3888 3895
imp 3896 89
imp 3897 89
imp 3881 3898
imp 3899 89
imp 3900 89
imp 357 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
s 3874
= 169 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 2762
all 3915
all 3916
* 112 939
s 3918
+ 3919 1
s 3882
* 3921 5
s 3922
= 3920 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 3918
= 17 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
imp 3936 89
imp 3917 3937
imp 3938 89
imp 3939 89
imp 357 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3909 3948
imp 448 3032
all 3950
all 3951
* 112 1437
s 3953
+ 3954 1
= 3955 471
imp 3956 89
all 3957
imp 3958 89
+ 476 3953
= 17 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
imp 3967 89
imp 3952 3968
imp 3969 89
imp 3970 89
imp 357 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3046 3979
all 3980
spec 1018 225 1397
spec 3981 133 3982
spec 3949 606 3983
* 449 112
s 3985
+ 3986 1
= 3987 3884
imp 3988 89
all 3989
imp 3990 89
+ 3889 3985
= 17 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3991 3997
imp 3998 89
imp 3999 89
imp 3881 4000
imp 4001 89
imp 4002 89
imp 357 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 3532 4011
spec 4012 1 1397
mp 2690 4013 1397
mp 3873 3984 4014
subst 3733 3734 3735 3833 4015
subst 3657 3658 148 3706 4016
intro 4017
mp 2692 1397 1397
intro 4019
intro 4020
mp 2694 1397 4021
intro 4022
dne 4023
mp 2692 4018 4024
intro 4025
mp 2690 1397 1397
intro 4027
intro 4028
mp 2694 1397 4029
intro 4030
dne 4031
mp 2690 4026 4032
intro 4033
mp 2695 4034 1397
mp 3621 1397 4035
intro 4036
gen 4037
mp 2697 3583 4038
intro 4039
dne 4040
intro 4041
gen 4042
intro 4043
gen 4044
mp 3367 3504 4045
intro 4046
gen 4047
gen 4048
gen 4049
mp 1172 3326 4050
intro 4051
= 51 350
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 348 4057
imp 4058 89
= 51 285
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 283 4064
imp 4065 89
s 3674
+ 4067 1
= 4068 368
imp 4069 89
all 4070
imp 4071 89
+ 373 3674
= 51 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4066 4080
imp 361 4081
all 4082
all 4083
imp 4059 89
imp 4084 4085
imp 4086 89
imp 4087 89
imp 4059 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
spec 1092 51 1397
* 51 51
s 4095
= 342 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 51
= 51 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
* 168 51
s 4110
= 7 4111
imp 4112 89
all 4113
imp 4114 89
* 1 4111
+ 4116 5
= 51 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
s 1056
+ 4125 1
* 366 51
s 4127
= 4126 4128
imp 4129 89
all 4130
imp 4131 89
* 1 4128
+ 4133 1056
= 51 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4132 4139
imp 4140 89
imp 4124 4141
imp 361 4142
all 4143
all 4144
imp 4109 89
imp 4145 4146
imp 4147 89
imp 4148 89
imp 4109 4149
imp 4150 89
spec 4091 51 1397
+ 341 0
= 4153 4096
spec 4098 0 1397
= 4153 1
+ 51 51
= 1 4096
= 4096 1
= 1 4157
= 4157 1
+ 51 0
s 4162
= 4163 193
add0 51
law 4165
refl 4163
law 4167
subst 4164 4162 51 4166 4168
addS 51 0
law 4170
subst 4161 4163 341 4169 4171
refl 4157
law 4173
subst 4160 4157 341 4172 4174
= 4096 193
spec 56 51 1397
refl 4096
law 4178
subst 4176 4095 51 4177 4179
subst 4159 341 4157 4175 4180
subst 4158 4096 4157 4181 4179
+ 4157 0
add0 4157
law 4184
+ 1 0
= 4153 4186
refl 4153
law 4188
subst 4187 341 4157 4175 4189
subst 4156 4183 4157 4185 4190
subst 4156 4157 4096 4182 4191
mp 4154 4155 4192
intro 4193
mp 4100 1397 4194
* 0 4096
+ 4196 51
= 51 4197
spec 4104 0 1397
= 1 4197
= 4197 1
+ 0 51
spec 3 51 1397
+ 1 51
= 4197 4204
= 4196 1
* 0 4157
spec 49 4157 1397
= 4196 48
refl 4196
law 4210
subst 4209 4096 4157 4181 4211
subst 4206 4207 0 4208 4212
refl 4197
law 4214
subst 4205 4196 0 4213 4215
subst 4201 4202 51 4203 4216
subst 4200 4197 51 4217 4215
mp 4198 4199 4218
intro 4219
mp 4106 4195 4220
intro 4221
mp 4109 1397 4222
= 169 17
imp 4224 89
all 4225
imp 4226 89
spec 181 5 1397
= 2 17
imp 4229 89
all 4230
imp 4231 89
= 386 0
imp 4233 89
all 4234
imp 4235 89
= 386 5
imp 4237 89
all 4238
imp 4239 89
imp 97 4240
imp 4236 4241
= 224 17
imp 4243 89
all 4244
imp 4245 89
= 224 5
imp 4247 89
all 4248
imp 4249 89
imp 108 4250
imp 4246 4251
all 4252
spec 125 6 1397
spec 4253 0 4254
spec 4242 5 4255
mp 361 4256 1397
spec 97 5 1397
mp 4232 4257 4258
mp 4227 4228 4259
intro 4260
dne 4261
intro 4262
intro 4263
gen 4264
gen 4265
mp 4145 1397 4266
mp 4109 4267 4222
intro 4268
mp 4148 4223 4269
intro 4270
mp 4151 4152 4271
intro 4272
mp 4093 4094 4273
intro 4274
gen 4275
mp 1095 4052 4276
intro 4277
* 127 362
s 4279
+ 4280 1
= 4281 1030
imp 4282 89
all 4283
imp 4284 89
+ 1035 4279
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 4293 89
imp 1027 4294
imp 4295 89
imp 4296 89
imp 357 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
= 169 1741
imp 4306 89
all 4307
imp 4308 89
imp 4309 1111
all 4310
all 4311
s 444
* 4313 5
s 4314
= 224 4315
imp 4316 89
all 4317
imp 4318 89
* 1 4315
+ 4320 127
= 17 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4319 4326
imp 4327 89
imp 4328 89
imp 4312 4329
imp 4330 89
imp 4331 89
imp 357 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
= 386 4315
imp 4341 89
all 4342
imp 4343 89
+ 4320 112
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 4312 4353
imp 4354 89
imp 4355 89
imp 357 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 104
imp 4340 4365
imp 1405 2038
all 4367
all 4368
= 224 1411
imp 4370 89
all 4371
imp 4372 89
+ 1416 127
= 17 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
imp 4381 89
imp 4369 4382
imp 4383 89
imp 4384 89
imp 357 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4369 1425
imp 4394 89
imp 4395 89
imp 357 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 104
imp 4393 4405
all 4406
imp 500 2762
all 4408
all 4409
imp 4410 572
imp 4411 89
imp 4412 89
imp 357 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4410 536
imp 4422 89
imp 4423 89
imp 357 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 104
imp 4421 4433
all 4434
all 4435
spec 588 112 1397
spec 4436 168 4437
spec 4407 1 4438
spec 4366 1056 4439
mp 1055 4440 1397
= 2254 4315
imp 4442 89
all 4443
imp 4444 89
+ 4320 2252
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 4312 4454
imp 4455 89
imp 4456 89
imp 357 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 2653 4465
spec 2311 17 2312
spec 4466 5 4467
mp 583 4468 1397
mp 4305 4441 4469
intro 4470
intro 4471
gen 4472
gen 4473
gen 4474
gen 4475
mp 1063 4278 4476
intro 4477
* 225 449
s 4479
+ 4480 1
= 4481 4315
imp 4482 89
all 4483
imp 4484 89
+ 4320 4479
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4485 4491
imp 4492 89
imp 4493 89
imp 4312 4494
imp 4495 89
imp 4496 89
imp 357 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
= 7 690
imp 4506 89
all 4507
imp 4508 89
* 1 690
+ 4510 5
= 362 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4509 4516
imp 4517 89
imp 4518 292
imp 4309 4519
all 4520
all 4521
imp 4522 89
imp 4493 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 820 292
imp 1405 4531
all 4532
all 4533
imp 4534 89
imp 1424 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
= 939 908
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 906 4548
imp 4549 89
imp 4550 292
imp 900 4551
all 4552
all 4553
imp 4554 89
imp 896 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
all 4563
all 4564
spec 931 5 1397
spec 4565 1 4566
spec 929 246 4567
spec 4543 2832 4568
* 362 501
s 4570
+ 4571 1
= 4572 1411
imp 4573 89
all 4574
imp 4575 89
+ 1416 4570
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 4369 4585
imp 4586 89
imp 4587 89
imp 357 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 1773 2762
all 4597
all 4598
* 449 939
s 4600
+ 4601 1
= 4602 1779
imp 4603 89
all 4604
imp 4605 89
+ 1784 4600
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 89
imp 4599 4615
imp 4616 89
imp 4617 89
imp 357 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
= 112 350
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 348 4631
imp 4632 89
= 225 285
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 283 4638
imp 4639 89
= 225 2030
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 2029 4645
imp 4646 89
imp 4640 4647
imp 1405 4648
all 4649
all 4650
= 112 4577
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4576 4656
imp 4657 89
imp 4658 89
imp 4651 4659
imp 4660 89
imp 4661 89
imp 4633 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
spec 4624 5 1397
spec 4665 1 1397
* 51 112
s 4670
= 342 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 51
= 127 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
= 415 444
imp 4685 89
all 4686
imp 4687 89
= 415 1020
imp 4689 89
all 4690
imp 4691 89
* 51 127
s 4693
= 7 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 5
= 225 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
* 51 17
s 4708
= 7 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 5
= 112 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
imp 4707 4722
imp 4692 4723
spec 4521 0 1397
spec 4724 51 4725
spec 419 225 1397
mp 4688 4726 4727
mp 4684 4728 1397
mp 357 1397 4729
= 5 449
imp 4731 89
* 366 225
s 4733
= 1098 4734
imp 4735 89
all 4736
imp 4737 89
* 1 4734
+ 4739 1096
= 362 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4738 4745
imp 4746 89
+ 366 1
= 4748 1741
imp 4749 89
all 4750
imp 4751 89
s 246
+ 4753 1
= 4754 1401
imp 4755 89
all 4756
imp 4757 89
* 4753 362
s 4759
= 7 4760
imp 4761 89
all 4762
imp 4763 89
* 1 4760
+ 4765 5
= 449 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4764 4771
imp 4772 89
* 4753 127
s 4774
= 7 4775
imp 4776 89
all 4777
imp 4778 89
* 1 4775
+ 4780 5
= 225 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4779 4786
imp 4787 89
imp 4773 4788
imp 4758 4789
* 1 501
imp 915 4518
imp 1773 4792
all 4793
spec 4794 6 1397
spec 4790 4791 4795
= 4754 6
imp 4797 89
all 4798
imp 4799 89
imp 4240 4800
spec 175 6 1397
spec 4801 449 4802
mp 1294 4803 1397
mp 4752 4796 4804
= 386 939
imp 4806 89
all 4807
imp 4808 89
* 246 362
s 4810
= 7 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 5
= 449 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
= 2025 4760
imp 4825 89
all 4826
imp 4827 89
+ 4765 2023
= 449 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 4824 4836
imp 4809 4837
* 366 449
s 4839
= 2749 4840
imp 4841 89
all 4842
imp 4843 89
* 1 4840
+ 4845 2747
= 501 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4844 4851
imp 4852 89
imp 915 4853
imp 1737 4854
all 4855
spec 4856 5 1397
spec 4838 1 4857
mp 1294 4858 1397
all 4794
imp 1847 949
all 4861
all 4862
= 386 1401
imp 4864 89
all 4865
imp 4866 89
imp 333 4824
imp 4867 4868
imp 4863 4869
s 1566
= 169 4871
imp 4872 89
all 4873
imp 4874 89
* 168 939
s 4876
= 7 4877
imp 4878 89
all 4879
imp 4880 89
* 1 4877
+ 4882 5
= 1437 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4881 4888
imp 4889 89
imp 4890 915
imp 4875 4891
all 4892
all 4893
imp 4518 915
imp 1773 4895
imp 4894 4896
all 4897
* 168 1437
s 4899
= 7 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 5
= 1505 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
imp 4913 948
imp 805 4914
all 4915
all 4916
imp 820 948
imp 956 4918
imp 4917 4919
all 4920
all 4921
* 168 1505
s 4923
= 7 4924
imp 4925 89
all 4926
imp 4927 89
* 1 4924
+ 4929 5
= 1566 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4928 4935
imp 4936 89
= 1437 813
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 811 4942
imp 4943 89
imp 4937 4944
imp 805 4945
all 4946
all 4947
= 501 861
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 859 4953
imp 4954 89
imp 4955 4890
imp 956 4956
imp 4948 4957
all 4958
all 4959
all 4960
* 168 1566
s 4962
= 7 4963
imp 4964 89
all 4965
imp 4966 89
* 1 4963
+ 4968 5
= 1613 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4967 4974
imp 4975 89
imp 4976 820
imp 805 4977
all 4978
all 4979
imp 963 4913
imp 956 4981
imp 4980 4982
all 4983
all 4984
all 4985
all 4986
= 2152 941
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 938 4992
imp 4993 89
imp 4994 820
imp 805 4995
all 4996
all 4997
= 1566 813
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 811 5003
imp 5004 89
imp 963 5005
imp 956 5006
imp 4998 5007
all 5008
all 5009
all 5010
all 5011
all 5012
spec 972 225 1397
spec 5013 127 5014
spec 4987 112 5015
spec 4961 17 5016
spec 4922 1020 5017
spec 4898 5 5018
spec 4870 1 5019
mp 4860 5020 1397
mp 4309 5021 1397
mp 292 5022 1397
mp 4518 4859 5023
mp 4747 4805 5024
intro 5025
= 25 501
imp 5027 89
all 5028
imp 5029 89
= 17 1
imp 5031 89
imp 5032 4240
imp 121 5033
spec 210 5 1397
spec 5034 449 5035
= 386 6
imp 5037 89
all 5038
imp 5039 89
imp 5040 121
spec 620 5 1397
spec 5041 449 5042
mp 4309 5043 1397
mp 5030 5036 5044
mp 4732 5045 1397
mp 1294 5026 5046
mp 1110 1397 5047
intro 5048
* 17 1437
s 5050
+ 5051 1
s 6
* 5053 127
s 5054
= 5052 5055
imp 5056 89
all 5057
imp 5058 89
* 1 5055
+ 5060 5050
= 225 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5059 5066
imp 5067 89
subst 2794 5 449 1397 2796
* 1851 127
s 5070
= 2025 5071
imp 5072 89
all 5073
imp 5074 89
* 1 5071
+ 5076 2023
= 225 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5075 5082
imp 5083 89
* 1741 112
s 5085
= 7 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 5
= 127 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
+ 1020 1
= 5100 5086
imp 5101 89
all 5102
imp 5103 89
+ 5091 449
= 127 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5104 5110
imp 5111 89
+ 1741 1
* 1401 127
s 5114
= 5113 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 501
= 225 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
= 7 5115
imp 5129 89
all 5130
imp 5131 89
+ 5120 5
= 225 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
= 449 1
imp 5140 5141
imp 5128 5142
* 1769 225
s 5144
= 169 5145
imp 5146 89
all 5147
imp 5148 89
* 1 5145
+ 5150 17
= 362 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5149 5156
imp 5157 89
= 7 5145
imp 5159 89
all 5160
imp 5161 89
+ 5150 5
= 362 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
imp 5170 104
imp 5158 5171
all 5172
= 169 4811
imp 5174 89
all 5175
imp 5176 89
+ 4816 17
= 449 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
imp 4824 104
imp 5185 5186
all 5187
all 5188
= 501 314
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 312 5194
imp 5195 89
= 501 326
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 325 5201
imp 5202 89
imp 5203 104
imp 5196 5204
all 5205
all 5206
all 5207
spec 339 112 1397
spec 5208 17 5209
spec 5189 449 5210
spec 5173 362 5211
spec 5143 1 5212
* 1741 225
s 5214
= 5100 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 449
= 362 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
= 5113 1741
imp 5229 89
all 5230
imp 5231 89
+ 1401 1
= 5233 1401
imp 5234 89
all 5235
imp 5236 89
* 1401 362
s 5238
= 7 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 5
= 449 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 5252 5140
imp 5237 5253
spec 4794 449 1397
spec 5254 362 5255
spec 92 1020 1397
mp 5232 5256 5257
mp 5228 5258 1397
mp 5112 5213 5259
= 169 734
imp 5261 89
all 5262
imp 5263 89
* 1 734
+ 5265 17
= 225 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
subst 5273 5 449 1397 1397
mp 5099 5260 5274
subst 5084 362 1 5275 1397
subst 5068 449 5 5069 5276
mp 1110 1397 5277
intro 5278
mp 4732 5049 5279
intro 5280
dne 5281
intro 5282
intro 5283
gen 5284
gen 5285
mp 4312 1397 5286
mp 4493 5287 1397
intro 5288
mp 4496 4730 5289
intro 5290
mp 4499 4669 5291
intro 5292
mp 4667 4668 5293
intro 5294
intro 5295
mp 4522 1397 1397
intro 5297
intro 5298
mp 4524 1397 5299
intro 5300
dne 5301
mp 4522 5296 5302
intro 5303
mp 4493 1397 1397
intro 5305
intro 5306
mp 4524 1397 5307
intro 5308
dne 5309
mp 4493 5304 5310
intro 5311
mp 4525 5312 1397
mp 4626 1397 5313
intro 5314
gen 5315
mp 4527 1397 5316
intro 5317
dne 5318
mp 4596 1397 5319
intro 5320
gen 5321
mp 4530 4569 5322
intro 5323
dne 5324
intro 5325
mp 896 1397 1397
intro 5327
intro 5328
mp 978 1397 5329
intro 5330
dne 5331
mp 896 5326 5332
intro 5333
mp 976 1397 1397
intro 5335
intro 5336
mp 978 1397 5337
intro 5338
dne 5339
mp 976 5334 5340
intro 5341
mp 979 1397 1397
intro 5343
intro 5344
mp 981 1397 5345
intro 5346
dne 5347
mp 979 5342 5348
intro 5349
mp 357 1397 1397
intro 5351
intro 5352
mp 981 1397 5353
intro 5354
dne 5355
mp 357 5350 5356
intro 5357
mp 982 5358 1397
mp 4505 1397 5359
intro 5360
gen 5361
mp 984 1397 5362
intro 5363
dne 5364
mp 4305 1397 5365
intro 5366
gen 5367
mp 987 1397 5368
intro 5369
dne 5370
intro 5371
gen 5372
gen 5373
gen 5374
mp 1019 4478 5375
intro 5376
* 246 449
s 5378
= 7 5379
imp 5380 89
all 5381
imp 5382 89
* 1 5379
+ 5384 5
= 501 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5383 5390
imp 5391 89
imp 5392 89
all 5393
imp 948 89
all 5395
imp 5396 89
= 1437 285
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 283 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
all 5407
spec 442 362 1397
spec 5408 225 5409
spec 5397 5 5410
= 169 5379
imp 5412 89
all 5413
imp 5414 89
+ 5384 17
= 501 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
* 223 501
s 5424
= 7 5425
imp 5426 89
all 5427
imp 5428 89
* 1 5425
+ 5430 5
= 939 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5429 5436
imp 5437 89
= 169 693
imp 5439 89
all 5440
imp 5441 89
* 1 693
+ 5443 17
= 362 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5442 5449
imp 5450 89
= 7 693
imp 5452 89
all 5453
imp 5454 89
+ 5443 5
= 362 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
* 223 362
s 5464
= 169 5465
imp 5466 89
all 5467
imp 5468 89
* 1 5465
+ 5470 17
= 449 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5469 5476
imp 5477 89
= 7 5465
imp 5479 89
all 5480
imp 5481 89
+ 5470 5
= 449 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 104
imp 5478 5491
* 226 449
s 5493
= 169 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 17
= 501 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
= 7 5494
imp 5508 89
all 5509
imp 5510 89
+ 5499 5
= 501 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5511 5517
imp 5518 89
imp 5519 104
imp 5507 5520
all 5521
* 246 501
s 5523
= 169 5524
imp 5525 89
all 5526
imp 5527 89
* 1 5524
+ 5529 17
= 939 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5528 5535
imp 5536 89
= 7 5524
imp 5538 89
all 5539
imp 5540 89
+ 5529 5
= 939 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5541 5547
imp 5548 89
imp 5549 104
imp 5537 5550
all 5551
all 5552
= 1437 314
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 312 5558
imp 5559 89
= 1437 326
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 325 5565
imp 5566 89
imp 5567 104
imp 5560 5568
all 5569
all 5570
all 5571
spec 339 225 1397
spec 5572 127 5573
spec 5553 17 5574
spec 5522 1 5575
spec 5492 5 5576
= 386 127
imp 5578 89
all 5579
imp 5580 89
= 224 225
imp 5582 89
all 5583
imp 5584 89
imp 5438 5490
imp 5585 5586
imp 900 4891
all 5588
spec 5589 17 1397
spec 5587 1 5590
mp 5581 5591 1397
mp 5392 5592 1397
mp 5463 5577 5593
mp 5451 5594 1397
subst 5438 1 5 5595 1397
mp 5423 1397 5596
intro 5597
gen 5598
mp 5394 5411 5599
intro 5600
dne 5601
intro 5602
intro 5603
intro 5604
gen 5605
gen 5606
gen 5607
gen 5608
gen 5609
gen 5610
gen 5611
mp 973 5377 5612
intro 5613
imp 677 636
imp 597 5615
all 5616
+ 225 17
+ 5618 1
= 5619 5
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5617 5624
imp 5625 89
imp 5626 89
imp 597 5627
imp 5628 89
imp 5629 89
all 5630
+ 362 112
+ 5632 1
= 5633 5
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 639 5638
imp 5639 89
imp 5640 89
imp 597 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
spec 649 113 1397
spec 5646 5 5647
imp 948 292
imp 500 5649
all 5650
all 5651
imp 5652 89
imp 571 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 915 868
imp 900 5662
all 5663
all 5664
imp 5665 89
all 5666
= 2843 5
imp 5668 89
all 5669
imp 5670 89
= 8 225
imp 5672 89
all 5673
imp 5674 89
imp 5675 636
imp 597 5676
all 5677
= 3758 5
imp 5679 89
all 5680
imp 5681 89
imp 948 868
imp 500 5683
all 5684
all 5685
imp 5686 89
all 5687
imp 5688 89
imp 5682 5689
imp 5678 5690
imp 597 5691
+ 449 1
= 5693 5
imp 5694 89
all 5695
imp 5696 89
imp 4890 868
imp 805 5698
all 5699
all 5700
imp 5701 89
all 5702
imp 5703 89
imp 5697 5704
imp 639 5705
imp 597 5706
all 5707
+ 501 1
= 5709 5
imp 5710 89
all 5711
imp 5712 89
= 1505 813
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 811 5718
imp 5719 89
imp 5720 868
imp 805 5721
all 5722
all 5723
imp 5724 89
all 5725
imp 5726 89
imp 5713 5727
imp 639 5728
imp 597 5729
all 5730
all 5731
spec 881 127 1397
spec 5732 112 5733
spec 5708 17 5734
spec 5692 1 5735
mp 597 5736 1397
mp 5617 5737 1397
= 2843 5618
imp 5739 89
all 5740
imp 5741 89
= 3758 5632
imp 5743 89
all 5744
imp 5745 89
imp 5637 5682
imp 5746 5747
= 5693 17
imp 5749 89
all 5750
imp 5751 89
imp 108 5697
imp 5752 5753
all 5754
spec 125 127 1397
spec 5755 3800 5756
spec 5748 1 5757
= 3800 3800
spec 5740 5 1397
refl 3800
law 5761
mp 5759 5760 5762
intro 5763
mp 5742 5758 5764
mp 5623 5765 1397
mp 5671 5738 5766
= 1364 1315
imp 5768 89
all 5769
imp 5770 89
+ 1320 225
= 17 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5771 5777
imp 5778 89
imp 4890 292
imp 1294 5780
all 5781
all 5782
imp 5783 89
imp 5779 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
* 226 112
s 5793
= 224 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 127
= 5 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
= 127 4511
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 4509 5812
imp 5813 89
= 112 4511
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 4509 5819
imp 5820 89
imp 5814 5821
imp 500 5822
all 5823
all 5824
imp 5825 89
imp 5807 5826
imp 5827 89
imp 5828 89
all 5829
imp 5675 725
imp 597 5831
all 5832
= 8 362
imp 5834 89
all 5835
imp 5836 89
imp 5837 791
imp 597 5838
all 5839
* 444 127
s 5841
= 169 5842
imp 5843 89
all 5844
imp 5845 89
* 1 5842
+ 5847 17
= 5 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5846 5853
imp 5854 89
= 225 813
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 811 5860
imp 5861 89
imp 5862 827
imp 1294 5863
all 5864
all 5865
imp 5866 89
imp 5855 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 632 5872
imp 5840 5873
imp 787 5874
imp 632 681
imp 597 5876
all 5877
= 5 5444
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5442 5883
imp 5884 89
= 362 908
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 906 5890
imp 5891 89
= 112 908
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 906 5897
imp 5898 89
imp 5892 5899
imp 805 5900
all 5901
all 5902
imp 5903 89
imp 5885 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 677 5909
imp 5878 5910
imp 673 5911
all 5912
spec 843 1 1397
spec 842 5 5914
spec 5913 112 5915
spec 5875 17 5916
mp 593 5917 1397
mp 5833 5918 1397
= 5633 17
imp 5920 89
all 5921
imp 5922 89
= 113 5632
imp 5924 89
all 5925
imp 5926 89
+ 449 127
= 128 5928
imp 5929 89
all 5930
imp 5931 89
+ 5928 1
= 5933 5
imp 5934 89
all 5935
imp 5936 89
imp 5937 853
imp 5932 5938
= 2843 17
imp 5940 89
all 5941
imp 5942 89
imp 108 5671
imp 5943 5944
all 5945
spec 125 17 1397
spec 5946 5618 5947
spec 5939 5 5948
+ 17 225
= 5950 5618
spec 5925 225 1397
spec 2888 225 2889
mp 5951 5952 5953
intro 5954
mp 5927 5949 5955
mp 5923 5956 1397
mp 117 5919 5957
imp 4913 292
imp 1703 5959
all 5960
all 5961
imp 5962 89
imp 2935 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
spec 5969 1 1397
imp 948 5821
imp 500 5973
all 5974
all 5975
imp 5976 89
imp 5807 5977
imp 5978 89
spec 5787 17 1397
mp 5807 1397 1397
= 386 501
imp 5982 89
all 5983
imp 5984 89
= 225 4817
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 4815 5990
imp 5991 89
= 127 4817
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 4815 5997
imp 5998 89
imp 5992 5999
imp 5985 6000
= 225 908
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 906 6006
imp 6007 89
imp 5892 6008
imp 1703 6009
all 6010
spec 6011 5 1397
spec 6001 1 6012
mp 500 6013 1397
* 246 939
s 6015
= 7 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 5
= 1437 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
imp 6029 5992
imp 5985 6030
imp 4913 5892
imp 1703 6032
all 6033
spec 6034 5 1397
spec 6031 1 6035
mp 500 6036 1397
mp 948 6037 1397
mp 5814 6014 6038
intro 6039
intro 6040
gen 6041
gen 6042
mp 5976 5981 6043
intro 6044
mp 5979 5980 6045
intro 6046
mp 5789 5972 6047
intro 6048
intro 6049
mp 5825 1397 1397
intro 6051
intro 6052
mp 5827 1397 6053
intro 6054
dne 6055
mp 5825 6050 6056
intro 6057
intro 5981
intro 6059
mp 5827 1397 6060
intro 6061
dne 6062
mp 5807 6058 6063
intro 6064
mp 5828 6065 1397
mp 5971 1397 6066
intro 6067
gen 6068
mp 5830 5958 6069
intro 6070
dne 6071
mp 5792 1397 6072
intro 6073
gen 6074
mp 5667 5767 6075
intro 6076
dne 6077
intro 6078
mp 5623 1397 1397
intro 6080
intro 6081
mp 5625 1397 6082
intro 6083
dne 6084
mp 5623 6079 6085
intro 6086
mp 5617 1397 1397
intro 6088
intro 6089
mp 5625 1397 6090
intro 6091
dne 6092
mp 5617 6087 6093
intro 6094
mp 5626 1397 1397
intro 6096
intro 6097
mp 5628 1397 6098
intro 6099
dne 6100
mp 5626 6095 6101
intro 6102
mp 597 1397 1397
intro 6104
intro 6105
mp 5628 1397 6106
intro 6107
dne 6108
mp 597 6103 6109
intro 6110
mp 5629 6111 1397
mp 5661 1397 6112
intro 6113
gen 6114
mp 5631 5648 6115
intro 6116
dne 6117
gen 6118
gen 6119
gen 6120
gen 6121
mp 932 5614 6122
intro 6123
= 169 127
imp 6125 89
all 6126
imp 6127 89
imp 915 5821
imp 6128 6129
all 6130
all 6131
imp 6132 89
all 6133
imp 6134 89
imp 632 6135
all 6136
= 25 17
imp 6138 89
all 6139
imp 6140 89
spec 6136 5 1397
spec 92 5 1397
mp 6141 6142 6143
intro 6144
= 169 223
imp 6146 89
all 6147
imp 6148 89
imp 6149 6129
all 6150
all 6151
imp 6152 89
all 6153
imp 6154 89
imp 732 6155
imp 6136 6156
all 6157
imp 361 869
all 6159
all 6160
imp 6161 89
all 6162
imp 6163 89
imp 4232 6164
ind 6136
= 0 285
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 283 6171
imp 6172 89
imp 4518 6173
imp 361 6174
all 6175
all 6176
spec 6162 0 1397
mp 6177 6178 4266
intro 6179
intro 6180
mp 6165 6166 6181
mp 632 1397 1397
= 169 226
imp 6184 89
all 6185
imp 6186 89
imp 948 827
imp 6187 6188
all 6189
all 6190
imp 6191 89
all 6192
imp 6193 89
imp 4824 89
all 6195
imp 915 89
all 6197
imp 6198 89
= 939 285
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 283 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
all 6209
spec 442 225 1397
spec 6210 127 6211
spec 6199 5 6212
imp 4890 5899
imp 448 6214
all 6215
all 6216
imp 6217 89
all 6218
imp 6219 89
* 223 225
s 6221
= 169 6222
imp 6223 89
all 6224
imp 6225 89
* 1 6222
+ 6227 17
= 5 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
imp 6008 5899
imp 900 6236
all 6237
all 6238
imp 6239 89
imp 6235 6240
imp 6241 89
imp 6242 89
all 6243
= 415 225
imp 6245 89
all 6246
imp 6247 89
= 59 362
imp 6249 89
all 6250
imp 6251 89
imp 5675 6252
imp 597 6253
all 6254
* 226 362
s 6256
= 169 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 17
= 5 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
= 362 941
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 938 6275
imp 6276 89
= 112 941
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 938 6282
imp 6283 89
imp 6277 6284
imp 500 6285
all 6286
all 6287
imp 6288 89
imp 6270 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 5675 6294
imp 6255 6295
imp 6248 6296
= 415 362
imp 6298 89
all 6299
imp 6300 89
= 59 449
imp 6302 89
all 6303
imp 6304 89
imp 632 6305
imp 597 6306
all 6307
= 5 5416
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 5415 6313
imp 6314 89
= 449 4883
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 4881 6320
imp 6321 89
= 112 4883
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 4881 6327
imp 6328 89
imp 6322 6329
imp 805 6330
all 6331
all 6332
imp 6333 89
imp 6315 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 5837 6339
imp 6308 6340
imp 6301 6341
all 6342
= 501 813
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 811 6348
imp 6349 89
imp 6350 827
imp 805 6351
all 6352
all 6353
imp 6354 89
imp 801 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 632 6360
imp 794 6361
imp 787 6362
all 6363
all 6364
spec 843 5 1397
spec 6365 112 6366
spec 6343 17 6367
spec 6297 1 6368
mp 673 6369 1397
= 8 449
imp 6371 89
all 6372
imp 6373 89
imp 6374 6252
imp 597 6375
spec 6376 1 1397
mp 597 6377 1397
= 128 362
imp 6379 89
all 6380
imp 6381 89
= 25 225
imp 6383 89
all 6384
imp 6385 89
imp 5671 108
imp 6386 6387
spec 125 1 1397
spec 124 112 6389
spec 6388 225 6390
mp 677 6391 1397
mp 6382 6392 1397
mp 5837 6378 6393
intro 6394
intro 6395
gen 6396
mp 684 6370 6397
= 5693 127
imp 6399 89
all 6400
imp 6401 89
imp 5713 108
imp 5030 6403
spec 124 362 6389
spec 6404 112 6405
* 223 449
s 6407
= 7 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 5
= 501 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
= 8 501
imp 6422 89
all 6423
imp 6424 89
imp 6421 6425
= 8 939
imp 6427 89
all 6428
imp 6429 89
imp 948 6430
all 6431
= 8 1437
imp 6433 89
all 6434
imp 6435 89
imp 5404 6436
all 6437
all 6438
spec 848 362 1397
spec 6439 225 6440
spec 6432 17 6441
spec 6426 1 6442
mp 4824 6443 1397
mp 6374 6406 6444
mp 6402 6445 1397
mp 677 6398 6446
imp 4913 6284
imp 1024 6448
all 6449
all 6450
imp 6451 89
all 6452
imp 6453 89
spec 6452 1 1397
= 5 225
imp 6456 89
= 386 449
imp 6458 89
all 6459
imp 6460 89
= 362 5542
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 5541 6466
imp 6467 89
= 127 5542
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 5541 6473
imp 6474 89
imp 6468 6475
imp 6461 6476
= 225 4883
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 4881 6482
imp 6483 89
imp 6322 6484
imp 1294 6485
all 6486
spec 6487 5 1397
spec 6477 1 6488
mp 900 6489 1397
* 246 1437
s 6491
= 7 6492
imp 6493 89
all 6494
imp 6495 89
* 1 6492
+ 6497 5
= 1505 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6496 6503
imp 6504 89
imp 6505 6468
imp 6461 6506
imp 4937 6322
imp 1294 6508
all 6509
spec 6510 5 1397
spec 6507 1 6511
mp 900 6512 1397
mp 4890 6513 1397
mp 6008 6490 6514
intro 6515
= 25 362
imp 6517 89
all 6518
imp 6519 89
spec 5034 225 5035
spec 5041 225 5042
mp 448 6522 1397
mp 6520 6521 6523
mp 6457 6524 1397
mp 900 6516 6525
mp 5899 1397 6526
intro 6527
* 6 501
s 6529
= 169 6530
imp 6531 89
all 6532
imp 6533 89
* 1 6530
+ 6535 17
= 127 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6534 6541
imp 6542 89
subst 2794 5 225 1397 2796
* 444 939
s 6545
= 7 6546
imp 6547 89
all 6548
imp 6549 89
* 1 6546
+ 6551 5
= 1437 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6550 6557
imp 6558 89
* 1020 501
s 6560
= 7 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 5
= 127 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
= 224 6546
imp 6575 89
all 6576
imp 6577 89
+ 6551 127
= 1437 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
* 1020 1437
s 6587
= 1364 6588
imp 6589 89
all 6590
imp 6591 89
* 1 6588
+ 6593 225
= 1505 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6592 6599
imp 6600 89
= 7 6588
imp 6602 89
all 6603
imp 6604 89
+ 6593 5
= 1505 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
= 127 1
imp 6613 6614
imp 6601 6615
* 1741 1505
s 6617
= 169 6618
imp 6619 89
all 6620
imp 6621 89
* 1 6618
+ 6623 17
= 1566 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6622 6629
imp 6630 89
= 7 6618
imp 6632 89
all 6633
imp 6634 89
+ 6623 5
= 1566 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6643 104
imp 6631 6644
all 6645
* 246 1566
s 6647
= 169 6648
imp 6649 89
all 6650
imp 6651 89
* 1 6648
+ 6653 17
= 1613 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6652 6659
imp 6660 89
= 7 6648
imp 6662 89
all 6663
imp 6664 89
+ 6653 5
= 1613 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6665 6671
imp 6672 89
imp 6673 104
imp 6661 6674
all 6675
all 6676
= 2152 314
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 312 6682
imp 6683 89
= 2152 326
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 325 6689
imp 6690 89
imp 6691 104
imp 6684 6692
all 6693
all 6694
all 6695
spec 339 939 1397
spec 6696 501 6697
spec 6677 225 6698
spec 6646 112 6699
spec 6616 1 6700
mp 6586 6701 1397
mp 6559 6702 1397
subst 6574 112 1 6703 1397
intro 6704
* 6 1437
s 6706
= 169 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 17
= 1505 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
= 1 362
refl 225
law 6722
subst 6721 225 5 6544 6723
subst 6720 5 225 6724 1397
mp 6559 6705 6725
subst 6543 225 5 6544 6726
mp 5899 1397 6727
intro 6728
mp 6457 6528 6729
intro 6730
dne 6731
intro 6732
intro 6733
gen 6734
gen 6735
mp 6217 6455 6736
intro 6737
intro 6738
mp 6239 1397 1397
intro 6740
intro 6741
mp 6241 1397 6742
intro 6743
dne 6744
mp 6239 6739 6745
intro 6746
mp 6235 1397 1397
intro 6748
intro 6749
mp 6241 1397 6750
intro 6751
dne 6752
mp 6235 6747 6753
intro 6754
mp 6242 6755 1397
mp 6454 1397 6756
intro 6757
gen 6758
mp 6244 6447 6759
intro 6760
dne 6761
mp 6220 1397 6762
intro 6763
gen 6764
mp 6196 6213 6765
intro 6766
dne 6767
mp 6194 1397 6768
intro 6769
gen 6770
mp 6134 6183 6771
intro 6772
dne 6773
intro 6774
= 25 168
imp 6776 89
all 6777
imp 6778 89
imp 186 108
imp 6779 6780
spec 124 193 6389
spec 6781 17 6782
spec 102 1 1397
mp 102 6783 6784
mp 732 6785 1397
mp 632 6775 6786
intro 6787
intro 6788
gen 6789
mp 6158 6182 6790
mp 6137 6145 6791
intro 6792
intro 6793
intro 6794
gen 6795
gen 6796
gen 6797
gen 6798
mp 882 6124 6799
intro 6800
mp 289 1397 1397
intro 6802
intro 6803
mp 291 1397 6804
intro 6805
dne 6806
+ 5 284
= 6808 127
spec 6384 284 1397
* 5 308
+ 17 6811
= 6812 1
= 1 225
refl 127
law 6815
subst 6814 127 285 1397 6816
= 25 42
spec 15 5 1397
spec 6818 284 6819
subst 6813 285 127 6817 6820
mp 6809 6810 6821
intro 6822
mp 6386 1397 6823
intro 6824
gen 6825
mp 288 6807 6826
intro 6827
dne 6828
intro 6829
gen 6830
gen 6831
gen 6832
gen 6833
mp 849 6801 6834
intro 6835
= 7 127
imp 6837 89
all 6838
imp 6839 89
* 6 225
s 6841
* 6842 1
* 6222 17
s 6844
= 6843 6845
imp 6846 89
all 6847
imp 6848 89
imp 6840 6849
all 6850
imp 6851 89
all 6852
imp 204 681
imp 597 6854
all 6855
* 6 362
s 6857
* 6858 1
* 4811 17
s 6860
= 6859 6861
imp 6862 89
all 6863
imp 6864 89
imp 732 6865
all 6866
imp 6867 89
all 6868
imp 6869 89
imp 6856 6870
imp 673 6871
spec 749 17 1397
spec 6872 5 6873
mp 787 6874 1397
mp 794 6875 1397
= 386 6222
imp 6877 89
all 6878
imp 6879 89
+ 6227 112
= 5 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6880 6886
imp 6887 89
imp 915 5899
imp 900 6889
all 6890
all 6891
imp 6892 89
imp 6888 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
* 308 5
s 6899
* 307 225
+ 6901 17
* 6900 6902
+ 225 6903
= 6904 314
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 312 6909
imp 6910 89
* 6257 112
s 6912
* 6256 449
+ 6914 127
* 6913 6915
+ 449 6916
= 6917 813
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 811 6922
imp 6923 89
imp 820 6924
imp 805 6925
all 6926
all 6927
imp 6928 89
imp 6911 6929
imp 6930 89
s 293
* 278 127
+ 6933 5
* 6932 6934
+ 127 6935
spec 6896 6936 1397
= 25 307
imp 6938 89
all 6939
imp 6940 89
imp 121 5040
spec 175 5 1397
spec 6942 278 6943
= 128 307
imp 6945 89
all 6946
imp 6947 89
= 25 127
imp 6949 89
all 6950
imp 6951 89
= 113 225
imp 6953 89
all 6954
imp 6955 89
imp 5671 121
imp 6956 6957
= 128 17
imp 6959 89
all 6960
imp 6961 89
imp 108 853
imp 6962 6963
all 6964
spec 125 5 1397
spec 6965 112 6966
spec 6958 278 6967
mp 6952 6968 1397
+ 4693 1
= 6970 307
imp 6971 89
all 6972
imp 6973 89
= 128 4693
imp 6975 89
all 6976
imp 6977 89
* 51 225
= 2843 6979
imp 6980 89
all 6981
imp 6982 89
+ 6979 1
= 6984 5
imp 6985 89
all 6986
imp 6987 89
imp 6988 5671
imp 6983 6989
= 3758 17
imp 6991 89
all 6992
imp 6993 89
imp 108 5682
imp 6994 6995
all 6996
spec 125 112 1397
spec 6997 4670 6998
spec 6990 278 6999
= 112 4670
imp 6614 5671
spec 110 112 1397
spec 7002 4670 7003
= 1 4693
spec 56 112 1397
refl 4670
law 7007
subst 7005 4670 112 7006 7008
mp 7001 7004 7009
mp 6978 7000 7010
= 128 127
imp 7012 89
all 7013
imp 7014 89
= 415 246
imp 7016 89
all 7017
imp 7018 89
= 415 223
imp 7020 89
all 7021
imp 7022 89
= 6984 231
imp 7024 89
all 7025
imp 7026 89
imp 5671 7027
imp 7023 7028
= 415 226
imp 7030 89
all 7031
imp 7032 89
+ 4708 1
= 7034 521
imp 7035 89
all 7036
imp 7037 89
imp 108 7038
imp 7033 7039
all 7040
= 7034 148
imp 7042 89
all 7043
imp 7044 89
imp 108 7045
imp 787 7046
all 7047
all 7048
spec 157 51 1397
spec 7049 168 7050
spec 7041 112 7051
spec 7029 112 7052
spec 419 17 1397
mp 7019 7053 7054
spec 92 112 1397
mp 7015 7055 7056
mp 6974 7011 7057
mp 6948 6969 7058
mp 6941 6944 7059
mp 312 1397 7060
* 1 6934
+ 7062 127
* 7063 279
+ 7064 5
= 6936 7065
spec 6906 7063 1397
s 764
* 7068 6902
+ 225 7069
* 1 6902
+ 7071 225
* 7072 308
+ 7073 17
= 7070 7074
* 6222 1
s 7076
* 6221 362
+ 7078 5
* 7077 7079
+ 362 7080
* 1 7079
+ 7082 362
* 7083 6222
+ 7084 5
= 7081 7085
all 7086
* 6257 1
s 7088
* 6256 17
+ 7090 5
* 7089 7091
+ 17 7092
* 1 7091
+ 7094 17
* 7095 6257
+ 7096 5
= 7093 7097
all 7098
all 7099
spec 762 278 1397
spec 7100 127 7101
spec 7087 5 7102
spec 7075 1 7103
mp 7066 7067 7104
intro 7105
mp 6908 7061 7106
intro 7107
mp 6911 1397 7108
* 807 1
= 7110 6916
imp 7111 89
all 7112
imp 7113 89
* 5379 1
= 7115 5
imp 7116 89
all 7117
imp 7118 89
+ 501 5
= 7120 5416
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 5415 7125
imp 7126 89
imp 7119 7127
imp 5423 7128
+ 7078 112
* 6845 7130
= 169 5425
imp 7132 89
all 7133
imp 7134 89
+ 5430 17
= 939 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7135 7141
imp 7142 89
* 5425 1
= 7144 5
imp 7145 89
all 7146
imp 7147 89
+ 939 5
= 7149 7136
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7135 7154
imp 7155 89
imp 7148 7156
imp 7143 7157
all 7158
= 169 6016
imp 7160 89
all 7161
imp 7162 89
+ 6021 17
= 1437 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7163 7169
imp 7170 89
* 6016 1
= 7172 5
imp 7173 89
all 7174
imp 7175 89
+ 1437 5
= 7177 7164
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7163 7182
imp 7183 89
imp 7176 7184
imp 7171 7185
all 7186
all 7187
= 1505 314
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 312 7193
imp 7194 89
+ 1505 5
= 7196 314
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 312 7201
imp 7202 89
imp 768 7203
imp 7195 7204
all 7205
all 7206
all 7207
spec 782 362 1397
spec 7208 225 7209
spec 7188 5 7210
spec 7159 1 7211
spec 7129 7131 7212
mp 820 7213 1397
= 7110 6913
imp 7215 89
all 7216
imp 7217 89
* 444 449
s 7219
* 7220 127
s 7221
= 7115 7222
imp 7223 89
all 7224
imp 7225 89
* 7222 5
= 7115 7227
imp 7228 89
all 7229
imp 7230 89
imp 7226 7231
= 7144 17
imp 7233 89
all 7234
imp 7235 89
= 7144 69
imp 7237 89
all 7238
imp 7239 89
imp 7236 7240
all 7241
spec 617 6842 1397
spec 7242 6845 7243
spec 7232 7130 7244
= 7 362
imp 7246 89
all 7247
imp 7248 89
* 6 449
s 7250
* 7251 1
= 7252 7222
imp 7253 89
all 7254
imp 7255 89
imp 7249 7256
spec 7257 5 1397
mp 805 7258 1397
mp 7218 7245 7259
mp 7114 7214 7260
intro 7261
intro 7262
gen 7263
gen 7264
mp 6928 7109 7265
intro 7266
mp 6931 6937 7267
intro 7268
mp 6898 1397 7269
intro 7270
gen 7271
mp 6853 6876 7272
intro 7273
dne 7274
intro 7275
intro 7276
intro 7277
gen 7278
gen 7279
gen 7280
gen 7281
mp 844 6836 7282
intro 7283
mp 312 1397 1397
intro 7285
intro 7286
mp 320 1397 7287
intro 7288
dne 7289
mp 312 1397 7290
mp 318 1397 1397
intro 7292
intro 7293
mp 320 1397 7294
intro 7295
dne 7296
+ 362 17
= 7298 6881
imp 7299 89
all 7300
imp 7301 89
= 7076 17
imp 7303 89
all 7304
+ 449 112
+ 6262 127
= 7306 7307
imp 7308 89
all 7309
imp 7310 89
* 8 6222
+ 7312 112
= 7298 7313
spec 7309 8 1397
* 18 6257
+ 7316 127
= 2887 7317
* 5 6222
+ 7319 112
= 1 449
refl 362
law 7322
subst 7321 362 7320 1397 7323
* 17 6257
+ 7325 127
+ 7326 1
= 7327 7317
= 1 112
* 6257 5
= 1 7330
refl 7076
law 7332
subst 7331 7076 17 1397 7333
refl 17
law 7335
subst 7329 17 7076 7334 7336
+ 7326 7330
= 7338 1
* 127 225
* 1 7340
* 5 7340
+ 1064 112
+ 7342 7343
+ 5 7344
+ 2691 7345
+ 7341 7346
+ 1 7347
= 1 7317
= 7317 1
+ 7342 1064
+ 5 7351
+ 2691 7352
+ 7341 7353
+ 1 7354
+ 7355 112
* 225 362
* 5 7357
* 17 7357
* 17 362
+ 7359 7360
+ 17 7361
+ 363 7362
+ 7358 7363
+ 5 7364
+ 7365 127
= 7366 1
+ 7354 112
+ 1 7368
+ 7364 127
+ 5 7370
= 7371 8
= 7370 1
+ 7353 112
+ 7341 7374
+ 7363 127
+ 7358 7376
+ 7358 1
= 7377 7378
= 7376 1
+ 7352 112
+ 2691 7381
+ 7362 127
+ 363 7383
+ 363 1
= 7384 7385
= 7383 1
+ 7351 112
+ 5 7388
+ 7361 127
+ 17 7390
= 7391 25
+ 7361 1
+ 7360 1
+ 7359 7394
= 7393 7395
* 362 449
* 112 7397
+ 7398 5
+ 7399 1
+ 7398 8
= 7400 7401
all 7402
spec 23 7342 1397
spec 7403 1064 7404
spec 7396 112 7405
refl 7389
law 7407
subst 7392 7388 7344 7406 7408
+ 7362 1
+ 17 7393
= 7410 7411
+ 112 8
= 159 7413
all 7414
spec 23 5 1397
spec 7415 7351 7416
spec 7412 112 7417
subst 7387 7389 7345 7409 7418
refl 7382
law 7420
subst 7386 7381 7345 7419 7421
+ 7363 1
+ 363 7410
= 7423 7424
* 17 449
+ 7426 5
+ 7427 1
+ 7426 8
= 7428 7429
all 7430
spec 23 2691 1397
spec 7431 7352 7432
spec 7425 112 7433
subst 7380 7382 7346 7422 7434
refl 7375
law 7436
subst 7379 7374 7346 7435 7437
+ 7364 1
+ 7358 7423
= 7439 7440
* 17 7397
+ 7442 5
+ 7443 1
+ 7442 8
= 7444 7445
all 7446
spec 23 7341 1397
spec 7447 7353 7448
spec 7441 112 7449
subst 7373 7375 7347 7438 7450
refl 7369
law 7452
subst 7372 7368 7347 7451 7453
+ 7365 1
+ 5 7439
= 7455 7456
spec 23 1 1397
spec 22 7354 7458
spec 7457 112 7459
subst 7367 7369 7348 7454 7460
+ 1 127
= 7317 7462
= 7316 1
+ 7340 225
+ 51 7465
* 13 7466
+ 5 17
+ 7357 362
+ 51 7469
* 7468 7470
= 7471 1
+ 7341 2691
+ 1 7473
+ 7474 7352
+ 7358 363
+ 5 7476
+ 7477 7362
= 7478 1
+ 7473 7352
+ 1 7480
+ 7476 7362
+ 5 7482
= 7483 8
+ 7476 1
+ 7358 7385
= 7485 7486
spec 7447 2691 7448
spec 7487 7352 7488
refl 7481
law 7490
subst 7484 7480 7354 7489 7491
+ 7477 1
+ 5 7485
= 7493 7494
spec 22 7473 7458
spec 7495 7352 7496
subst 7479 7481 7355 7492 7497
* 1 7466
* 5 7466
+ 7499 7500
* 5 7470
* 17 7470
+ 7502 7503
= 7504 1
+ 7474 7500
+ 7477 7503
= 7507 7493
= 7503 1
* 5 51
* 5 7465
+ 7510 7511
* 17 51
* 17 7469
+ 7513 7514
= 7515 1
+ 5 7511
+ 17 7514
= 7518 25
+ 7357 1
* 17 7520
+ 7359 70
= 7521 7522
* 112 8
+ 148 606
= 7524 7525
all 7526
spec 74 5 1397
spec 7527 7340 7528
spec 7523 225 7529
refl 7517
law 7531
subst 7519 7511 7351 7530 7532
+ 1 7514
= 7515 7534
refl 7512
law 7536
subst 7535 7510 5 3480 7537
subst 7516 7517 7352 7533 7538
* 17 415
+ 7513 70
= 7540 7541
spec 7527 51 7528
spec 7542 7465 7543
subst 7509 7512 7352 7539 7544
refl 7506
law 7546
subst 7508 7500 7352 7545 7547
+ 1 7503
= 7504 7549
= 7502 1
* 1 7465
+ 52 7552
* 5 7469
+ 7510 7554
= 7555 1
+ 1 7552
+ 5 7554
= 7558 8
* 5 7520
+ 7358 59
= 7560 7561
spec 74 1 1397
spec 73 7340 7563
spec 7562 225 7564
refl 7557
law 7566
subst 7559 7552 7473 7565 7567
+ 1 7554
= 7555 7569
spec 53 1 1397
refl 7553
law 7572
subst 7570 52 1 7571 7573
subst 7556 7557 7474 7568 7574
* 5 415
+ 7510 59
= 7576 7577
spec 73 51 7563
spec 7578 7465 7579
subst 7551 7553 7474 7575 7580
refl 7501
law 7582
subst 7550 7499 7474 7581 7583
subst 7505 7506 7475 7548 7584
* 7468 1
+ 59 70
= 7586 7587
spec 80 1 1397
spec 79 5 7589
spec 7588 7466 7590
subst 7472 7501 7475 7585 7591
subst 7472 7475 7355 7498 7592
* 13 6222
* 7468 6257
= 7595 7586
= 6257 1
+ 7465 51
+ 7469 51
= 7599 1
+ 51 225
+ 7340 7601
+ 7357 415
+ 51 7520
= 7603 7604
+ 7397 8
+ 7397 1
+ 5 7607
= 7606 7608
all 7609
spec 34 7340 1397
spec 7610 51 7611
spec 7605 225 7612
+ 7340 3790
+ 362 51
+ 7357 7615
= 7616 7520
+ 1 362
= 3758 7618
spec 15 225 1397
spec 7619 51 7620
refl 7614
law 7622
subst 7617 3790 7601 7621 7623
+ 7469 1
+ 7357 3758
= 7625 7626
+ 7397 5
+ 7628 1
= 7629 7606
all 7630
spec 23 7340 1397
spec 7631 225 7632
spec 7627 51 7633
subst 7600 7614 7602 7624 7634
subst 7600 7602 7466 7613 7635
s 7465
= 1 7599
+ 7465 0
s 7639
+ 7469 0
s 7641
= 7642 193
add0 7465
law 7644
refl 7640
law 7646
subst 7643 7639 7465 7645 7647
addS 7465 0
law 7649
subst 7600 7640 7637 7648 7650
refl 7598
law 7652
subst 7638 7598 7637 7651 7653
= 6257 193
= 6256 1
* 3776 225
* 7601 362
= 7658 1
+ 225 7340
spec 7619 7340 7620
+ 6979 7340
* 51 362
+ 7663 7357
+ 1 7357
= 7664 7665
spec 56 225 1397
refl 7662
law 7668
subst 7666 6979 225 7667 7669
* 7601 1
+ 55 2856
= 7671 7672
+ 51 5
* 7674 1
+ 55 59
= 7675 7676
all 7677
spec 80 51 1397
spec 7678 127 7679
spec 7673 225 7680
subst 7659 7662 7660 7670 7681
subst 7659 7660 7465 7661 7682
= 6256 3533
= 226 1
= 1 3790
= 3790 1
+ 127 0
s 7688
= 3391 193
add0 127
law 7691
refl 7689
law 7693
subst 7690 7688 127 7692 7694
addS 127 0
law 7696
subst 7687 7689 223 7695 7697
refl 3788
law 7699
subst 7686 3788 223 7698 7700
subst 7685 3788 3776 3793 7701
refl 6221
law 7703
subst 7684 223 3776 7702 7704
subst 7656 7657 7465 7683 7705
refl 6222
law 7707
subst 7655 6221 7465 7706 7708
subst 7597 7637 7598 7654 7709
subst 7597 7598 7466 7636 7710
refl 7594
law 7712
subst 7596 6222 7466 7711 7713
= 7316 6262
spec 6818 1 6819
refl 7312
law 7717
subst 7715 8 13 7716 7718
subst 7464 7594 7467 7714 7719
subst 7464 7467 7355 7593 7720
refl 7313
law 7722
subst 7463 7312 7355 7721 7723
subst 7350 7356 7348 7461 7724
subst 7349 7313 7348 7725 7723
+ 7345 7474
+ 7360 127
+ 7359 7728
+ 17 7729
+ 7730 7477
= 7731 1
+ 2691 7344
+ 7341 7733
+ 1 7734
+ 5 7735
+ 363 7729
+ 7358 7737
+ 5 7738
+ 17 7739
= 7740 1
+ 5 7734
+ 1 7742
+ 17 7738
+ 5 7744
= 7745 8
= 7744 1
+ 5 7733
+ 7341 7748
+ 17 7737
+ 7358 7750
= 7751 7378
+ 17 7385
+ 363 25
= 7753 7754
+ 5 113
= 7413 7756
all 7757
spec 34 5 1397
spec 7758 2691 7759
spec 7755 7344 7760
refl 7749
law 7762
subst 7752 7748 7346 7761 7763
+ 17 7378
+ 7358 25
= 7765 7766
spec 7758 7341 7759
spec 7767 7733 7768
subst 7747 7749 7347 7764 7769
refl 7743
law 7771
subst 7746 7742 7347 7770 7772
spec 7758 1 7759
spec 32 7734 7774
subst 7741 7743 7348 7773 7775
+ 7344 7474
+ 5 7777
+ 7729 7477
+ 17 7779
= 7780 25
= 7779 1
+ 2691 7343
+ 7341 7783
+ 1 7784
+ 7342 7785
+ 363 7728
+ 7358 7787
+ 5 7788
+ 7359 7789
= 7790 1
+ 7342 7784
+ 1 7792
+ 7359 7788
+ 5 7794
= 7795 8
= 7794 1
+ 7342 7783
+ 7341 7798
+ 7359 7787
+ 7358 7800
= 7801 7378
+ 7359 7385
+ 7359 1
+ 363 7804
= 7803 7805
+ 7398 1
+ 5 7807
= 7401 7808
all 7809
spec 34 7342 1397
spec 7810 2691 7811
spec 7806 7343 7812
refl 7799
law 7814
subst 7802 7798 7733 7813 7815
+ 7359 7378
+ 7358 7804
= 7817 7818
spec 7810 7341 7811
spec 7819 7783 7820
subst 7797 7799 7734 7816 7821
refl 7793
law 7823
subst 7796 7792 7734 7822 7824
+ 7359 8
+ 5 7804
= 7826 7827
spec 7810 1 7811
spec 7828 7784 7829
subst 7791 7793 7735 7825 7830
+ 7343 7474
+ 7342 7832
+ 7728 7477
+ 7359 7834
= 7835 7804
= 7834 1
+ 2691 112
+ 7341 7838
+ 1 7839
+ 1064 7840
+ 363 127
+ 7358 7842
+ 5 7843
+ 7360 7844
= 7845 1
+ 1064 7839
+ 1 7847
+ 7360 7843
+ 5 7849
= 7850 8
= 7849 1
+ 1064 7838
+ 7341 7853
+ 7360 7842
+ 7358 7855
= 7856 7378
+ 7360 7385
+ 363 7394
= 7858 7859
+ 2252 8
+ 2252 1
+ 5 7862
= 7861 7863
all 7864
spec 34 1064 1397
spec 7865 2691 7866
spec 7860 112 7867
refl 7854
law 7869
subst 7857 7853 7783 7868 7870
+ 7360 7378
+ 7358 7394
= 7872 7873
spec 7865 7341 7866
spec 7874 7838 7875
subst 7852 7854 7784 7871 7876
refl 7848
law 7878
subst 7851 7847 7784 7877 7879
+ 7360 8
+ 5 7394
= 7881 7882
spec 7865 1 7866
spec 7883 7839 7884
subst 7846 7848 7785 7880 7885
+ 112 7474
+ 1064 7887
+ 127 7477
+ 7360 7889
= 7890 7394
= 7889 1
+ 112 7473
+ 1 7893
+ 127 7476
+ 5 7895
= 7896 8
= 7895 1
+ 112 2691
+ 7341 7899
+ 127 363
+ 7358 7901
= 7902 7378
= 128 7462
spec 15 112 1397
spec 7904 2691 7905
refl 7900
law 7907
subst 7903 7899 7838 7906 7908
+ 127 7378
+ 7358 128
= 7910 7911
+ 225 8
+ 5 2843
= 7913 7914
all 7915
spec 34 112 1397
spec 7916 7341 7917
spec 7912 2691 7918
subst 7898 7900 7839 7909 7919
refl 7894
law 7921
subst 7897 7893 7839 7920 7922
spec 7916 1 7917
spec 3783 7473 7924
subst 7892 7894 7840 7923 7925
refl 7888
law 7927
subst 7891 7887 7840 7926 7928
+ 7728 1
+ 7360 128
= 7930 7931
+ 2252 5
+ 7933 1
= 7934 7861
all 7935
spec 23 1064 1397
spec 7936 112 7937
spec 7932 7474 7938
subst 7837 7888 7841 7929 7939
subst 7837 7841 7785 7886 7940
refl 7833
law 7942
subst 7836 7832 7785 7941 7943
+ 7729 1
+ 7359 7930
= 7945 7946
spec 7403 7343 7404
spec 7947 7474 7948
subst 7782 7833 7786 7944 7949
subst 7782 7786 7735 7831 7950
refl 7778
law 7952
subst 7781 7777 7735 7951 7953
+ 7730 1
+ 17 7945
= 7955 7956
spec 7415 7344 7416
spec 7957 7474 7958
subst 7732 7778 7736 7954 7959
subst 7732 7736 7348 7776 7960
+ 7345 7076
+ 7730 7330
= 7963 7955
= 7330 1
* 7466 1
* 7470 5
= 7967 1
* 7465 1
+ 55 7969
* 7469 5
+ 343 7971
= 7972 1
+ 1 7969
+ 5 7971
= 7975 8
= 7971 1
* 7340 1
+ 7978 2856
* 7357 5
+ 7980 2874
= 7981 1
+ 7341 2856
+ 7358 2874
= 7984 7378
= 2875 3533
spec 66 225 1397
spec 7986 1 7987
refl 7983
law 7989
subst 7985 2856 2691 7988 7990
+ 1 2874
= 7981 7992
= 7980 1
* 127 2691
* 225 363
= 7996 1
* 2654 225
* 1064 1
* 5 2856
= 7999 8000
spec 85 127 3678
spec 8001 225 8002
* 3664 225
* 3692 362
= 8005 3533
spec 2857 1 2858
refl 8004
law 8008
subst 8006 3664 2654 8007 8009
= 1 8005
* 2874 1
* 362 59
= 8012 8013
all 8014
spec 86 127 1397
spec 8015 1 8016
spec 3695 225 8017
subst 8011 8004 7995 8018 8009
subst 7997 8004 7998 8010 8019
subst 7997 7998 7341 8003 8020
* 127 2856
* 225 2874
= 8023 2856
refl 8022
law 8025
subst 8024 2856 2691 7988 8026
* 7357 1
* 225 2875
= 8028 8029
spec 8015 225 8016
spec 8030 1 8031
subst 7994 8022 7995 8027 8032
subst 7994 7995 7341 8021 8033
refl 7979
law 8035
subst 7993 7978 7341 8034 8036
subst 7982 7983 7473 7991 8037
* 7469 1
+ 8028 2875
= 8039 8040
* 7628 1
* 7397 1
+ 8043 59
= 8042 8044
all 8045
spec 80 7340 1397
spec 8046 225 8047
spec 8041 1 8048
subst 7977 7979 7473 8038 8049
refl 7974
law 8051
subst 7976 7969 7473 8050 8052
+ 1 7971
= 7972 8054
refl 7970
law 8056
subst 8055 55 1 2428 8057
subst 7973 7974 7474 8053 8058
* 7470 1
+ 55 8039
= 8060 8061
spec 7678 7465 7679
spec 8062 1 8063
subst 7968 7970 7474 8059 8064
= 7330 64
subst 8066 6222 7466 7711 7333
subst 7965 7966 7474 8065 8067
refl 7962
law 8069
subst 7964 7076 7474 8068 8070
+ 1 7330
= 7338 8072
= 7326 1
= 7326 7462
= 7325 1
= 7325 70
refl 7319
law 8078
subst 8077 6222 7466 7711 8079
subst 8076 7500 7352 7545 8080
refl 7320
law 8082
subst 8075 7319 7352 8081 8083
subst 8074 7381 7345 7419 8084
+ 7320 7076
refl 8086
law 8087
subst 8073 7320 7345 8085 8088
subst 7339 7962 7727 8071 8089
subst 7339 7727 7348 7961 8090
subst 7339 7348 7313 7726 8091
subst 7328 7076 17 7337 8092
subst 7318 7320 362 7324 8093
mp 7314 7315 8094
intro 8095
mp 7311 1397 8096
intro 8097
gen 8098
mp 7305 1397 8099
intro 8100
dne 8101
mp 7302 1397 8102
intro 8103
gen 8104
mp 317 7297 8105
intro 8106
dne 8107
mp 773 7291 8108
intro 8109
intro 8110
intro 8111
gen 8112
gen 8113
gen 8114
gen 8115
gen 8116
mp 783 7284 8117
intro 8118
+ 2984 17
* 883 8120
+ 112 8121
= 8122 1
* 1 1056
* 17 112
* 1 8125
* 17 1259
* 1 8127
+ 17 8125
+ 5 8129
+ 8128 8130
+ 8126 8131
+ 8124 8132
+ 64 8133
* 5 8120
+ 8135 112
* 8136 223
+ 8137 17
= 1 8138
= 8138 1
+ 8128 8129
+ 8126 8141
+ 8124 8142
+ 64 8143
+ 8144 5
* 5 17
* 5 2832
* 5 2392
* 127 127
* 112 8149
* 5 8150
+ 112 2392
+ 8151 8152
+ 8148 8153
+ 8147 8154
+ 8146 8155
+ 8156 17
= 8157 1
+ 8143 5
+ 64 8159
+ 8155 17
+ 8146 8161
+ 8146 1
= 8162 8163
= 8161 1
+ 8142 5
+ 8124 8166
+ 8154 17
+ 8147 8168
+ 8147 1
= 8169 8170
= 8168 1
+ 8141 5
+ 8126 8173
+ 8153 17
+ 8148 8175
+ 8148 1
= 8176 8177
= 8175 1
+ 8129 5
+ 8128 8180
+ 8152 17
+ 8151 8182
+ 8151 1
= 8183 8184
= 8182 1
+ 5 8125
+ 17 8187
+ 112 25
+ 17 113
= 8189 8190
spec 3784 5 3785
spec 8191 8125 8192
+ 8125 5
+ 17 8194
+ 2392 17
+ 112 8196
= 8197 113
+ 2392 1
+ 1 2392
= 8199 8200
spec 15 8125 1397
spec 8201 5 8202
refl 8195
law 8204
subst 8198 8194 8187 8203 8205
+ 8152 1
+ 112 8199
= 8207 8208
spec 3803 8125 3804
spec 8209 5 8210
subst 8186 8195 8188 8206 8211
subst 8186 8188 8130 8193 8212
refl 8181
law 8214
subst 8185 8180 8130 8213 8215
+ 8153 1
+ 8151 8207
= 8217 8218
* 225 225
* 127 8220
* 17 8221
+ 8222 5
+ 8223 1
+ 8222 8
= 8224 8225
all 8226
spec 23 8128 1397
spec 8227 8129 8228
spec 8219 5 8229
subst 8179 8181 8131 8216 8230
refl 8174
law 8232
subst 8178 8173 8131 8231 8233
+ 8154 1
+ 8148 8217
= 8235 8236
* 17 7340
+ 8238 5
+ 8239 1
+ 8238 8
= 8240 8241
all 8242
spec 23 8126 1397
spec 8243 8141 8244
spec 8237 5 8245
subst 8172 8174 8132 8234 8246
refl 8167
law 8248
subst 8171 8166 8132 8247 8249
+ 8155 1
+ 8147 8235
= 8251 8252
* 17 989
+ 8254 5
+ 8255 1
+ 8254 8
= 8256 8257
all 8258
spec 23 8124 1397
spec 8259 8142 8260
spec 8253 5 8261
subst 8165 8167 8133 8250 8262
refl 8160
law 8264
subst 8164 8159 8133 8263 8265
+ 8156 1
+ 8146 8251
= 8267 8268
+ 8194 1
+ 8125 8
= 8270 8271
all 8272
spec 23 64 1397
spec 8273 8143 8274
spec 8269 5 8275
subst 8158 8160 8134 8266 8276
= 8138 42
= 8137 1
+ 8126 17
+ 64 8280
* 8281 2839
+ 8148 112
+ 8146 8283
* 8284 3776
= 8285 1
+ 64 8124
+ 8287 8142
+ 8146 8147
+ 8289 1
+ 8146 8170
= 8290 8291
spec 8273 8124 8274
spec 8292 8142 8293
* 64 2839
* 8280 2839
+ 8295 8296
* 8146 3776
* 8283 3776
+ 8298 8299
= 8300 1
+ 8287 8296
+ 8289 8299
= 8303 8290
= 8299 1
+ 8126 8128
+ 8306 8129
+ 8148 8151
+ 8308 1
+ 8148 8184
= 8309 8310
spec 8243 8128 8244
spec 8311 8129 8312
* 8126 2839
* 17 2839
+ 8314 8315
* 8148 3776
* 112 3776
+ 8317 8318
= 8319 1
+ 8306 8315
+ 8308 8318
= 8322 8309
= 8318 1
+ 7513 8125
* 112 51
+ 8326 2392
= 8327 8200
spec 53 17 1397
refl 8325
law 8330
subst 8328 7513 17 8329 8331
* 112 415
+ 8326 606
= 8333 8334
* 127 8
+ 3659 3664
= 8336 8337
all 8338
spec 74 17 1397
spec 8339 51 8340
spec 8335 112 8341
subst 8324 8325 8129 8332 8342
refl 8321
law 8344
subst 8323 8315 8129 8343 8345
+ 1 8318
= 8319 8347
= 8317 1
* 8126 51
* 8126 112
+ 8350 8351
* 8148 51
* 8148 127
+ 8353 8354
= 8355 1
+ 8126 8351
+ 8148 8354
= 8358 8177
= 8354 1
* 8125 112
* 1 8361
* 2392 127
* 5 8363
= 8364 59
* 2392 1
* 112 3664
= 8366 8367
all 3691
spec 86 17 1397
spec 8369 112 8370
spec 8368 112 8371
refl 8362
law 8373
subst 8365 8361 8127 8372 8374
* 8148 1
* 5 8366
= 8376 8377
spec 85 8125 3678
spec 8378 112 8379
subst 8360 8362 8128 8375 8380
refl 8357
law 8382
subst 8359 8351 8128 8381 8383
+ 1 8354
= 8355 8385
spec 53 8126 1397
refl 8352
law 8388
subst 8386 8350 8126 8387 8389
subst 8356 8357 8306 8384 8390
* 8148 415
+ 8353 8376
= 8392 8393
* 8238 8
* 8238 5
* 8238 1
+ 8396 8397
= 8395 8398
all 8399
spec 74 8126 1397
spec 8400 51 8401
spec 8394 112 8402
subst 8349 8352 8306 8391 8403
refl 8316
law 8405
subst 8348 8314 8306 8404 8406
subst 8320 8321 8307 8346 8407
* 8283 1
+ 8376 606
= 8409 8410
* 8239 1
+ 8397 59
= 8412 8413
all 8414
spec 80 8126 1397
spec 8415 17 8416
spec 8411 2839 8417
subst 8305 8316 8307 8408 8418
subst 8305 8307 8142 8313 8419
refl 8302
law 8421
subst 8304 8296 8142 8420 8422
+ 1 8299
= 8300 8424
= 8298 1
* 64 51
* 64 112
+ 8427 8428
* 8146 51
* 8146 127
+ 8430 8431
= 8432 1
+ 64 8428
+ 8146 8431
= 8435 8163
* 8146 1
* 5 70
= 8437 8438
spec 85 5 3678
spec 8439 112 8440
refl 8434
law 8442
subst 8436 8428 8124 8441 8443
+ 1 8431
= 8432 8445
spec 53 64 1397
refl 8429
law 8448
subst 8446 8427 64 8447 8449
subst 8433 8434 8287 8444 8450
* 8146 415
+ 8430 8437
= 8452 8453
* 8125 8
* 8125 5
* 8125 1
+ 8456 8457
= 8455 8458
all 8459
spec 74 64 1397
spec 8460 51 8461
spec 8454 112 8462
subst 8426 8429 8287 8451 8463
refl 8297
law 8465
subst 8425 8295 8287 8464 8466
subst 8301 8302 8288 8423 8467
* 8284 1
+ 8437 8409
= 8469 8470
* 8194 1
+ 8457 59
= 8472 8473
all 8474
spec 80 64 1397
spec 8475 8280 8476
spec 8471 2839 8477
subst 8286 8297 8288 8468 8478
subst 8286 8288 8144 8294 8479
* 8281 246
* 8284 223
= 8482 8469
= 223 1
spec 7904 51 7905
= 1 3788
= 3788 1
= 7689 193
add0 112
law 8489
refl 2897
law 8491
subst 8488 2896 112 8490 8492
addS 112 0
law 8494
subst 8487 2897 246 8493 8495
refl 2891
law 8497
subst 8486 2891 246 8496 8498
subst 8484 2891 2839 8485 8499
refl 8481
law 8501
subst 8483 246 2839 8500 8502
* 1 223
= 8137 8504
= 8136 1
+ 64 8126
+ 8507 17
+ 8146 8148
+ 8509 1
+ 8146 8177
= 8510 8511
spec 8273 8126 8274
spec 8512 17 8513
= 8136 2887
= 8135 1
* 1 8187
* 5 25
+ 8146 59
= 8518 8519
spec 73 5 7563
spec 8520 8125 8521
= 8135 59
= 8120 1
= 8120 42
spec 3682 17 3683
refl 752
law 8527
subst 8525 662 8125 8526 8528
subst 8524 8194 8187 8203 8529
refl 755
law 8531
subst 8523 752 8187 8530 8532
subst 8516 8517 8507 8522 8533
refl 756
law 8535
subst 8515 755 8507 8534 8536
subst 8506 8508 8281 8514 8537
refl 757
law 8539
subst 8505 756 8281 8538 8540
subst 8279 8481 8282 8503 8541
subst 8279 8282 8144 8480 8542
refl 758
law 8544
subst 8278 757 8144 8543 8545
subst 8140 8145 8134 8277 8546
subst 8139 758 8134 8547 8545
+ 8128 8187
+ 8126 8549
+ 8124 8550
+ 64 8551
+ 17 8552
+ 17 2392
+ 8151 8554
+ 8148 8555
+ 8147 8556
+ 8146 8557
+ 112 8558
= 8559 1
+ 17 8551
+ 64 8561
+ 112 8557
+ 8146 8563
= 8564 8163
= 8563 1
+ 17 8550
+ 8124 8567
+ 112 8556
+ 8147 8569
= 8570 8170
= 8569 1
+ 17 8549
+ 8126 8573
+ 112 8555
+ 8148 8575
= 8576 8177
= 8575 1
+ 8128 8188
+ 112 8554
+ 8151 8580
= 8581 8184
refl 8579
law 8583
subst 8582 8188 8130 8193 8584
+ 112 8184
+ 8151 113
= 8586 8587
spec 3784 8128 3785
spec 8588 8187 8589
subst 8578 8579 8131 8585 8590
refl 8574
law 8592
subst 8577 8573 8131 8591 8593
+ 112 8177
+ 8148 113
= 8595 8596
spec 3784 8126 3785
spec 8597 8549 8598
subst 8572 8574 8132 8594 8599
refl 8568
law 8601
subst 8571 8567 8132 8600 8602
+ 112 8170
+ 8147 113
= 8604 8605
spec 3784 8124 3785
spec 8606 8550 8607
subst 8566 8568 8133 8603 8608
refl 8562
law 8610
subst 8565 8561 8133 8609 8611
+ 112 8163
+ 8146 113
= 8613 8614
spec 3784 64 3785
spec 8615 8551 8616
subst 8560 8562 8134 8612 8617
= 8122 113
= 8121 1
+ 1 548
+ 51 8621
* 8622 8187
+ 5 3674
+ 51 8624
* 8625 8554
= 8626 1
+ 8124 8306
+ 64 8628
+ 8187 8629
+ 8147 8308
+ 8146 8631
+ 8554 8632
= 8633 1
+ 8128 8125
+ 8126 8635
+ 8124 8636
+ 64 8637
+ 5 8638
+ 8151 2392
+ 8148 8640
+ 8147 8641
+ 8146 8642
+ 17 8643
= 8644 1
+ 5 8637
+ 64 8646
+ 17 8642
+ 8146 8648
= 8649 8163
= 8648 1
+ 5 8636
+ 8124 8652
+ 17 8641
+ 8147 8654
= 8655 8170
= 8654 1
+ 5 8635
+ 8126 8658
+ 17 8640
+ 8148 8660
= 8661 8177
+ 17 8184
+ 8151 25
= 8663 8664
spec 7758 8128 7759
spec 8665 8125 8666
refl 8659
law 8668
subst 8662 8658 8549 8667 8669
+ 17 8177
+ 8148 25
= 8671 8672
spec 7758 8126 7759
spec 8673 8635 8674
subst 8657 8659 8550 8670 8675
refl 8653
law 8677
subst 8656 8652 8550 8676 8678
+ 17 8170
+ 8147 25
= 8680 8681
spec 7758 8124 7759
spec 8682 8636 8683
subst 8651 8653 8551 8679 8684
refl 8647
law 8686
subst 8650 8646 8551 8685 8687
+ 17 8163
+ 8146 25
= 8689 8690
spec 7758 64 7759
spec 8691 8637 8692
subst 8645 8647 8552 8688 8693
+ 8125 8629
+ 5 8695
+ 2392 8632
+ 17 8697
= 8698 25
= 8697 1
+ 8125 8628
+ 64 8701
+ 2392 8631
+ 8146 8703
= 8704 8163
= 8703 1
+ 8125 8306
+ 8124 8707
+ 2392 8308
+ 8147 8709
= 8710 8170
= 8709 1
+ 8125 8128
+ 8126 8713
+ 2392 8151
+ 8148 8715
= 8716 8177
spec 8201 8128 8202
refl 8714
law 8719
subst 8717 8713 8635 8718 8720
+ 2392 8177
+ 8148 8199
= 8722 8723
+ 7340 8
+ 7340 1
+ 5 8726
= 8725 8727
all 8728
spec 34 8125 1397
spec 8729 8126 8730
spec 8724 8128 8731
subst 8712 8714 8636 8721 8732
refl 8708
law 8734
subst 8711 8707 8636 8733 8735
+ 2392 8170
+ 8147 8199
= 8737 8738
spec 8729 8124 8730
spec 8739 8306 8740
subst 8706 8708 8637 8736 8741
refl 8702
law 8743
subst 8705 8701 8637 8742 8744
+ 2392 8163
+ 8146 8199
= 8746 8747
spec 8729 64 8730
spec 8748 8628 8749
subst 8700 8702 8638 8745 8750
refl 8696
law 8752
subst 8699 8695 8638 8751 8753
+ 8554 1
+ 17 8199
= 8755 8756
spec 7415 8125 7416
spec 8757 8629 8758
subst 8634 8696 8639 8754 8759
subst 8634 8639 8552 8694 8760
* 51 8187
* 8621 8187
+ 8762 8763
* 51 8554
* 8624 8554
+ 8765 8766
= 8767 1
+ 8187 8763
+ 8554 8766
= 8770 8755
= 8766 1
+ 8124 8128
+ 8507 8773
+ 8147 8151
+ 8509 8775
= 8776 1
+ 8126 8773
+ 64 8778
+ 8148 8775
+ 8146 8780
= 8781 8163
+ 8148 8170
+ 8147 8177
= 8783 8784
+ 8238 1
+ 5 8786
= 8241 8787
all 8788
spec 34 8126 1397
spec 8789 8124 8790
spec 8785 8128 8791
refl 8779
law 8793
subst 8782 8778 8628 8792 8794
spec 8512 8773 8513
subst 8777 8779 8629 8795 8796
* 548 8187
+ 8517 8798
* 5 8554
* 3674 8554
+ 8800 8801
= 8802 1
+ 8507 8798
+ 8509 8801
= 8805 8510
= 8801 1
* 548 5
* 548 8125
+ 8808 8809
* 3674 17
* 3674 2392
+ 8811 8812
= 8813 1
+ 8124 8809
+ 8147 8812
= 8816 8170
= 8812 1
* 112 8125
* 1 8819
* 127 2392
* 5 8821
= 8822 59
= 8821 1
* 662 112
* 2984 127
= 8826 2654
refl 8825
law 8828
subst 8827 662 8125 8526 8829
= 1 8826
* 2984 1
* 127 606
= 8832 8833
spec 3696 17 3697
spec 8834 112 8835
subst 8831 8825 8819 8836 8829
subst 8824 8825 8361 8830 8837
subst 8824 8361 8127 8372 8838
refl 8820
law 8840
subst 8823 8819 8127 8839 8841
spec 3677 8125 3679
subst 8818 8820 8128 8842 8843
refl 8815
law 8845
subst 8817 8809 8128 8844 8846
+ 1 8812
= 8813 8848
= 8811 1
* 1 148
* 5 146
= 8852 59
spec 3682 5 3683
refl 8851
law 8855
subst 8853 148 1056 8854 8856
spec 3677 5 3679
subst 8850 8851 8124 8857 8858
refl 8810
law 8860
subst 8849 8808 8124 8859 8861
subst 8814 8815 8773 8847 8862
* 3674 25
+ 8811 3675
= 8864 8865
* 17 225
* 8867 8
* 8867 5
* 8867 1
+ 8869 8870
= 8868 8871
all 8872
spec 74 548 1397
spec 8873 5 8874
spec 8866 8125 8875
subst 8807 8810 8773 8863 8876
refl 8804
law 8878
subst 8806 8798 8773 8877 8879
+ 1 8801
= 8802 8881
refl 8799
law 8883
subst 8882 8517 8507 8522 8884
subst 8803 8804 8774 8880 8885
* 8624 1
+ 59 3675
= 8887 8888
spec 79 548 7589
spec 8889 8187 8890
subst 8772 8799 8774 8886 8891
subst 8772 8774 8629 8797 8892
refl 8769
law 8894
subst 8771 8763 8629 8893 8895
+ 1 8766
= 8767 8897
= 8765 1
* 51 8125
+ 343 8900
* 51 2392
+ 4708 8902
= 8903 1
+ 5 8900
+ 17 8902
= 8906 25
spec 56 8125 1397
refl 8905
law 8909
subst 8907 8900 8125 8908 8910
+ 1 8902
= 8903 8912
spec 56 5 1397
refl 8901
law 8915
subst 8913 343 5 8914 8916
subst 8904 8905 8187 8911 8917
* 51 25
+ 4708 55
= 8919 8920
* 51 8
+ 343 55
= 8922 8923
all 8924
spec 74 51 1397
spec 8925 5 8926
spec 8921 8125 8927
subst 8899 8901 8187 8918 8928
refl 8764
law 8930
subst 8898 8762 8187 8929 8931
subst 8768 8769 8630 8896 8932
* 8625 1
+ 55 8887
= 8934 8935
spec 7678 8621 7679
spec 8936 8187 8937
subst 8627 8764 8630 8933 8938
subst 8627 8630 8552 8761 8939
* 8622 752
* 8625 8120
= 8942 8934
refl 8941
law 8944
subst 8943 752 8187 8530 8945
* 1 8120
= 8121 8947
= 883 1
+ 8621 51
+ 8624 51
= 8951 1
+ 51 548
+ 1 8953
+ 5 415
+ 51 8
= 8955 8956
spec 34 1 1397
spec 33 51 8958
spec 8957 548 8959
+ 548 51
+ 1 8961
+ 3674 51
+ 5 8963
= 8964 8
+ 3674 1
+ 1 3674
= 8966 8967
spec 15 548 1397
spec 8968 51 8969
refl 8962
law 8971
subst 8965 8961 8953 8970 8972
+ 8624 1
+ 5 8966
= 8974 8975
spec 22 548 7458
spec 8976 51 8977
subst 8952 8962 8954 8973 8978
subst 8952 8954 8622 8960 8979
s 8621
= 1 8951
+ 8621 0
s 8983
+ 8624 0
s 8985
= 8986 193
add0 8621
law 8988
refl 8984
law 8990
subst 8987 8983 8621 8989 8991
addS 8621 0
law 8993
subst 8952 8984 8981 8992 8994
refl 8950
law 8996
subst 8982 8950 8981 8995 8997
= 883 193
= 231 1
* 2839 1
* 3776 5
= 9002 1
+ 55 606
+ 343 3659
= 9005 1
+ 1 606
+ 5 3659
= 9008 8
refl 9007
law 9010
subst 9009 606 548 3684 9011
+ 1 3659
= 9005 9013
refl 9004
law 9015
subst 9014 55 1 2428 9016
subst 9006 9007 8621 9012 9017
* 3776 1
+ 55 3664
= 9019 9020
spec 7678 112 7679
spec 9021 1 9022
subst 9003 9004 8621 9018 9023
= 231 64
refl 251
law 9026
subst 9025 246 2839 8500 9027
subst 9000 9001 8621 9024 9028
refl 751
law 9030
subst 8999 251 8621 9029 9031
subst 8949 8981 8950 8998 9032
subst 8949 8950 8622 8980 9033
refl 753
law 9035
subst 8948 751 8622 9034 9036
subst 8620 8941 8623 8946 9037
subst 8620 8623 8552 8940 9038
refl 754
law 9040
subst 8619 753 8552 9039 9041
subst 8123 8553 8134 8618 9042
subst 8123 8134 758 8548 9043
gen 9044
gen 9045
gen 9046
gen 9047
mp 763 8119 9048
intro 9049
imp 732 6849
all 9051
imp 9052 89
all 9053
imp 9054 89
imp 204 9055
all 9056
spec 9056 1 1397
spec 92 1 1397
mp 92 9058 9059
intro 9060
imp 263 6849
all 9062
imp 9063 89
all 9064
imp 9065 89
imp 219 9066
imp 9056 9067
all 9068
= 7 0
imp 9070 89
all 9071
imp 9072 89
imp 9073 741
all 9074
imp 9075 89
all 9076
imp 9077 89
imp 97 9078
ind 9056
* 6 112
s 9081
* 9082 1
* 279 0
s 9084
= 9083 9085
imp 9086 89
all 9087
imp 9088 89
imp 9073 9089
all 9090
spec 9076 0 1397
spec 181 1 1397
imp 97 186
imp 361 9094
= 386 17
imp 9096 89
all 9097
imp 9098 89
imp 108 4240
imp 9099 9100
all 9101
spec 125 193 1397
spec 9102 0 9103
spec 9095 1 9104
mp 9073 9105 1397
spec 97 1 1397
mp 97 9106 9107
mp 180 9093 9108
intro 9109
dne 9110
intro 9111
gen 9112
mp 9091 9092 9113
intro 9114
intro 9115
mp 9079 9080 9116
spec 6781 5 6782
mp 102 9118 6784
mp 219 9119 1397
mp 204 1397 9120
= 7 223
imp 9122 89
all 9123
imp 9124 89
* 6257 17
s 9126
= 6859 9127
imp 9128 89
all 9129
imp 9130 89
imp 9125 9131
all 9132
imp 9133 89
all 9134
imp 9135 89
* 693 5
= 9137 7077
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
= 113 112
imp 9144 89
all 9145
imp 9146 89
* 807 5
= 9148 7089
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 6840 9155
imp 7015 9156
imp 6255 9157
imp 6248 9158
imp 5837 6305
imp 597 9160
all 9161
* 902 5
s 7115
= 9163 9164
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 219 9171
imp 6386 9172
imp 9162 9173
imp 6301 9174
all 9175
= 415 449
imp 9177 89
all 9178
imp 9179 89
= 59 501
imp 9181 89
all 9182
imp 9183 89
imp 677 9184
imp 597 9185
all 9186
* 934 5
* 5524 1
s 9189
= 9188 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 219 9197
imp 688 9198
imp 9187 9199
imp 9180 9200
all 9201
all 9202
spec 709 112 1397
spec 9203 17 9204
spec 9176 17 9205
spec 9159 5 9206
mp 673 9207 1397
mp 684 9208 1397
spec 92 17 1397
mp 9147 9209 9210
mp 956 9211 1397
= 7 226
imp 9213 89
all 9214
imp 9215 89
* 7220 17
s 9217
= 7252 9218
imp 9219 89
all 9220
imp 9221 89
imp 9216 9222
all 9223
imp 9224 89
all 9225
imp 9226 89
= 7 444
imp 9228 89
all 9229
imp 9230 89
* 6530 1
* 6561 17
s 9233
= 9232 9234
imp 9235 89
all 9236
imp 9237 89
imp 9231 9238
all 9239
imp 9240 89
all 9241
imp 9242 89
* 127 9218
+ 9244 17
* 7220 9245
s 9246
= 7252 9247
imp 9248 89
all 9249
imp 9250 89
imp 9216 9251
all 9252
* 17 7077
+ 9254 1
spec 9241 9255 1397
* 934 1
= 9257 5
imp 9258 89
all 9259
imp 9260 89
s 7330
* 6913 9262
* 112 9262
+ 9264 5
* 6257 9265
s 9266
= 1 9247
* 7220 1
s 9269
* 127 9270
+ 9271 1
* 7220 9272
s 9273
* 7222 9270
= 9274 9275
* 6561 1
s 9277
* 5 9278
+ 9279 1
* 6561 9280
s 9281
* 6561 5
s 9283
* 9284 9278
= 9282 9285
all 9286
spec 720 6257 1397
spec 9287 112 9288
spec 9276 5 9289
refl 9267
law 9291
subst 9268 9267 9263 9290 9292
= 1 127
imp 9294 89
* 7222 9218
= 7252 9296
imp 9297 89
all 9298
imp 9299 89
* 6561 225
s 9301
= 9257 9302
imp 9303 89
all 9304
imp 9305 89
* 9302 5
= 9257 9307
imp 9308 89
all 9309
imp 9310 89
imp 9306 9311
= 7172 17
imp 9313 89
all 9314
imp 9315 89
= 7172 69
imp 9317 89
all 9318
imp 9319 89
imp 9316 9320
all 9321
* 193 362
s 9323
spec 617 9324 1397
spec 9322 6913 9325
spec 9312 9262 9326
= 7 225
imp 9328 89
all 9329
imp 9330 89
= 9232 9302
imp 9332 89
all 9333
imp 9334 89
imp 7249 9335
spec 9336 1 1397
spec 210 1 1397
spec 209 127 9338
spec 620 1 1397
spec 619 127 9340
mp 9216 9341 1397
mp 5675 9339 9342
mp 9295 9343 1397
mp 9331 9337 9344
mp 7256 9327 9345
mp 9300 1397 9346
intro 9347
* 6561 112
s 9349
* 9302 9350
= 9232 9351
imp 9352 89
all 9353
imp 9354 89
subst 1699 1 127 1397 1922
* 444 501
s 9357
* 9358 1
= 9359 5
imp 9360 89
all 9361
imp 9362 89
* 9262 6913
= 1 9296
* 7222 1
* 1 7222
= 9366 9367
spec 66 6913 1397
spec 9368 9262 9369
refl 9263
law 9371
subst 9365 9263 9364 9370 9372
* 5494 1
= 9374 9218
imp 9375 89
all 9376
imp 9377 89
= 9359 9350
imp 9379 89
all 9380
imp 9381 89
* 9350 5
= 9359 9383
imp 9384 89
all 9385
imp 9386 89
imp 9382 9387
* 1020 939
s 9389
* 9390 1
= 9391 17
imp 9392 89
all 9393
imp 9394 89
= 9391 69
imp 9396 89
all 9397
imp 9398 89
imp 9395 9399
all 9400
spec 617 5465 1397
spec 9401 9262 9402
spec 9388 6913 9403
* 5465 17
= 9405 9262
spec 9376 17 1397
mp 9406 9407 1397
intro 9408
mp 9378 9404 9409
subst 9363 9364 9263 9373 9410
subst 9355 127 1 9356 9411
mp 9300 1397 9412
intro 9413
mp 9295 9348 9414
intro 9415
dne 9416
subst 9261 9263 9267 9293 9417
intro 9418
gen 9419
mp 9253 9256 9420
intro 9421
mp 9243 1397 9422
intro 9423
gen 9424
mp 9140 1397 9425
intro 9426
dne 9427
mp 9227 1397 9428
intro 9429
gen 9430
mp 9143 9212 9431
intro 9432
dne 9433
mp 9136 1397 9434
intro 9435
gen 9436
mp 9054 9121 9437
intro 9438
dne 9439
intro 9440
intro 9441
gen 9442
mp 9069 9117 9443
mp 9057 9061 9444
intro 9445
intro 9446
gen 9447
gen 9448
mp 750 9050 9449
intro 9450
s 148
* 17 9452
+ 9453 5
* 112 9454
s 9455
= 9456 1
* 5 1398
* 1 9458
* 1 17
+ 9460 8146
+ 9459 9461
+ 51 9462
s 662
* 9464 9452
= 1 9465
= 9465 1
+ 51 8146
+ 51 9460
* 9468 9469
+ 51 8125
+ 51 1056
* 9471 9472
= 9473 1
+ 9459 8146
+ 9469 9475
* 5 8127
+ 9477 8125
+ 9472 9478
= 9479 1
+ 9460 9475
+ 51 9481
+ 1056 9478
+ 51 9483
= 9484 415
+ 9477 1
+ 1056 9486
+ 1056 1
+ 9477 9488
= 9487 9489
+ 2832 8
+ 2832 1
+ 5 9492
= 9491 9493
all 9494
spec 34 9460 1397
spec 9495 9459 9496
spec 9490 8146 9497
refl 9482
law 9499
subst 9485 9481 9462 9498 9500
+ 9472 1
+ 51 9488
= 9502 9503
+ 7674 1
= 9505 8956
all 9506
spec 23 51 1397
spec 9507 9460 9508
spec 9504 9475 9509
subst 9480 9482 9463 9501 9510
* 51 9469
* 8146 9469
+ 9512 9513
* 51 9472
* 8125 9472
+ 9515 9516
= 9517 1
+ 9469 9513
+ 9472 9516
= 9520 9502
= 9516 1
+ 8146 9459
+ 8125 1
+ 1 8125
= 9524 9525
spec 15 8146 1397
spec 9526 9459 9527
* 8146 9460
+ 8430 9529
* 8125 51
* 8125 1056
+ 9531 9532
= 9533 1
+ 8146 9529
+ 8125 9532
= 9536 9524
= 9532 1
* 1 1398
* 5 9539
* 5 1259
* 17 9541
= 9542 1
* 64 1398
spec 8439 1398 8440
* 59 1398
* 69 1259
* 1 1259
= 9547 9548
= 70 9460
spec 66 5 1397
spec 9550 1 9551
refl 9546
law 9553
subst 9549 59 64 9552 9554
= 1 9547
* 148 1
* 112 59
= 9557 9558
all 9559
spec 86 5 1397
spec 9560 1 9561
spec 84 1398 9562
subst 9556 9546 9540 9563 9554
subst 9543 9546 9544 9555 9564
subst 9543 9544 9459 9545 9565
* 17 9460
* 5 9567
* 112 1056
* 17 9569
= 9570 70
= 9569 1
* 9460 17
* 1056 1
* 5 606
= 9574 9575
spec 85 17 3678
spec 9576 17 9577
* 70 17
* 148 112
= 9580 548
= 606 548
spec 66 17 1397
spec 9582 1 9583
refl 9579
law 9585
subst 9581 70 9460 9584 9586
= 1 9580
spec 8369 1 8370
spec 9559 17 9589
subst 9588 9579 9567 9590 9586
subst 9572 9579 9573 9587 9591
subst 9572 9573 9539 9578 9592
refl 9568
law 9594
subst 9571 9567 9539 9593 9595
* 17 606
= 8457 9597
spec 9560 17 9561
spec 9598 9460 9599
subst 9538 9568 9540 9596 9600
subst 9538 9540 9459 9566 9601
refl 9535
law 9603
subst 9537 9529 9459 9602 9604
+ 1 9532
= 9533 9606
spec 53 8146 1397
refl 9530
law 9609
subst 9607 8430 8146 9608 9610
subst 9534 9535 9523 9605 9611
* 8125 415
+ 9531 8457
= 9613 9614
* 2392 8
* 2392 5
+ 9617 8366
= 9616 9618
all 9619
spec 74 8146 1397
spec 9620 51 9621
spec 9615 9460 9622
subst 9522 9530 9523 9612 9623
subst 9522 9523 9475 9528 9624
refl 9519
law 9626
subst 9521 9513 9475 9625 9627
+ 1 9516
= 9517 9629
= 9515 1
* 51 9460
+ 4095 9632
* 51 1056
+ 4095 9634
= 9635 1
+ 51 9632
+ 51 9634
= 9638 415
spec 56 9460 1397
refl 9637
law 9641
subst 9639 9632 9460 9640 9642
+ 1 9634
= 9635 9644
refl 9633
law 9646
subst 9645 4095 51 4177 9647
subst 9636 9637 9469 9643 9648
* 51 415
+ 4095 55
= 9650 9651
spec 8925 51 8926
spec 9652 9460 9653
subst 9631 9633 9469 9649 9654
refl 9514
law 9656
subst 9630 9512 9469 9655 9657
subst 9518 9519 9476 9628 9658
* 9471 1
+ 55 8457
= 9660 9661
spec 7678 8146 7679
spec 9662 9469 9663
subst 9474 9514 9476 9659 9664
subst 9474 9476 9463 9511 9665
* 9468 711
* 9471 9452
= 9668 9660
= 9452 1
+ 9460 51
+ 1 1056
= 9488 9672
spec 15 9460 1397
spec 9673 51 9674
s 9460
+ 1056 51
= 1 9677
= 9677 1
+ 9460 0
s 9680
+ 1056 0
s 9682
= 9683 193
add0 9460
law 9685
refl 9681
law 9687
subst 9684 9680 9460 9686 9688
addS 9460 0
law 9690
subst 9679 9681 9676 9689 9691
refl 9671
law 9693
subst 9678 9671 9676 9692 9694
= 9452 193
refl 711
law 9697
subst 9696 70 9460 9584 9698
subst 9670 9676 9671 9695 9699
subst 9670 9671 9469 9675 9700
refl 9667
law 9702
subst 9669 711 9469 9701 9703
* 1 9452
= 9465 9705
= 9464 1
+ 8146 51
spec 9526 51 9527
s 8146
+ 8125 51
= 1 9711
= 9711 1
+ 8146 0
s 9714
+ 8125 0
s 9716
= 9717 193
add0 8146
law 9719
refl 9715
law 9721
subst 9718 9714 8146 9720 9722
addS 8146 0
law 9724
subst 9713 9715 9710 9723 9725
refl 9708
law 9727
subst 9712 9708 9710 9726 9728
= 9464 193
spec 9582 5 9583
refl 716
law 9732
subst 9730 69 8146 9731 9733
subst 9707 9710 9708 9729 9734
subst 9707 9708 9468 9709 9735
refl 717
law 9737
subst 9706 716 9468 9736 9738
subst 9467 9667 9470 9704 9739
subst 9467 9470 9463 9666 9740
subst 9466 717 9463 9741 9738
+ 9462 51
+ 1056 8125
+ 9477 9744
+ 9745 51
= 9746 1
+ 51 9461
+ 9459 9748
+ 9477 415
+ 51 9486
= 9750 9751
* 17 8150
+ 9753 8
+ 9753 1
+ 5 9755
= 9754 9756
all 9757
spec 34 9459 1397
spec 9758 51 9759
spec 9752 9461 9760
+ 9461 51
+ 9459 9762
+ 9744 51
+ 9477 9764
= 9765 9486
= 9764 1
+ 9460 9468
+ 1056 415
= 9769 9503
spec 9495 51 9496
spec 9770 8146 9771
+ 9460 9708
+ 1056 9711
= 9774 9488
refl 9773
law 9776
subst 9775 9708 9468 9709 9777
+ 9744 1
+ 1056 9524
= 9779 9780
+ 2832 5
+ 9782 1
= 9783 9491
all 9784
spec 23 9460 1397
spec 9785 8146 9786
spec 9781 51 9787
subst 9767 9773 9768 9778 9788
subst 9767 9768 9748 9772 9789
refl 9763
law 9791
subst 9766 9762 9748 9790 9792
+ 9745 1
+ 9477 9779
= 9794 9795
+ 9753 5
+ 9797 1
= 9798 9754
all 9799
spec 23 9459 1397
spec 9800 9461 9801
spec 9796 51 9802
subst 9747 9763 9749 9793 9803
subst 9747 9749 9463 9761 9804
s 9462
= 1 9746
+ 9462 0
s 9808
+ 9745 0
s 9810
= 9811 193
add0 9462
law 9813
refl 9809
law 9815
subst 9812 9808 9462 9814 9816
addS 9462 0
law 9818
subst 9747 9809 9806 9817 9819
refl 9743
law 9821
subst 9807 9743 9806 9820 9822
= 9456 193
= 9455 1
* 1 8146
+ 9826 5
+ 1 9827
* 17 9828
* 5 8125
+ 9830 17
+ 5 9831
* 112 9832
= 9833 1
* 17 9827
+ 70 9835
* 112 9831
+ 148 9837
= 9838 1
+ 9460 9835
+ 1056 9837
= 9841 9488
= 9837 1
* 17 9826
+ 9844 69
* 112 9830
+ 9846 662
= 9847 1
+ 9459 69
+ 9477 662
= 9850 9486
refl 9849
law 9852
subst 9851 69 8146 9731 9853
+ 1 662
= 9847 9855
= 9846 1
* 17 8146
* 1 9858
* 5 8819
= 9860 59
= 8819 1
* 8146 17
spec 9598 17 9599
* 69 17
= 8825 548
refl 9865
law 9867
subst 9866 69 8146 9731 9868
= 1 8825
* 662 1
* 112 70
= 9871 9872
spec 8369 5 8370
spec 9873 17 9874
subst 9870 9865 9858 9875 9868
subst 9862 9865 9863 9869 9876
subst 9862 9863 9458 9864 9877
refl 9859
law 9879
subst 9861 9858 9458 9878 9880
* 9460 8146
spec 9576 8146 9577
* 70 8146
* 148 8125
= 9885 8126
refl 9884
law 9887
subst 9886 70 9460 9584 9888
= 1 9885
spec 9559 8146 9589
subst 9890 9884 9844 9891 9888
subst 9857 9884 9882 9889 9892
subst 9857 9882 9859 9883 9893
subst 9857 9859 9459 9881 9894
refl 9845
law 9896
subst 9856 9844 9459 9895 9897
subst 9848 9849 9475 9854 9898
+ 9830 1
* 112 9900
+ 9846 606
= 9901 9902
spec 8339 9826 8340
spec 9903 5 9904
subst 9843 9845 9475 9899 9905
refl 9840
law 9907
subst 9842 9835 9475 9906 9908
+ 1 9837
= 9838 9910
refl 9836
law 9912
subst 9911 70 9460 9584 9913
subst 9839 9840 9481 9909 9914
spec 8339 1 8340
spec 7526 9827 9916
subst 9834 9836 9481 9915 9917
subst 9834 9481 9462 9498 9918
= 9455 606
= 9454 1
+ 9827 1
+ 9831 5
= 9923 1
+ 9826 13
+ 9830 8
+ 5 9900
= 9926 9927
* 17 2392
+ 9929 8
+ 9929 1
+ 5 9931
= 9930 9932
all 9933
spec 34 9826 1397
spec 9934 1 9935
spec 9928 5 9936
+ 9826 8
+ 9830 18
= 9939 9900
refl 9938
law 9941
subst 9940 8 13 7716 9942
+ 9831 1
+ 9830 25
= 9944 9945
+ 9929 5
+ 9947 1
= 9948 9930
all 9949
spec 23 9826 1397
spec 9950 5 9951
spec 9946 1 9952
subst 9924 9938 9925 9943 9953
subst 9924 9925 9828 9937 9954
= 9454 13
= 9453 1
* 5 9469
* 17 9472
= 9959 1
+ 5 9826
spec 6818 9826 6819
* 5 9460
+ 7510 9963
* 17 1056
+ 7513 9965
= 9966 1
+ 5 9963
+ 17 9965
= 9969 25
= 9965 1
* 64 17
spec 8439 17 8440
* 59 17
* 69 112
= 9975 548
refl 9974
law 9977
subst 9976 59 64 9552 9978
= 1 9975
spec 84 17 9562
subst 9980 9974 9963 9981 9978
subst 9971 9974 9972 9979 9982
subst 9971 9972 9826 9973 9983
refl 9968
law 9985
subst 9970 9963 9826 9984 9986
+ 1 9965
= 9966 9988
refl 9964
law 9990
subst 9989 7510 5 3480 9991
subst 9967 9968 9961 9987 9992
spec 7542 9460 7543
subst 9960 9964 9961 9993 9994
subst 9960 9961 9827 9962 9995
= 9453 70
refl 712
law 9998
subst 9997 711 9469 9701 9999
subst 9957 9958 9827 9996 10000
refl 713
law 10002
subst 9956 712 9827 10001 10003
subst 9921 9922 9828 9955 10004
refl 714
law 10006
subst 9920 713 9828 10005 10007
subst 9825 9829 9462 9919 10008
refl 715
law 10010
subst 9824 714 9462 10009 10011
subst 9457 9806 9743 9823 10012
subst 9457 9743 9463 9805 10013
subst 9457 9463 717 9742 10014
gen 10015
gen 10016
gen 10017
mp 721 9451 10018
intro 10019
* 4811 5
* 5465 1
s 10022
= 10021 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
= 58 225
imp 10031 89
all 10032
spec 6254 193 1397
spec 419 1 1397
mp 419 10034 10035
= 113 127
imp 10037 89
all 10038
imp 10039 89
imp 853 186
imp 6128 10041
spec 9102 17 9103
spec 10042 112 10043
+ 193 5
= 10045 17
spec 730 5 1397
+ 6 17
= 10048 1
+ 51 13
+ 168 5
= 1 10051
= 10051 1
+ 2837 5
= 10054 1
+ 51 18
= 10056 415
refl 8956
law 10058
subst 10057 8 13 7716 10059
+ 2837 1
+ 51 25
= 10061 10062
spec 9507 5 9508
spec 10063 1 10064
subst 10055 8956 10050 10060 10065
= 10051 13
= 168 1
+ 5 51
spec 6818 51 6819
= 1 2886
= 2886 1
+ 5 0
s 10073
= 2895 193
add0 5
law 10076
refl 10074
law 10078
subst 10075 10073 5 10077 10079
addS 5 0
law 10081
subst 10072 10074 6 10080 10082
refl 10069
law 10084
subst 10071 10069 6 10083 10085
subst 10068 10069 7674 10070 10086
refl 7
law 10088
subst 10067 6 7674 10087 10089
subst 10053 9505 10050 10066 10090
subst 10052 7 10050 10091 10089
+ 415 5
spec 9507 1 9508
spec 9506 5 10094
= 10048 42
= 6 1
spec 15 1 1397
spec 14 51 10098
= 1 10069
= 10069 1
s 4186
= 10074 193
add0 1
law 10104
refl 10102
law 10106
subst 10103 4186 1 10105 10107
addS 1 0
law 10109
subst 10101 10102 193 10108 10110
refl 4204
law 10112
subst 10100 4204 193 10111 10113
subst 10097 4204 415 10099 10114
refl 10045
law 10116
subst 10096 193 415 10115 10117
subst 10049 10093 10050 10095 10118
subst 10049 10050 7 10092 10119
subst 10049 7 17 1397 10120
mp 10046 10047 10121
intro 10122
mp 732 10044 10123
mp 10040 10124 1397
mp 6840 10036 10125
* 6408 5
s 9374
= 10127 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
* 4811 1
* 4810 4810
* 4810 10137
s 10138
= 10136 10139
imp 10140 89
all 10141
= 415 4810
imp 10143 89
all 10144
imp 10145 89
spec 660 689 1397
= 415 231
imp 10148 89
all 10149
imp 10150 89
imp 597 10151
imp 7023 10152
spec 604 168 1397
spec 10153 225 10154
mp 7019 10155 7054
mp 6301 10156 1397
mp 10146 10147 10157
* 226 501
s 10159
* 10160 5
s 9359
= 10161 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
* 223 17
* 223 6407
* 10170 10171
+ 10172 5
* 6408 10173
= 10174 10128
imp 10175 89
all 10176
imp 10177 89
* 246 4810
* 1365 10179
+ 10180 1
spec 10167 10181 1397
* 4811 10181
* 5465 10180
s 10184
= 10183 10185
spec 10176 10180 1397
= 10174 1
* 4811 10180
+ 10189 10136
* 6408 10172
+ 10191 10127
= 10192 1
+ 10189 10139
* 6407 6407
* 6407 10195
s 10196
+ 10191 10197
= 10198 1
* 806 10180
s 10200
+ 10189 10201
* 5378 10172
s 10203
+ 10191 10204
= 10205 1
+ 4811 806
* 10207 10180
s 10208
+ 6408 5378
* 10210 10172
s 10211
* 1 10172
s 10213
= 10212 10214
= 1 5494
= 5494 1
+ 246 168
* 10218 362
s 10219
+ 223 246
* 10221 449
s 10222
= 10223 1
+ 4810 806
s 10225
= 1 10210
+ 6408 1
+ 6407 1
s 10229
= 10228 10230
spec 11 4810 1397
spec 10231 806 10232
refl 10207
law 10234
subst 10227 10207 10226 10233 10235
= 10223 193
* 10221 1
+ 234 251
= 10238 10239
+ 226 5
* 10241 1
* 226 1
+ 10243 59
= 10242 10244
all 10245
spec 80 246 1397
spec 10246 168 10247
spec 10240 362 10248
refl 10220
law 10250
subst 10237 10219 10225 10249 10251
subst 10224 10226 10207 10236 10252
s 3570
= 5494 10254
+ 246 17
s 10256
= 1 10221
addS 246 17
law 10259
refl 10218
law 10261
subst 10258 10218 10257 10260 10262
= 226 193
+ 223 112
= 1 10265
refl 10256
law 10267
subst 10266 10256 127 1397 10268
refl 223
law 10270
subst 10264 127 10256 10269 10271
subst 7685 10257 10218 10263 10272
refl 5465
law 10274
subst 10255 223 10218 10273 10275
subst 10217 10220 10207 10253 10276
subst 10216 5465 10207 10277 10275
refl 10209
law 10279
subst 10215 10207 5465 10278 10280
+ 10189 10200
s 10282
+ 10191 10203
s 10284
= 10285 193
= 1 10211
* 10210 1
* 6408 1
* 5378 1
+ 10289 10290
= 10288 10291
+ 10160 5
* 10293 1
* 10160 1
+ 10295 59
= 10294 10296
all 10297
spec 80 4811 1397
spec 10298 806 10299
spec 10292 10180 10300
refl 10208
law 10302
subst 10287 10208 10282 10301 10303
refl 10283
law 10305
subst 10286 10282 10208 10304 10306
addS 10189 10200
law 10308
subst 10206 10283 10209 10307 10309
subst 10206 10209 10185 10281 10310
+ 10191 193
= 10198 10312
= 1 10203
= 10203 1
* 168 1365
* 362 10179
* 10316 10317
* 449 10171
* 1 10319
= 10320 10196
* 246 10170
= 1 10322
= 10322 1
* 168 5
* 246 10325
* 246 17
* 223 10327
= 10328 234
refl 10326
law 10330
subst 10329 10325 362 1397 10331
+ 9830 1056
+ 8146 10333
+ 5 10334
= 1 10328
= 10328 1
+ 5 8146
* 2839 10338
* 3776 8129
= 10340 1
+ 10338 10333
+ 8129 1
+ 17 9524
= 10343 10344
spec 7415 8146 7416
spec 10345 10333 10346
* 51 10338
* 112 10338
+ 10348 10349
* 51 8129
* 127 8129
+ 10351 10352
= 10353 1
+ 10338 10349
+ 8129 10352
= 10356 10343
= 10352 1
+ 1056 9830
+ 1 2832
= 9492 10360
spec 15 1056 1397
spec 10361 9830 10362
* 112 8146
+ 148 10364
* 127 8125
+ 146 10366
= 10367 1
+ 1056 10364
+ 2832 10366
= 10370 9492
= 10366 1
* 5 662
* 17 2984
= 10374 70
refl 10373
law 10376
subst 10375 662 8125 8526 10377
* 1056 17
* 2832 1
* 17 3664
= 10380 10381
spec 9560 112 9561
spec 10382 17 10383
* 148 17
* 146 112
= 10386 548
refl 10385
law 10388
subst 10387 148 1056 8854 10389
= 1 10386
* 146 1
* 127 70
= 10392 10393
spec 3696 5 3697
spec 10394 17 10395
subst 10391 10385 10364 10396 10389
subst 10372 10385 10379 10390 10397
subst 10372 10379 10373 10384 10398
subst 10372 10373 9830 10378 10399
refl 10369
law 10401
subst 10371 10364 9830 10400 10402
+ 1 10366
= 10367 10404
refl 10365
law 10406
subst 10405 148 1056 8854 10407
subst 10368 10369 10359 10403 10408
* 127 25
+ 146 3664
= 10410 10411
* 225 8
+ 3692 2856
= 10413 10414
all 10415
spec 74 112 1397
spec 10416 5 10417
spec 10412 8146 10418
subst 10358 10365 10359 10409 10419
subst 10358 10359 10333 10363 10420
refl 10355
law 10422
subst 10357 10349 10333 10421 10423
+ 1 10352
= 10353 10425
= 10351 1
* 51 8146
+ 343 10428
+ 4708 8900
= 10430 1
+ 5 10428
+ 17 8900
= 10433 25
spec 56 8146 1397
refl 10432
law 10436
subst 10434 10428 8146 10435 10437
+ 1 8900
= 10430 10439
refl 10429
law 10441
subst 10440 343 5 8914 10442
subst 10431 10432 10338 10438 10443
spec 8921 8146 8927
subst 10427 10429 10338 10444 10445
refl 10350
law 10447
subst 10426 10348 10338 10446 10448
subst 10354 10355 10342 10424 10449
spec 9021 10338 9022
subst 10341 10350 10342 10450 10451
subst 10341 10342 10335 10347 10452
* 2839 10325
* 3776 10327
= 10455 9019
= 10327 1
* 2837 5
* 2839 17
= 10459 1
+ 343 69
+ 4708 662
= 10462 1
+ 5 69
+ 17 662
= 10465 25
refl 10464
law 10467
subst 10466 69 8146 9731 10468
= 10462 9855
refl 10461
law 10471
subst 10470 343 5 8914 10472
subst 10463 10464 10338 10469 10473
= 9001 9004
spec 7678 17 7679
spec 10475 5 10476
subst 10460 10461 10338 10474 10477
= 10327 9460
refl 10325
law 10480
subst 10479 168 2837 2910 10481
subst 10457 10458 10338 10478 10482
refl 10454
law 10484
subst 10456 10325 10338 10483 10485
* 1 10327
= 10328 10487
subst 10488 246 2839 8500 10331
subst 10337 10454 10339 10486 10489
subst 10337 10339 10335 10453 10490
subst 10336 10326 10335 10491 10331
+ 5 1056
* 2837 10493
+ 17 2832
* 2839 10495
= 10496 1
+ 8146 9830
+ 10493 10498
+ 8125 9929
+ 10495 10500
= 10501 1
+ 1056 10498
+ 5 10503
+ 2832 10500
+ 17 10505
= 10506 25
= 10505 1
+ 8146 10359
+ 2832 9929
+ 8125 10510
= 10511 9524
refl 10509
law 10513
subst 10512 10359 10333 10363 10514
+ 2832 9524
+ 8125 9492
= 10516 10517
+ 989 8
+ 989 1
+ 5 10520
= 10519 10521
all 10522
spec 34 1056 1397
spec 10523 8146 10524
spec 10518 9830 10525
subst 10508 10509 10334 10515 10526
refl 10504
law 10528
subst 10507 10503 10334 10527 10529
+ 10495 1
+ 17 9492
= 10531 10532
spec 7415 1056 7416
spec 10533 10498 10534
subst 10502 10504 10335 10530 10535
* 51 10493
* 17 10493
+ 10537 10538
* 51 10495
* 112 10495
+ 10540 10541
= 10542 1
+ 10493 10538
+ 10495 10541
= 10545 10531
= 10541 1
+ 69 9965
* 112 2832
+ 662 10549
= 10550 1
+ 8146 9965
+ 8125 10549
= 10553 9524
= 10549 1
* 8146 112
spec 9598 112 9599
* 662 127
= 10558 2654
refl 9975
law 10560
subst 10559 69 8146 9731 10561
= 1 10558
spec 9873 112 9874
subst 10563 9975 9965 10564 10561
subst 10555 9975 10556 10562 10565
subst 10555 10556 9830 10557 10566
refl 10552
law 10568
subst 10554 9965 9830 10567 10569
+ 1 10549
= 10550 10571
refl 10548
law 10573
subst 10572 69 8146 9731 10574
subst 10551 10552 10498 10570 10575
* 112 25
+ 662 606
= 10577 10578
spec 8339 5 8340
spec 10579 1056 10580
subst 10547 10548 10498 10576 10581
refl 10544
law 10583
subst 10546 10538 10498 10582 10584
+ 1 10541
= 10542 10586
= 10540 1
+ 343 9634
* 51 2832
+ 4708 10590
= 10591 1
+ 5 9634
+ 17 10590
= 10594 25
spec 56 1056 1397
refl 10593
law 10597
subst 10595 9634 1056 10596 10598
+ 1 10590
= 10591 10600
refl 10589
law 10602
subst 10601 343 5 8914 10603
subst 10592 10593 10493 10599 10604
spec 8921 1056 8927
subst 10588 10589 10493 10605 10606
refl 10539
law 10608
subst 10587 10537 10493 10607 10609
subst 10543 10544 10499 10585 10610
spec 10475 10493 10476
subst 10497 10539 10499 10611 10612
subst 10497 10499 10335 10536 10613
* 2837 1365
* 2839 10170
= 10616 9001
= 10170 1
* 2839 5
* 3776 17
= 10620 1
+ 343 148
+ 4708 146
= 10623 1
+ 5 148
+ 17 146
= 10626 25
refl 10625
law 10628
subst 10627 148 1056 8854 10629
+ 1 146
= 10623 10631
refl 10622
law 10633
subst 10632 343 5 8914 10634
subst 10624 10625 10493 10630 10635
spec 9021 5 9022
subst 10621 10622 10493 10636 10637
= 10170 9460
refl 1365
law 10640
subst 10639 246 2839 8500 10641
subst 10618 10619 10493 10638 10642
refl 10615
law 10644
subst 10617 1365 10493 10643 10645
* 1 10170
= 10322 10647
refl 10316
law 10649
subst 10648 168 2837 2910 10650
subst 10324 10615 10494 10646 10651
subst 10324 10494 10335 10614 10652
subst 10324 10335 10326 10492 10653
subst 10324 10326 4810 10332 10654
subst 10323 10316 4810 10655 10650
* 6407 1
= 10657 10196
= 1 10319
= 10319 1
* 362 246
* 10661 4810
* 449 223
* 10663 6407
* 1 6407
= 10664 10665
* 449 1
= 10667 3570
spec 66 362 1397
spec 10668 246 10669
refl 10662
law 10671
subst 10666 10661 4810 10670 10672
= 1 10664
* 10663 1
* 449 234
= 10675 10676
* 501 5
* 10678 1
* 501 59
= 10679 10680
all 10681
spec 86 362 1397
spec 10682 246 10683
spec 10677 4810 10684
subst 10674 10662 10317 10685 10672
subst 10660 10662 10137 10673 10686
refl 10317
law 10688
subst 10659 10317 10137 10687 10689
refl 10138
law 10691
subst 10658 10137 10317 10690 10692
subst 10321 4810 10316 10656 10693
* 10170 1
* 5378 10695
* 10322 10667
= 10696 10697
* 5424 59
* 501 1
* 231 10700
= 10699 10701
all 10702
* 226 17
* 10704 59
* 521 70
= 10705 10706
all 10707
all 10708
spec 668 168 1397
spec 10709 362 10710
spec 10703 1365 10711
spec 10698 10179 10712
subst 10315 10318 10138 10694 10713
refl 10200
law 10715
subst 10314 10200 10138 10714 10716
refl 10194
law 10718
subst 10313 10138 10200 10717 10719
subst 10199 10202 10185 10311 10720
+ 10191 1
= 10192 10722
refl 10190
law 10724
subst 10723 10136 10139 1397 10725
subst 10193 10194 10185 10721 10726
+ 10172 1
* 6408 10728
+ 10191 10289
= 10729 10730
* 10160 8
+ 10161 10295
= 10732 10733
all 10734
spec 74 4811 1397
spec 10735 10180 10736
spec 10731 1 10737
subst 10188 10190 10185 10727 10738
mp 10186 10187 10739
intro 10740
mp 10178 10182 10741
intro 10742
mp 10169 1397 10743
intro 10744
gen 10745
mp 10142 10158 10746
intro 10747
dne 10748
mp 10135 1397 10749
intro 10750
gen 10751
mp 10033 10126 10752
intro 10753
dne 10754
mp 10030 1397 10755
intro 10756
gen 10757
mp 218 1397 10758
intro 10759
dne 10760
intro 10761
intro 10762
intro 10763
intro 10764
gen 10765
gen 10766
gen 10767
gen 10768
mp 710 10020 10769
intro 10770
* 2984 69
= 10772 1
* 112 83
* 112 69
* 127 10775
= 10776 1
* 112 8438
* 146 148
= 1 10779
spec 10394 70 10395
refl 664
law 10782
subst 10780 664 10778 10781 10783
= 10776 3664
= 10775 1
* 17 148
= 1 10787
= 10787 1
= 10787 70
refl 8438
law 10791
subst 10790 70 9460 9584 10792
subst 10789 9963 9826 9984 10793
subst 10788 8438 9826 10794 10792
* 17 64
= 10364 1
* 1 69
= 10373 59
refl 10798
law 10800
subst 10799 69 8146 9731 10801
* 9460 5
spec 9576 5 9577
* 70 5
= 10385 9460
refl 10805
law 10807
subst 10806 70 9460 9584 10808
= 1 10385
spec 9559 5 9589
subst 10810 10805 10796 10811 10808
subst 10797 10805 10803 10809 10812
subst 10797 10803 10798 10804 10813
subst 10797 10798 9826 10802 10814
= 10775 606
refl 83
law 10817
subst 10816 59 64 9552 10818
subst 10786 10796 9826 10815 10819
subst 10786 9826 8438 10795 10820
refl 10774
law 10822
subst 10785 83 8438 10821 10823
subst 10777 10778 664 10784 10824
spec 8834 59 8835
subst 10773 10774 664 10825 10826
gen 10827
gen 10828
gen 10829
gen 10830
mp 669 10771 10831
intro 10832
spec 651 1 1397
mp 597 10834 1397
* 168 1
* 17 1398
s 10837
= 10836 10838
imp 10839 89
all 10840
imp 10841 89
s 59
* 6 10843
= 10844 655
spec 10840 10843 1397
s 64
* 193 10847
* 1 1
* 1 10849
s 10850
= 10848 10851
subst 2794 5 193 1397 2796
* 6 5
s 10854
* 5053 10855
= 10856 1
+ 10849 10850
+ 10849 10858
+ 10849 10859
+ 1 10860
+ 1 10861
+ 1 10862
+ 51 10863
+ 51 10864
* 193 193
* 193 10866
s 10867
* 6 6
* 6 10869
s 10870
= 1 10871
= 10871 1
+ 10864 51
+ 653 654
+ 653 10875
+ 653 10876
+ 5 10877
+ 5 10878
+ 5 10879
+ 51 10880
+ 10881 51
= 10882 1
+ 10863 51
+ 51 10884
+ 10880 51
+ 51 10886
= 10887 415
= 10886 1
+ 51 10862
+ 1 10890
spec 8957 10862 8959
+ 10862 51
+ 1 10893
+ 10879 51
+ 5 10895
= 10896 8
= 10895 1
+ 51 10861
+ 1 10899
spec 8957 10861 8959
+ 10861 51
+ 1 10902
+ 10878 51
+ 5 10904
= 10905 8
= 10904 1
+ 51 10860
+ 1 10908
spec 8957 10860 8959
+ 10860 51
+ 1 10911
+ 10877 51
+ 5 10913
= 10914 8
= 10913 1
+ 51 10859
+ 10849 10917
+ 653 415
+ 653 1
+ 51 10920
= 10919 10921
+ 1398 8
+ 1398 1
+ 5 10924
= 10923 10925
all 10926
spec 34 10849 1397
spec 10927 51 10928
spec 10922 10859 10929
+ 10859 51
+ 10849 10931
+ 10876 51
+ 653 10933
= 10934 10920
= 10933 1
+ 51 10858
+ 10849 10937
spec 10922 10858 10929
+ 10858 51
+ 10849 10940
+ 10875 51
+ 653 10942
= 10943 10920
= 10942 1
+ 51 10850
+ 10849 10946
spec 10922 10850 10929
+ 10850 51
+ 10849 10949
+ 654 51
+ 653 10951
= 10952 10920
+ 654 1
+ 1 654
= 10954 10955
spec 15 10850 1397
spec 10956 51 10957
refl 10950
law 10959
subst 10953 10949 10946 10958 10960
+ 10875 1
+ 653 10954
= 10962 10963
+ 1398 5
+ 10965 1
= 10966 10923
all 10967
spec 23 10849 1397
spec 10968 10850 10969
spec 10964 51 10970
subst 10945 10950 10947 10961 10971
subst 10945 10947 10937 10948 10972
refl 10941
law 10974
subst 10944 10940 10937 10973 10975
+ 10876 1
+ 653 10962
= 10977 10978
spec 10968 10858 10969
spec 10979 51 10980
subst 10936 10941 10938 10976 10981
subst 10936 10938 10917 10939 10982
refl 10932
law 10984
subst 10935 10931 10917 10983 10985
+ 10877 1
+ 653 10977
= 10987 10988
spec 10968 10859 10969
spec 10989 51 10990
subst 10916 10932 10918 10986 10991
subst 10916 10918 10908 10930 10992
refl 10912
law 10994
subst 10915 10911 10908 10993 10995
+ 10878 1
+ 5 10987
= 10997 10998
spec 22 10860 7458
spec 10999 51 11000
subst 10907 10912 10909 10996 11001
subst 10907 10909 10899 10910 11002
refl 10903
law 11004
subst 10906 10902 10899 11003 11005
+ 10879 1
+ 5 10997
= 11007 11008
spec 22 10861 7458
spec 11009 51 11010
subst 10898 10903 10900 11006 11011
subst 10898 10900 10890 10901 11012
refl 10894
law 11014
subst 10897 10893 10890 11013 11015
+ 10880 1
+ 5 11007
= 11017 11018
spec 22 10862 7458
spec 11019 51 11020
subst 10889 10894 10891 11016 11021
subst 10889 10891 10864 10892 11022
refl 10885
law 11024
subst 10888 10884 10864 11023 11025
+ 10881 1
+ 51 11017
= 11027 11028
spec 9507 10863 9508
spec 11029 51 11030
subst 10883 10885 10865 11026 11031
s 10864
= 1 10882
+ 10864 0
s 11035
+ 10881 0
s 11037
= 11038 193
add0 10864
law 11040
refl 11036
law 11042
subst 11039 11035 10864 11041 11043
addS 10864 0
law 11045
subst 10883 11036 11033 11044 11046
refl 10874
law 11048
subst 11034 10874 11033 11047 11049
= 10871 193
= 10870 1
+ 1 10849
+ 1 11053
+ 51 11054
* 415 11055
+ 5 653
+ 5 11057
+ 51 11058
* 7674 11059
= 11060 1
+ 1 10859
+ 11055 11062
+ 5 10876
+ 11059 11064
= 11065 1
+ 11054 11062
+ 51 11067
+ 11058 11064
+ 51 11069
= 11070 415
= 11069 1
+ 11053 11062
+ 1 11073
+ 11057 11064
+ 5 11075
= 11076 8
= 11075 1
+ 10849 11062
+ 1 11079
+ 653 11064
+ 5 11081
= 11082 8
+ 653 8
+ 5 10920
= 11084 11085
spec 10927 1 10928
spec 11086 10859 11087
refl 11080
law 11089
subst 11083 11079 10861 11088 11090
+ 11057 1
= 11092 11085
spec 22 10849 7458
spec 11093 11062 11094
subst 11078 11080 10862 11091 11095
refl 11074
law 11097
subst 11077 11073 10862 11096 11098
+ 11058 1
+ 5 11092
= 11100 11101
spec 22 11053 7458
spec 11102 11062 11103
subst 11072 11074 10863 11099 11104
refl 11068
law 11106
subst 11071 11067 10863 11105 11107
+ 11059 1
+ 51 11100
= 11109 11110
spec 9507 11054 9508
spec 11111 11062 11112
subst 11066 11068 10864 11108 11113
* 51 11055
* 1 11055
+ 11115 11116
* 51 11059
* 5 11059
+ 11118 11119
= 11120 1
+ 11055 11116
+ 11059 11119
= 11123 11109
= 11119 1
* 1 11054
+ 52 11126
* 5 11058
+ 7510 11128
= 11129 1
+ 1 11126
+ 5 11128
= 11132 8
= 11128 1
* 1 11053
+ 10849 11135
* 5 11057
+ 653 11137
= 11138 10920
* 5 8
+ 653 59
= 11140 11141
spec 73 1 7563
spec 11142 10849 11143
refl 11136
law 11145
subst 11139 11135 10858 11144 11146
spec 11142 11053 11143
subst 11134 11136 10859 11147 11148
refl 11131
law 11150
subst 11133 11126 10859 11149 11151
+ 1 11128
= 11129 11153
refl 11127
law 11155
subst 11154 52 1 7571 11156
subst 11130 11131 11062 11152 11157
spec 7578 11054 7579
subst 11125 11127 11062 11158 11159
refl 11122
law 11161
subst 11124 11116 11062 11160 11162
+ 1 11119
= 11120 11164
= 11118 1
* 51 11054
+ 4095 11167
* 51 11058
+ 4095 11169
= 11170 1
+ 51 11167
+ 51 11169
= 11173 415
= 11169 1
* 51 11053
+ 55 11176
* 51 11057
+ 343 11178
= 11179 1
+ 1 11176
+ 5 11178
= 11182 8
= 11178 1
* 51 10849
+ 55 11185
* 51 653
+ 343 11187
= 11188 1
+ 1 11185
+ 5 11187
= 11191 8
spec 56 10849 1397
refl 11190
law 11194
subst 11192 11185 10849 11193 11195
+ 1 11187
= 11188 11197
refl 11186
law 11199
subst 11198 55 1 2428 11200
subst 11189 11190 11053 11196 11201
spec 8925 1 8926
spec 8924 10849 11203
subst 11184 11186 11053 11202 11204
refl 11181
law 11206
subst 11183 11176 11053 11205 11207
+ 1 11178
= 11179 11209
refl 11177
law 11211
subst 11210 55 1 2428 11212
subst 11180 11181 11054 11208 11213
spec 8924 11053 11203
subst 11175 11177 11054 11214 11215
refl 11172
law 11217
subst 11174 11167 11054 11216 11218
+ 1 11169
= 11170 11220
refl 11168
law 11222
subst 11221 4095 51 4177 11223
subst 11171 11172 11055 11219 11224
spec 9652 11054 9653
subst 11166 11168 11055 11225 11226
refl 11117
law 11228
subst 11165 11115 11055 11227 11229
subst 11121 11122 11063 11163 11230
spec 7678 1 7679
spec 7677 11055 11232
subst 11061 11117 11063 11231 11233
subst 11061 11063 10864 11114 11234
* 415 10866
* 7674 10869
= 11237 7675
= 10869 1
* 415 415
* 7674 7674
= 11241 1
+ 415 11053
spec 9506 11053 10094
* 1 415
+ 9650 11245
* 51 7674
* 5 7674
+ 11247 11248
= 11249 1
+ 415 11245
+ 7674 11248
= 11252 9505
= 11248 1
+ 52 10849
+ 7510 653
+ 1 653
= 11256 11257
refl 11255
law 11259
subst 11258 52 1 7571 11260
spec 7578 1 7579
subst 11254 11255 11053 11261 11262
refl 11251
law 11264
subst 11253 11245 11053 11263 11265
+ 1 11248
= 11249 11267
= 11247 1
+ 4095 343
= 11270 1
+ 51 55
+ 51 343
= 11273 415
refl 11272
law 11275
subst 11274 55 1 2428 11276
+ 1 343
= 11270 11278
refl 9651
law 11280
subst 11279 4095 51 4177 11281
subst 11271 11272 415 11277 11282
spec 9652 1 9653
subst 11269 9651 415 11283 11284
refl 11246
law 11286
subst 11268 9650 415 11285 11287
subst 11250 11251 11243 11266 11288
spec 7677 415 11232
subst 11242 11246 11243 11289 11290
subst 11242 11243 11055 11244 11291
* 415 193
* 7674 6
= 11294 7675
refl 11293
law 11296
subst 11295 193 415 10115 11297
* 1 6
= 10869 11299
refl 10866
law 11301
subst 11300 193 415 10115 11302
subst 11239 11293 11240 11298 11303
subst 11239 11240 11055 11292 11304
refl 11236
law 11306
subst 11238 10866 11055 11305 11307
* 1 10869
= 10870 11309
refl 10867
law 11311
subst 11310 193 415 10115 11312
subst 11052 11236 11056 11308 11313
subst 11052 11056 10864 11235 11314
refl 10868
law 11316
subst 11051 10867 10864 11315 11317
subst 10873 11033 10874 11050 11318
subst 10873 10874 10865 11032 11319
subst 10872 10868 10865 11320 11317
+ 51 415
+ 51 11053
* 11322 11323
+ 51 7674
+ 51 11057
* 11325 11326
= 11327 1
+ 1 11062
+ 51 11329
+ 11323 11330
+ 5 11064
+ 51 11332
+ 11326 11333
= 11334 1
+ 11053 11330
+ 51 11336
+ 11057 11333
+ 51 11338
= 11339 415
= 11338 1
+ 10849 11330
+ 1 11342
+ 653 11333
+ 5 11344
= 11345 8
= 11344 1
+ 10849 11329
+ 51 11348
+ 653 11332
+ 51 11350
= 11351 415
= 11350 1
spec 11086 11062 11087
subst 11353 11080 10862 11091 11354
refl 11349
law 11356
subst 11352 11348 10862 11355 11357
spec 10922 11329 10929
subst 11347 11349 10890 11358 11359
refl 11343
law 11361
subst 11346 11342 10890 11360 11362
spec 11093 11330 11094
subst 11341 11343 10891 11363 11364
subst 11341 10891 10864 10892 11365
refl 11337
law 11367
subst 11340 11336 10864 11366 11368
+ 11326 1
+ 51 11092
= 11370 11371
spec 9507 11053 9508
spec 11372 11330 11373
subst 11335 11337 10865 11369 11374
* 51 11323
* 415 11323
+ 11376 11377
* 51 11326
* 7674 11326
+ 11379 11380
= 11381 1
+ 11323 11377
+ 11326 11380
= 11384 11370
= 11380 1
+ 1 10858
+ 11323 11387
+ 5 10875
+ 11326 11389
= 11390 1
+ 11053 11387
+ 51 11392
+ 11057 11389
+ 51 11394
= 11395 415
= 11394 1
+ 10849 11387
+ 1 11398
+ 653 11389
+ 5 11400
= 11401 8
spec 11086 10858 11087
refl 11399
law 11404
subst 11402 11398 11062 11403 11405
spec 11093 11387 11094
subst 11397 11399 11329 11406 11407
refl 11393
law 11409
subst 11396 11392 11329 11408 11410
spec 11372 11387 11373
subst 11391 11393 11330 11411 11412
* 1 11323
+ 11376 11414
* 5 11326
+ 11379 11416
= 11417 1
+ 11323 11414
+ 11326 11416
= 11420 11370
= 11416 1
+ 52 11135
+ 7510 11137
= 11424 1
+ 1 11135
+ 5 11137
= 11427 8
refl 11426
law 11429
subst 11428 11135 10858 11144 11430
+ 1 11137
= 11424 11432
refl 11423
law 11434
subst 11433 52 1 7571 11435
subst 11425 11426 11387 11431 11436
spec 7578 11053 7579
subst 11422 11423 11387 11437 11438
refl 11419
law 11440
subst 11421 11414 11387 11439 11441
+ 1 11416
= 11417 11443
= 11379 1
+ 4095 11176
+ 4095 11178
= 11447 1
+ 51 11176
+ 51 11178
= 11450 415
refl 11449
law 11452
subst 11451 11176 11053 11205 11453
= 11447 11209
refl 11446
law 11456
subst 11455 4095 51 4177 11457
subst 11448 11449 11323 11454 11458
spec 9652 11053 9653
subst 11445 11446 11323 11459 11460
refl 11415
law 11462
subst 11444 11376 11323 11461 11463
subst 11418 11419 11388 11442 11464
spec 7677 11323 11232
subst 11386 11415 11388 11465 11466
subst 11386 11388 11330 11413 11467
refl 11383
law 11469
subst 11385 11377 11330 11468 11470
+ 1 11380
= 11381 11472
refl 11378
law 11474
subst 11473 11376 11323 11461 11475
subst 11382 11383 11331 11471 11476
* 11325 1
+ 55 7675
= 11478 11479
spec 7678 415 7679
spec 11480 11323 11481
subst 11328 11378 11331 11477 11482
subst 11328 11331 10865 11375 11483
* 193 1
s 11485
* 11322 11486
* 11325 10855
= 11488 11478
= 10855 1
+ 11053 51
+ 11057 51
= 11492 1
+ 51 10849
+ 1 11494
spec 8957 10849 8959
+ 10849 51
+ 1 11497
+ 653 51
+ 5 11499
= 11500 8
= 10920 11257
spec 15 10849 1397
spec 11502 51 11503
refl 11498
law 11505
subst 11501 11497 11494 11504 11506
spec 11093 51 11094
subst 11493 11498 11495 11507 11508
subst 11493 11495 11323 11496 11509
s 11053
= 1 11492
+ 11053 0
s 11513
+ 11057 0
s 11515
= 11516 193
add0 11053
law 11518
refl 11514
law 11520
subst 11517 11513 11053 11519 11521
addS 11053 0
law 11523
subst 11493 11514 11511 11522 11524
refl 11491
law 11526
subst 11512 11491 11511 11525 11527
= 10855 193
= 10854 1
* 415 1
* 7674 5
= 11532 1
+ 55 10849
+ 343 653
= 11535 11257
refl 11534
law 11537
subst 11536 55 1 2428 11538
spec 7677 1 11232
subst 11533 11534 11053 11539 11540
= 10854 64
refl 11485
law 11543
subst 11542 193 415 10115 11544
subst 11530 11531 11053 11541 11545
refl 11486
law 11547
subst 11529 11485 11053 11546 11548
subst 11490 11511 11491 11528 11549
subst 11490 11491 11323 11510 11550
refl 11487
law 11552
subst 11489 11486 11323 11551 11553
* 1 10855
= 10856 11555
s 193
= 5053 1
+ 415 51
+ 7674 51
= 11560 1
+ 51 4204
+ 51 10069
= 11563 415
refl 11562
law 11565
subst 11564 4204 415 10099 11566
spec 9506 51 10094
subst 11561 11562 11322 11567 11568
s 415
= 1 11560
+ 415 0
s 11572
+ 7674 0
s 11574
= 11575 193
add0 415
law 11577
refl 11573
law 11579
subst 11576 11572 415 11578 11580
addS 415 0
law 11582
subst 11561 11573 11570 11581 11583
refl 11559
law 11585
subst 11571 11559 11570 11584 11586
= 5053 193
refl 11557
law 11589
subst 11588 193 415 10115 11590
subst 11558 11570 11559 11587 11591
subst 11558 11559 11322 11569 11592
* 11557 11486
refl 11594
law 11595
subst 11556 11557 11322 11593 11596
subst 10857 11487 11324 11554 11597
subst 10857 11324 10865 11484 11598
subst 10857 10865 10868 11321 11599
subst 10852 193 5 10853 11600
mp 10845 10846 11601
intro 11602
mp 10842 1397 11603
intro 11604
gen 11605
mp 196 10835 11606
intro 11607
dne 11608
intro 11609
gen 11610
mp 661 10833 11611
intro 11612
spec 198 1 1397
= 0 1
imp 11615 89
imp 597 11616
spec 189 0 1397
spec 11617 1 11618
mp 597 11619 1397
subst 1699 1 0 1397 1922
mp 11615 11620 11621
intro 11622
mp 192 11614 11623
intro 11624
gen 11625
mp 652 11613 11626
intro 11627
= 8 246
imp 11629 89
all 11630
imp 11631 89
imp 11632 636
imp 597 11633
all 11634
imp 11635 640
imp 11636 89
imp 11637 89
imp 597 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 648 11643
all 11644
= 8 0
imp 11646 89
all 11647
imp 11648 89
imp 11649 636
imp 597 11650
all 11651
imp 11652 200
imp 11653 89
imp 11654 89
imp 597 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
ind 648
= 59 168
imp 11662 89
all 11663
imp 11664 89
imp 11649 11665
imp 597 11666
all 11667
imp 102 89
imp 11668 11669
imp 11670 89
imp 11671 89
imp 419 11672
imp 11673 89
spec 11658 193 1397
mp 419 1397 10035
= 415 0
imp 11677 89
all 11678
imp 11679 89
spec 181 0 1397
imp 108 597
imp 593 11682
all 11683
spec 125 51 1397
spec 11684 1 11685
spec 11683 0 11686
mp 597 11687 1397
mp 11649 11688 1397
mp 11680 11681 11689
intro 11690
dne 11691
intro 11692
intro 11693
gen 11694
mp 11668 1397 11695
mp 102 11696 6784
intro 11697
mp 11671 11676 11698
intro 11699
mp 11674 11675 11700
intro 11701
mp 11660 11661 11702
= 8 223
imp 11704 89
all 11705
imp 11706 89
imp 11707 636
imp 597 11708
all 11709
imp 853 89
imp 11710 11711
imp 11712 89
imp 11713 89
imp 597 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
* 5 168
= 415 11720
imp 11721 89
all 11722
imp 11723 89
* 17 246
= 59 11725
imp 11726 89
all 11727
imp 11728 89
imp 11632 11729
imp 597 11730
all 11731
= 113 11720
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11732 11737
imp 11738 89
imp 11739 89
imp 11724 11740
imp 11741 89
spec 11717 11299 1397
= 415 168
imp 11744 89
all 11745
imp 11746 89
spec 604 1 1397
spec 603 6 11748
mp 597 11749 1397
spec 419 5 1397
mp 11747 11750 11751
mp 11724 1397 11752
= 1 168
imp 11754 89
= 70 112
imp 11756 89
all 11757
imp 11758 89
= 70 148
imp 11760 89
all 11761
imp 11762 89
imp 11759 11763
spec 617 1 1397
spec 616 5 11765
spec 11764 168 11766
imp 677 725
imp 597 11768
spec 11769 1 1397
mp 597 11770 1397
spec 619 17 9340
spec 209 168 9338
mp 11632 11773 1397
mp 11755 11774 1397
mp 263 11772 11775
mp 632 11771 11776
mp 636 11767 11777
mp 11729 1397 11778
intro 11779
= 64 11720
spec 11727 5 1397
= 9460 11725
subst 1699 1 168 1397 1922
* 1 246
= 251 11785
spec 66 168 1397
spec 11786 5 11787
subst 11783 168 1 11784 11788
mp 11781 11782 11789
intro 11790
mp 11729 1397 11791
intro 11792
mp 11755 11780 11793
intro 11794
dne 11795
intro 11796
intro 11797
gen 11798
mp 11732 1397 11799
= 8 11720
imp 11801 89
all 11802
imp 11803 89
spec 5946 1 5947
spec 6964 11299 11805
mp 121 11806 1397
spec 627 1 1397
spec 626 6 11808
mp 11747 11809 11751
mp 11804 11807 11810
mp 11736 11800 11811
intro 11812
mp 11739 11753 11813
intro 11814
mp 11742 11743 11815
intro 11816
intro 11817
mp 121 1397 1397
intro 11819
intro 11820
mp 641 1397 11821
intro 11822
dne 11823
mp 121 11818 11824
intro 11825
mp 639 1397 1397
intro 11827
intro 11828
mp 641 1397 11829
intro 11830
dne 11831
mp 639 11826 11832
intro 11833
mp 642 1397 1397
intro 11835
intro 11836
mp 644 1397 11837
intro 11838
dne 11839
mp 642 11834 11840
intro 11841
mp 644 1397 6106
intro 11843
dne 11844
mp 597 11842 11845
intro 11846
mp 645 11847 1397
mp 11719 1397 11848
intro 11849
gen 11850
mp 647 1397 11851
intro 11852
dne 11853
intro 11854
gen 11855
mp 11645 11703 11856
gen 11857
mp 650 11628 11858
intro 11859
+ 7513 1
= 11861 69
imp 11862 89
all 11863
imp 11864 89
= 25 7513
imp 11866 89
all 11867
imp 11868 89
= 113 8326
imp 11870 89
all 11871
imp 11872 89
+ 8326 1
= 11874 5
imp 11875 89
all 11876
imp 11877 89
imp 11878 121
imp 11873 11879
spec 6965 7510 6966
spec 11880 59 11881
= 5 7510
imp 5031 121
spec 110 5 1397
spec 11884 7510 11885
= 1 7513
refl 7510
law 11888
subst 11887 7510 5 3480 11889
mp 11883 11886 11890
mp 11869 11882 11891
= 11874 148
imp 11893 89
all 11894
imp 11895 89
imp 597 11896
imp 9147 11897
= 147 3659
imp 11899 89
all 11900
imp 11901 89
imp 108 11902
imp 7015 11903
all 11904
= 2843 112
imp 11906 89
all 11907
imp 11908 89
* 225 17
+ 11910 1
= 11911 148
imp 11912 89
all 11913
imp 11914 89
imp 108 11915
imp 11909 11916
all 11917
all 11918
spec 157 5 1397
spec 11919 5 11920
spec 11905 51 11921
spec 11898 1 11922
mp 6141 11923 6143
mp 597 11924 1397
mp 11865 11892 11925
intro 11926
gen 11927
gen 11928
mp 628 11860 11929
intro 11930
+ 2886 1
= 11932 10069
imp 11933 89
all 11934
imp 11935 89
= 3801 18
imp 11937 89
all 11938
imp 11939 89
imp 11940 6962
all 11941
spec 166 5 1397
spec 11942 1 11943
spec 164 51 11944
= 169 10069
imp 11946 89
all 11947
imp 11948 89
= 11932 168
imp 11950 89
all 11951
imp 11952 89
+ 2891 1
= 11954 246
imp 11955 89
all 11956
imp 11957 89
= 11954 5
imp 11959 89
all 11960
imp 11961 89
imp 4240 11962
imp 11958 11963
+ 3788 1
= 11965 17
imp 11966 89
all 11967
imp 11968 89
= 11965 5
imp 11970 89
all 11971
imp 11972 89
imp 108 11973
imp 11969 11974
all 11975
spec 125 10069 1397
spec 11976 6 11977
spec 11964 4204 11978
= 10069 6
imp 10072 11962
spec 110 10069 1397
spec 11981 6 11982
refl 6
law 11984
subst 11754 6 7674 10087 11985
subst 10072 7674 6 11986 10070
mp 11980 11983 11987
mp 11953 11979 11988
= 7 10069
imp 11990 89
all 11991
imp 11992 89
= 386 168
imp 11994 89
all 11995
imp 11996 89
imp 186 4240
imp 11997 11998
spec 4253 193 4254
spec 11999 4204 12000
mp 173 12001 1397
= 193 4204
imp 10097 186
spec 110 193 1397
spec 12004 4204 12005
subst 10100 4204 415 10099 10113
subst 10097 415 4204 12007 10115
mp 12003 12006 12008
mp 11993 12002 12009
mp 11949 11989 12010
mp 11936 11945 12011
intro 12012
gen 12013
gen 12014
mp 621 11931 12015
intro 12016
= 3664 662
imp 12018 89
all 12019
imp 12020 89
* 112 64
= 12022 69
spec 12019 64 1397
* 127 8146
= 12025 1
* 606 5
* 3659 17
= 12028 9460
refl 12027
law 12030
subst 12029 606 17 1397 12031
= 1 12028
spec 3691 5 3698
subst 12033 12027 12022 12034 12031
subst 12026 12027 69 12032 12035
mp 12023 12024 12036
intro 12037
mp 12021 1397 12038
intro 12039
gen 12040
mp 609 1397 12041
intro 12042
dne 12043
intro 12044
gen 12045
gen 12046
gen 12047
mp 618 12017 12048
intro 12049
+ 4095 1
= 12051 69
imp 12052 89
all 12053
imp 12054 89
= 415 4095
imp 12056 89
all 12057
imp 12058 89
= 12051 5
imp 12060 89
all 12061
imp 12062 89
imp 12063 597
imp 12059 12064
spec 11684 4095 11685
spec 12065 59 12066
= 51 4095
= 51 1
imp 12069 597
spec 110 51 1397
spec 12070 4095 12071
= 1 4095
refl 4095
law 12074
subst 12073 4095 51 4177 12075
mp 12068 12072 12076
mp 12059 12067 12077
= 12051 148
imp 12079 89
all 12080
imp 12081 89
imp 597 12082
imp 787 12083
= 7034 3659
imp 12085 89
all 12086
imp 12087 89
imp 108 12088
imp 673 12089
all 12090
spec 7049 5 7050
spec 12091 51 12092
spec 12084 1 12093
mp 593 12094 1397
mp 597 12095 1397
mp 12055 12078 12096
intro 12097
intro 12098
gen 12099
gen 12100
mp 605 12050 12101
intro 12102
= 224 1030
imp 12104 89
all 12105
imp 12106 89
+ 1035 127
= 17 12108
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 12107 12113
imp 12114 89
imp 12115 89
imp 1027 12116
imp 12117 89
imp 12118 89
imp 357 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 1055 104
imp 12127 12128
all 12129
all 12130
imp 587 12131
all 12132
= 224 344
imp 12134 89
all 12135
imp 12136 89
+ 349 127
= 17 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 12145 89
imp 2582 12146
imp 12147 89
imp 12148 89
imp 357 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 2593 104
imp 12157 12158
all 12159
all 12160
ind 587
imp 3381 411
spec 413 17 1397
spec 12163 1 12164
mp 2593 12165 1397
subst 1699 1 51 12166 1922
spec 12163 5 12164
mp 12157 12168 1397
subst 5031 51 1 12167 12169
intro 12170
intro 12171
gen 12172
gen 12173
mp 12161 12162 12174
= 17 2654
imp 12176 89
imp 2653 12177
imp 12178 89
imp 12179 89
all 12180
= 386 1708
imp 12182 89
all 12183
imp 12184 89
+ 1713 112
= 17 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12185 12191
imp 12192 89
imp 12193 89
imp 2923 12194
imp 12195 89
imp 12196 89
imp 357 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 2693
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 4364 12210
imp 2282 485
imp 12212 89
imp 12213 89
imp 357 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 4432 3535
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12222 12227
all 12228
spec 558 112 1397
spec 12229 17 12230
spec 12211 5 12231
mp 12127 12232 1397
= 17 2691
imp 12234 89
imp 12205 12235
imp 12236 89
imp 12237 89
all 12238
imp 2974 3535
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 4404 12244
spec 3579 112 3580
spec 12245 5 12246
mp 4340 12247 1397
= 112 17
= 7360 1
mp 12234 1397 1397
intro 12251
intro 12252
mp 12236 1397 12253
intro 12254
dne 12255
subst 7329 17 2691 12256 7336
= 7360 3533
imp 2923 1722
imp 12259 89
imp 12260 89
imp 357 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 2950 1757
imp 12270 89
imp 12271 89
imp 357 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 2974 5031
imp 12280 12281
imp 1812 3032
all 12283
all 12284
imp 12285 1831
imp 12286 89
imp 12287 89
imp 357 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
= 386 1817
imp 12297 89
all 12298
imp 12299 89
+ 1822 112
= 17 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12300 12306
imp 12307 89
imp 12308 89
imp 12285 12309
imp 12310 89
imp 12311 89
imp 357 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 12320 104
imp 12296 12321
all 12322
spec 12323 5 1397
spec 12282 1 12324
= 112 1064
imp 12326 89
imp 12269 12327
mp 12269 1397 1397
intro 12329
intro 12330
mp 12328 1397 12331
intro 12332
dne 12333
mp 12269 12325 12334
mp 12205 1397 1397
intro 12336
intro 12337
mp 12236 1397 12338
intro 12339
dne 12340
mp 12205 12335 12341
refl 1064
law 12343
subst 12258 5 1 12342 12344
subst 12250 2691 17 12257 12345
mp 12326 1397 1397
intro 12347
intro 12348
mp 12328 1397 12349
intro 12350
dne 12351
subst 6614 1064 17 12346 12352
mp 12249 1397 12353
intro 12354
gen 12355
mp 12239 12248 12356
intro 12357
dne 12358
mp 37 1397 12359
intro 12360
gen 12361
mp 12181 12233 12362
intro 12363
dne 12364
intro 12365
intro 12366
gen 12367
gen 12368
intro 12369
gen 12370
mp 12133 12175 12371
gen 12372
mp 589 12103 12373
intro 12374
imp 12181 89
= 112 2691
imp 12377 89
imp 12205 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
s 10704
= 7 12384
imp 12385 89
all 12386
imp 12387 89
* 1 12384
+ 12389 5
= 112 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12388 12395
imp 12396 89
imp 12397 89
all 12398
imp 4640 89
all 12400
imp 12401 89
all 12402
spec 442 5 1397
spec 12403 1 12404
spec 440 112 12405
= 127 3533
imp 12407 89
imp 2974 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
spec 12411 1 1397
= 127 350
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 348 12419
imp 12420 89
= 362 285
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 283 12426
imp 12427 89
= 362 1103
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 1102 12433
imp 12434 89
imp 12428 12435
imp 1294 12436
all 12437
all 12438
= 169 1315
imp 12440 89
all 12441
imp 12442 89
+ 1320 17
= 127 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12443 12449
imp 12450 89
imp 12451 89
imp 12439 12452
imp 12453 89
imp 12454 89
imp 12421 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
spec 12203 17 1397
= 342 4709
imp 12462 89
all 12463
imp 12464 89
+ 4714 51
= 112 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 12465 12471
imp 12472 89
* 366 127
s 12474
= 504 12475
imp 12476 89
all 12477
imp 12478 89
* 1 12475
+ 12480 502
= 225 12481
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 12479 12486
imp 12487 89
imp 963 12488
imp 500 12489
all 12490
all 12491
imp 12492 12398
imp 12493 89
imp 12494 89
imp 12473 12495
imp 12496 89
spec 12458 5 1397
mp 12473 1397 1397
= 386 1741
imp 12500 89
all 12501
imp 12502 89
* 4753 225
s 12504
= 1098 12505
imp 12506 89
all 12507
imp 12508 89
* 1 12505
+ 12510 1096
= 362 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12509 12516
imp 12517 89
imp 5463 12518
imp 12503 12519
* 366 362
s 12521
= 2025 12522
imp 12523 89
all 12524
imp 12525 89
* 1 12522
+ 12527 2023
= 449 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 12526 12533
imp 12534 89
imp 820 12535
imp 1405 12536
all 12537
spec 12538 5 1397
spec 12520 1 12539
= 5693 1020
imp 12541 89
all 12542
imp 12543 89
imp 5713 4240
imp 5985 12545
spec 4253 362 4254
spec 12546 444 12547
mp 500 12548 1397
spec 102 362 1397
mp 12544 12549 12550
mp 1024 12540 12551
mp 963 12552 1397
intro 12553
intro 12554
gen 12555
gen 12556
mp 12492 1397 12557
mp 12397 12558 1397
intro 12559
mp 12494 12499 12560
intro 12561
mp 12497 12498 12562
intro 12563
mp 12460 12461 12564
intro 12565
mp 12205 1397 12566
* 1028 17
s 12568
= 365 12569
imp 12570 89
all 12571
imp 12572 89
* 1 12569
+ 12574 363
= 112 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12573 12580
imp 12581 89
= 224 12569
imp 12583 89
all 12584
imp 12585 89
+ 12574 127
= 112 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 12586 12592
imp 12593 89
* 4313 112
s 12595
= 1364 12596
imp 12597 89
all 12598
imp 12599 89
* 1 12596
+ 12601 225
= 127 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
= 7 12596
imp 12610 89
all 12611
imp 12612 89
+ 12601 5
= 127 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 12613 12619
imp 12620 89
imp 12621 6614
imp 12609 12622
* 1409 127
s 12624
= 169 12625
imp 12626 89
all 12627
imp 12628 89
* 1 12625
+ 12630 17
= 225 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12629 12636
imp 12637 89
= 7 12625
imp 12639 89
all 12640
imp 12641 89
+ 12630 5
= 225 12643
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
imp 12642 12648
imp 12649 89
imp 12650 104
imp 12638 12651
all 12652
imp 5463 104
imp 5451 12654
all 12655
all 12656
= 449 314
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
imp 312 12662
imp 12663 89
= 449 326
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
imp 325 12669
imp 12670 89
imp 12671 104
imp 12664 12672
all 12673
all 12674
all 12675
spec 339 17 1397
spec 12676 5 12677
spec 12657 223 12678
spec 12653 112 12679
spec 12623 2691 12680
mp 12594 12681 1397
= 1364 226
imp 12683 89
all 12684
imp 12685 89
= 1527 444
imp 12687 89
all 12688
imp 12689 89
* 444 112
s 12691
= 7 12692
imp 12693 89
all 12694
imp 12695 89
* 1 12692
+ 12697 5
= 127 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 12696 12703
imp 12704 89
= 452 12596
imp 12706 89
all 12707
imp 12708 89
+ 12601 450
= 127 12710
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 12709 12715
imp 12716 89
imp 12705 12717
imp 12690 12718
imp 1024 12489
all 12720
spec 12721 127 1397
spec 12719 1 12722
spec 92 223 1397
mp 12686 12723 12724
mp 12397 12725 1397
mp 12582 12682 12726
mp 12377 12567 12727
intro 12728
mp 12380 12414 12729
intro 12730
mp 12413 1397 12731
intro 12732
gen 12733
mp 12399 12406 12734
intro 12735
dne 12736
intro 12737
mp 484 1397 1397
intro 12739
intro 12740
mp 486 1397 12741
intro 12742
dne 12743
mp 484 12738 12744
intro 12745
mp 468 1397 1397
intro 12747
intro 12748
mp 486 1397 12749
intro 12750
dne 12751
mp 468 12746 12752
intro 12753
mp 487 1397 1397
intro 12755
intro 12756
mp 489 1397 12757
intro 12758
dne 12759
mp 487 12754 12760
intro 12761
mp 489 1397 5353
intro 12763
dne 12764
mp 357 12762 12765
intro 12766
mp 490 12767 1397
mp 12383 1397 12768
intro 12769
gen 12770
mp 492 1397 12771
intro 12772
dne 12773
mp 12376 1397 12774
intro 12775
gen 12776
mp 495 1397 12777
intro 12778
dne 12779
intro 12780
gen 12781
gen 12782
gen 12783
mp 559 12375 12784
intro 12785
imp 301 89
all 12787
+ 764 5
= 12789 17
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
imp 325 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
* 193 5
spec 431 12800 1397
spec 12799 17 12801
imp 333 89
all 12803
imp 12804 89
spec 12803 1 1397
= 12789 225
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 325 12811
imp 12812 89
imp 12813 333
* 690 1
+ 12815 5
= 12816 362
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
imp 4509 12821
imp 12822 89
imp 12823 4518
all 12824
= 294 449
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 283 12830
imp 12831 89
= 449 285
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 283 12837
imp 12838 89
imp 12832 12839
all 12840
all 12841
spec 436 112 1397
spec 12842 17 12843
spec 12825 5 12844
spec 12814 1 12845
mp 301 12846 1397
mp 292 12806 12847
intro 12848
mp 12805 1397 12849
intro 12850
gen 12851
mp 12788 12802 12852
intro 12853
dne 12854
gen 12855
gen 12856
gen 12857
mp 443 12786 12858
intro 12859
mp 283 1397 1397
intro 12861
intro 12862
mp 300 1397 12863
intro 12864
dne 12865
mp 283 1397 12866
mp 298 1397 1397
intro 12868
intro 12869
mp 300 1397 12870
intro 12871
dne 12872
spec 316 1 1397
= 225 1
+ 6899 17
= 12876 42
= 764 313
spec 66 279 1397
spec 12878 1 12879
refl 294
law 12881
subst 12877 293 284 12880 12882
= 1 12876
subst 12884 294 127 1397 12882
subst 12875 294 285 12883 12885
mp 286 12874 12886
intro 12887
mp 318 1397 12888
intro 12889
gen 12890
mp 297 12873 12891
intro 12892
dne 12893
mp 289 12867 12894
intro 12895
intro 12896
gen 12897
gen 12898
gen 12899
gen 12900
mp 437 12860 12901
intro 12902
= 264 168
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 263 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 430 12913
all 12914
= 7 168
imp 12916 89
all 12917
imp 12918 89
+ 10836 5
= 12920 0
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
imp 12919 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
ind 430
+ 58 0
= 12932 0
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 419 12937
imp 12938 89
spec 12928 0 1397
* 193 0
+ 12941 0
= 12942 0
spec 12934 0 1397
* 6 0
+ 12945 0
= 12946 1
mul0 193
law 12948
add0 12941
law 12950
subst 12947 12941 0 12949 12951
mp 12943 12944 12952
intro 12953
mp 12936 11676 12954
intro 12955
mp 12939 12940 12956
intro 12957
mp 12930 12931 12958
+ 234 5
= 12960 246
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 9125 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
mp 424 1397 1397
intro 12971
intro 12972
mp 426 1397 12973
intro 12974
dne 12975
+ 10243 5
= 12977 223
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
imp 9216 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
= 6 246
imp 12988 89
= 4748 223
imp 12990 89
all 12991
imp 12992 89
+ 234 168
= 12994 246
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
spec 12985 6 1397
imp 10068 89
= 4754 5
imp 13004 89
all 13005
imp 13006 89
imp 13003 13007
imp 4240 13008
spec 210 6 1397
spec 13009 246 13010
mp 6149 13011 1397
mp 12989 13012 1397
mp 12993 1397 13013
+ 251 6
= 13015 168
spec 12996 1 1397
+ 231 168
= 13018 1
s 264
+ 231 17
s 13021
= 13022 193
refl 13020
law 13024
subst 13023 264 17 1397 13025
addS 251 5
law 13027
subst 13019 13020 168 13026 13028
mp 13016 13017 13029
intro 13030
mp 12998 13014 13031
intro 13032
mp 13001 13002 13033
intro 13034
mp 12987 1397 13035
intro 13036
+ 234 0
= 13038 246
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 7023 13043
imp 13044 89
spec 12985 0 1397
spec 419 112 1397
mp 7023 1397 13047
* 246 193
+ 13049 0
= 13050 168
spec 13040 193 1397
* 223 6
+ 13053 0
= 13054 1
+ 251 246
+ 231 223
= 13057 1
+ 64 1
+ 64 168
= 13059 13060
= 1 223
subst 11754 6 246 1397 11985
refl 246
law 13064
subst 13062 246 6 13063 13065
+ 58 6
refl 13067
law 13068
subst 13061 6 246 13066 13069
subst 13058 13015 168 13029 13070
mulS 246 1
law 13072
add0 13049
law 13074
subst 13055 13049 13056 13073 13075
subst 13055 13056 168 13071 13076
mp 13051 13052 13077
intro 13078
mp 13042 13048 13079
intro 13080
mp 13045 13046 13081
intro 13082
mp 12987 1397 13083
intro 13084
mp 12989 13037 13085
intro 13086
dne 13087
mp 12987 1397 13088
intro 13089
gen 13090
mp 423 12976 13091
intro 13092
dne 13093
intro 13094
mp 263 1397 1397
intro 13096
intro 13097
mp 426 1397 13098
intro 13099
dne 13100
mp 263 13095 13101
mp 12970 1397 13102
intro 13103
gen 13104
mp 429 1397 13105
intro 13106
dne 13107
intro 13108
gen 13109
mp 12915 12959 13110
gen 13111
mp 432 12903 13112
intro 13113
imp 97 419
spec 175 0 1397
spec 13115 1 13116
mp 97 13117 9107
gen 13118
mp 420 13114 13119
intro 13120
= 5 51
= 17 51
= 224 4709
imp 13124 89
all 13125
imp 13126 89
+ 4714 127
= 112 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13127 13133
imp 13134 89
imp 4722 1563
imp 13135 13136
= 169 4671
imp 13138 89
all 13139
imp 13140 89
+ 4676 17
= 127 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 13141 13147
imp 13148 89
= 7 4671
imp 13150 89
all 13151
imp 13152 89
+ 4676 5
= 127 13154
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 13153 13159
imp 13160 89
imp 13161 104
imp 13149 13162
all 13163
= 362 314
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 312 13169
imp 13170 89
= 362 326
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
imp 325 13176
imp 13177 89
imp 13178 104
imp 13171 13179
all 13180
all 13181
all 13182
spec 339 5 1397
spec 13183 1 13184
spec 337 0 13185
spec 13164 17 13186
spec 13137 51 13187
mp 398 13188 1397
mp 357 13189 1397
intro 13190
mp 398 1397 1397
intro 13192
intro 13193
mp 400 1397 13194
intro 13195
dne 13196
mp 398 13191 13197
intro 13198
mp 385 1397 1397
intro 13200
intro 13201
mp 400 1397 13202
intro 13203
dne 13204
mp 385 13199 13205
intro 13206
mp 401 1397 1397
intro 13208
intro 13209
mp 403 1397 13210
intro 13211
dne 13212
mp 401 13207 13213
intro 13214
mp 403 1397 5353
intro 13216
dne 13217
mp 357 13215 13218
intro 13219
mp 404 13220 1397
mp 13123 1397 13221
intro 13222
gen 13223
mp 406 1397 13224
intro 13225
dne 13226
mp 13122 1397 13227
intro 13228
gen 13229
mp 409 1397 13230
intro 13231
dne 13232
intro 13233
gen 13234
gen 13235
mp 414 13121 13236
intro 13237
+ 764 17
= 13239 225
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 312 13244
imp 13245 89
+ 7076 112
= 13247 362
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 6880 13252
imp 13253 89
= 7 6222
imp 13255 89
all 13256
imp 13257 89
+ 7076 5
= 13259 362
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 13258 13264
imp 13265 89
imp 13266 5031
imp 13254 13267
+ 7088 17
= 13269 449
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 6261 13274
imp 13275 89
= 7 6257
imp 13277 89
all 13278
imp 13279 89
+ 7088 5
= 13281 449
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 13280 13286
imp 13287 89
imp 13288 104
imp 13276 13289
all 13290
= 252 501
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 250 13296
imp 13297 89
= 264 501
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 263 13303
imp 13304 89
imp 13305 104
imp 13298 13306
all 13307
all 13308
spec 276 127 1397
spec 13309 278 13310
spec 13291 5 13311
spec 13268 1 13312
+ 6227 5
= 362 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13258 13319
imp 13320 89
imp 13321 13266
+ 7110 5
= 13323 449
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 811 13328
imp 13329 89
imp 820 13330
all 13331
= 501 285
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 283 13337
imp 13338 89
= 294 501
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 283 13344
imp 13345 89
imp 13339 13346
all 13347
all 13348
spec 305 127 1397
spec 13349 112 13350
spec 13332 17 13351
spec 13322 5 13352
mp 321 13353 1397
mp 13246 13313 13354
spec 13322 1 13352
mp 333 13356 1397
mp 12813 13355 13357
intro 13358
intro 13359
gen 13360
gen 13361
gen 13362
gen 13363
gen 13364
mp 340 13238 13365
intro 13366
mp 291 1397 12863
intro 13368
dne 13369
mp 283 1397 13370
spec 13241 1 1397
= 12876 1
subst 13373 285 127 6817 12883
mp 295 13372 13374
intro 13375
mp 13243 1397 13376
intro 13377
gen 13378
mp 288 6807 13379
intro 13380
dne 13381
mp 298 13371 13382
intro 13383
intro 13384
gen 13385
gen 13386
gen 13387
gen 13388
mp 306 13367 13389
intro 13390
imp 236 89
all 13392
= 232 13021
= 7462 2887
= 127 112
imp 13395 13396
= 2844 13
= 225 5
imp 13398 13399
all 13400
spec 46 112 1397
spec 13401 17 13402
spec 13397 231 13403
+ 10704 127
= 13405 1
= 362 1
+ 10243 112
+ 10704 112
= 13408 13409
imp 632 5031
imp 121 13411
spec 214 5 1397
spec 13412 1 13413
= 386 226
imp 13415 89
all 13416
imp 13417 89
= 224 444
imp 13419 89
all 13420
imp 13421 89
+ 521 112
= 13423 362
+ 10243 127
= 13425 362
imp 13426 204
imp 13424 13427
imp 13422 13428
= 1364 1020
imp 13430 89
all 13431
imp 13432 89
+ 1314 127
= 13434 449
* 444 1
+ 13436 225
= 13437 449
imp 13438 204
imp 13435 13439
imp 13433 13440
all 13441
= 1527 1741
imp 13443 89
all 13444
imp 13445 89
+ 1707 225
= 13447 501
* 1020 1
+ 13449 17
= 13450 501
imp 13451 204
imp 13448 13452
imp 13446 13453
all 13454
all 13455
= 224 1401
imp 13457 89
all 13458
imp 13459 89
+ 1742 112
= 13461 939
* 1741 1
+ 13463 17
= 13464 939
imp 13465 204
imp 13462 13466
imp 13460 13467
all 13468
all 13469
all 13470
= 232 1437
= 235 1437
imp 13473 204
imp 13472 13474
imp 230 13475
all 13476
all 13477
all 13478
all 13479
spec 244 225 1397
spec 13480 127 13481
spec 13471 17 13482
spec 13456 112 13483
spec 13442 1 13484
spec 13429 5 13485
mp 13418 13486 1397
mp 236 13487 1397
mp 233 13488 1397
mp 108 13414 13489
= 1364 444
imp 13491 89
all 13492
imp 13493 89
= 13405 362
= 13408 362
imp 13496 632
imp 13495 13497
imp 13494 13498
= 1527 1020
imp 13500 89
all 13501
imp 13502 89
+ 1314 225
= 13504 449
+ 13436 127
= 13506 449
imp 13507 204
imp 13505 13508
imp 13503 13509
all 13510
= 5100 1741
imp 13512 89
all 13513
imp 13514 89
+ 1707 362
= 13516 501
imp 13517 13452
imp 13515 13518
all 13519
all 13520
spec 13471 112 13482
spec 13521 17 13522
spec 13511 5 13523
spec 13499 1 13524
mp 230 13525 1397
mp 233 13526 1397
mp 236 13527 1397
mp 204 13490 13528
subst 2794 5 1 13529 2796
subst 1699 1 5 13530 1922
refl 13021
law 13532
subst 13410 5 1 13531 13533
= 1 13423
refl 235
law 13536
subst 13535 235 225 1397 13537
subst 13407 235 13021 13534 13538
subst 13406 225 13021 13539 1397
mp 13394 13404 13540
mp 12249 1397 13541
intro 13542
gen 13543
mp 13393 1397 13544
intro 13545
dne 13546
mp 37 1397 13547
intro 13548
gen 13549
mp 255 1397 13550
intro 13551
dne 13552
intro 13553
mp 268 1397 1397
intro 13555
intro 13556
mp 270 1397 13557
intro 13558
dne 13559
mp 268 13554 13560
intro 13561
mp 270 1397 13098
intro 13563
dne 13564
mp 263 13562 13565
intro 13566
mp 271 13567 1397
intro 13568
mp 256 1397 1397
intro 13570
intro 13571
mp 258 1397 13572
intro 13573
dne 13574
mp 256 13569 13575
intro 13576
mp 250 1397 1397
intro 13578
intro 13579
mp 258 1397 13580
intro 13581
dne 13582
mp 250 13577 13583
intro 13584
mp 259 13585 1397
intro 13586
intro 13587
gen 13588
gen 13589
gen 13590
gen 13591
mp 277 13391 13592
intro 13593
s 13405
+ 13595 1
= 13596 13405
imp 13597 89
all 13598
imp 13599 89
spec 181 232 1397
+ 13423 1
= 13602 13405
imp 13603 89
all 13604
imp 13605 89
= 13596 13423
imp 13607 89
all 13608
imp 13609 89
+ 12691 225
s 13611
+ 13612 1
* 444 17
+ 13614 127
= 13613 13615
imp 13616 89
all 13617
imp 13618 89
+ 13615 1
= 13620 5
imp 13621 89
all 13622
imp 13623 89
= 13613 5
imp 13625 89
all 13626
imp 13627 89
imp 13624 13628
imp 13619 13629
* 1020 127
+ 13631 362
s 13632
+ 13633 1
= 13634 17
imp 13635 89
all 13636
imp 13637 89
= 13634 5
imp 13639 89
all 13640
imp 13641 89
imp 108 13642
imp 13638 13643
all 13644
s 232
spec 125 13646 1397
spec 13645 235 13647
spec 13630 232 13648
+ 10704 226
+ 13650 1
= 13651 13423
imp 13652 89
all 13653
imp 13654 89
= 13596 13650
imp 13656 89
all 13657
imp 13658 89
+ 12691 444
= 13613 13660
imp 13661 89
all 13662
imp 13663 89
+ 13660 1
= 13665 5
imp 13666 89
all 13667
imp 13668 89
imp 13669 13628
imp 13664 13670
spec 13645 13057 13647
spec 13671 235 13672
+ 10704 223
+ 13674 1
= 13675 13650
imp 13676 89
all 13677
imp 13678 89
= 13596 13674
imp 13680 89
all 13681
imp 13682 89
+ 12691 226
= 13613 13684
imp 13685 89
all 13686
imp 13687 89
+ 13684 1
= 13689 5
imp 13690 89
all 13691
imp 13692 89
imp 13693 13628
imp 13688 13694
+ 231 246
spec 13645 13696 13647
spec 13695 13057 13697
= 13646 13696
= 13595 1
imp 13700 13628
spec 110 13646 1397
spec 13701 13696 13702
= 1 13674
addS 231 112
law 13705
refl 13696
law 13707
subst 13704 13696 13646 13706 13708
mp 13699 13703 13709
mp 13683 13698 13710
+ 10704 1
= 13712 10704
imp 13713 89
all 13714
imp 13715 89
+ 12691 1
= 13717 12691
imp 13718 89
all 13719
imp 13720 89
= 1364 5
imp 13722 89
all 13723
imp 13724 89
+ 12691 5
= 13689 13726
imp 13727 89
all 13728
imp 13729 89
imp 13725 13730
imp 13721 13731
+ 13631 1
= 13733 13631
imp 13734 89
all 13735
imp 13736 89
+ 13631 17
+ 13738 1
+ 13631 5
= 13739 13740
imp 13741 89
all 13742
imp 13743 89
imp 108 13744
imp 13737 13745
all 13746
+ 5214 1
= 13748 112
imp 13749 89
all 13750
imp 13751 89
+ 5214 17
+ 13753 1
= 13754 135
imp 13755 89
all 13756
imp 13757 89
imp 108 13758
imp 13752 13759
all 13760
all 13761
spec 144 231 1397
spec 13762 231 13763
spec 13747 246 13764
spec 13732 223 13765
spec 92 231 1397
mp 13716 13766 13767
mp 230 13768 1397
mp 13679 13711 13769
mp 13659 13673 13770
+ 521 1
= 13772 13423
imp 13773 89
all 13774
imp 13775 89
= 13651 521
imp 13777 89
all 13778
imp 13779 89
= 13665 13614
imp 13781 89
all 13782
imp 13783 89
+ 13614 1
= 13785 5
imp 13786 89
all 13787
imp 13788 89
imp 13789 13669
imp 13784 13790
+ 13631 1020
+ 13792 1
= 13793 17
imp 13794 89
all 13795
imp 13796 89
= 13793 5
imp 13798 89
all 13799
imp 13800 89
imp 108 13801
imp 13797 13802
all 13803
spec 125 13057 1397
spec 13804 234 13805
spec 13791 235 13806
* 226 168
+ 13808 1
= 13809 521
imp 13810 89
all 13811
imp 13812 89
= 13651 13808
imp 13814 89
all 13815
imp 13816 89
* 444 246
= 13665 13818
imp 13819 89
all 13820
imp 13821 89
+ 13818 1
= 13823 5
imp 13824 89
all 13825
imp 13826 89
imp 13827 13669
imp 13822 13828
spec 13804 13053 13805
spec 13829 234 13830
= 13057 13053
= 13650 1
imp 13833 13669
spec 110 13057 1397
spec 13834 13053 13835
= 1 13808
mulS 223 5
law 13838
refl 13053
law 13840
subst 13837 13053 13057 13839 13841
mp 13832 13836 13842
mp 13817 13831 13843
= 13823 1314
imp 13845 89
all 13846
imp 13847 89
imp 4240 13848
imp 12690 13849
= 5100 1020
imp 13851 89
all 13852
imp 13853 89
* 1020 17
+ 13855 1
= 13856 1707
imp 13857 89
all 13858
imp 13859 89
imp 108 13860
imp 13854 13861
all 13862
= 5113 112
imp 13864 89
all 13865
imp 13866 89
* 1741 17
+ 13868 1
= 13869 148
imp 13870 89
all 13871
imp 13872 89
imp 108 13873
imp 13867 13874
all 13875
all 13876
spec 157 223 1397
spec 13877 223 13878
spec 13863 6 13879
spec 13850 1 13880
mp 12686 13881 12724
mp 186 13882 1397
mp 13813 13844 13883
mp 13780 13807 13884
= 235 235
spec 13774 17 1397
mp 13886 13887 13537
intro 13888
mp 13776 13885 13889
mp 13655 13771 13890
mp 13610 13649 13891
= 235 232
= 13423 1
imp 13894 13624
spec 110 235 1397
spec 13895 232 13896
= 1 13405
refl 232
law 13899
subst 13898 232 225 1397 13900
subst 13894 225 232 13901 1397
mp 13893 13897 13902
mp 13606 13892 13903
mp 13600 13601 13904
intro 13905
imp 204 89
spec 221 1 1397
spec 220 5 13908
mp 13907 13909 1397
mp 186 13906 13910
intro 13911
dne 13912
intro 13913
intro 13914
intro 13915
gen 13916
gen 13917
gen 13918
gen 13919
gen 13920
gen 13921
mp 245 13594 13922
intro 13923
imp 1699 89
spec 209 5 9338
imp 640 632
spec 206 5 1397
spec 13927 1 13928
mp 200 13929 1397
mp 204 13926 13930
spec 11884 1 11885
subst 1699 1 5 1397 1922
mp 104 13932 13933
mp 108 1397 13934
intro 13935
mp 13925 13931 13936
intro 13937
gen 13938
gen 13939
mp 222 13924 13940
intro 13941
spec 4253 1 4254
spec 9101 5 13943
spec 5034 1 5035
mp 108 13945 1397
mp 187 13946 1397
mp 186 13944 13947
mp 204 13948 1397
mp 4227 4228 13949
intro 13950
dne 13951
intro 13952
intro 13953
gen 13954
gen 13955
mp 215 13942 13956
intro 13957
mp 192 11614 1397
= 224 112
imp 13960 89
all 13961
imp 13962 89
spec 13961 1 1397
+ 223 5
= 13965 1
= 1 133
refl 135
law 13968
subst 13967 135 17 1397 13969
subst 7329 17 135 13970 7336
= 13965 128
+ 51 2887
+ 112 193
+ 127 6
= 1 13975
= 13975 1
+ 127 7674
= 13978 1
+ 51 3800
= 13980 415
spec 7904 1 7905
refl 3779
law 13983
subst 13981 113 2887 13982 13984
+ 127 415
+ 51 128
= 13986 13987
spec 7916 51 7917
spec 13988 1 13989
subst 13979 3779 13973 13985 13990
= 13975 128
refl 13974
law 13993
subst 13992 193 415 10115 13994
subst 13977 3778 13973 13991 13995
subst 13976 13974 13973 13996 13994
+ 2839 1
+ 3776 5
= 13999 1
+ 3776 1
= 14001 13987
spec 9507 112 9508
spec 14002 1 14003
subst 14000 3779 13973 13985 14004
= 13965 13
refl 386
law 14007
subst 14006 246 2839 8500 14008
subst 13966 13998 13973 14005 14009
subst 13966 13973 13974 13997 14010
subst 13972 193 5 10853 14011
subst 13966 135 17 13971 14012
mp 9096 13964 14013
intro 14014
mp 13963 1397 14015
intro 14016
gen 14017
mp 196 13959 14018
intro 14019
dne 14020
mp 9099 1397 14021
intro 14022
= 112 113
subst 14024 0 1 11621 3499
subst 1563 25 5 1397 14025
mp 37 1397 14026
intro 14027
dne 14028
mp 9099 1397 14029
intro 14030
mp 192 14023 14031
intro 14032
dne 14033
mp 9099 1397 14034
intro 14035
gen 14036
mp 107 1397 14037
intro 14038
dne 14039
intro 14040
intro 14041
gen 14042
gen 14043
mp 211 13958 14044
intro 14045
imp 186 89
= 8 168
imp 14048 89
all 14049
imp 14050 89
imp 14047 14051
all 14052
imp 206 14053
all 14054
imp 97 89
imp 14056 11649
all 14057
ind 206
mp 97 1397 9107
intro 14060
dne 14061
intro 14062
gen 14063
mp 14058 14059 14064
= 25 246
imp 14066 89
all 14067
imp 14068 89
spec 175 1 1397
spec 174 17 14070
imp 11711 677
spec 14072 1 1397
= 224 6
imp 14074 89
all 14075
imp 14076 89
imp 853 14077
spec 175 17 1397
spec 14078 1 14079
mp 121 14080 1397
subst 4250 193 5 10853 14081
mp 9099 1397 14082
intro 14083
mp 640 14073 14084
mp 632 14071 14085
subst 11707 193 5 10853 14086
mp 14069 1397 14087
intro 14088
gen 14089
mp 196 13959 14090
intro 14091
dne 14092
mp 14051 1397 14093
intro 14094
spec 97 6 1397
subst 11632 0 1 11621 14096
mp 14051 1397 14097
intro 14098
mp 192 14095 14099
intro 14100
dne 14101
intro 14102
gen 14103
intro 14104
gen 14105
mp 14055 14065 14106
mp 207 14046 14107
intro 14108
= 193 0
imp 14110 89
= 6 193
imp 14112 89
all 14113
imp 14114 89
imp 14111 14115
imp 198 14116
all 14117
= 0 0
imp 14119 89
= 0 193
imp 14121 89
all 14122
imp 14123 89
imp 14120 14124
ind 198
refl 0
law 14127
mp 14119 1397 14128
intro 14129
dne 14130
intro 14131
mp 14125 14126 14132
= 193 193
spec 14113 1 1397
refl 193
law 14136
mp 14134 14135 14137
intro 14138
intro 14139
intro 14140
gen 14141
mp 14118 14133 14142
mp 199 14109 14143
intro 14144
mp 186 13944 1397
spec 110 1 1397
spec 109 5 14147
subst 2794 5 1 1397 2796
mp 1699 14148 14149
mp 204 14146 14150
mp 4227 4228 14151
intro 14152
intro 14153
gen 14154
gen 14155
mp 190 14145 14156
intro 14157
nz 1
law 14159
+ 5 193
= 14161 10073
+ 1 6
= 14163 4186
= 6 0
imp 14164 14165
+ 1 168
= 14167 13
= 168 5
imp 14168 14169
all 14170
spec 46 193 1397
spec 14171 0 14172
spec 14166 5 14173
+ 17 6
= 14175 1
= 1 2894
refl 10073
law 14178
subst 14177 10073 5 10077 14179
subst 10053 5 10073 14180 1397
+ 17 7674
= 14182 1
+ 17 415
= 14184 10062
spec 7758 51 7759
spec 14185 1 14186
subst 14183 8956 10050 10060 14187
= 14175 25
refl 14161
law 14190
subst 14189 193 415 10115 14191
subst 14176 8955 10050 14188 14192
subst 14176 10050 7 10092 14193
subst 14176 7 10073 14181 14194
mp 14162 14174 14195
mp 14110 14160 14196
mp 89 1397 14197
intro 14198
gen 14199
mp 179 1397 14200
intro 14201
dne 14202
intro 14203
gen 14204
mp 182 14158 14205
intro 14206
spec 11995 1 1397
+ 246 5
= 14209 193
= 1 135
refl 25
law 14212
subst 14211 25 5 1397 14213
subst 2794 5 25 14214 2796
= 14209 1
+ 51 42
s 25
s 135
= 1 14219
= 14219 1
+ 42 51
+ 5 112
+ 14223 51
= 14224 1
+ 1 2837
spec 8957 17 8959
+ 1 2886
+ 5 2891
= 14229 8
refl 14228
law 14231
subst 14230 2886 2837 2890 14232
+ 14223 1
= 14234 7756
spec 22 17 7458
spec 14235 51 14236
subst 14225 14228 14226 14233 14237
subst 14225 14226 14217 14227 14238
s 42
= 1 14224
+ 42 0
s 14242
+ 14223 0
s 14244
= 14245 193
add0 42
law 14247
refl 14243
law 14249
subst 14246 14242 42 14248 14250
addS 42 0
law 14252
subst 14225 14243 14240 14251 14253
refl 14222
law 14255
subst 14241 14222 14240 14254 14256
= 14219 193
spec 2888 1 2889
refl 14218
law 14260
subst 14258 25 42 14259 14261
subst 14221 14240 14222 14257 14262
subst 14221 14222 14217 14239 14263
subst 14220 14218 14217 14264 14261
+ 2839 5
= 14266 1
+ 51 135
= 14268 415
refl 10062
law 14270
subst 14269 25 42 14259 14271
= 13998 3779
spec 9507 17 9508
spec 14273 1 14274
subst 14267 10062 14217 14272 14275
= 14209 13
refl 169
law 14278
subst 14277 168 2837 2910 14279
subst 14216 10061 14217 14276 14280
subst 14216 14217 14218 14265 14281
subst 14210 25 5 14215 14282
mp 170 14208 14283
intro 14284
mp 11997 1397 14285
intro 14286
gen 14287
mp 107 1397 14288
intro 14289
dne 14290
intro 14291
gen 14292
gen 14293
mp 176 14207 14294
intro 14295
spec 130 1 1397
+ 113 5
= 14298 18
= 3801 113
= 3800 112
imp 14300 14301
= 5619 8
= 5618 5
imp 14303 14304
all 14305
spec 40 113 1397
spec 14306 17 14307
spec 14302 5 14308
+ 3800 17
= 14310 1
+ 1 14223
+ 133 5
= 1 14313
= 14313 1
+ 3739 5
= 14316 1
+ 5 2887
spec 32 112 7774
+ 17 3800
= 14320 25
refl 7756
law 14322
subst 14321 113 2887 13982 14323
+ 3739 1
+ 17 128
= 14325 14326
spec 7415 112 7416
spec 14327 1 14328
subst 14317 7756 14318 14324 14329
subst 14317 14318 14312 14319 14330
= 14313 13
spec 7904 5 7905
refl 159
law 14334
subst 14332 135 14223 14333 14335
subst 14315 14234 14312 14331 14336
subst 14314 159 14312 14337 14335
+ 2887 5
+ 5 127
+ 14340 17
= 14341 1
+ 1 135
+ 5 133
= 14344 8
refl 14343
law 14346
subst 14345 135 14223 14333 14347
+ 14340 1
= 14349 3782
spec 22 112 7458
spec 14350 5 14351
subst 14342 14343 14312 14348 14352
= 14310 42
refl 14298
law 14355
subst 14354 113 2887 13982 14356
subst 14311 14339 14312 14353 14357
subst 14311 14312 159 14338 14358
subst 14311 159 18 1397 14359
mp 14299 14309 14360
mp 114 14297 14361
intro 14362
mp 132 1397 14363
intro 14364
gen 14365
mp 162 1397 14366
intro 14367
dne 14368
intro 14369
gen 14370
gen 14371
gen 14372
mp 167 14296 14373
intro 14374
+ 1134 1
= 14376 146
imp 14377 89
all 14378
imp 14379 89
+ 1181 1
= 14381 1134
imp 14382 89
all 14383
imp 14384 89
+ 1056 3664
+ 1134 14386
= 14387 146
spec 14383 14386 1397
+ 2832 64
+ 1181 14390
= 14391 548
= 1 7298
refl 769
law 14394
subst 14393 769 127 1397 14395
subst 6814 127 769 14396 6816
* 7298 5
+ 2832 14398
+ 1181 14399
* 7298 1
= 14400 14401
= 1 3800
refl 113
law 14404
subst 14403 113 17 1397 14405
subst 7329 17 113 14406 7336
= 14400 1
+ 1056 989
+ 2691 14409
+ 64 14410
* 769 113
* 7298 3800
= 1 14413
= 14413 1
+ 5 225
* 14416 2887
+ 17 362
* 14418 14340
= 14419 1
+ 64 1056
+ 2691 989
+ 14421 14422
+ 8146 2832
+ 363 4279
+ 14424 14425
= 14426 1
+ 1056 14422
+ 64 14428
+ 2832 14425
+ 8146 14430
= 14431 8163
+ 2832 7385
+ 363 9492
= 14433 14434
spec 10523 2691 10524
spec 14435 989 14436
refl 14429
law 14438
subst 14432 14428 14410 14437 14439
+ 14424 1
+ 8146 9492
= 14441 14442
spec 8273 1056 8274
spec 14443 14422 14444
subst 14427 14429 14411 14440 14445
* 5 2887
* 225 2887
+ 14447 14448
* 17 14340
* 362 14340
+ 14450 14451
= 14452 1
+ 14421 14448
+ 14424 14451
= 14455 14441
= 14451 1
+ 2856 1134
+ 2874 1181
= 14459 1
+ 2691 1134
+ 363 1181
= 14462 7385
spec 7986 112 7987
refl 14461
law 14465
subst 14463 1134 989 14464 14466
+ 1 1181
= 14459 14468
refl 14458
law 14470
subst 14469 2856 2691 7988 14471
subst 14460 14461 14422 14467 14472
* 449 8
* 449 5
+ 14475 10667
= 14474 14476
all 14477
spec 74 225 1397
spec 14478 1 14479
spec 2877 112 14480
subst 14457 14458 14422 14473 14481
refl 14454
law 14483
subst 14456 14448 14422 14482 14484
+ 1 14451
= 14452 14486
= 14450 1
+ 59 1056
+ 69 2832
= 14490 10360
refl 14489
law 14492
subst 14491 59 64 9552 14493
spec 7527 1 7528
spec 72 112 14495
subst 14488 14489 14421 14494 14496
refl 14449
law 14498
subst 14487 14447 14421 14497 14499
subst 14453 14454 14423 14485 14500
* 14418 1
+ 70 2875
= 14502 14503
* 135 1
+ 606 59
= 14505 14506
all 14507
spec 80 5 1397
spec 14508 225 14509
spec 14504 2887 14510
subst 14420 14449 14423 14501 14511
subst 14420 14423 14411 14446 14512
* 14416 113
* 14418 3800
= 14515 14502
refl 14514
law 14517
subst 14516 113 2887 13982 14518
* 1 3800
= 14413 14520
spec 7619 5 7620
refl 14412
law 14523
subst 14521 769 14416 14522 14524
subst 14415 14514 14417 14519 14525
subst 14415 14417 14411 14513 14526
subst 14414 14412 14411 14527 14524
+ 2691 1056
+ 64 14529
+ 989 14530
+ 363 2832
+ 8146 14532
+ 4279 14533
= 14534 1
+ 989 14529
+ 64 14536
+ 4279 14532
+ 8146 14538
= 14539 8163
= 14538 1
+ 989 1056
+ 2691 14542
+ 4279 2832
+ 363 14544
= 14545 7385
+ 4279 1
+ 1 4279
= 14547 14548
spec 15 989 1397
spec 14549 1056 14550
refl 14543
law 14552
subst 14546 14542 14409 14551 14553
+ 4279 7385
+ 363 14547
= 14555 14556
+ 4479 8
+ 4479 1
+ 5 14559
= 14558 14560
all 14561
spec 34 989 1397
spec 14562 2691 14563
spec 14557 1056 14564
subst 14541 14543 14410 14554 14565
refl 14537
law 14567
subst 14540 14536 14410 14566 14568
+ 4279 8163
+ 8146 14547
= 14570 14571
spec 14562 64 14563
spec 14572 14529 14573
subst 14535 14537 14411 14569 14574
* 769 1
+ 1056 14576
+ 989 14577
+ 4279 14399
= 14579 14547
= 14399 1
+ 64 2691
+ 1056 14582
+ 8146 363
+ 2832 14584
= 14585 1
+ 1056 2691
+ 64 14587
+ 2832 363
+ 8146 14589
= 14590 8163
spec 10361 2691 10362
refl 14588
law 14593
subst 14591 14587 14529 14592 14594
+ 2832 8163
= 14596 14442
spec 10523 64 10524
spec 14597 2691 14598
subst 14586 14588 14530 14595 14599
= 14399 9492
= 14398 1
* 14416 1
* 14418 5
= 14604 1
+ 59 2856
+ 69 2874
= 14607 1
+ 64 2856
+ 8146 2874
= 14610 8163
refl 14609
law 14612
subst 14611 2856 2691 7988 14613
= 14607 7992
refl 14606
law 14616
subst 14615 59 64 9552 14617
subst 14608 14609 14582 14614 14618
spec 14504 1 14510
subst 14605 14606 14582 14619 14620
= 14398 64
refl 14576
law 14623
subst 14622 769 14416 14522 14624
subst 14602 14603 14582 14621 14625
refl 14577
law 14627
subst 14601 14576 14582 14626 14628
subst 14581 14583 14530 14600 14629
refl 14578
law 14631
subst 14580 14577 14530 14630 14632
+ 1 14399
= 14400 14634
+ 1134 14577
refl 14636
law 14637
subst 14635 1134 989 14464 14638
subst 14408 14578 14531 14633 14639
subst 14408 14531 14411 14575 14640
subst 14408 14411 14412 14528 14641
subst 14402 113 17 14407 14642
subst 14392 769 127 14397 14643
mp 14388 14389 14644
intro 14645
mp 14385 1397 14646
intro 14647
gen 14648
mp 116 1397 14649
intro 14650
dne 14651
mp 14380 1397 14652
intro 14653
gen 14654
mp 131 1397 14655
intro 14656
dne 14657
intro 14658
intro 14659
gen 14660
gen 14661
gen 14662
gen 14663
mp 158 14375 14664
intro 14665
+ 3736 1
= 14667 133
imp 14668 89
all 14669
imp 14670 89
+ 1137 1
= 14672 3736
imp 14673 89
all 14674
imp 14675 89
+ 3736 8
= 14677 133
spec 14674 8 1397
+ 1137 18
= 14680 2887
+ 7298 1
= 14680 14682
= 14680 1
+ 5 3773
+ 1 14685
+ 769 113
+ 7298 3800
= 1 14688
= 14688 1
+ 14416 2887
+ 14418 14340
= 14692 1
+ 1 3773
+ 5 14694
spec 32 3773 7774
+ 225 2887
+ 5 14697
+ 362 14340
+ 17 14699
= 14700 25
= 14699 1
+ 1 3736
+ 5 1137
= 14704 8
spec 7619 112 7620
refl 14703
law 14707
subst 14705 3736 3773 14706 14708
+ 449 8
+ 5 5693
= 14710 14711
all 14712
spec 34 225 1397
spec 14713 1 14714
spec 3760 112 14715
subst 14702 14703 14694 14709 14716
refl 14698
law 14718
subst 14701 14697 14694 14717 14719
+ 14418 1
+ 17 3758
= 14721 14722
spec 7415 225 7416
spec 14723 2887 14724
subst 14693 14698 14695 14720 14725
subst 14693 14695 14686 14696 14726
+ 14416 113
+ 14418 3800
= 14729 14721
refl 14728
law 14731
subst 14730 113 2887 13982 14732
+ 1 3800
= 14688 14734
refl 14687
law 14736
subst 14735 769 14416 14522 14737
subst 14690 14728 14691 14733 14738
subst 14690 14691 14686 14727 14739
subst 14689 14687 14686 14740 14737
+ 3773 13
+ 127 362
+ 14743 7468
= 14744 1
+ 1 14416
+ 112 14746
+ 5 14418
+ 127 14748
= 14749 1
+ 112 14416
+ 1 14751
+ 127 14418
+ 5 14753
= 14754 8
+ 127 25
= 14756 14326
spec 7916 5 7917
spec 14757 225 14758
refl 14752
law 14760
subst 14755 14751 14685 14759 14761
spec 3783 14416 7924
subst 14750 14752 14686 14762 14763
+ 225 13
+ 112 14765
+ 362 7468
+ 127 14767
= 14768 128
= 14767 1
+ 1 769
+ 5 7298
= 14772 8
refl 14771
law 14774
subst 14773 769 14416 14522 14775
spec 3760 5 14715
subst 14770 14771 14746 14776 14777
refl 14766
law 14779
subst 14769 14765 14746 14778 14780
+ 14743 1
+ 127 3758
= 14782 14783
+ 769 1
= 14785 7913
all 14786
spec 23 112 1397
spec 14787 225 14788
spec 14784 13 14789
subst 14745 14766 14747 14781 14790
subst 14745 14747 14686 14764 14791
+ 3773 8
+ 14743 18
= 14794 14782
refl 14793
law 14796
subst 14795 8 13 7716 14797
+ 1 18
= 14680 14799
refl 14677
law 14801
subst 14800 3736 3773 14706 14802
subst 14684 14793 14742 14798 14803
subst 14684 14742 14686 14792 14804
subst 14684 14686 14687 14741 14805
subst 14683 113 17 14407 14806
subst 14681 769 127 14397 14807
mp 14678 14679 14808
intro 14809
mp 14676 1397 14810
intro 14811
gen 14812
mp 116 1397 14813
intro 14814
dne 14815
mp 14671 1397 14816
intro 14817
gen 14818
mp 131 1397 14819
intro 14820
dne 14821
intro 14822
intro 14823
gen 14824
gen 14825
gen 14826
gen 14827
mp 145 14666 14828
intro 14829
= 3781 17
spec 11907 8 1397
+ 225 18
= 14833 1
= 14833 13
= 1 5618
subst 14836 3800 112 1397 5762
refl 112
law 14838
subst 9294 112 3800 14837 14839
+ 1 14340
+ 5618 5
= 1 14842
= 14842 1
+ 5950 5
= 14845 1
+ 5 7462
spec 32 127 7774
+ 17 769
= 14849 25
spec 2845 1 2846
refl 3782
law 14852
subst 14850 128 7462 14851 14853
+ 5950 1
+ 17 2843
= 14855 14856
spec 7415 127 7416
spec 14857 1 14858
subst 14846 3782 14847 14854 14859
subst 14846 14847 14841 14848 14860
= 14842 13
spec 2845 5 2846
refl 3801
law 14864
subst 14862 3800 14340 14863 14865
subst 14844 14349 14841 14861 14866
subst 14843 3801 14841 14867 14865
+ 127 13
+ 225 7468
= 14870 1
+ 5 5618
= 14872 8
refl 14734
law 14874
subst 14873 3800 14340 14863 14875
spec 3761 1 3762
spec 7915 5 14877
subst 14871 14734 14841 14876 14878
= 14833 2843
refl 3781
law 14881
subst 14880 8 13 7716 14882
subst 14834 14869 14841 14879 14883
subst 14834 14841 3801 14868 14884
subst 14835 3800 112 14840 14885
subst 14834 113 17 14407 14886
mp 14831 14832 14887
intro 14888
mp 11909 1397 14889
intro 14890
gen 14891
mp 116 1397 14892
intro 14893
dne 14894
mp 6962 1397 14895
intro 14896
gen 14897
mp 116 1397 14898
intro 14899
dne 14900
intro 14901
intro 14902
gen 14903
gen 14904
gen 14905
mp 126 14830 14906
intro 14907
= 10073 1
spec 106 0 1397
= 2894 1
subst 14911 5 1 1397 10077
mp 14909 14910 14912
intro 14913
intro 14914
gen 14915
gen 14916
mp 111 14908 14917
intro 14918
= 4204 193
spec 100 51 1397
= 1 6
subst 14922 193 415 10115 14137
subst 10101 415 193 14923 10099
mp 14920 14921 14924
intro 14925
gen 14926
mp 103 14919 14927
intro 14928
spec 95 1 1397
spec 3 1 1397
mp 3 14930 14931
intro 14932
gen 14933
mp 98 14929 14934
intro 14935
= 4186 1
spec 90 0 1397
mp 14937 14938 10105
intro 14939
gen 14940
mp 93 14936 14941
intro 14942
* 69 193
* 5 193
* 17 14945
= 14944 14946
imp 84 14947
all 14948
* 59 0
* 1 0
* 5 14951
= 14950 14952
ind 84
* 69 0
= 14955 1
* 5 0
= 2626 70
= 1 14957
mul0 1
law 14960
refl 14951
law 14962
subst 14959 14951 0 14961 14963
refl 14957
law 14965
subst 14958 0 14951 14964 14966
= 1 2626
mul0 5
law 14969
subst 14968 14957 0 14970 14966
subst 11615 14957 14952 14967 14971
mul0 59
law 14973
subst 14956 0 14952 14972 14974
mp 14953 14954 14975
* 662 6
= 14977 1
+ 82 69
* 662 5
+ 14980 662
= 14981 1
+ 83 69
+ 10775 662
= 14984 1
+ 59 5
* 17 14986
+ 69 17
* 112 14988
= 14989 606
* 17 6
= 1 14991
mulS 5 1
law 14993
refl 14945
law 14995
subst 14992 14945 14986 14994 14996
refl 14987
law 14998
subst 14990 14986 14945 14997 14999
= 1 14989
+ 69 1
* 112 15002
+ 10775 606
= 15003 15004
spec 8339 59 8340
spec 15005 5 15006
subst 15001 14987 14983 15007 14999
subst 14985 14987 14946 15000 15008
= 14981 9855
refl 14979
law 15011
subst 15010 82 83 1397 15012
subst 14982 14983 14946 15009 15013
mulS 69 1
law 15015
subst 14978 14979 14946 15014 15016
intro 15017
gen 15018
mp 14949 14976 15019
gen 15020
gen 15021
mp 87 14943 15022
intro 15023
+ 112 17
* 15025 5
= 15026 1
* 1 18
* 5 15025
= 15029 1
+ 9460 64
+ 1056 8146
= 15032 1
+ 70 64
+ 148 8146
+ 148 1
= 15035 15036
spec 66 1 1397
spec 65 5 15038
refl 15034
law 15040
subst 15037 64 59 15039 15041
+ 1 8146
= 15032 15043
spec 65 17 15038
refl 15031
law 15046
subst 15044 9460 70 15045 15047
subst 15033 15034 77 15042 15048
* 5 113
+ 1056 59
= 15050 15051
spec 73 17 7563
spec 15052 5 15053
subst 15030 15031 77 15049 15054
* 15025 1
* 1 15025
= 15056 15057
spec 66 18 1397
spec 15058 1 15059
subst 15027 15028 77 15055 15060
gen 15061
gen 15062
gen 15063
mp 81 15024 15064
intro 15065
* 17 14161
* 17 193
+ 69 15068
= 15067 15069
imp 72 15070
all 15071
* 5 4186
+ 59 14957
= 15073 15074
ind 72
* 17 10073
= 15077 1
= 69 1
+ 59 0
+ 69 0
= 15081 15002
refl 15080
law 15083
subst 15082 0 14957 14971 15084
= 1 15081
add0 59
law 15087
subst 15086 15080 59 15088 15084
subst 15079 15080 15074 15085 15089
= 15077 70
refl 15073
law 15092
subst 15091 4186 1 10105 15093
subst 15078 59 15074 15090 15094
mp 15075 15076 15095
* 112 14175
= 15097 1
* 17 9
s 18
* 112 15100
= 15101 1
+ 68 17
* 112 18
+ 15104 112
= 15105 1
+ 71 17
+ 662 148
+ 15108 112
= 15109 1
+ 70 17
+ 69 15111
+ 148 112
+ 662 15113
+ 662 1
= 15114 15115
* 112 6
= 1 15117
mulS 17 1
law 15119
refl 15068
law 15121
subst 15118 15068 15111 15120 15122
refl 15112
law 15124
subst 15116 15111 15068 15123 15125
+ 15108 1
+ 662 15036
= 15127 15128
+ 2984 5
+ 15130 1
+ 2984 8
= 15131 15132
all 15133
spec 23 69 1397
spec 15134 70 15135
spec 15129 17 15136
subst 15110 15112 15069 15126 15137
= 15105 2887
refl 15103
law 15140
subst 15139 68 71 1397 15141
subst 15106 15107 15069 15138 15142
mulS 17 8
law 15144
subst 15102 15103 15069 15143 15145
= 15097 606
addS 5 1
law 15148
refl 15067
law 15150
subst 15147 14161 9 15149 15151
subst 15098 15099 15069 15146 15152
intro 15153
gen 15154
mp 15072 15096 15155
gen 15156
gen 15157
mp 75 15066 15158
intro 15159
= 14945 12800
imp 65 15161
all 15162
= 14951 48
ind 65
= 14957 1
* 0 5
= 1 15167
spec 49 1 1397
refl 48
law 15170
subst 15168 48 0 15169 15171
subst 15166 0 48 15172 14961
mp 15164 15165 15173
= 14991 1
= 14988 1
+ 64 5
* 6 17
= 1 15178
spec 62 1 1397
spec 61 5 15180
refl 12800
law 15182
subst 15179 12800 15177 15181 15183
= 14988 42
refl 14986
law 15186
subst 15185 59 64 1397 15187
subst 15176 15177 12800 15184 15188
subst 15175 14986 12800 15189 14994
intro 15190
gen 15191
mp 15163 15174 15192
gen 15193
mp 67 15160 15194
intro 15195
* 6 193
+ 14945 193
= 15197 15198
imp 61 15199
all 15200
+ 14951 0
= 12941 15202
ind 61
= 12945 1
+ 14957 0
= 1 15206
add0 14951
law 15208
refl 15202
law 15210
subst 15207 15202 14951 15209 15211
subst 11615 14951 15202 15212 14964
subst 15205 0 15202 15213 12949
mp 15203 15204 15214
* 168 6
= 15216 1
+ 10325 168
= 15218 1
+ 60 6
+ 69 5
+ 15221 168
= 15222 1
+ 60 5
s 15224
+ 15221 17
s 15226
= 15227 1
+ 14986 1
s 15229
+ 14988 5
s 15231
= 15232 1
+ 14986 193
+ 14988 6
= 15235 14163
refl 15234
law 15237
subst 15236 14986 14945 14997 15238
= 1 15235
addS 14986 1
law 15241
subst 15240 15234 15230 15242 15238
subst 15233 15234 15198 15239 15243
= 15227 193
+ 15221 1
+ 15002 5
= 15246 15247
+ 752 1
+ 15115 5
= 15249 15250
all 15251
spec 29 59 1397
spec 15252 1 15253
spec 15248 5 15254
refl 15225
law 15256
subst 15245 15224 15229 15255 15257
subst 15228 15230 15198 15244 15258
addS 60 5
law 15260
subst 15223 15225 15198 15259 15261
= 15218 14167
subst 15263 58 60 1397 13069
subst 15219 15220 15198 15262 15264
mulS 6 1
law 15266
subst 15217 13067 15198 15265 15267
intro 15268
gen 15269
mp 15201 15215 15270
gen 15271
mp 63 15196 15272
intro 15273
* 51 193
= 15275 193
imp 56 15276
all 15277
* 51 0
= 15279 0
ind 56
mul0 51
law 15282
mp 15280 15281 15283
* 51 6
= 15285 1
+ 55 51
+ 343 51
= 15288 1
+ 55 0
s 15290
+ 343 0
s 15292
= 15293 1
s 55
= 344 193
refl 15295
law 15297
subst 15296 55 1 1397 15298
= 15293 193
add0 55
law 15301
refl 15291
law 15303
subst 15300 15290 55 15302 15304
subst 15294 15295 193 15299 15305
addS 55 0
law 15307
subst 15289 15291 193 15306 15308
mulS 51 1
law 15310
subst 15286 15287 193 15309 15311
intro 15312
gen 15313
mp 15278 15284 15314
mp 57 15274 15315
intro 15316
= 7510 1
+ 14951 1
+ 14957 5
= 15320 1
= 15320 13
refl 15319
law 15323
subst 15322 14951 0 14961 15324
subst 15321 2 1 14931 15325
mulS 1 0
law 15327
subst 15318 15319 1 15326 15328
gen 15329
mp 54 15317 15330
intro 15331
* 0 193
= 15333 0
imp 49 15334
all 15335
* 0 0
= 15337 0
ind 49
mul0 0
law 15340
mp 15338 15339 15341
* 0 6
= 15343 1
+ 48 0
+ 15167 0
= 15346 1
add0 48
law 15348
subst 15347 48 0 1397 15349
mulS 0 1
law 15351
subst 15344 15345 0 15350 15352
intro 15353
gen 15354
mp 15336 15342 15355
mp 50 15332 15356
intro 15357
= 113 25
imp 15359 12249
= 128 8
= 127 5
imp 15361 15362
all 15363
spec 40 17 1397
spec 15364 5 15365
spec 15360 1 15366
= 135 1
= 14223 1
spec 14 5 10098
subst 15369 13 8 15370 1397
subst 15368 42 8 15371 14259
mp 36 15367 15372
intro 15373
gen 15374
gen 15375
gen 15376
mp 47 15358 15377
intro 15378
+ 17 193
= 15380 14161
imp 15381 37
imp 38 15382
all 15383
= 10073 4186
imp 15385 104
ind 38
subst 14911 4186 1 10105 1397
subst 5031 10073 1 15388 14180
intro 15389
mp 15386 15387 15390
= 14218 9
inj 25 8
law 15393
+ 112 6
= 15395 1
subst 15396 14161 9 15149 1397
= 1 15395
addS 17 1
law 15399
refl 15380
law 15401
subst 15398 15380 14218 15400 15402
subst 14221 15380 9 15397 15403
mp 15392 15394 15404
mp 36 1397 15405
intro 15406
intro 15407
gen 15408
mp 15384 15391 15409
gen 15410
gen 15411
mp 41 15379 15412
intro 15413
+ 112 18
= 15415 1
+ 15025 5
= 15417 1
+ 7468 1
+ 17 112
+ 15420 1
= 15421 8190
spec 7415 17 7416
spec 15422 1 15423
= 15417 13
spec 2888 5 2889
refl 19
law 15427
subst 15425 18 7468 15426 15428
subst 15418 15419 31 15424 15429
= 1 15417
+ 15025 1
= 15432 8189
spec 3803 5 3804
spec 15433 1 15434
subst 15431 19 20 15435 15428
subst 15416 19 31 15430 15436
gen 15437
gen 15438
gen 15439
mp 35 15414 15440
intro 15441
+ 17 13
+ 135 17
= 1 15444
spec 3803 1 3804
spec 7414 5 15446
refl 26
law 15448
subst 15445 26 15443 15447 15449
= 15415 113
refl 20
law 15452
subst 15451 8 13 7716 15453
subst 15416 15443 26 15450 15454
subst 15418 20 26 15455 15435
gen 15456
gen 15457
gen 15458
mp 30 15442 15459
intro 15460
+ 18 193
+ 17 14161
= 15462 15463
imp 21 15464
all 15465
+ 8 0
+ 5 4186
= 15467 15468
ind 21
+ 18 0
= 15471 1
= 18 25
= 1 10073
refl 4186
law 15475
subst 15474 4186 1 10105 15476
refl 8
law 15478
subst 15473 1 4186 15477 15479
add0 8
law 15481
subst 15472 8 15468 15480 15482
mp 15469 15470 15483
+ 15025 6
= 15485 1
s 19
s 15417
= 15488 1
s 20
s 15415
= 15491 1
+ 17 9
+ 112 15100
= 15494 113
= 1 14175
subst 15496 14161 9 15149 14191
refl 15493
law 15498
subst 15495 9 14161 15497 15499
= 1 15494
addS 17 8
law 15502
subst 15501 15493 15490 15503 15499
subst 15492 15493 15463 15500 15504
= 15488 193
refl 15487
law 15507
subst 15506 19 20 1397 15508
subst 15489 15490 15463 15505 15509
addS 18 1
law 15511
subst 15486 15487 15463 15510 15512
intro 15513
gen 15514
mp 15466 15484 15515
gen 15516
gen 15517
mp 24 15461 15518
intro 15519
= 14161 10045
imp 14 15521
all 15522
= 4186 2
ind 14
+ 0 5
= 1 15526
refl 2
law 15528
subst 15527 2 1 14931 15529
subst 14909 1 2 15530 10105
mp 15524 15525 15531
= 15100 1
s 13
= 1 10048
spec 11 1 1397
spec 10 5 15536
subst 15535 10045 15534 15537 10117
= 15100 193
refl 9
law 15540
subst 15539 8 13 1397 15541
subst 15533 15534 10045 15538 15542
subst 14176 9 10045 15543 15149
intro 15544
gen 15545
mp 15523 15532 15546
gen 15547
mp 16 15520 15548
intro 15549
+ 6 193
s 14161
= 15551 15552
imp 10 15553
all 15554
+ 193 0
= 15556 10102
ind 10
+ 6 0
= 15559 1
subst 14112 1 4186 15477 14137
add0 193
law 15562
subst 15560 193 10102 15561 15563
mp 15557 15558 15564
+ 168 6
= 15566 1
s 7
s 10051
= 15569 1
s 9
s 15100
= 15572 193
refl 15571
law 15574
subst 15573 9 14161 15497 15575
= 15569 193
refl 15568
law 15578
subst 15577 7 9 1397 15579
subst 15570 15571 15552 15576 15580
addS 6 1
law 15582
subst 15567 15568 15552 15581 15583
intro 15584
gen 15585
mp 15555 15565 15586
gen 15587
mp 12 15550 15588
intro 15589
+ 0 193
= 15591 193
imp 3 15592
all 15593
+ 0 0
= 15595 0
ind 3
add0 0
law 15598
mp 15596 15597 15599
+ 0 6
= 15601 1
s 2
s 15526
= 15604 193
refl 15603
law 15606
subst 15605 2 1 1397 15607
addS 0 1
law 15609
subst 15602 15603 193 15608 15610
intro 15611
gen 15612
mp 15594 15600 15613
mp 4 15590 15614"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = ((n2 * n2) * n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)))))))))) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)))))))))) → (n3 = ((n2 * n2) * n2)))))))) :=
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
