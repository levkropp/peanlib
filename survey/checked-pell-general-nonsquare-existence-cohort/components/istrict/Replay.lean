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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
v n2
* 2 16
+ 22 11
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 2
v n9
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
* 31 4
s 40
= 39 41
imp 42 6
all 43
imp 44 6
* 2 41
+ 46 14
= 0 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 45 52
imp 53 6
s 12
* 14 55
s 56
+ 57 2
s 31
* 59 4
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 56
= 0 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
imp 54 74
imp 37 75
all 76
all 77
s 4
+ 79 2
v n7
s 81
* 82 14
s 83
= 80 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 4
= 21 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 97 6
imp 78 98
imp 99 6
imp 100 6
imp 30 101
imp 102 6
imp 103 6
all 104
imp 105 6
imp 106 6
all 107
imp 108 6
v n5
= 32 110
imp 111 6
all 112
imp 113 6
s 55
v n10
* 115 116
s 115
+ 117 118
* 14 119
s 120
+ 121 2
= 122 61
imp 123 6
all 124
imp 125 6
+ 66 120
= 0 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 126 132
imp 133 6
imp 54 134
imp 114 135
all 136
all 137
s 110
+ 139 2
* 79 14
s 141
= 140 142
imp 143 6
all 144
imp 145 6
* 2 142
+ 147 110
= 21 148
imp 149 6
all 150
imp 151 6
imp 152 6
imp 146 153
imp 154 6
imp 155 6
imp 138 156
imp 157 6
imp 158 6
imp 30 159
imp 160 6
imp 161 6
all 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
imp 109 168
imp 169 6
imp 170 6
all 171
imp 172 6
v n8
= 32 174
imp 175 6
all 176
imp 177 6
imp 178 75
all 179
all 180
v n6
s 182
* 183 14
s 184
= 80 185
imp 186 6
all 187
imp 188 6
* 2 185
+ 190 4
= 21 191
imp 192 6
all 193
imp 194 6
imp 195 6
imp 189 196
imp 197 6
imp 198 6
imp 181 199
imp 200 6
imp 201 6
imp 30 202
imp 203 6
imp 204 6
all 205
imp 206 6
imp 207 6
all 208
imp 209 6
= 3 142
imp 211 6
all 212
imp 213 6
+ 147 0
= 21 215
imp 216 6
all 217
imp 218 6
imp 219 6
imp 214 220
imp 221 6
imp 222 6
imp 138 223
imp 224 6
imp 225 6
imp 30 226
imp 227 6
imp 228 6
all 229
imp 230 6
imp 231 6
all 232
imp 233 6
imp 234 6
imp 210 235
imp 236 6
imp 237 6
all 238
imp 239 6
= 32 14
imp 241 6
all 242
imp 243 6
imp 240 244
imp 173 245
imp 9 246
all 247
all 248
all 249
all 250
all 251"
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
s 127
+ 216 1
= 217 112
imp 218 89
all 219
imp 220 89
+ 51 1
= 222 17
imp 223 89
all 224
imp 225 89
s 146
+ 227 1
= 228 148
imp 229 89
all 230
imp 231 89
imp 108 232
imp 226 233
imp 221 234
all 235
all 236
all 237
all 238
= 7 17
imp 240 89
all 241
imp 242 89
imp 200 243
all 244
all 245
v n5
s 247
= 217 248
imp 249 89
all 250
imp 251 89
* 216 5
+ 253 112
= 254 247
* 216 1
+ 256 17
= 257 247
imp 258 204
imp 255 259
imp 252 260
all 261
all 262
all 263
all 264
all 265
all 266
s 112
= 169 268
imp 269 89
all 270
imp 271 89
* 268 1
+ 273 17
= 274 127
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
= 7 268
imp 282 89
all 283
imp 284 89
+ 273 5
= 286 127
imp 287 89
all 288
imp 289 89
imp 290 89
imp 285 291
imp 292 89
imp 293 104
imp 281 294
all 295
all 296
all 297
all 298
* 168 112
s 300
= 7 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 5
= 127 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
* 301 1
+ 315 5
= 316 127
imp 317 89
all 318
imp 319 89
imp 320 89
imp 305 321
imp 322 89
imp 314 323
all 324
all 325
all 326
all 327
* 268 127
s 329
= 169 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 17
= 247 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
= 7 330
imp 344 89
all 345
imp 346 89
+ 335 5
= 247 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 354 89
imp 355 104
imp 343 356
all 357
all 358
all 359
all 360
all 361
s 51
+ 363 1
* 51 5
s 365
= 364 366
imp 367 89
all 368
imp 369 89
* 1 366
+ 371 51
= 17 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
= 169 0
imp 380 89
all 381
imp 382 89
v n6
* 5 384
s 385
+ 386 1
s 168
* 388 112
s 389
= 387 390
imp 391 89
all 392
imp 393 89
* 1 390
+ 395 385
= 127 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 394 401
imp 402 89
imp 314 403
imp 383 404
all 405
all 406
+ 268 1
= 408 366
imp 409 89
all 410
imp 411 89
+ 371 112
= 17 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 420 89
imp 407 421
imp 422 89
imp 423 89
imp 379 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
= 1 51
imp 432 433
all 434
all 435
= 222 6
imp 437 89
all 438
imp 439 89
all 440
= 286 17
imp 442 89
all 443
imp 444 89
imp 445 89
imp 285 446
imp 447 89
imp 448 89
all 449
imp 450 89
all 451
all 452
imp 323 314
all 454
all 455
all 456
all 457
imp 314 89
all 459
imp 460 89
all 461
all 462
all 463
s 384
= 169 465
imp 466 89
all 467
imp 468 89
v n7
* 5 470
s 471
+ 472 1
= 473 390
imp 474 89
all 475
imp 476 89
+ 395 471
= 127 478
imp 479 89
all 480
imp 481 89
imp 482 89
imp 477 483
imp 484 89
imp 314 485
imp 469 486
all 487
all 488
s 216
* 490 5
s 491
= 408 492
imp 493 89
all 494
imp 495 89
* 1 492
+ 497 112
= 17 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
imp 505 89
imp 489 506
imp 507 89
imp 508 89
imp 379 509
imp 510 89
imp 511 89
all 512
imp 513 89
imp 514 89
all 515
imp 516 89
= 169 470
imp 518 89
all 519
imp 520 89
v n8
* 5 522
s 523
+ 524 1
= 525 390
imp 526 89
all 527
imp 528 89
+ 395 523
= 127 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 529 535
imp 536 89
imp 314 537
imp 521 538
all 539
all 540
* 248 5
s 542
= 408 543
imp 544 89
all 545
imp 546 89
* 1 543
+ 548 112
= 17 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
imp 556 89
imp 541 557
imp 558 89
imp 559 89
imp 379 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
* 1 112
= 5 569
imp 570 89
imp 568 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 517 576
all 577
all 578
all 579
= 222 5
imp 581 89
all 582
imp 583 89
= 222 69
imp 585 89
all 586
imp 587 89
imp 584 588
imp 226 589
all 590
all 591
= 169 384
imp 593 89
all 594
imp 595 89
imp 596 486
all 597
all 598
s 253
= 408 600
imp 601 89
all 602
imp 603 89
* 1 600
+ 605 112
= 17 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 604 611
imp 612 89
imp 613 89
imp 599 614
imp 615 89
imp 616 89
imp 379 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 584
all 626
all 627
imp 584 628
all 629
= 25 69
imp 631 89
all 632
imp 633 89
imp 584 634
all 635
all 636
= 70 5
imp 638 89
all 639
imp 640 89
imp 192 108
imp 641 642
all 643
all 644
* 5 247
s 646
+ 647 1
= 648 390
imp 649 89
all 650
imp 651 89
+ 395 646
= 127 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 652 658
imp 659 89
imp 314 660
imp 383 661
all 662
all 663
imp 379 89
imp 664 665
imp 666 89
imp 667 89
imp 379 668
imp 669 89
imp 670 89
all 671
imp 672 89
imp 673 89
all 674
imp 675 89
all 676
* 112 1
= 678 17
imp 679 89
all 680
imp 681 89
= 678 69
imp 683 89
all 684
imp 685 89
imp 682 686
all 687
all 688
all 689
imp 173 108
all 691
all 692
= 8 112
imp 694 89
all 695
imp 696 89
= 59 17
imp 698 89
all 699
imp 700 89
imp 697 701
imp 584 702
all 703
imp 121 89
imp 704 705
imp 706 89
imp 707 89
imp 584 708
imp 709 89
imp 710 89
all 711
imp 712 89
all 713
all 714
imp 584 197
all 716
* 5 5
* 5 718
s 719
= 58 720
imp 721 89
all 722
imp 723 89
imp 584 724
all 725
* 112 17
* 727 59
* 148 70
= 728 729
all 730
all 731
all 732
all 733
= 222 127
imp 735 89
all 736
imp 737 89
= 8 127
imp 739 89
all 740
imp 741 89
= 59 247
imp 743 89
all 744
imp 745 89
imp 742 746
imp 584 747
all 748
= 25 112
imp 750 89
all 751
imp 752 89
* 168 247
s 754
* 755 5
* 268 247
s 757
* 758 1
s 759
= 756 760
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
imp 243 767
imp 753 768
imp 749 769
imp 738 770
all 771
all 772
all 773
all 774
s 70
* 5 776
+ 777 1
* 17 778
s 779
s 69
* 781 776
= 780 782
all 783
all 784
all 785
= 59 112
imp 787 89
all 788
imp 789 89
imp 204 790
imp 584 791
all 792
= 7 112
imp 794 89
all 795
imp 796 89
* 6 127
s 798
* 799 1
* 330 17
s 801
= 800 802
imp 803 89
all 804
imp 805 89
imp 797 806
all 807
imp 808 89
all 809
imp 810 89
imp 793 811
imp 226 812
all 813
all 814
s 273
+ 727 5
* 816 817
+ 17 818
* 1 817
+ 820 17
* 821 268
+ 822 5
= 819 823
all 824
all 825
all 826
all 827
* 330 1
= 829 5
imp 830 89
all 831
imp 832 89
+ 247 5
= 834 336
imp 835 89
all 836
imp 837 89
imp 838 89
imp 334 839
imp 840 89
imp 833 841
imp 343 842
all 843
all 844
all 845
all 846
all 847
= 222 112
imp 849 89
all 850
imp 851 89
= 59 127
imp 853 89
all 854
imp 855 89
imp 697 856
imp 584 857
all 858
= 5 336
imp 860 89
all 861
imp 862 89
imp 863 89
imp 334 864
imp 865 89
= 169 247
imp 867 89
all 868
imp 869 89
* 168 384
s 871
= 7 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 5
= 470 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
= 112 878
imp 886 89
all 887
imp 888 89
imp 889 89
imp 876 890
imp 891 89
imp 885 892
imp 870 893
all 894
all 895
imp 896 89
imp 866 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 697 902
imp 859 903
imp 852 904
all 905
all 906
all 907
all 908
imp 314 742
all 910
all 911
all 912
all 913
= 128 5
imp 915 89
all 916
imp 917 89
* 168 127
s 919
= 7 920
imp 921 89
all 922
imp 923 89
* 1 920
+ 925 5
= 112 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 924 931
imp 932 89
imp 885 933
imp 870 934
all 935
all 936
imp 937 89
all 938
imp 939 89
imp 918 940
imp 704 941
imp 584 942
all 943
all 944
all 945
all 946
* 168 470
s 948
= 7 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 5
= 522 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 314
imp 596 963
all 964
all 965
imp 966 89
imp 613 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
all 975
all 976
all 977
all 978
* 168 522
s 980
= 7 981
imp 982 89
all 983
imp 984 89
v n9
* 1 981
+ 987 5
= 986 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 985 993
imp 994 89
imp 995 885
imp 870 996
all 997
all 998
= 169 112
imp 1000 89
all 1001
imp 1002 89
= 247 926
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 924 1008
imp 1009 89
imp 1010 885
imp 1003 1011
imp 999 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
* 112 247
s 1021
+ 1022 1
= 1023 492
imp 1024 89
all 1025
imp 1026 89
+ 497 1021
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 489 1036
imp 1037 89
imp 1038 89
imp 379 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 625 1047
all 1048
all 1049
all 1050
imp 625 89
all 1052
imp 1053 89
all 1054
all 1055
= 217 543
imp 1057 89
all 1058
imp 1059 89
+ 548 127
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 541 1069
imp 1070 89
imp 1071 89
imp 379 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 568 104
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 986
s 1087
+ 1088 1
= 1089 390
imp 1090 89
all 1091
imp 1092 89
+ 395 1087
= 127 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 314 1101
imp 596 1102
all 1103
all 1104
imp 1105 614
imp 1106 89
imp 1107 89
imp 379 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 522 384
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 247 112
s 1125
+ 1126 1
+ 384 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 379 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 625 1159
all 1160
all 1161
all 1162
= 169 522
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 465 5
s 1171
= 217 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 379 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 521 1102
all 1198
all 1199
imp 1200 557
imp 1201 89
imp 1202 89
imp 379 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 641
imp 1197 1212
imp 132 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 222 247
imp 1220 89
all 1221
imp 1222 89
imp 1211 108
imp 1197 1224
imp 132 1225
imp 1223 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 364 247
imp 1233 89
all 1234
imp 1235 89
imp 1211 186
imp 1197 1237
imp 221 1238
imp 1236 1239
all 1240
all 1241
all 1242
all 1243
all 1244
= 169 986
imp 1246 89
all 1247
imp 1248 89
s 363
* 5 1250
s 1251
+ 1252 1
= 1253 390
imp 1254 89
all 1255
imp 1256 89
+ 395 1251
= 127 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 314 1265
imp 1249 1266
all 1267
all 1268
s 470
* 1270 5
s 1271
= 408 1272
imp 1273 89
all 1274
imp 1275 89
* 1 1272
+ 1277 112
= 17 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1276 1283
imp 1284 89
imp 1285 89
imp 1269 1286
imp 1287 89
imp 1288 89
imp 379 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
s 1250
v n10
* 1298 1299
s 1298
+ 1300 1301
* 5 1302
s 1303
+ 1304 1
= 1305 390
imp 1306 89
all 1307
imp 1308 89
+ 395 1303
= 127 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 314 1317
imp 870 1318
all 1319
all 1320
+ 248 1
* 268 5
s 1323
= 1322 1324
imp 1325 89
all 1326
imp 1327 89
* 1 1324
+ 1329 247
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1328 1335
imp 1336 89
imp 1337 89
imp 1321 1338
imp 1339 89
imp 1340 89
imp 379 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1297 1350
imp 1351 89
imp 1352 89
all 1353
hyp
= 408 17
imp 1356 89
all 1357
imp 1358 89
v n11
* 1298 1360
+ 1361 1301
* 5 1362
s 1363
+ 1364 1
= 1365 390
imp 1366 89
all 1367
imp 1368 89
+ 395 1363
= 127 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 314 1377
imp 870 1378
all 1379
all 1380
imp 1381 1338
imp 1382 89
imp 1383 89
imp 379 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1297 1393
imp 1394 89
imp 1395 89
all 1396
imp 596 1378
all 1398
all 1399
+ 465 1
= 1401 600
imp 1402 89
all 1403
imp 1404 89
+ 605 384
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 1413 89
imp 1400 1414
imp 1415 89
imp 1416 89
imp 379 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
* 1298 470
+ 1426 1301
= 364 1427
imp 1428 89
all 1429
imp 1430 89
* 1298 522
+ 1432 1301
= 364 1433
imp 1434 89
all 1435
imp 1436 89
v n12
* 1298 1438
+ 1439 1301
* 5 1440
s 1441
+ 1442 1
= 1443 390
imp 1444 89
all 1445
imp 1446 89
+ 395 1441
= 127 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
imp 314 1455
imp 521 1456
all 1457
all 1458
+ 1270 1
= 1460 543
imp 1461 89
all 1462
imp 1463 89
+ 548 470
= 17 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1464 1470
imp 1471 89
imp 1472 89
imp 1459 1473
imp 1474 89
imp 1475 89
imp 379 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 596 1456
all 1485
all 1486
imp 1487 614
imp 1488 89
imp 1489 89
imp 379 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
= 1322 5
imp 1499 89
all 1500
imp 1501 89
imp 1498 1502
imp 1484 1503
imp 1359 1504
imp 1437 1505
* 1298 986
+ 1507 1301
= 364 1508
imp 1509 89
all 1510
imp 1511 89
v n13
* 1298 1513
+ 1514 1301
* 5 1515
s 1516
+ 1517 1
= 1518 390
imp 1519 89
all 1520
imp 1521 89
+ 395 1516
= 127 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
imp 314 1530
imp 1167 1531
all 1532
all 1533
imp 1534 1186
imp 1535 89
imp 1536 89
imp 379 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 521 1531
all 1546
all 1547
imp 1548 557
imp 1549 89
imp 1550 89
imp 379 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 186
imp 1545 1560
imp 221 1561
imp 1512 1562
all 1563
= 364 1302
imp 1565 89
all 1566
imp 1567 89
= 1322 112
imp 1569 89
all 1570
imp 1571 89
v n14
* 1298 1573
+ 1574 1301
* 5 1575
s 1576
+ 1577 1
= 1578 390
imp 1579 89
all 1580
imp 1581 89
+ 395 1576
= 127 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1582 1588
imp 1589 89
imp 314 1590
imp 1249 1591
all 1592
all 1593
= 217 1272
imp 1595 89
all 1596
imp 1597 89
+ 1277 127
= 17 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1598 1604
imp 1605 89
imp 1606 89
imp 1594 1607
imp 1608 89
imp 1609 89
imp 379 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 521 1591
all 1619
all 1620
imp 1621 557
imp 1622 89
imp 1623 89
imp 379 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 186
imp 1618 1633
imp 1572 1634
imp 1568 1635
all 1636
all 1637
= 364 1362
imp 1639 89
all 1640
imp 1641 89
v n15
* 1298 1643
+ 1644 1301
* 5 1645
s 1646
+ 1647 1
= 1648 390
imp 1649 89
all 1650
imp 1651 89
+ 395 1646
= 127 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 314 1660
imp 1167 1661
all 1662
all 1663
imp 1664 1186
imp 1665 89
imp 1666 89
imp 379 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 521 1661
all 1676
all 1677
imp 1678 557
imp 1679 89
imp 1680 89
imp 379 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 186
imp 1675 1690
imp 221 1691
imp 1642 1692
all 1693
all 1694
all 1695
* 1298 384
+ 1697 1301
spec 1244 1698 1355
spec 1696 5 1699
spec 1638 1 1700
spec 1564 112 1701
spec 1506 17 1702
= 364 363
imp 1704 89
all 1705
imp 1706 89
= 364 5
imp 1708 89
all 1709
imp 1710 89
imp 1711 1711
imp 1707 1712
= 364 17
imp 1714 89
all 1715
imp 1716 89
imp 108 1711
imp 1717 1718
all 1719
spec 125 363 1355
spec 1720 363 1721
spec 1713 1698 1722
= 363 363
= 363 1
imp 1725 1711
spec 110 363 1355
spec 1726 363 1727
refl 363
law 1729
mp 1724 1728 1730
mp 1707 1723 1731
+ 1426 1250
+ 363 1733
+ 1734 1
= 1735 1427
imp 1736 89
all 1737
imp 1738 89
= 364 1734
imp 1740 89
all 1741
imp 1742 89
+ 1432 1250
+ 363 1744
= 364 1745
imp 1746 89
all 1747
imp 1748 89
+ 1745 1
= 1750 5
imp 1751 89
all 1752
imp 1753 89
imp 1754 1711
imp 1749 1755
+ 1697 1250
+ 363 1757
spec 1720 1758 1721
spec 1756 1698 1759
= 1758 1758
spec 1741 1757 1355
refl 1758
law 1763
mp 1761 1762 1764
intro 1765
mp 1743 1760 1766
= 1758 1698
= 1734 1
imp 1769 1754
spec 110 1758 1355
spec 1770 1698 1771
+ 384 384
+ 384 1773
+ 384 1774
+ 51 1775
+ 51 1776
+ 51 1777
+ 51 1778
+ 51 1779
= 1 1427
= 1427 1
+ 51 51
+ 51 1783
+ 51 1784
+ 51 1785
+ 1775 1786
+ 470 470
+ 470 1788
+ 470 1789
+ 1790 1786
= 1791 1
+ 51 1774
+ 51 1793
+ 51 1794
+ 51 1795
+ 51 1796
+ 384 1797
+ 51 1789
+ 51 1799
+ 51 1800
+ 51 1801
+ 51 1802
+ 470 1803
= 1804 1
+ 384 1796
+ 51 1806
+ 470 1802
+ 51 1808
= 1809 222
= 1808 1
+ 384 1795
+ 51 1812
+ 470 1801
+ 51 1814
= 1815 222
= 1814 1
+ 384 1794
+ 51 1818
+ 470 1800
+ 51 1820
= 1821 222
= 1820 1
+ 384 1793
+ 51 1824
+ 470 1799
+ 51 1826
= 1827 222
+ 470 222
+ 470 1
+ 51 1830
= 1829 1831
+ 522 8
+ 522 1
+ 5 1834
= 1833 1835
all 1836
spec 34 384 1355
spec 1837 51 1838
spec 1832 1774 1839
refl 1825
law 1841
subst 1828 1824 1776 1840 1842
spec 1832 1793 1839
subst 1823 1825 1777 1843 1844
refl 1819
law 1846
subst 1822 1818 1777 1845 1847
spec 1832 1794 1839
subst 1817 1819 1778 1848 1849
refl 1813
law 1851
subst 1816 1812 1778 1850 1852
spec 1832 1795 1839
subst 1811 1813 1779 1853 1854
refl 1807
law 1856
subst 1810 1806 1779 1855 1857
spec 1832 1796 1839
subst 1805 1807 1780 1858 1859
+ 1774 1786
+ 384 1861
+ 1789 1786
+ 470 1863
= 1864 1830
= 1863 1
+ 51 1773
+ 51 1867
+ 51 1868
+ 51 1869
+ 51 1870
+ 384 1871
+ 51 1788
+ 51 1873
+ 51 1874
+ 51 1875
+ 51 1876
+ 470 1877
= 1878 1
+ 384 1870
+ 51 1880
+ 470 1876
+ 51 1882
= 1883 222
= 1882 1
+ 384 1869
+ 51 1886
+ 470 1875
+ 51 1888
= 1889 222
= 1888 1
+ 384 1868
+ 51 1892
+ 470 1874
+ 51 1894
= 1895 222
= 1894 1
+ 384 1867
+ 51 1898
+ 470 1873
+ 51 1900
= 1901 222
spec 1832 1773 1839
refl 1899
law 1904
subst 1902 1898 1793 1903 1905
spec 1832 1867 1839
subst 1897 1899 1794 1906 1907
refl 1893
law 1909
subst 1896 1892 1794 1908 1910
spec 1832 1868 1839
subst 1891 1893 1795 1911 1912
refl 1887
law 1914
subst 1890 1886 1795 1913 1915
spec 1832 1869 1839
subst 1885 1887 1796 1916 1917
refl 1881
law 1919
subst 1884 1880 1796 1918 1920
spec 1832 1870 1839
subst 1879 1881 1797 1921 1922
+ 1773 1786
+ 384 1924
+ 1788 1786
+ 470 1926
= 1927 1830
= 1926 1
+ 51 384
+ 51 1930
+ 51 1931
+ 51 1932
+ 51 1933
+ 384 1934
+ 51 470
+ 51 1936
+ 51 1937
+ 51 1938
+ 51 1939
+ 470 1940
= 1941 1
+ 384 1933
+ 51 1943
+ 470 1939
+ 51 1945
= 1946 222
= 1945 1
+ 384 1932
+ 51 1949
+ 470 1938
+ 51 1951
= 1952 222
= 1951 1
+ 384 1931
+ 51 1955
+ 470 1937
+ 51 1957
= 1958 222
= 1957 1
+ 384 1930
+ 51 1961
+ 470 1936
+ 51 1963
= 1964 222
spec 1832 384 1839
refl 1962
law 1967
subst 1965 1961 1867 1966 1968
spec 1832 1930 1839
subst 1960 1962 1868 1969 1970
refl 1956
law 1972
subst 1959 1955 1868 1971 1973
spec 1832 1931 1839
subst 1954 1956 1869 1974 1975
refl 1950
law 1977
subst 1953 1949 1869 1976 1978
spec 1832 1932 1839
subst 1948 1950 1870 1979 1980
refl 1944
law 1982
subst 1947 1943 1870 1981 1983
spec 1832 1933 1839
subst 1942 1944 1871 1984 1985
+ 384 1786
+ 384 1987
+ 470 1786
+ 470 1989
= 1990 1830
= 1989 1
+ 384 1785
+ 51 1993
+ 470 1785
+ 51 1995
= 1996 222
= 1995 1
+ 384 1784
+ 51 1999
+ 470 1784
+ 51 2001
= 2002 222
= 2001 1
+ 384 1783
+ 51 2005
+ 470 1783
+ 51 2007
= 2008 222
= 2007 1
+ 384 51
+ 51 2011
+ 470 51
+ 51 2013
= 2014 222
+ 1 470
= 1830 2016
spec 15 384 1355
spec 2017 51 2018
refl 2012
law 2020
subst 2015 2011 1930 2019 2021
spec 1832 51 1839
subst 2010 2012 1931 2022 2023
refl 2006
law 2025
subst 2009 2005 1931 2024 2026
spec 1832 1783 1839
subst 2004 2006 1932 2027 2028
refl 2000
law 2030
subst 2003 1999 1932 2029 2031
spec 1832 1784 1839
subst 1998 2000 1933 2032 2033
refl 1994
law 2035
subst 1997 1993 1933 2034 2036
spec 1832 1785 1839
subst 1992 1994 1934 2037 2038
refl 1988
law 2040
subst 1991 1987 1934 2039 2041
+ 1788 1
+ 470 1830
= 2043 2044
+ 522 5
+ 2046 1
= 2047 1833
all 2048
spec 23 384 1355
spec 2049 384 2050
spec 2045 1786 2051
subst 1929 1988 1935 2042 2052
subst 1929 1935 1871 1986 2053
refl 1925
law 2055
subst 1928 1924 1871 2054 2056
+ 1789 1
+ 470 2043
= 2058 2059
spec 2049 1773 2050
spec 2060 1786 2061
subst 1866 1925 1872 2057 2062
subst 1866 1872 1797 1923 2063
refl 1862
law 2065
subst 1865 1861 1797 2064 2066
+ 1790 1
+ 470 2058
= 2068 2069
spec 2049 1774 2050
spec 2070 1786 2071
subst 1792 1862 1798 2067 2072
subst 1792 1798 1780 1860 2073
+ 1775 1301
+ 1790 1301
= 2076 2068
= 1301 1
+ 1785 51
= 2079 1
+ 1784 51
+ 51 2081
= 2082 222
= 2081 1
+ 1783 51
+ 51 2085
= 2086 222
+ 1783 1
+ 51 222
= 2088 2089
+ 51 5
+ 2091 1
+ 51 8
= 2092 2093
all 2094
spec 23 51 1355
spec 2095 51 2096
spec 2090 51 2097
refl 2086
law 2099
subst 2087 2085 1784 2098 2100
+ 1784 1
+ 51 2088
= 2102 2103
spec 2095 1783 2096
spec 2104 51 2105
subst 2084 2086 1785 2101 2106
refl 2082
law 2108
subst 2083 2081 1785 2107 2109
+ 1785 1
+ 51 2102
= 2111 2112
spec 2095 1784 2096
spec 2113 51 2114
subst 2080 2082 1786 2110 2115
s 1785
= 1 2079
+ 1785 0
s 2119
= 2120 193
add0 1785
law 2122
refl 2120
law 2124
subst 2121 2119 1785 2123 2125
addS 1785 0
law 2127
subst 2080 2120 2117 2126 2128
refl 2079
law 2130
subst 2118 2079 2117 2129 2131
= 1301 193
= 1298 1
s 1784
= 1 2081
+ 1784 0
s 2137
= 2138 193
add0 1784
law 2140
refl 2138
law 2142
subst 2139 2137 1784 2141 2143
addS 1784 0
law 2145
subst 2084 2138 2135 2144 2146
refl 2081
law 2148
subst 2136 2081 2135 2147 2149
= 1298 193
= 1250 1
s 1783
= 1 2085
= 2085 1
+ 1783 0
s 2156
= 2157 193
add0 1783
law 2159
refl 2157
law 2161
subst 2158 2156 1783 2160 2162
addS 1783 0
law 2164
subst 2155 2157 2153 2163 2165
refl 2085
law 2167
subst 2154 2085 2153 2166 2168
= 1250 193
= 1 1783
= 1783 1
+ 51 0
s 2173
= 2174 193
add0 51
law 2176
refl 2174
law 2178
subst 2175 2173 51 2177 2179
addS 51 0
law 2181
subst 2172 2174 363 2180 2182
refl 1783
law 2184
subst 2171 1783 363 2183 2185
refl 1250
law 2187
subst 2170 363 1783 2186 2188
subst 2152 2153 2085 2169 2189
subst 2152 2085 1784 2098 2190
refl 1298
law 2192
subst 2151 1250 1784 2191 2193
subst 2134 2135 2081 2150 2194
subst 2134 2081 1785 2107 2195
refl 1301
law 2197
subst 2133 1298 1785 2196 2198
subst 2078 2117 2079 2132 2199
subst 2078 2079 1786 2116 2200
refl 2075
law 2202
subst 2077 1301 1786 2201 2203
+ 1 1301
= 1427 2205
= 1426 1
* 1785 384
* 1785 470
= 2209 1
* 51 384
* 1784 384
+ 2211 2212
* 51 470
* 1784 470
+ 2214 2215
= 2216 1
+ 384 2212
+ 470 2215
= 2219 1830
= 2215 1
* 1783 384
+ 2211 2222
* 1783 470
+ 2214 2224
= 2225 1
+ 384 2222
+ 470 2224
= 2228 1830
= 2224 1
+ 2211 2211
+ 2214 2214
= 2232 1
+ 384 2211
+ 470 2214
= 2235 1830
spec 56 384 1355
refl 2234
law 2238
subst 2236 2211 384 2237 2239
+ 1 2214
= 2232 2241
refl 2231
law 2243
subst 2242 2211 384 2237 2244
subst 2233 2234 1773 2240 2245
* 1783 1
+ 55 55
= 2247 2248
* 2091 1
+ 55 59
= 2250 2251
all 2252
spec 80 51 1355
spec 2253 51 2254
spec 2249 384 2255
subst 2230 2231 1773 2246 2256
refl 2227
law 2258
subst 2229 2222 1773 2257 2259
+ 1 2224
= 2225 2261
refl 2223
law 2263
subst 2262 2211 384 2237 2264
subst 2226 2227 1774 2260 2265
* 1784 1
+ 55 2247
= 2267 2268
spec 2253 1783 2254
spec 2269 384 2270
subst 2221 2223 1774 2266 2271
refl 2218
law 2273
subst 2220 2212 1774 2272 2274
+ 1 2215
= 2216 2276
refl 2213
law 2278
subst 2277 2211 384 2237 2279
subst 2217 2218 1775 2275 2280
* 1785 1
+ 55 2267
= 2282 2283
spec 2253 1784 2254
spec 2284 384 2285
subst 2210 2213 1775 2281 2286
* 1 470
= 1426 2288
refl 1697
law 2290
subst 2289 1298 1785 2196 2291
subst 2207 2208 1775 2287 2292
refl 1698
law 2294
subst 2206 1697 1775 2293 2295
subst 1782 2075 1787 2204 2296
subst 1782 1787 1780 2074 2297
subst 1781 1698 1780 2298 2295
+ 1783 1778
spec 2090 1778 2097
+ 1783 1757
+ 1783 1733
= 2303 2088
= 1733 1
+ 1775 1784
+ 1790 1784
= 2307 1
+ 1774 1784
+ 384 2309
+ 1789 1784
+ 470 2311
= 2312 1830
= 2311 1
+ 1773 1784
+ 384 2315
+ 1788 1784
+ 470 2317
= 2318 1830
= 2317 1
+ 384 1999
+ 470 2001
= 2322 1830
refl 2321
law 2324
subst 2323 1999 1932 2029 2325
spec 2045 1784 2051
subst 2320 2321 1949 2326 2327
subst 2320 1949 1869 1976 2328
refl 2316
law 2330
subst 2319 2315 1869 2329 2331
spec 2060 1784 2061
subst 2314 2316 1886 2332 2333
subst 2314 1886 1795 1913 2334
refl 2310
law 2336
subst 2313 2309 1795 2335 2337
spec 2070 1784 2071
subst 2308 2310 1812 2338 2339
subst 2308 1812 1778 1850 2340
+ 1775 1250
+ 1790 1250
= 2343 2068
refl 2342
law 2345
subst 2344 1250 1784 2191 2346
+ 1 1250
= 1733 2348
refl 1757
law 2350
subst 2349 1697 1775 2293 2351
subst 2305 2342 2306 2347 2352
subst 2305 2306 1778 2341 2353
refl 2302
law 2355
subst 2304 1757 1778 2354 2356
+ 1 1733
= 1734 2358
subst 2359 363 1783 2186 1764
subst 1769 2302 2300 2357 2360
subst 1769 2300 1780 2301 2361
subst 1769 1780 1698 2299 2362
mp 1768 1772 2363
mp 1739 1767 2364
mp 1431 1732 2365
mp 1431 1703 2366
mp 186 2367 1355
mp 1425 2368 1355
mp 1392 2369 1355
intro 2370
= 169 1299
imp 2372 89
all 2373
imp 2374 89
imp 2375 1266
all 2376
all 2377
s 522
* 2379 5
s 2380
= 217 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 127
= 17 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
imp 2394 89
imp 2378 2395
imp 2396 89
imp 2397 89
imp 379 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
= 1401 247
imp 2407 89
all 2408
imp 2409 89
= 364 1250
imp 2411 89
all 2412
imp 2413 89
= 1460 384
imp 2415 89
all 2416
imp 2417 89
= 169 1360
imp 2419 89
all 2420
imp 2421 89
imp 2422 1266
all 2423
all 2424
s 986
* 2426 5
s 2427
= 1322 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 247
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2425 2442
imp 2443 89
imp 2444 89
imp 379 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
= 408 2381
imp 2454 89
all 2455
imp 2456 89
+ 2386 112
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
imp 2465 89
imp 2378 2466
imp 2467 89
imp 2468 89
imp 379 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
= 408 5
imp 2478 89
all 2479
imp 2480 89
imp 2477 2481
imp 2453 2482
imp 2418 2483
imp 2414 2484
+ 2379 1
= 2486 470
imp 2487 89
all 2488
imp 2489 89
= 169 1438
imp 2491 89
all 2492
imp 2493 89
imp 2494 1266
all 2495
all 2496
s 1299
* 2498 5
s 2499
= 217 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 127
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 89
imp 2497 2514
imp 2515 89
imp 2516 89
imp 379 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
= 408 2428
imp 2526 89
all 2527
imp 2528 89
+ 2433 112
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
imp 2537 89
imp 2425 2538
imp 2539 89
imp 2540 89
imp 379 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 186
imp 2525 2550
imp 2490 2551
imp 2414 2552
all 2553
+ 2426 1
= 2555 112
imp 2556 89
all 2557
imp 2558 89
= 169 1513
imp 2560 89
all 2561
imp 2562 89
imp 2563 1266
all 2564
all 2565
s 1360
* 2567 5
s 2568
= 217 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 127
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 89
imp 2566 2583
imp 2584 89
imp 2585 89
imp 379 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 521 1266
all 2595
all 2596
imp 2597 557
imp 2598 89
imp 2599 89
imp 379 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 186
imp 2594 2609
imp 2559 2610
imp 2414 2611
all 2612
all 2613
imp 1167 1266
all 2615
all 2616
imp 2617 1186
imp 2618 89
imp 2619 89
imp 379 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 2609
imp 221 2629
imp 2414 2630
all 2631
all 2632
all 2633
spec 1244 1250 1355
spec 2634 247 2635
spec 2614 127 2636
spec 2554 5 2637
spec 2485 1 2638
+ 363 51
= 2640 1250
spec 2412 51 1355
= 2640 1
= 1 1250
subst 2644 1250 1784 2191 2188
+ 1 51
= 2640 2646
refl 2640
law 2648
subst 2647 363 1783 2186 2649
subst 2643 2085 1784 2098 2650
subst 2643 1784 1250 2645 2651
mp 2641 2642 2652
intro 2653
mp 2414 2639 2654
mp 2410 2655 1355
mp 2406 2656 1355
mp 1297 2657 1355
mp 186 2371 2658
intro 2659
mp 1392 1355 1355
intro 2661
intro 2662
mp 1394 1355 2663
intro 2664
dne 2665
mp 1392 2660 2666
intro 2667
mp 1297 1355 1355
intro 2669
intro 2670
mp 1394 1355 2671
intro 2672
dne 2673
mp 1297 2668 2674
intro 2675
mp 1395 2676 1355
mp 221 1355 2677
intro 2678
gen 2679
mp 1397 1355 2680
intro 2681
dne 2682
intro 2683
mp 1349 1355 1355
intro 2685
intro 2686
mp 1351 1355 2687
intro 2688
dne 2689
mp 1349 2684 2690
intro 2691
mp 1351 1355 2671
intro 2693
dne 2694
mp 1297 2692 2695
intro 2696
mp 1352 2697 1355
mp 1359 1355 2698
intro 2699
gen 2700
mp 1354 1355 2701
intro 2702
dne 2703
intro 2704
intro 2705
intro 2706
gen 2707
gen 2708
gen 2709
gen 2710
gen 2711
intro 2712
* 17 247
+ 2714 1
= 2715 5
imp 2716 89
all 2717
imp 2718 89
= 169 2714
imp 2720 89
all 2721
imp 2722 89
* 112 384
= 408 2724
imp 2725 89
all 2726
imp 2727 89
+ 2724 1
= 2729 5
imp 2730 89
all 2731
imp 2732 89
imp 2733 2481
imp 2728 2734
= 217 17
imp 2736 89
all 2737
imp 2738 89
= 217 5
imp 2740 89
all 2741
imp 2742 89
imp 108 2743
imp 2739 2744
all 2745
* 5 127
spec 125 6 1355
spec 2746 2747 2748
spec 2735 1 2749
* 51 17
s 2751
+ 2752 1
= 2753 2714
imp 2754 89
all 2755
imp 2756 89
= 169 2752
imp 2758 89
all 2759
imp 2760 89
* 51 112
s 2762
= 408 2763
imp 2764 89
all 2765
imp 2766 89
+ 2763 1
= 2768 5
imp 2769 89
all 2770
imp 2771 89
imp 2772 2481
imp 2767 2773
spec 2746 366 2748
spec 2774 2747 2775
= 6 366
= 168 1
imp 2778 2481
spec 110 6 1355
spec 2779 366 2780
= 1 2752
= 2752 1
+ 5 51
= 25 42
spec 15 5 1355
spec 2785 51 2786
+ 17 51
= 1 2788
= 2788 1
+ 5 0
s 2791
+ 17 0
s 2793
= 2794 193
add0 5
law 2796
refl 2792
law 2798
subst 2795 2791 5 2797 2799
addS 5 0
law 2801
subst 2790 2792 6 2800 2802
refl 2784
law 2804
subst 2789 2784 6 2803 2805
= 2752 193
spec 56 5 1355
refl 366
law 2809
subst 2807 365 5 2808 2810
subst 2783 6 2784 2806 2811
subst 2783 2784 2091 2787 2812
subst 2782 366 2091 2813 2810
subst 2778 2784 2091 2787 2806
subst 2778 2091 366 2814 2815
mp 2777 2781 2816
mp 2761 2776 2817
* 247 17
+ 2819 1
= 2820 2714
imp 2821 89
all 2822
imp 2823 89
= 2753 2819
imp 2825 89
all 2826
imp 2827 89
* 384 112
= 2768 2829
imp 2830 89
all 2831
imp 2832 89
+ 2829 1
= 2834 5
imp 2835 89
all 2836
imp 2837 89
imp 2838 2772
imp 2833 2839
* 51 127
s 2841
+ 2842 1
= 2843 17
imp 2844 89
all 2845
imp 2846 89
= 2843 5
imp 2848 89
all 2849
imp 2850 89
imp 108 2851
imp 2847 2852
all 2853
* 127 5
spec 125 366 1355
spec 2854 2855 2856
spec 2840 2747 2857
= 25 17
imp 2859 89
all 2860
imp 2861 89
= 364 384
imp 2863 89
all 2864
imp 2865 89
* 384 5
= 2768 2867
imp 2868 89
all 2869
imp 2870 89
imp 121 2871
imp 852 2872
imp 2866 2873
= 364 470
imp 2875 89
all 2876
imp 2877 89
* 470 5
= 2753 2879
imp 2880 89
all 2881
imp 2882 89
imp 108 2883
imp 226 2884
imp 2878 2885
all 2886
= 364 112
imp 2888 89
all 2889
imp 2890 89
= 2753 148
imp 2892 89
all 2893
imp 2894 89
imp 108 2895
imp 226 2896
imp 2891 2897
all 2898
all 2899
spec 238 51 1355
spec 2900 127 2901
spec 2887 5 2902
spec 2874 5 2903
mp 1236 2904 1355
* 5 1299
s 2906
+ 2907 1
= 2908 390
imp 2909 89
all 2910
imp 2911 89
+ 395 2906
= 127 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2912 2918
imp 2919 89
imp 314 2920
imp 1249 2921
all 2922
all 2923
imp 2924 1286
imp 2925 89
imp 2926 89
imp 379 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 584
* 5 1360
s 2937
+ 2938 1
= 2939 390
imp 2940 89
all 2941
imp 2942 89
+ 395 2937
= 127 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
imp 314 2951
imp 596 2952
all 2953
all 2954
imp 2955 614
imp 2956 89
imp 2957 89
imp 379 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 584
all 2967
spec 629 127 1355
= 222 363
imp 2970 89
all 2971
imp 2972 89
imp 1711 584
imp 2973 2974
imp 108 584
imp 226 2976
all 2977
spec 125 51 1355
spec 2978 363 2979
spec 2975 127 2980
spec 102 51 1355
mp 2973 2981 2982
mp 1236 2983 1355
mp 1223 2969 2984
spec 2968 112 2985
spec 2936 5 2986
mp 1197 2987 1355
mp 226 2905 2988
spec 92 5 1355
mp 2862 2989 2990
mp 2828 2858 2991
= 2855 2747
= 2819 1
imp 2994 2838
spec 110 2855 1355
spec 2995 2747 2996
* 247 1
* 1 247
= 2998 2999
spec 66 127 1355
spec 3000 5 3001
mp 2993 2997 3002
mp 2824 2992 3003
mp 2757 2818 3004
mp 2723 2750 3005
= 169 2379
imp 3007 89
all 3008
imp 3009 89
imp 3010 1102
all 3011
all 3012
* 127 470
s 3014
+ 3015 1
s 465
* 3017 5
s 3018
= 3016 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 3014
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3013 3033
imp 3034 89
imp 3035 89
imp 379 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
= 222 384
imp 3045 89
all 3046
imp 3047 89
= 1322 127
imp 3049 89
all 3050
imp 3051 89
= 169 2426
imp 3053 89
all 3054
imp 3055 89
imp 3056 2921
all 3057
all 3058
* 247 522
s 3060
+ 3061 1
s 1270
* 3063 5
s 3064
= 3062 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 3060
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
imp 3059 3079
imp 3080 89
imp 3081 89
imp 379 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 1167 2921
all 3091
all 3092
= 408 1172
imp 3094 89
all 3095
imp 3096 89
+ 1177 112
= 17 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3097 3103
imp 3104 89
imp 3105 89
imp 3093 3106
imp 3107 89
imp 3108 89
imp 379 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 2733
imp 3090 3118
imp 3052 3119
imp 3048 3120
= 222 470
imp 3122 89
all 3123
imp 3124 89
= 169 2498
imp 3126 89
all 3127
imp 3128 89
imp 3129 2952
all 3130
all 3131
s 2379
* 3133 5
s 3134
= 217 3135
imp 3136 89
all 3137
imp 3138 89
* 1 3135
+ 3140 127
= 17 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3139 3146
imp 3147 89
imp 3148 89
imp 3132 3149
imp 3150 89
imp 3151 89
imp 379 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 1249 2952
all 3161
all 3162
imp 3163 1286
imp 3164 89
imp 3165 89
imp 379 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 108
imp 3160 3175
imp 2410 3176
imp 3125 3177
all 3178
= 222 522
imp 3180 89
all 3181
imp 3182 89
= 1460 112
imp 3184 89
all 3185
imp 3186 89
= 169 2567
imp 3188 89
all 3189
imp 3190 89
* 5 1438
s 3192
+ 3193 1
= 3194 390
imp 3195 89
all 3196
imp 3197 89
+ 395 3192
= 127 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 314 3206
imp 3191 3207
all 3208
all 3209
s 2426
* 3211 5
s 3212
= 217 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 127
= 17 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
imp 3226 89
imp 3210 3227
imp 3228 89
imp 3229 89
imp 379 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 521 3207
all 3239
all 3240
imp 3241 557
imp 3242 89
imp 3243 89
imp 379 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 108
imp 3238 3253
imp 3187 3254
imp 3183 3255
all 3256
all 3257
= 222 986
imp 3259 89
all 3260
imp 3261 89
* 5 1513
s 3263
+ 3264 1
= 3265 390
imp 3266 89
all 3267
imp 3268 89
+ 395 3263
= 127 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3276 89
imp 314 3277
imp 1167 3278
all 3279
all 3280
imp 3281 1186
imp 3282 89
imp 3283 89
imp 379 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 521 3278
all 3293
all 3294
imp 3295 557
imp 3296 89
imp 3297 89
imp 379 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 108
imp 3292 3307
imp 132 3308
imp 3262 3309
all 3310
all 3311
all 3312
spec 1231 127 1355
spec 3313 268 3314
spec 3258 17 3315
spec 3179 2747 3316
spec 3121 1 3317
mp 1223 3318 2984
mp 221 3319 1355
* 112 522
s 3321
+ 3322 1
= 3323 3065
imp 3324 89
all 3325
imp 3326 89
+ 3070 3321
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
imp 3335 89
imp 3059 3336
imp 3337 89
imp 3338 89
imp 379 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 2935 3347
imp 469 2952
all 3349
all 3350
* 112 986
s 3352
+ 3353 1
= 3354 492
imp 3355 89
all 3356
imp 3357 89
+ 497 3352
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
imp 3366 89
imp 3351 3367
imp 3368 89
imp 3369 89
imp 379 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 2966 3378
all 3379
spec 1050 127 1355
spec 3380 112 3381
spec 3348 5 3382
mp 1197 3383 1355
mp 3044 3320 3384
mp 1211 3385 1355
mp 2719 3006 3386
intro 3387
intro 3388
intro 3389
intro 3390
gen 3391
gen 3392
gen 3393
gen 3394
gen 3395
mp 1245 2713 3396
intro 3397
= 678 5
imp 3399 89
all 3400
imp 3401 89
imp 192 121
imp 3402 3403
spec 644 5 1355
spec 3404 1 3405
+ 247 1
= 3407 127
imp 3408 89
all 3409
imp 3410 89
= 1322 1272
imp 3412 89
all 3413
imp 3414 89
+ 1277 247
= 17 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3415 3421
imp 3422 89
imp 3423 89
imp 2924 3424
imp 3425 89
imp 3426 89
imp 379 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3117 3402
imp 3435 3436
imp 3411 3437
+ 384 1
= 3439 247
imp 3440 89
all 3441
imp 3442 89
imp 2375 2952
all 3444
all 3445
imp 3446 2395
imp 3447 89
imp 3448 89
imp 379 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3174 641
imp 3457 3458
imp 3443 3459
all 3460
= 1830 112
imp 3462 89
all 3463
imp 3464 89
imp 2422 3207
all 3466
all 3467
= 217 2428
imp 3469 89
all 3470
imp 3471 89
+ 2433 127
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
imp 3480 89
imp 3468 3481
imp 3482 89
imp 3483 89
imp 379 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3252 641
imp 3492 3493
imp 3465 3494
all 3495
all 3496
imp 3306 641
imp 3292 3498
imp 132 3499
all 3500
all 3501
all 3502
spec 1218 127 1355
spec 3503 112 3504
spec 3497 17 3505
spec 3461 5 3506
spec 3438 1 3507
mp 132 3508 1355
mp 1197 3509 1355
mp 1211 3510 1355
mp 641 3406 3511
= 0 1
imp 3513 89
imp 584 3514
spec 189 0 1355
spec 3515 1 3516
imp 3117 584
mp 1223 2969 1355
spec 2968 17 3519
spec 3518 1 3520
mp 1211 3521 1355
mp 584 3517 3522
= 1 5
refl 1
law 3525
subst 3524 1 0 1355 3526
mp 3513 3523 3527
intro 3528
mp 192 3512 3529
intro 3530
intro 3531
intro 3532
intro 3533
gen 3534
gen 3535
gen 3536
gen 3537
gen 3538
mp 1232 3398 3539
intro 3540
imp 2966 89
all 3542
imp 596 3207
all 3544
all 3545
imp 3546 614
imp 3547 89
imp 3548 89
imp 379 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
spec 1055 247 1355
spec 3560 1 3561
* 127 1
= 3563 112
imp 3564 89
all 3565
imp 3566 89
= 2998 5
imp 3568 89
all 3569
imp 3570 89
imp 3163 3424
imp 3572 89
imp 3573 89
imp 379 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
s 2829
+ 3583 1
= 3584 1272
imp 3585 89
all 3586
imp 3587 89
+ 1277 2829
= 17 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3588 3594
imp 3595 89
imp 3596 89
imp 3163 3597
imp 3598 89
imp 3599 89
imp 379 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 2375 3207
all 3609
all 3610
* 470 127
s 3612
+ 3613 1
= 3614 2381
imp 3615 89
all 3616
imp 3617 89
+ 2386 3612
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3618 3624
imp 3625 89
imp 3626 89
imp 3611 3627
imp 3628 89
imp 3629 89
imp 379 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3611 2466
imp 3639 89
imp 3640 89
imp 379 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
= 2855 1
imp 3649 3650
imp 3638 3651
imp 2422 3278
all 3653
all 3654
imp 3655 3481
imp 3656 89
imp 3657 89
imp 379 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3655 2538
imp 3667 89
imp 3668 89
imp 379 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 104
imp 3666 3678
all 3679
* 5 1573
s 3681
+ 3682 1
= 3683 390
imp 3684 89
all 3685
imp 3686 89
+ 395 3681
= 127 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
imp 314 3695
imp 521 3696
all 3697
all 3698
imp 3699 1069
imp 3700 89
imp 3701 89
imp 379 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3699 557
imp 3711 89
imp 3712 89
imp 379 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 104
imp 3710 3722
all 3723
all 3724
spec 1085 384 1355
spec 3725 127 3726
spec 3680 678 3727
spec 3652 17 3728
imp 870 3207
all 3730
all 3731
= 3614 1324
imp 3733 89
all 3734
imp 3735 89
+ 1329 3612
= 17 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3736 3742
imp 3743 89
imp 3744 89
imp 3732 3745
imp 3746 89
imp 3747 89
imp 379 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
+ 1360 470
= 169 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 3207
all 3762
all 3763
* 470 112
s 3765
+ 3766 1
+ 986 247
s 3768
* 3769 5
s 3770
= 3767 3771
imp 3772 89
all 3773
imp 3774 89
* 1 3771
+ 3776 3765
= 17 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3775 3782
imp 3783 89
imp 3784 89
imp 3764 3785
imp 3786 89
imp 3787 89
imp 379 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3252 3796
imp 596 3278
all 3798
all 3799
imp 3800 614
imp 3801 89
imp 3802 89
imp 379 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
+ 1438 384
= 169 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 3278
all 3817
all 3818
* 522 112
s 3820
+ 3821 1
+ 1299 127
s 3823
* 3824 5
s 3825
= 3822 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 3820
= 17 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
imp 3839 89
imp 3819 3840
imp 3841 89
imp 3842 89
imp 379 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3811 3851
all 3852
= 1401 2381
imp 3854 89
all 3855
imp 3856 89
+ 2386 384
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 3865 89
imp 3446 3866
imp 3867 89
imp 3868 89
imp 379 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3468 2538
imp 3878 89
imp 3879 89
imp 379 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 596 3696
all 3889
all 3890
imp 3891 614
imp 3892 89
imp 3893 89
imp 379 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
+ 1513 384
= 169 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 3696
all 3908
all 3909
+ 1360 127
s 3911
* 3912 5
s 3913
= 1127 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 1125
= 17 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
imp 3927 89
imp 3910 3928
imp 3929 89
imp 3930 89
imp 379 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3902 3939
all 3940
all 3941
imp 3888 3942
* 5 1643
s 3944
+ 3945 1
= 3946 390
imp 3947 89
all 3948
imp 3949 89
+ 395 3944
= 127 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 314 3958
imp 596 3959
all 3960
all 3961
imp 3962 614
imp 3963 89
imp 3964 89
imp 379 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 1121 3959
all 3974
all 3975
imp 3976 1145
imp 3977 89
imp 3978 89
imp 379 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3973 3987
all 3988
all 3989
imp 3811 3990
all 3991
spec 1162 384 1355
spec 3992 247 3993
spec 3943 112 3994
mp 3877 3995 1355
spec 3853 5 3996
spec 3797 1 3997
mp 2966 3998 1355
subst 3756 834 127 1355 3999
mp 3608 3729 4000
mp 3582 4001 1355
= 678 678
= 3563 2855
imp 4004 89
spec 4005 1 1355
refl 678
law 4007
mp 4003 4006 4008
intro 4009
subst 3571 678 17 4002 4010
mp 3567 1355 4011
intro 4012
gen 4013
mp 3543 3562 4014
intro 4015
dne 4016
mp 682 1355 4017
intro 4018
gen 4019
mp 131 1355 4020
intro 4021
dne 4022
intro 4023
intro 4024
intro 4025
gen 4026
gen 4027
gen 4028
gen 4029
gen 4030
mp 1219 3541 4031
intro 4032
imp 469 1102
all 4034
all 4035
imp 4036 506
imp 4037 89
imp 4038 89
imp 379 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
+ 522 465
= 169 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 1102
all 4053
all 4054
+ 384 216
s 4056
* 4057 5
s 4058
= 1127 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 1125
= 17 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
imp 4072 89
imp 4055 4073
imp 4074 89
imp 4075 89
imp 379 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4047 4084
all 4085
imp 1158 4086
all 4087
imp 383 538
all 4089
all 4090
imp 4091 421
imp 4092 89
imp 4093 89
imp 379 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
+ 470 0
= 169 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 538
all 4108
all 4109
* 127 112
s 4111
+ 4112 1
+ 247 0
s 4114
* 4115 5
s 4116
= 4113 4117
imp 4118 89
all 4119
imp 4120 89
* 1 4117
+ 4122 4111
= 17 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4121 4128
imp 4129 89
imp 4130 89
imp 4110 4131
imp 4132 89
imp 4133 89
imp 379 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4102 4142
all 4143
ind 1158
+ 522 0
= 169 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 1102
all 4151
all 4152
+ 384 0
s 4154
* 4155 5
s 4156
= 408 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 112
= 17 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
imp 4170 89
imp 4153 4171
imp 4172 89
imp 4173 89
imp 379 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
= 1 69
= 70 17
imp 383 1102
all 4185
all 4186
imp 4187 421
imp 4188 89
imp 4189 89
imp 379 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 433
spec 435 112 1355
spec 4199 1 4200
mp 4102 4201 1355
subst 3524 1 51 4202 3526
spec 53 5 1355
subst 4184 51 1 4203 4204
refl 59
law 4206
subst 4183 59 5 4205 4207
imp 870 1102
all 4209
all 4210
imp 4211 1338
imp 4212 89
imp 4213 89
imp 379 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
+ 112 0
= 1 4223
add0 17
law 4225
refl 2793
law 4227
subst 4224 2793 17 4226 4228
subst 4222 17 2793 4229 1355
subst 4182 5 59 4208 4230
intro 4231
gen 4232
mp 4144 4145 4233
imp 521 2921
all 4235
all 4236
imp 4237 557
imp 4238 89
imp 4239 89
imp 379 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
= 5 2999
imp 4249 89
imp 4248 4250
imp 4251 89
imp 4252 89
all 4253
= 169 1270
imp 4255 89
all 4256
imp 4257 89
imp 4258 2921
all 4259
all 4260
s 248
* 4262 5
s 4263
= 408 4264
imp 4265 89
all 4266
imp 4267 89
* 1 4264
+ 4269 112
= 17 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
imp 4277 89
imp 4261 4278
imp 4279 89
imp 4280 89
imp 379 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 1167 2952
all 4290
all 4291
imp 4292 3106
imp 4293 89
imp 4294 89
imp 379 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
* 1 384
= 5 4304
imp 4305 89
imp 4303 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4289 4311
imp 3351 506
imp 4313 89
imp 4314 89
imp 379 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
= 5 2288
imp 4324 89
imp 3252 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4323 4330
all 4331
spec 579 127 1355
spec 4332 5 4333
spec 4312 1 4334
mp 4047 4335 1355
+ 986 1270
= 169 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 2921
all 4342
all 4343
* 384 127
s 4345
+ 4346 1
+ 470 248
s 4348
* 4349 5
s 4350
= 4347 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 4345
= 17 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
imp 4364 89
imp 4344 4365
imp 4366 89
imp 4367 89
imp 379 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
+ 1299 2379
= 169 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 2952
all 4382
all 4383
s 4048
* 4385 5
s 4386
= 408 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 112
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
imp 4400 89
imp 4384 4401
imp 4402 89
imp 4403 89
imp 379 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
* 678 247
* 2855 384
= 4414 1
* 112 2999
* 127 385
= 4417 3563
= 1 17
refl 5
law 4420
subst 4419 5 2999 1355 4421
refl 4416
law 4423
subst 4418 2999 5 4422 4424
* 1 1021
= 1 4417
= 4417 1
* 569 247
* 2747 1
* 5 3563
= 4430 4431
spec 86 1 1355
spec 85 112 4433
spec 4432 247 4434
= 4414 4304
* 1 127
= 3563 4437
spec 66 112 1355
spec 4438 1 4439
refl 4413
law 4441
subst 4436 678 569 4440 4442
= 1 4414
* 2855 1
* 127 59
= 4445 4446
* 247 5
* 4448 1
* 247 59
= 4449 4450
all 4451
spec 86 112 1355
spec 4452 1 4453
spec 4447 247 4454
subst 4444 4413 4416 4455 4442
subst 4428 4413 4429 4443 4456
subst 4428 4429 4426 4435 4457
subst 4427 4416 4426 4458 4424
subst 4415 4429 4426 4435 4443
subst 4415 4426 4416 4459 4460
subst 4415 4416 148 4425 4461
imp 870 2952
all 4463
all 4464
* 3612 986
s 4466
+ 4467 1
= 4468 1324
imp 4469 89
all 4470
imp 4471 89
+ 1329 4466
= 17 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4472 4478
imp 4479 89
imp 4480 89
imp 4465 4481
imp 4482 89
imp 4483 89
imp 379 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
s 133
+ 127 168
+ 247 112
s 4495
= 4496 1
+ 17 127
+ 51 4498
+ 247 268
= 1 4500
= 4500 1
+ 51 17
+ 127 4503
+ 51 112
+ 247 4505
= 4506 1
+ 51 133
+ 51 4495
= 4509 222
+ 1 247
= 3407 4511
spec 15 127 1355
spec 4512 17 4513
refl 4508
law 4515
subst 4510 133 4498 4514 4516
+ 247 222
+ 51 3407
= 4518 4519
+ 384 8
+ 5 3439
= 4521 4522
all 4523
spec 34 127 1355
spec 4524 51 4525
spec 4520 17 4526
subst 4507 4508 4499 4517 4527
= 4500 3407
= 268 1
+ 1 112
= 113 4531
spec 15 17 1355
spec 4532 51 4533
+ 112 51
= 1 4535
= 4535 1
s 4223
= 4538 193
refl 2794
law 4540
subst 4539 2793 17 4226 4541
addS 17 0
law 4543
subst 4537 2794 168 4542 4544
refl 2788
law 4546
subst 4536 2788 168 4545 4547
subst 4530 2788 4503 4534 4548
refl 4494
law 4550
subst 4529 168 4503 4549 4551
subst 4502 4504 4499 4528 4552
subst 4501 4494 4499 4553 4551
+ 4498 51
+ 112 247
+ 4556 51
= 4557 1
+ 51 127
+ 17 4559
+ 112 222
+ 51 113
= 4561 4562
+ 127 8
+ 5 128
= 4564 4565
all 4566
spec 34 17 1355
spec 4567 51 4568
spec 4563 127 4569
+ 127 51
+ 17 4571
+ 247 51
+ 112 4573
= 4574 113
spec 4512 51 4513
refl 4572
law 4577
subst 4575 4571 4559 4576 4578
+ 4556 1
+ 112 3407
= 4580 4581
+ 127 5
+ 4583 1
= 4584 4564
all 4585
spec 23 17 1355
spec 4586 127 4587
spec 4582 51 4588
subst 4558 4572 4560 4579 4589
subst 4558 4560 4499 4570 4590
s 4498
= 1 4557
+ 4498 0
s 4594
+ 4556 0
s 4596
= 4597 193
add0 4498
law 4599
refl 4595
law 4601
subst 4598 4594 4498 4600 4602
addS 4498 0
law 4604
subst 4558 4595 4592 4603 4605
refl 4555
law 4607
subst 4593 4555 4592 4606 4608
= 4496 193
refl 4493
law 4611
subst 4610 133 4498 4514 4612
subst 4497 4592 4555 4609 4613
subst 4497 4555 4499 4591 4614
subst 4497 4499 4494 4554 4615
+ 986 470
= 169 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 2921
all 4622
all 4623
+ 470 247
s 4625
* 4626 5
s 4627
= 3584 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 2829
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 89
imp 4624 4642
imp 4643 89
imp 4644 89
imp 379 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
+ 1299 522
= 169 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 2952
all 4659
all 4660
s 1117
* 4662 5
s 4663
= 408 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 112
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
imp 4677 89
imp 4661 4678
imp 4679 89
imp 4680 89
imp 379 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
s 4654
= 169 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 2952
all 4695
all 4696
s 4662
* 4698 5
s 4699
= 3354 4700
imp 4701 89
all 4702
imp 4703 89
* 1 4700
+ 4705 3352
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4704 4711
imp 4712 89
imp 4713 89
imp 4697 4714
imp 4715 89
imp 4716 89
imp 379 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4689 4725
imp 469 3207
all 4727
all 4728
* 112 1299
s 4730
+ 4731 1
= 4732 492
imp 4733 89
all 4734
imp 4735 89
+ 497 4730
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 89
imp 4729 4745
imp 4746 89
imp 4747 89
imp 379 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 3557 4756
all 4757
spec 1050 247 1355
spec 4758 133 4759
spec 4726 678 4760
= 3767 4664
imp 4762 89
all 4763
imp 4764 89
+ 4669 3765
= 17 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4765 4771
imp 4772 89
imp 4773 89
imp 4661 4774
imp 4775 89
imp 4776 89
imp 379 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4303 4785
spec 4786 1 1355
mp 4248 4787 1355
mp 4653 4761 4788
subst 4492 4493 4494 4616 4789
subst 4412 4413 148 4462 4790
intro 4791
mp 4249 1355 1355
intro 4793
intro 4794
mp 4251 1355 4795
intro 4796
dne 4797
mp 4249 4792 4798
intro 4799
mp 4248 1355 1355
intro 4801
intro 4802
mp 4251 1355 4803
intro 4804
dne 4805
mp 4248 4800 4806
intro 4807
mp 4252 4808 1355
mp 4376 1355 4809
intro 4810
gen 4811
mp 4254 4336 4812
intro 4813
dne 4814
intro 4815
gen 4816
intro 4817
gen 4818
mp 4088 4234 4819
intro 4820
gen 4821
gen 4822
gen 4823
mp 1163 4033 4824
intro 4825
imp 4258 538
all 4827
all 4828
= 217 4264
imp 4830 89
all 4831
imp 4832 89
+ 4269 127
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 4841 89
imp 4829 4842
imp 4843 89
imp 4844 89
imp 379 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4829 4278
imp 4854 89
imp 4855 89
imp 379 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 104
imp 4853 4865
all 4866
all 4867
imp 1084 4868
all 4869
imp 383 486
all 4871
all 4872
= 217 366
imp 4874 89
all 4875
imp 4876 89
+ 371 127
= 17 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4877 4883
imp 4884 89
imp 4885 89
imp 4873 4886
imp 4887 89
imp 4888 89
imp 379 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4873 421
imp 4898 89
imp 4899 89
imp 379 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 104
imp 4897 4909
all 4910
all 4911
ind 1084
= 17 1
imp 4102 433
spec 435 17 1355
spec 4915 1 4916
mp 4908 4917 1355
subst 3524 1 51 4918 3526
spec 4915 5 4916
mp 4897 4920 1355
subst 4914 51 1 4919 4921
intro 4922
intro 4923
gen 4924
gen 4925
mp 4912 4913 4926
imp 1170 3106
imp 4928 89
imp 4929 89
imp 379 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
= 17 4437
imp 4939 89
imp 4938 4940
imp 4941 89
imp 4942 89
all 4943
= 408 3019
imp 4945 89
all 4946
imp 4947 89
+ 3024 112
= 17 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4948 4954
imp 4955 89
imp 4956 89
imp 3013 4957
imp 4958 89
imp 4959 89
imp 379 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 2935 4250
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4968 4973
imp 469 2921
all 4975
all 4976
imp 4977 506
imp 4978 89
imp 4979 89
imp 379 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 521 2952
all 4989
all 4990
imp 4991 557
imp 4992 89
imp 4993 89
imp 379 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 4306
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 4988 5007
all 5008
spec 579 112 1355
spec 5009 17 5010
spec 4974 5 5011
mp 4853 5012 1355
= 17 2999
imp 5014 89
imp 2935 5015
imp 5016 89
imp 5017 89
all 5018
= 217 3019
imp 5020 89
all 5021
imp 5022 89
+ 3024 127
= 17 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
imp 5031 89
imp 3013 5032
imp 5033 89
imp 5034 89
imp 379 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
= 408 3065
imp 5044 89
all 5045
imp 5046 89
+ 3070 112
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
imp 5055 89
imp 3059 5056
imp 5057 89
imp 5058 89
imp 379 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 3446 2466
imp 5068 89
imp 5069 89
imp 379 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 4306
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5067 5083
spec 4332 112 4333
spec 5084 5 5085
mp 5043 5086 1355
= 112 17
= 127 1
* 17 384
= 5090 1
= 1 112
mp 5014 1355 1355
intro 5093
intro 5094
mp 5016 1355 5095
intro 5096
dne 5097
refl 17
law 5099
subst 5092 17 2999 5098 5100
= 5090 4304
imp 2924 1607
imp 5103 89
imp 5104 89
imp 379 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
= 1322 2381
imp 5114 89
all 5115
imp 5116 89
+ 2386 247
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 5125 89
imp 3446 5126
imp 5127 89
imp 5128 89
imp 379 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5078 4914
imp 5137 5138
imp 3888 104
imp 3492 5140
all 5141
spec 5142 5 1355
spec 5139 1 5143
= 112 646
imp 5145 89
imp 5113 5146
mp 5113 1355 1355
intro 5148
intro 5149
mp 5147 1355 5150
intro 5151
dne 5152
mp 5113 5144 5153
mp 2935 1355 1355
intro 5155
intro 5156
mp 5016 1355 5157
intro 5158
dne 5159
mp 2935 5154 5160
refl 646
law 5162
subst 5102 5 1 5161 5163
subst 5091 2999 17 5101 5164
mp 5145 1355 1355
intro 5166
intro 5167
mp 5147 1355 5168
intro 5169
dne 5170
subst 5089 646 17 5165 5171
mp 5088 1355 5172
intro 5173
gen 5174
mp 5019 5087 5175
intro 5176
dne 5177
mp 37 1355 5178
intro 5179
gen 5180
mp 4944 5013 5181
intro 5182
dne 5183
intro 5184
intro 5185
gen 5186
gen 5187
intro 5188
gen 5189
mp 4870 4927 5190
gen 5191
mp 1086 4826 5192
intro 5193
imp 517 89
all 5195
imp 5196 89
imp 1054 5197
all 5198
imp 432 89
all 5200
imp 5201 89
ind 1054
spec 5200 51 1355
spec 676 1 1355
mp 676 5204 5205
intro 5206
mp 5202 5203 5207
imp 4864 89
all 5209
imp 5210 89
* 1 17
spec 5209 5212 1355
s 2724
+ 5214 1
= 5215 4264
imp 5216 89
all 5217
imp 5218 89
+ 4269 2724
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 89
imp 4829 5228
imp 5229 89
imp 5230 89
imp 379 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 568 5239
* 112 470
s 5241
+ 5242 1
= 5243 492
imp 5244 89
all 5245
imp 5246 89
+ 497 5241
= 17 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 5247 5253
imp 5254 89
imp 5255 89
imp 4036 5256
imp 5257 89
imp 5258 89
imp 379 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 1116 5267
all 5268
spec 1050 17 1355
spec 5269 5 5270
spec 5240 1 5271
mp 625 5272 1355
mp 1047 5213 5273
intro 5274
mp 5211 1355 5275
intro 5276
gen 5277
mp 1053 1355 5278
intro 5279
dne 5280
intro 5281
gen 5282
mp 5199 5208 5283
gen 5284
mp 1056 5194 5285
intro 5286
* 127 384
s 5288
+ 5289 1
= 5290 4264
imp 5291 89
all 5292
imp 5293 89
+ 4269 5288
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5294 5300
imp 5301 89
imp 5302 89
imp 4829 5303
imp 5304 89
imp 5305 89
imp 379 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
* 247 470
s 5315
+ 5316 1
= 5317 3019
imp 5318 89
all 5319
imp 5320 89
+ 3024 5315
= 17 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5321 5327
imp 5328 89
imp 5329 89
imp 3013 5330
imp 5331 89
imp 5332 89
imp 379 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
= 7 755
imp 5342 89
all 5343
imp 5344 89
* 1 755
+ 5346 5
= 384 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
imp 5354 314
imp 3010 5355
all 5356
all 5357
imp 5358 89
imp 5329 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 885 314
imp 3056 5367
all 5368
all 5369
imp 5370 89
imp 5055 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
* 17 127
= 986 955
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 953 5385
imp 5386 89
imp 5387 314
imp 596 5388
all 5389
all 5390
imp 5391 89
imp 613 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
all 5400
all 5401
spec 978 5 1355
spec 5402 1 5403
spec 976 268 5404
spec 5379 5380 5405
* 384 522
s 5407
+ 5408 1
= 5409 3065
imp 5410 89
all 5411
imp 5412 89
+ 3070 5407
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 5421 89
imp 3059 5422
imp 5423 89
imp 5424 89
imp 379 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
* 470 986
s 5434
+ 5435 1
= 5436 3135
imp 5437 89
all 5438
imp 5439 89
+ 3140 5434
= 17 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5440 5446
imp 5447 89
imp 5448 89
imp 3132 5449
imp 5450 89
imp 5451 89
imp 379 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
= 112 372
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 370 5465
imp 5466 89
= 247 307
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 305 5472
imp 5473 89
= 247 2913
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 2912 5479
imp 5480 89
imp 5474 5481
imp 3056 5482
all 5483
all 5484
= 112 5414
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5413 5490
imp 5491 89
imp 5492 89
imp 5485 5493
imp 5494 89
imp 5495 89
imp 5467 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
spec 5458 5 1355
spec 5499 1 1355
= 364 2763
imp 5504 89
all 5505
imp 5506 89
* 1 2763
+ 5508 51
= 127 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5507 5514
imp 5515 89
= 222 465
imp 5517 89
all 5518
imp 5519 89
= 222 1270
imp 5521 89
all 5522
imp 5523 89
= 7 2842
imp 5525 89
all 5526
imp 5527 89
* 1 2842
+ 5529 5
= 247 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5528 5535
imp 5536 89
= 7 2752
imp 5538 89
all 5539
imp 5540 89
* 1 2752
+ 5542 5
= 112 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5541 5548
imp 5549 89
imp 5537 5550
imp 5524 5551
spec 5357 0 1355
spec 5552 51 5553
spec 440 247 1355
mp 5520 5554 5555
mp 5516 5556 1355
mp 379 1355 5557
= 5 470
imp 5559 89
* 388 247
s 5561
= 1089 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 1087
= 384 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
+ 388 1
= 5576 2379
imp 5577 89
all 5578
imp 5579 89
s 268
+ 5581 1
= 5582 2426
imp 5583 89
all 5584
imp 5585 89
* 5581 384
s 5587
= 7 5588
imp 5589 89
all 5590
imp 5591 89
* 1 5588
+ 5593 5
= 470 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5592 5599
imp 5600 89
* 5581 127
s 5602
= 7 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 5
= 247 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5601 5616
imp 5586 5617
* 1 522
imp 962 5354
imp 3129 5620
all 5621
spec 5622 6 1355
spec 5618 5619 5623
= 5582 6
imp 5625 89
all 5626
imp 5627 89
imp 2481 5628
spec 175 6 1355
spec 5629 470 5630
mp 1167 5631 1355
mp 5580 5624 5632
= 408 986
imp 5634 89
all 5635
imp 5636 89
* 268 384
s 5638
= 7 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 5
= 470 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
= 2908 5588
imp 5653 89
all 5654
imp 5655 89
+ 5593 2906
= 470 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5656 5662
imp 5663 89
imp 5652 5664
imp 5637 5665
* 388 470
s 5667
= 2939 5668
imp 5669 89
all 5670
imp 5671 89
* 1 5668
+ 5673 2937
= 522 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5672 5679
imp 5680 89
imp 962 5681
imp 2375 5682
all 5683
spec 5684 5 1355
spec 5666 1 5685
mp 1167 5686 1355
all 5622
imp 3191 996
all 5689
all 5690
= 408 2426
imp 5692 89
all 5693
imp 5694 89
imp 355 5652
imp 5695 5696
imp 5691 5697
s 1438
= 169 5699
imp 5700 89
all 5701
imp 5702 89
* 168 986
s 5704
= 7 5705
imp 5706 89
all 5707
imp 5708 89
* 1 5705
+ 5710 5
= 1299 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5709 5716
imp 5717 89
imp 5718 962
imp 5703 5719
all 5720
all 5721
imp 5354 962
imp 3129 5723
imp 5722 5724
all 5725
* 168 1299
s 5727
= 7 5728
imp 5729 89
all 5730
imp 5731 89
* 1 5728
+ 5733 5
= 1360 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5732 5739
imp 5740 89
imp 5741 995
imp 870 5742
all 5743
all 5744
imp 885 995
imp 1003 5746
imp 5745 5747
all 5748
all 5749
* 168 1360
s 5751
= 7 5752
imp 5753 89
all 5754
imp 5755 89
* 1 5752
+ 5757 5
= 1438 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5756 5763
imp 5764 89
= 1299 878
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 876 5770
imp 5771 89
imp 5765 5772
imp 870 5773
all 5774
all 5775
= 522 926
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 924 5781
imp 5782 89
imp 5783 5718
imp 1003 5784
imp 5776 5785
all 5786
all 5787
all 5788
* 168 1438
s 5790
= 7 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 5
= 1513 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
imp 5804 885
imp 870 5805
all 5806
all 5807
imp 1010 5741
imp 1003 5809
imp 5808 5810
all 5811
all 5812
all 5813
all 5814
= 1573 988
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 985 5820
imp 5821 89
imp 5822 885
imp 870 5823
all 5824
all 5825
= 1438 878
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 876 5831
imp 5832 89
imp 1010 5833
imp 1003 5834
imp 5826 5835
all 5836
all 5837
all 5838
all 5839
all 5840
spec 1019 247 1355
spec 5841 127 5842
spec 5815 112 5843
spec 5789 17 5844
spec 5750 1270 5845
spec 5726 5 5846
spec 5698 1 5847
mp 5688 5848 1355
mp 3010 5849 1355
mp 314 5850 1355
mp 5354 5687 5851
mp 5575 5633 5852
intro 5853
= 25 522
imp 5855 89
all 5856
imp 5857 89
imp 4914 89
imp 5859 2481
imp 121 5860
spec 210 5 1355
spec 5861 470 5862
= 408 6
imp 5864 89
all 5865
imp 5866 89
imp 5867 121
spec 692 5 1355
spec 5868 470 5869
mp 3010 5870 1355
mp 5858 5863 5871
mp 5560 5872 1355
mp 1167 5854 5873
mp 1101 1355 5874
intro 5875
* 17 1299
s 5877
+ 5878 1
s 6
* 5880 127
s 5881
= 5879 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 5877
= 247 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
subst 4419 5 470 1355 4421
* 3211 127
s 5897
= 2908 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 2906
= 247 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
* 2379 112
s 5912
= 7 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 5
= 127 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
= 1460 5913
imp 5927 89
all 5928
imp 5929 89
+ 5918 470
= 127 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5930 5936
imp 5937 89
* 2426 127
s 5939
= 2486 5940
imp 5941 89
all 5942
imp 5943 89
* 1 5940
+ 5945 522
= 247 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
= 7 5940
imp 5954 89
all 5955
imp 5956 89
+ 5945 5
= 247 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
= 470 1
imp 5965 5966
imp 5953 5967
* 2498 247
s 5969
= 169 5970
imp 5971 89
all 5972
imp 5973 89
* 1 5970
+ 5975 17
= 384 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5974 5981
imp 5982 89
= 7 5970
imp 5984 89
all 5985
imp 5986 89
+ 5975 5
= 384 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5995 104
imp 5983 5996
all 5997
= 169 5639
imp 5999 89
all 6000
imp 6001 89
+ 5644 17
= 470 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 5652 104
imp 6010 6011
all 6012
all 6013
= 522 336
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 334 6019
imp 6020 89
= 522 348
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 347 6026
imp 6027 89
imp 6028 104
imp 6021 6029
all 6030
all 6031
all 6032
spec 361 112 1355
spec 6033 17 6034
spec 6014 470 6035
spec 5998 384 6036
spec 5968 1 6037
* 2379 247
s 6039
= 1460 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 470
= 384 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
= 2486 2379
imp 6054 89
all 6055
imp 6056 89
= 2555 2426
imp 6058 89
all 6059
imp 6060 89
* 2426 384
s 6062
= 7 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 5
= 470 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
imp 6076 5965
imp 6061 6077
spec 5622 470 1355
spec 6078 384 6079
spec 92 1270 1355
mp 6057 6080 6081
mp 6053 6082 1355
mp 5938 6038 6083
= 169 799
imp 6085 89
all 6086
imp 6087 89
* 1 799
+ 6089 17
= 247 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6088 6095
imp 6096 89
subst 6097 5 470 1355 1355
mp 5926 6084 6098
subst 5911 384 1 6099 1355
subst 5895 470 5 5896 6100
mp 1101 1355 6101
intro 6102
mp 5560 5876 6103
intro 6104
dne 6105
intro 6106
intro 6107
gen 6108
gen 6109
mp 3013 1355 6110
mp 5329 6111 1355
intro 6112
mp 5332 5558 6113
intro 6114
mp 5335 5503 6115
intro 6116
mp 5501 5502 6117
intro 6118
intro 6119
mp 5358 1355 1355
intro 6121
intro 6122
mp 5360 1355 6123
intro 6124
dne 6125
mp 5358 6120 6126
intro 6127
mp 5329 1355 1355
intro 6129
intro 6130
mp 5360 1355 6131
intro 6132
dne 6133
mp 5329 6128 6134
intro 6135
mp 5361 6136 1355
mp 5460 1355 6137
intro 6138
gen 6139
mp 5363 1355 6140
intro 6141
dne 6142
mp 5433 1355 6143
intro 6144
gen 6145
mp 5366 5406 6146
intro 6147
dne 6148
intro 6149
mp 613 1355 1355
intro 6151
intro 6152
mp 615 1355 6153
intro 6154
dne 6155
mp 613 6150 6156
intro 6157
mp 599 1355 1355
intro 6159
intro 6160
mp 615 1355 6161
intro 6162
dne 6163
mp 599 6158 6164
intro 6165
mp 616 1355 1355
intro 6167
intro 6168
mp 618 1355 6169
intro 6170
dne 6171
mp 616 6166 6172
intro 6173
mp 379 1355 1355
intro 6175
intro 6176
mp 618 1355 6177
intro 6178
dne 6179
mp 379 6174 6180
intro 6181
mp 619 6182 1355
mp 5341 1355 6183
intro 6184
gen 6185
mp 621 1355 6186
intro 6187
dne 6188
mp 5314 1355 6189
intro 6190
gen 6191
mp 624 1355 6192
intro 6193
dne 6194
intro 6195
gen 6196
gen 6197
gen 6198
mp 1051 5287 6199
intro 6200
* 268 470
s 6202
= 7 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 5
= 522 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
imp 6216 89
all 6217
imp 995 89
all 6219
imp 6220 89
= 1299 307
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 305 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
all 6231
spec 463 384 1355
spec 6232 247 6233
spec 6221 5 6234
= 169 6203
imp 6236 89
all 6237
imp 6238 89
+ 6208 17
= 522 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6239 6245
imp 6246 89
* 216 522
s 6248
= 7 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 5
= 986 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
= 169 758
imp 6263 89
all 6264
imp 6265 89
* 1 758
+ 6267 17
= 384 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6266 6273
imp 6274 89
= 7 758
imp 6276 89
all 6277
imp 6278 89
+ 6267 5
= 384 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6279 6285
imp 6286 89
* 216 384
s 6288
= 169 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 17
= 470 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
= 7 6289
imp 6303 89
all 6304
imp 6305 89
+ 6294 5
= 470 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6306 6312
imp 6313 89
imp 6314 104
imp 6302 6315
* 248 470
s 6317
= 169 6318
imp 6319 89
all 6320
imp 6321 89
* 1 6318
+ 6323 17
= 522 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6322 6329
imp 6330 89
= 7 6318
imp 6332 89
all 6333
imp 6334 89
+ 6323 5
= 522 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6335 6341
imp 6342 89
imp 6343 104
imp 6331 6344
all 6345
* 268 522
s 6347
= 169 6348
imp 6349 89
all 6350
imp 6351 89
* 1 6348
+ 6353 17
= 986 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6352 6359
imp 6360 89
= 7 6348
imp 6362 89
all 6363
imp 6364 89
+ 6353 5
= 986 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
imp 6373 104
imp 6361 6374
all 6375
all 6376
= 1299 336
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 334 6382
imp 6383 89
= 1299 348
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 347 6389
imp 6390 89
imp 6391 104
imp 6384 6392
all 6393
all 6394
all 6395
spec 361 247 1355
spec 6396 127 6397
spec 6377 17 6398
spec 6346 1 6399
spec 6316 5 6400
= 408 127
imp 6402 89
all 6403
imp 6404 89
= 217 247
imp 6406 89
all 6407
imp 6408 89
imp 6262 6314
imp 6409 6410
imp 596 5719
all 6412
spec 6413 17 1355
spec 6411 1 6414
mp 6405 6415 1355
mp 6216 6416 1355
mp 6287 6401 6417
mp 6275 6418 1355
subst 6262 1 5 6419 1355
mp 6247 1355 6420
intro 6421
gen 6422
mp 6218 6235 6423
intro 6424
dne 6425
intro 6426
intro 6427
intro 6428
gen 6429
gen 6430
gen 6431
gen 6432
gen 6433
gen 6434
gen 6435
mp 1020 6201 6436
intro 6437
imp 742 701
imp 584 6439
all 6440
+ 247 17
+ 6442 1
= 6443 5
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6441 6448
imp 6449 89
imp 6450 89
imp 584 6451
imp 6452 89
imp 6453 89
all 6454
+ 384 112
+ 6456 1
= 6457 5
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 704 6462
imp 6463 89
imp 6464 89
imp 584 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
spec 714 113 1355
spec 6470 5 6471
imp 995 314
imp 521 6473
all 6474
all 6475
imp 6476 89
imp 1068 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 962 933
imp 596 6486
all 6487
all 6488
imp 6489 89
all 6490
= 3407 5
imp 6492 89
all 6493
imp 6494 89
= 8 247
imp 6496 89
all 6497
imp 6498 89
imp 6499 701
imp 584 6500
all 6501
= 3439 5
imp 6503 89
all 6504
imp 6505 89
imp 995 933
imp 521 6507
all 6508
all 6509
imp 6510 89
all 6511
imp 6512 89
imp 6506 6513
imp 6502 6514
imp 584 6515
= 1830 5
imp 6517 89
all 6518
imp 6519 89
imp 5718 933
imp 870 6521
all 6522
all 6523
imp 6524 89
all 6525
imp 6526 89
imp 6520 6527
imp 704 6528
imp 584 6529
all 6530
= 1834 5
imp 6532 89
all 6533
imp 6534 89
= 1360 878
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 876 6540
imp 6541 89
imp 6542 933
imp 870 6543
all 6544
all 6545
imp 6546 89
all 6547
imp 6548 89
imp 6535 6549
imp 704 6550
imp 584 6551
all 6552
all 6553
spec 946 127 1355
spec 6554 112 6555
spec 6531 17 6556
spec 6516 1 6557
mp 584 6558 1355
mp 6441 6559 1355
= 3407 6442
imp 6561 89
all 6562
imp 6563 89
= 3439 6456
imp 6565 89
all 6566
imp 6567 89
imp 6461 6506
imp 6568 6569
= 1830 17
imp 6571 89
all 6572
imp 6573 89
imp 108 6520
imp 6574 6575
all 6576
spec 125 127 1355
spec 6577 4583 6578
spec 6570 1 6579
= 4583 4583
spec 6562 5 1355
refl 4583
law 6583
mp 6581 6582 6584
intro 6585
mp 6564 6580 6586
mp 6447 6587 1355
mp 6495 6560 6588
= 1322 1172
imp 6590 89
all 6591
imp 6592 89
+ 1177 247
= 17 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6593 6599
imp 6600 89
imp 5718 314
imp 1167 6602
all 6603
all 6604
imp 6605 89
imp 6601 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
* 248 112
s 6615
= 217 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 127
= 5 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
= 127 5347
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 5345 6634
imp 6635 89
= 112 5347
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 5345 6641
imp 6642 89
imp 6636 6643
imp 521 6644
all 6645
all 6646
imp 6647 89
imp 6629 6648
imp 6649 89
imp 6650 89
all 6651
imp 6499 790
imp 584 6653
all 6654
= 8 384
imp 6656 89
all 6657
imp 6658 89
imp 6659 856
imp 584 6660
all 6661
* 465 127
s 6663
= 169 6664
imp 6665 89
all 6666
imp 6667 89
* 1 6664
+ 6669 17
= 5 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6668 6675
imp 6676 89
= 247 878
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 876 6682
imp 6683 89
imp 6684 892
imp 1167 6685
all 6686
all 6687
imp 6688 89
imp 6677 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 697 6694
imp 6662 6695
imp 852 6696
imp 697 746
imp 584 6698
all 6699
= 5 6268
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6266 6705
imp 6706 89
= 384 955
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 953 6712
imp 6713 89
= 112 955
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 953 6719
imp 6720 89
imp 6714 6721
imp 870 6722
all 6723
all 6724
imp 6725 89
imp 6707 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 742 6731
imp 6700 6732
imp 738 6733
all 6734
spec 908 1 1355
spec 907 5 6736
spec 6735 112 6737
spec 6697 17 6738
mp 226 6739 1355
mp 6655 6740 1355
= 6457 17
imp 6742 89
all 6743
imp 6744 89
= 113 6456
imp 6746 89
all 6747
imp 6748 89
+ 470 127
= 128 6750
imp 6751 89
all 6752
imp 6753 89
+ 6750 1
= 6755 5
imp 6756 89
all 6757
imp 6758 89
imp 6759 918
imp 6754 6760
= 3407 17
imp 6762 89
all 6763
imp 6764 89
imp 108 6495
imp 6765 6766
all 6767
spec 125 17 1355
spec 6768 6442 6769
spec 6761 5 6770
+ 17 247
= 6772 6442
spec 6747 247 1355
spec 4532 247 4533
mp 6773 6774 6775
intro 6776
mp 6749 6771 6777
mp 6745 6778 1355
mp 117 6741 6779
= 1401 1272
imp 6781 89
all 6782
imp 6783 89
+ 1277 384
= 17 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6784 6790
imp 6791 89
imp 5741 314
imp 1249 6793
all 6794
all 6795
imp 6796 89
imp 6792 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
spec 6803 1 1355
imp 995 6643
imp 521 6807
all 6808
all 6809
imp 6810 89
imp 6629 6811
imp 6812 89
spec 6609 17 1355
mp 6629 1355 1355
= 408 522
imp 6816 89
all 6817
imp 6818 89
= 247 5645
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 5643 6824
imp 6825 89
= 127 5645
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 5643 6831
imp 6832 89
imp 6826 6833
imp 6819 6834
= 247 955
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 953 6840
imp 6841 89
imp 6714 6842
imp 1249 6843
all 6844
spec 6845 5 1355
spec 6835 1 6846
mp 521 6847 1355
* 268 986
s 6849
= 7 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 5
= 1299 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
imp 6863 6826
imp 6819 6864
imp 5741 6714
imp 1249 6866
all 6867
spec 6868 5 1355
spec 6865 1 6869
mp 521 6870 1355
mp 995 6871 1355
mp 6636 6848 6872
intro 6873
intro 6874
gen 6875
gen 6876
mp 6810 6815 6877
intro 6878
mp 6813 6814 6879
intro 6880
mp 6611 6806 6881
intro 6882
intro 6883
mp 6647 1355 1355
intro 6885
intro 6886
mp 6649 1355 6887
intro 6888
dne 6889
mp 6647 6884 6890
intro 6891
intro 6815
intro 6893
mp 6649 1355 6894
intro 6895
dne 6896
mp 6629 6892 6897
intro 6898
mp 6650 6899 1355
mp 6805 1355 6900
intro 6901
gen 6902
mp 6652 6780 6903
intro 6904
dne 6905
mp 6614 1355 6906
intro 6907
gen 6908
mp 6491 6589 6909
intro 6910
dne 6911
intro 6912
mp 6447 1355 1355
intro 6914
intro 6915
mp 6449 1355 6916
intro 6917
dne 6918
mp 6447 6913 6919
intro 6920
mp 6441 1355 1355
intro 6922
intro 6923
mp 6449 1355 6924
intro 6925
dne 6926
mp 6441 6921 6927
intro 6928
mp 6450 1355 1355
intro 6930
intro 6931
mp 6452 1355 6932
intro 6933
dne 6934
mp 6450 6929 6935
intro 6936
mp 584 1355 1355
intro 6938
intro 6939
mp 6452 1355 6940
intro 6941
dne 6942
mp 584 6937 6943
intro 6944
mp 6453 6945 1355
mp 6485 1355 6946
intro 6947
gen 6948
mp 6455 6472 6949
intro 6950
dne 6951
gen 6952
gen 6953
gen 6954
gen 6955
mp 979 6438 6956
intro 6957
= 169 127
imp 6959 89
all 6960
imp 6961 89
imp 962 6643
imp 6962 6963
all 6964
all 6965
imp 6966 89
all 6967
imp 6968 89
imp 697 6969
all 6970
spec 6970 5 1355
mp 2862 6972 2990
intro 6973
= 169 216
imp 6975 89
all 6976
imp 6977 89
imp 6978 6963
all 6979
all 6980
imp 6981 89
all 6982
imp 6983 89
imp 797 6984
imp 6970 6985
all 6986
= 2 17
imp 6988 89
all 6989
imp 6990 89
imp 383 934
all 6992
all 6993
imp 6994 89
all 6995
imp 6996 89
imp 6991 6997
ind 6970
= 0 307
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 305 7004
imp 7005 89
imp 5354 7006
imp 383 7007
all 7008
all 7009
spec 6995 0 1355
= 169 17
imp 7012 89
all 7013
imp 7014 89
spec 181 5 1355
= 408 0
imp 7017 89
all 7018
imp 7019 89
imp 97 2481
imp 7020 7021
spec 2746 0 2748
spec 7022 5 7023
mp 383 7024 1355
spec 97 5 1355
mp 6991 7025 7026
mp 7015 7016 7027
intro 7028
dne 7029
intro 7030
intro 7031
gen 7032
gen 7033
mp 7010 7011 7034
intro 7035
intro 7036
mp 6998 6999 7037
mp 697 1355 1355
= 169 248
imp 7040 89
all 7041
imp 7042 89
imp 995 892
imp 7043 7044
all 7045
all 7046
imp 7047 89
all 7048
imp 7049 89
imp 5652 89
all 7051
imp 962 89
all 7053
imp 7054 89
= 986 307
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 305 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
all 7065
spec 463 247 1355
spec 7066 127 7067
spec 7055 5 7068
imp 5718 6721
imp 469 7070
all 7071
all 7072
imp 7073 89
all 7074
imp 7075 89
* 216 247
s 7077
= 169 7078
imp 7079 89
all 7080
imp 7081 89
* 1 7078
+ 7083 17
= 5 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7082 7089
imp 7090 89
imp 6842 6721
imp 596 7092
all 7093
all 7094
imp 7095 89
imp 7091 7096
imp 7097 89
imp 7098 89
all 7099
= 59 384
imp 7101 89
all 7102
imp 7103 89
imp 6499 7104
imp 584 7105
all 7106
* 248 384
s 7108
= 169 7109
imp 7110 89
all 7111
imp 7112 89
* 1 7109
+ 7114 17
= 5 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7113 7120
imp 7121 89
= 384 988
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 985 7127
imp 7128 89
= 112 988
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 985 7134
imp 7135 89
imp 7129 7136
imp 521 7137
all 7138
all 7139
imp 7140 89
imp 7122 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 6499 7146
imp 7107 7147
imp 1223 7148
= 59 470
imp 7150 89
all 7151
imp 7152 89
imp 697 7153
imp 584 7154
all 7155
= 5 6240
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 6239 7161
imp 7162 89
= 470 5711
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 5709 7168
imp 7169 89
= 112 5711
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 5709 7175
imp 7176 89
imp 7170 7177
imp 870 7178
all 7179
all 7180
imp 7181 89
imp 7163 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 6659 7187
imp 7156 7188
imp 3048 7189
all 7190
= 522 878
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 876 7196
imp 7197 89
imp 7198 892
imp 870 7199
all 7200
all 7201
imp 7202 89
imp 866 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 697 7208
imp 859 7209
imp 852 7210
all 7211
all 7212
spec 908 5 1355
spec 7213 112 7214
spec 7191 17 7215
spec 7149 1 7216
mp 738 7217 1355
= 8 470
imp 7219 89
all 7220
imp 7221 89
imp 7222 7104
imp 584 7223
spec 7224 1 1355
mp 584 7225 1355
= 128 384
imp 7227 89
all 7228
imp 7229 89
= 25 247
imp 7231 89
all 7232
imp 7233 89
imp 6495 108
imp 7234 7235
spec 125 1 1355
spec 124 112 7237
spec 7236 247 7238
mp 742 7239 1355
mp 7230 7240 1355
mp 6659 7226 7241
intro 7242
intro 7243
gen 7244
mp 749 7218 7245
= 1830 127
imp 7247 89
all 7248
imp 7249 89
imp 6535 108
imp 5858 7251
spec 124 384 7237
spec 7252 112 7253
* 216 470
s 7255
= 7 7256
imp 7257 89
all 7258
imp 7259 89
* 1 7256
+ 7261 5
= 522 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7260 7267
imp 7268 89
= 8 522
imp 7270 89
all 7271
imp 7272 89
imp 7269 7273
= 8 986
imp 7275 89
all 7276
imp 7277 89
imp 995 7278
all 7279
= 8 1299
imp 7281 89
all 7282
imp 7283 89
imp 6228 7284
all 7285
all 7286
spec 913 384 1355
spec 7287 247 7288
spec 7280 17 7289
spec 7274 1 7290
mp 5652 7291 1355
mp 7222 7254 7292
mp 7250 7293 1355
mp 742 7246 7294
imp 5741 7136
imp 4258 7296
all 7297
all 7298
imp 7299 89
all 7300
imp 7301 89
spec 7300 1 1355
= 5 247
imp 7304 89
= 408 470
imp 7306 89
all 7307
imp 7308 89
= 384 6366
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 6365 7314
imp 7315 89
= 127 6366
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 6365 7321
imp 7322 89
imp 7316 7323
imp 7309 7324
= 247 5711
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 5709 7330
imp 7331 89
imp 7170 7332
imp 1167 7333
all 7334
spec 7335 5 1355
spec 7325 1 7336
mp 596 7337 1355
* 268 1299
s 7339
= 7 7340
imp 7341 89
all 7342
imp 7343 89
* 1 7340
+ 7345 5
= 1360 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 7344 7351
imp 7352 89
imp 7353 7316
imp 7309 7354
imp 5765 7170
imp 1167 7356
all 7357
spec 7358 5 1355
spec 7355 1 7359
mp 596 7360 1355
mp 5718 7361 1355
mp 6842 7338 7362
intro 7363
= 25 384
imp 7365 89
all 7366
imp 7367 89
spec 5861 247 5862
spec 5868 247 5869
mp 469 7370 1355
mp 7368 7369 7371
mp 7305 7372 1355
mp 596 7364 7373
mp 6721 1355 7374
intro 7375
* 6 522
s 7377
= 169 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 17
= 127 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
subst 4419 5 247 1355 4421
* 465 986
s 7393
= 7 7394
imp 7395 89
all 7396
imp 7397 89
* 1 7394
+ 7399 5
= 1299 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
* 1270 522
s 7408
= 7 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 5
= 127 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
= 217 7394
imp 7423 89
all 7424
imp 7425 89
+ 7399 127
= 1299 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
* 1270 1299
s 7435
= 1322 7436
imp 7437 89
all 7438
imp 7439 89
* 1 7436
+ 7441 247
= 1360 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7440 7447
imp 7448 89
= 7 7436
imp 7450 89
all 7451
imp 7452 89
+ 7441 5
= 1360 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7453 7459
imp 7460 89
imp 7461 5089
imp 7449 7462
* 2379 1360
s 7464
= 169 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 17
= 1438 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
= 7 7465
imp 7479 89
all 7480
imp 7481 89
+ 7470 5
= 1438 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 7490 104
imp 7478 7491
all 7492
* 268 1438
s 7494
= 169 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 17
= 1513 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
= 7 7495
imp 7509 89
all 7510
imp 7511 89
+ 7500 5
= 1513 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
imp 7520 104
imp 7508 7521
all 7522
all 7523
= 1573 336
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 334 7529
imp 7530 89
= 1573 348
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 347 7536
imp 7537 89
imp 7538 104
imp 7531 7539
all 7540
all 7541
all 7542
spec 361 986 1355
spec 7543 522 7544
spec 7524 247 7545
spec 7493 112 7546
spec 7463 1 7547
mp 7434 7548 1355
mp 7407 7549 1355
subst 7422 112 1 7550 1355
intro 7551
* 6 1299
s 7553
= 169 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 17
= 1360 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
= 1 384
refl 247
law 7569
subst 7568 247 5 7392 7570
subst 7567 5 247 7571 1355
mp 7407 7552 7572
subst 7391 247 5 7392 7573
mp 6721 1355 7574
intro 7575
mp 7305 7376 7576
intro 7577
dne 7578
intro 7579
intro 7580
gen 7581
gen 7582
mp 7073 7303 7583
intro 7584
intro 7585
mp 7095 1355 1355
intro 7587
intro 7588
mp 7097 1355 7589
intro 7590
dne 7591
mp 7095 7586 7592
intro 7593
mp 7091 1355 1355
intro 7595
intro 7596
mp 7097 1355 7597
intro 7598
dne 7599
mp 7091 7594 7600
intro 7601
mp 7098 7602 1355
mp 7302 1355 7603
intro 7604
gen 7605
mp 7100 7295 7606
intro 7607
dne 7608
mp 7076 1355 7609
intro 7610
gen 7611
mp 7052 7069 7612
intro 7613
dne 7614
mp 7050 1355 7615
intro 7616
gen 7617
mp 6968 7039 7618
intro 7619
dne 7620
intro 7621
= 25 168
imp 7623 89
all 7624
imp 7625 89
imp 186 108
imp 7626 7627
spec 124 193 7237
spec 7628 17 7629
spec 102 1 1355
mp 102 7630 7631
mp 797 7632 1355
mp 697 7622 7633
intro 7634
intro 7635
gen 7636
mp 6987 7038 7637
mp 6971 6974 7638
intro 7639
intro 7640
intro 7641
gen 7642
gen 7643
gen 7644
gen 7645
mp 947 6958 7646
intro 7647
mp 311 1355 1355
intro 7649
intro 7650
mp 313 1355 7651
intro 7652
dne 7653
+ 5 306
= 7655 127
spec 7232 306 1355
* 5 330
+ 17 7658
= 7659 1
= 1 247
refl 127
law 7662
subst 7661 127 307 1355 7663
spec 2785 306 2786
subst 7660 307 127 7664 7665
mp 7656 7657 7666
intro 7667
mp 7234 1355 7668
intro 7669
gen 7670
mp 310 7654 7671
intro 7672
dne 7673
intro 7674
gen 7675
gen 7676
gen 7677
gen 7678
mp 914 7648 7679
intro 7680
= 7 127
imp 7682 89
all 7683
imp 7684 89
* 6 247
s 7686
* 7687 1
* 7078 17
s 7689
= 7688 7690
imp 7691 89
all 7692
imp 7693 89
imp 7685 7694
all 7695
imp 7696 89
all 7697
imp 204 746
imp 584 7699
all 7700
* 6 384
s 7702
* 7703 1
* 5639 17
s 7705
= 7704 7706
imp 7707 89
all 7708
imp 7709 89
imp 797 7710
all 7711
imp 7712 89
all 7713
imp 7714 89
imp 7701 7715
imp 738 7716
spec 814 17 1355
spec 7717 5 7718
mp 852 7719 1355
mp 859 7720 1355
= 408 7078
imp 7722 89
all 7723
imp 7724 89
+ 7083 112
= 5 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7725 7731
imp 7732 89
imp 962 6721
imp 596 7734
all 7735
all 7736
imp 7737 89
imp 7733 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
* 330 5
s 7744
* 329 247
+ 7746 17
* 7745 7747
+ 247 7748
= 7749 336
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 334 7754
imp 7755 89
* 7109 112
s 7757
* 7108 470
+ 7759 127
* 7758 7760
+ 470 7761
= 7762 878
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 876 7767
imp 7768 89
imp 885 7769
imp 870 7770
all 7771
all 7772
imp 7773 89
imp 7756 7774
imp 7775 89
s 315
* 300 127
+ 7778 5
* 7777 7779
+ 127 7780
spec 7741 7781 1355
= 25 329
imp 7783 89
all 7784
imp 7785 89
imp 121 5867
spec 175 5 1355
spec 7787 300 7788
= 128 329
imp 7790 89
all 7791
imp 7792 89
= 25 127
imp 7794 89
all 7795
imp 7796 89
= 113 247
imp 7798 89
all 7799
imp 7800 89
imp 6495 121
imp 7801 7802
= 128 17
imp 7804 89
all 7805
imp 7806 89
imp 108 918
imp 7807 7808
all 7809
spec 125 5 1355
spec 7810 112 7811
spec 7803 300 7812
mp 7797 7813 1355
+ 2841 1
= 7815 329
imp 7816 89
all 7817
imp 7818 89
= 128 2841
imp 7820 89
all 7821
imp 7822 89
* 51 247
= 3407 7824
imp 7825 89
all 7826
imp 7827 89
+ 7824 1
= 7829 5
imp 7830 89
all 7831
imp 7832 89
imp 7833 6495
imp 7828 7834
= 3439 17
imp 7836 89
all 7837
imp 7838 89
imp 108 6506
imp 7839 7840
all 7841
spec 125 112 1355
spec 7842 2762 7843
spec 7835 300 7844
= 112 2762
imp 5089 6495
spec 110 112 1355
spec 7847 2762 7848
= 1 2841
spec 56 112 1355
refl 2762
law 7852
subst 7850 2762 112 7851 7853
mp 7846 7849 7854
mp 7823 7845 7855
= 128 127
imp 7857 89
all 7858
imp 7859 89
= 222 268
imp 7861 89
all 7862
imp 7863 89
= 222 216
imp 7865 89
all 7866
imp 7867 89
= 7829 253
imp 7869 89
all 7870
imp 7871 89
imp 6495 7872
imp 7868 7873
= 222 248
imp 7875 89
all 7876
imp 7877 89
+ 2751 1
= 7879 542
imp 7880 89
all 7881
imp 7882 89
imp 108 7883
imp 7878 7884
all 7885
= 7879 148
imp 7887 89
all 7888
imp 7889 89
imp 108 7890
imp 852 7891
all 7892
all 7893
spec 157 51 1355
spec 7894 168 7895
spec 7886 112 7896
spec 7874 112 7897
spec 440 17 1355
mp 7864 7898 7899
spec 92 112 1355
mp 7860 7900 7901
mp 7819 7856 7902
mp 7793 7814 7903
mp 7786 7789 7904
mp 334 1355 7905
* 1 7779
+ 7907 127
* 7908 301
+ 7909 5
= 7781 7910
spec 7751 7908 1355
s 829
* 7913 7747
+ 247 7914
* 1 7747
+ 7916 247
* 7917 330
+ 7918 17
= 7915 7919
* 7078 1
s 7921
* 7077 384
+ 7923 5
* 7922 7924
+ 384 7925
* 1 7924
+ 7927 384
* 7928 7078
+ 7929 5
= 7926 7930
all 7931
* 7109 1
s 7933
* 7108 17
+ 7935 5
* 7934 7936
+ 17 7937
* 1 7936
+ 7939 17
* 7940 7109
+ 7941 5
= 7938 7942
all 7943
all 7944
spec 827 300 1355
spec 7945 127 7946
spec 7932 5 7947
spec 7920 1 7948
mp 7911 7912 7949
intro 7950
mp 7753 7906 7951
intro 7952
mp 7756 1355 7953
* 872 1
= 7955 7761
imp 7956 89
all 7957
imp 7958 89
* 6203 1
= 7960 5
imp 7961 89
all 7962
imp 7963 89
= 2046 6240
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 6239 7969
imp 7970 89
imp 7964 7971
imp 6247 7972
+ 7923 112
* 7690 7974
= 169 6249
imp 7976 89
all 7977
imp 7978 89
+ 6254 17
= 986 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7979 7985
imp 7986 89
* 6249 1
= 7988 5
imp 7989 89
all 7990
imp 7991 89
+ 986 5
= 7993 7980
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7979 7998
imp 7999 89
imp 7992 8000
imp 7987 8001
all 8002
= 169 6850
imp 8004 89
all 8005
imp 8006 89
+ 6855 17
= 1299 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8007 8013
imp 8014 89
* 6850 1
= 8016 5
imp 8017 89
all 8018
imp 8019 89
+ 1299 5
= 8021 8008
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8007 8026
imp 8027 89
imp 8020 8028
imp 8015 8029
all 8030
all 8031
= 1360 336
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 334 8037
imp 8038 89
+ 1360 5
= 8040 336
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 334 8045
imp 8046 89
imp 833 8047
imp 8039 8048
all 8049
all 8050
all 8051
spec 847 384 1355
spec 8052 247 8053
spec 8032 5 8054
spec 8003 1 8055
spec 7973 7975 8056
mp 885 8057 1355
= 7955 7758
imp 8059 89
all 8060
imp 8061 89
* 465 470
s 8063
* 8064 127
s 8065
= 7960 8066
imp 8067 89
all 8068
imp 8069 89
* 8066 5
= 7960 8071
imp 8072 89
all 8073
imp 8074 89
imp 8070 8075
= 7988 17
imp 8077 89
all 8078
imp 8079 89
= 7988 69
imp 8081 89
all 8082
imp 8083 89
imp 8080 8084
all 8085
spec 689 7687 1355
spec 8086 7690 8087
spec 8076 7974 8088
= 7 384
imp 8090 89
all 8091
imp 8092 89
* 6 470
s 8094
* 8095 1
= 8096 8066
imp 8097 89
all 8098
imp 8099 89
imp 8093 8100
spec 8101 5 1355
mp 870 8102 1355
mp 8062 8089 8103
mp 7959 8058 8104
intro 8105
intro 8106
gen 8107
gen 8108
mp 7773 7954 8109
intro 8110
mp 7776 7782 8111
intro 8112
mp 7743 1355 8113
intro 8114
gen 8115
mp 7698 7721 8116
intro 8117
dne 8118
intro 8119
intro 8120
intro 8121
gen 8122
gen 8123
gen 8124
gen 8125
mp 909 7681 8126
intro 8127
mp 334 1355 1355
intro 8129
intro 8130
mp 342 1355 8131
intro 8132
dne 8133
mp 334 1355 8134
mp 340 1355 1355
intro 8136
intro 8137
mp 342 1355 8138
intro 8139
dne 8140
+ 384 17
= 8142 7726
imp 8143 89
all 8144
imp 8145 89
= 7921 17
imp 8147 89
all 8148
+ 470 112
+ 7114 127
= 8150 8151
imp 8152 89
all 8153
imp 8154 89
* 8 7078
+ 8156 112
= 8142 8157
spec 8153 8 1355
* 18 7109
+ 8160 127
= 4531 8161
* 5 7078
+ 8163 112
= 1 470
refl 384
law 8166
subst 8165 384 8164 1355 8167
* 17 7109
+ 8169 127
+ 8170 1
= 8171 8161
* 7109 5
= 1 8173
refl 7921
law 8175
subst 8174 7921 17 1355 8176
subst 5092 17 7921 8177 5100
+ 8170 8173
= 8179 1
* 127 247
* 1 8181
* 5 8181
+ 646 112
+ 8183 8184
+ 5 8185
+ 2999 8186
+ 8182 8187
+ 1 8188
= 1 8161
= 8161 1
+ 8183 646
+ 5 8192
+ 2999 8193
+ 8182 8194
+ 1 8195
+ 8196 112
* 247 384
* 5 8198
* 17 8198
+ 8200 5090
+ 17 8201
+ 385 8202
+ 8199 8203
+ 5 8204
+ 8205 127
= 8206 1
+ 8195 112
+ 1 8208
+ 8204 127
+ 5 8210
= 8211 8
= 8210 1
+ 8194 112
+ 8182 8214
+ 8203 127
+ 8199 8216
+ 8199 1
= 8217 8218
= 8216 1
+ 8193 112
+ 2999 8221
+ 8202 127
+ 385 8223
+ 385 1
= 8224 8225
= 8223 1
+ 8192 112
+ 5 8228
+ 8201 127
+ 17 8230
= 8231 25
+ 8201 1
+ 5090 1
+ 8200 8234
= 8233 8235
* 384 470
* 112 8237
+ 8238 5
+ 8239 1
+ 8238 8
= 8240 8241
all 8242
spec 23 8183 1355
spec 8243 646 8244
spec 8236 112 8245
refl 8229
law 8247
subst 8232 8228 8185 8246 8248
+ 8202 1
+ 17 8233
= 8250 8251
+ 112 8
= 159 8253
all 8254
spec 23 5 1355
spec 8255 8192 8256
spec 8252 112 8257
subst 8227 8229 8186 8249 8258
refl 8222
law 8260
subst 8226 8221 8186 8259 8261
+ 8203 1
+ 385 8250
= 8263 8264
* 17 470
+ 8266 5
+ 8267 1
+ 8266 8
= 8268 8269
all 8270
spec 23 2999 1355
spec 8271 8193 8272
spec 8265 112 8273
subst 8220 8222 8187 8262 8274
refl 8215
law 8276
subst 8219 8214 8187 8275 8277
+ 8204 1
+ 8199 8263
= 8279 8280
* 17 8237
+ 8282 5
+ 8283 1
+ 8282 8
= 8284 8285
all 8286
spec 23 8182 1355
spec 8287 8194 8288
spec 8281 112 8289
subst 8213 8215 8188 8278 8290
refl 8209
law 8292
subst 8212 8208 8188 8291 8293
+ 8205 1
+ 5 8279
= 8295 8296
spec 23 1 1355
spec 22 8195 8298
spec 8297 112 8299
subst 8207 8209 8189 8294 8300
+ 1 127
= 8161 8302
= 8160 1
+ 8181 247
+ 51 8305
* 13 8306
+ 5 17
+ 8198 384
+ 51 8309
* 8308 8310
= 8311 1
+ 8182 2999
+ 1 8313
+ 8314 8193
+ 8199 385
+ 5 8316
+ 8317 8202
= 8318 1
+ 8313 8193
+ 1 8320
+ 8316 8202
+ 5 8322
= 8323 8
+ 8316 1
+ 8199 8225
= 8325 8326
spec 8287 2999 8288
spec 8327 8193 8328
refl 8321
law 8330
subst 8324 8320 8195 8329 8331
+ 8317 1
+ 5 8325
= 8333 8334
spec 22 8313 8298
spec 8335 8193 8336
subst 8319 8321 8196 8332 8337
* 1 8306
* 5 8306
+ 8339 8340
* 5 8310
* 17 8310
+ 8342 8343
= 8344 1
+ 8314 8340
+ 8317 8343
= 8347 8333
= 8343 1
* 5 51
* 5 8305
+ 8350 8351
* 17 51
* 17 8309
+ 8353 8354
= 8355 1
+ 5 8351
+ 17 8354
= 8358 25
+ 8198 1
* 17 8360
+ 8200 70
= 8361 8362
* 112 8
+ 148 678
= 8364 8365
all 8366
spec 74 5 1355
spec 8367 8181 8368
spec 8363 247 8369
refl 8357
law 8371
subst 8359 8351 8192 8370 8372
+ 1 8354
= 8355 8374
refl 8352
law 8376
subst 8375 8350 5 4204 8377
subst 8356 8357 8193 8373 8378
* 17 222
+ 8353 70
= 8380 8381
spec 8367 51 8368
spec 8382 8305 8383
subst 8349 8352 8193 8379 8384
refl 8346
law 8386
subst 8348 8340 8193 8385 8387
+ 1 8343
= 8344 8389
= 8342 1
* 1 8305
+ 52 8392
* 5 8309
+ 8350 8394
= 8395 1
+ 1 8392
+ 5 8394
= 8398 8
* 5 8360
+ 8199 59
= 8400 8401
spec 74 1 1355
spec 73 8181 8403
spec 8402 247 8404
refl 8397
law 8406
subst 8399 8392 8313 8405 8407
+ 1 8394
= 8395 8409
spec 53 1 1355
refl 8393
law 8412
subst 8410 52 1 8411 8413
subst 8396 8397 8314 8408 8414
* 5 222
+ 8350 59
= 8416 8417
spec 73 51 8403
spec 8418 8305 8419
subst 8391 8393 8314 8415 8420
refl 8341
law 8422
subst 8390 8339 8314 8421 8423
subst 8345 8346 8315 8388 8424
* 8308 1
+ 59 70
= 8426 8427
spec 80 1 1355
spec 79 5 8429
spec 8428 8306 8430
subst 8312 8341 8315 8425 8431
subst 8312 8315 8196 8338 8432
* 13 7078
* 8308 7109
= 8435 8426
= 7109 1
+ 8305 51
+ 8309 51
= 8439 1
+ 51 247
+ 8181 8441
+ 8198 222
+ 51 8360
= 8443 8444
+ 8237 8
+ 8237 1
+ 5 8447
= 8446 8448
all 8449
spec 34 8181 1355
spec 8450 51 8451
spec 8445 247 8452
+ 8181 4573
+ 8198 2011
= 8455 8360
+ 1 384
= 3439 8457
spec 15 247 1355
spec 8458 51 8459
refl 8454
law 8461
subst 8456 4573 8441 8460 8462
+ 8309 1
+ 8198 3439
= 8464 8465
+ 8237 5
+ 8467 1
= 8468 8446
all 8469
spec 23 8181 1355
spec 8470 247 8471
spec 8466 51 8472
subst 8440 8454 8442 8463 8473
subst 8440 8442 8306 8453 8474
s 8305
= 1 8439
+ 8305 0
s 8478
+ 8309 0
s 8480
= 8481 193
add0 8305
law 8483
refl 8479
law 8485
subst 8482 8478 8305 8484 8486
addS 8305 0
law 8488
subst 8440 8479 8476 8487 8489
refl 8438
law 8491
subst 8477 8438 8476 8490 8492
= 7109 193
= 7108 1
* 4559 247
* 8441 384
= 8497 1
+ 247 8181
spec 8458 8181 8459
+ 7824 8181
+ 2211 8198
+ 1 8198
= 8502 8503
spec 56 247 1355
refl 8501
law 8506
subst 8504 7824 247 8505 8507
* 8441 1
+ 55 2998
= 8509 8510
spec 2253 127 2254
spec 8511 247 8512
subst 8498 8501 8499 8508 8513
subst 8498 8499 8305 8500 8514
= 7108 4304
= 248 1
= 1 4573
= 4573 1
+ 127 0
s 8520
= 4115 193
add0 127
law 8523
refl 8521
law 8525
subst 8522 8520 127 8524 8526
addS 127 0
law 8528
subst 8519 8521 216 8527 8529
refl 4571
law 8531
subst 8518 4571 216 8530 8532
subst 8517 4571 4559 4576 8533
refl 7077
law 8535
subst 8516 216 4559 8534 8536
subst 8495 8496 8305 8515 8537
refl 7078
law 8539
subst 8494 7077 8305 8538 8540
subst 8437 8476 8438 8493 8541
subst 8437 8438 8306 8475 8542
refl 8434
law 8544
subst 8436 7078 8306 8543 8545
= 8160 7114
spec 2785 1 2786
refl 8156
law 8549
subst 8547 8 13 8548 8550
subst 8304 8434 8307 8546 8551
subst 8304 8307 8196 8433 8552
refl 8157
law 8554
subst 8303 8156 8196 8553 8555
subst 8191 8197 8189 8301 8556
subst 8190 8157 8189 8557 8555
+ 8186 8314
+ 5090 127
+ 8200 8560
+ 17 8561
+ 8562 8317
= 8563 1
+ 2999 8185
+ 8182 8565
+ 1 8566
+ 5 8567
+ 385 8561
+ 8199 8569
+ 5 8570
+ 17 8571
= 8572 1
+ 5 8566
+ 1 8574
+ 17 8570
+ 5 8576
= 8577 8
= 8576 1
+ 5 8565
+ 8182 8580
+ 17 8569
+ 8199 8582
= 8583 8218
+ 17 8225
+ 385 25
= 8585 8586
+ 5 113
= 8253 8588
all 8589
spec 34 5 1355
spec 8590 2999 8591
spec 8587 8185 8592
refl 8581
law 8594
subst 8584 8580 8187 8593 8595
+ 17 8218
+ 8199 25
= 8597 8598
spec 8590 8182 8591
spec 8599 8565 8600
subst 8579 8581 8188 8596 8601
refl 8575
law 8603
subst 8578 8574 8188 8602 8604
spec 8590 1 8591
spec 32 8566 8606
subst 8573 8575 8189 8605 8607
+ 8185 8314
+ 5 8609
+ 8561 8317
+ 17 8611
= 8612 25
= 8611 1
+ 2999 8184
+ 8182 8615
+ 1 8616
+ 8183 8617
+ 385 8560
+ 8199 8619
+ 5 8620
+ 8200 8621
= 8622 1
+ 8183 8616
+ 1 8624
+ 8200 8620
+ 5 8626
= 8627 8
= 8626 1
+ 8183 8615
+ 8182 8630
+ 8200 8619
+ 8199 8632
= 8633 8218
+ 8200 8225
+ 8200 1
+ 385 8636
= 8635 8637
+ 8238 1
+ 5 8639
= 8241 8640
all 8641
spec 34 8183 1355
spec 8642 2999 8643
spec 8638 8184 8644
refl 8631
law 8646
subst 8634 8630 8565 8645 8647
+ 8200 8218
+ 8199 8636
= 8649 8650
spec 8642 8182 8643
spec 8651 8615 8652
subst 8629 8631 8566 8648 8653
refl 8625
law 8655
subst 8628 8624 8566 8654 8656
+ 8200 8
+ 5 8636
= 8658 8659
spec 8642 1 8643
spec 8660 8616 8661
subst 8623 8625 8567 8657 8662
+ 8184 8314
+ 8183 8664
+ 8560 8317
+ 8200 8666
= 8667 8636
= 8666 1
+ 2999 112
+ 8182 8670
+ 1 8671
+ 646 8672
+ 385 127
+ 8199 8674
+ 5 8675
+ 5090 8676
= 8677 1
+ 646 8671
+ 1 8679
+ 5090 8675
+ 5 8681
= 8682 8
= 8681 1
+ 646 8670
+ 8182 8685
+ 5090 8674
+ 8199 8687
= 8688 8218
+ 5090 8225
+ 385 8234
= 8690 8691
+ 5241 8
+ 5241 1
+ 5 8694
= 8693 8695
all 8696
spec 34 646 1355
spec 8697 2999 8698
spec 8692 112 8699
refl 8686
law 8701
subst 8689 8685 8615 8700 8702
+ 5090 8218
+ 8199 8234
= 8704 8705
spec 8697 8182 8698
spec 8706 8670 8707
subst 8684 8686 8616 8703 8708
refl 8680
law 8710
subst 8683 8679 8616 8709 8711
+ 5090 8
+ 5 8234
= 8713 8714
spec 8697 1 8698
spec 8715 8671 8716
subst 8678 8680 8617 8712 8717
+ 112 8314
+ 646 8719
+ 127 8317
+ 5090 8721
= 8722 8234
= 8721 1
+ 112 8313
+ 1 8725
+ 127 8316
+ 5 8727
= 8728 8
= 8727 1
+ 112 2999
+ 8182 8731
+ 127 385
+ 8199 8733
= 8734 8218
= 128 8302
spec 15 112 1355
spec 8736 2999 8737
refl 8732
law 8739
subst 8735 8731 8670 8738 8740
+ 127 8218
+ 8199 128
= 8742 8743
+ 247 8
+ 5 3407
= 8745 8746
all 8747
spec 34 112 1355
spec 8748 8182 8749
spec 8744 2999 8750
subst 8730 8732 8671 8741 8751
refl 8726
law 8753
subst 8729 8725 8671 8752 8754
spec 8748 1 8749
spec 4566 8313 8756
subst 8724 8726 8672 8755 8757
refl 8720
law 8759
subst 8723 8719 8672 8758 8760
+ 8560 1
+ 5090 128
= 8762 8763
+ 5241 5
+ 8765 1
= 8766 8693
all 8767
spec 23 646 1355
spec 8768 112 8769
spec 8764 8314 8770
subst 8669 8720 8673 8761 8771
subst 8669 8673 8617 8718 8772
refl 8665
law 8774
subst 8668 8664 8617 8773 8775
+ 8561 1
+ 8200 8762
= 8777 8778
spec 8243 8184 8244
spec 8779 8314 8780
subst 8614 8665 8618 8776 8781
subst 8614 8618 8567 8663 8782
refl 8610
law 8784
subst 8613 8609 8567 8783 8785
+ 8562 1
+ 17 8777
= 8787 8788
spec 8255 8185 8256
spec 8789 8314 8790
subst 8564 8610 8568 8786 8791
subst 8564 8568 8189 8608 8792
+ 8186 7921
+ 8562 8173
= 8795 8787
= 8173 1
* 8306 1
* 8310 5
= 8799 1
* 8305 1
+ 55 8801
* 8309 5
+ 365 8803
= 8804 1
+ 1 8801
+ 5 8803
= 8807 8
= 8803 1
* 8181 1
+ 8810 2998
* 8198 5
+ 8812 2867
= 8813 1
+ 8182 2998
+ 8199 2867
= 8816 8218
* 384 1
= 8818 4304
spec 66 247 1355
spec 8819 1 8820
refl 8815
law 8822
subst 8817 2998 2999 8821 8823
+ 1 2867
= 8813 8825
= 8812 1
* 127 2999
* 247 385
= 8829 1
* 4437 247
* 646 1
* 5 2998
= 8832 8833
spec 85 127 4433
spec 8834 247 8835
* 3563 247
* 4448 384
= 8838 4304
spec 3000 1 3001
refl 8837
law 8841
subst 8839 3563 4437 8840 8842
= 1 8838
* 2867 1
* 384 59
= 8845 8846
all 8847
spec 86 127 1355
spec 8848 1 8849
spec 4451 247 8850
subst 8844 8837 8828 8851 8842
subst 8830 8837 8831 8843 8852
subst 8830 8831 8182 8836 8853
* 127 2998
* 247 2867
= 8856 2998
refl 8855
law 8858
subst 8857 2998 2999 8821 8859
* 8198 1
* 247 8818
= 8861 8862
spec 8848 247 8849
spec 8863 1 8864
subst 8827 8855 8828 8860 8865
subst 8827 8828 8182 8854 8866
refl 8811
law 8868
subst 8826 8810 8182 8867 8869
subst 8814 8815 8313 8824 8870
* 8309 1
+ 8861 8818
= 8872 8873
* 8467 1
* 8237 1
+ 8876 59
= 8875 8877
all 8878
spec 80 8181 1355
spec 8879 247 8880
spec 8874 1 8881
subst 8809 8811 8313 8871 8882
refl 8806
law 8884
subst 8808 8801 8313 8883 8885
+ 1 8803
= 8804 8887
spec 56 1 1355
refl 8802
law 8890
subst 8888 55 1 8889 8891
subst 8805 8806 8314 8886 8892
* 8310 1
+ 55 8872
= 8894 8895
spec 2253 8305 2254
spec 8896 1 8897
subst 8800 8802 8314 8893 8898
= 8173 64
subst 8900 7078 8306 8543 8176
subst 8797 8798 8314 8899 8901
refl 8794
law 8903
subst 8796 7921 8314 8902 8904
+ 1 8173
= 8179 8906
= 8170 1
= 8170 8302
= 8169 1
= 8169 70
refl 8163
law 8912
subst 8911 7078 8306 8543 8913
subst 8910 8340 8193 8385 8914
refl 8164
law 8916
subst 8909 8163 8193 8915 8917
subst 8908 8221 8186 8259 8918
+ 8164 7921
refl 8920
law 8921
subst 8907 8164 8186 8919 8922
subst 8180 8794 8559 8905 8923
subst 8180 8559 8189 8793 8924
subst 8180 8189 8157 8558 8925
subst 8172 7921 17 8178 8926
subst 8162 8164 384 8168 8927
mp 8158 8159 8928
intro 8929
mp 8155 1355 8930
intro 8931
gen 8932
mp 8149 1355 8933
intro 8934
dne 8935
mp 8146 1355 8936
intro 8937
gen 8938
mp 339 8141 8939
intro 8940
dne 8941
mp 838 8135 8942
intro 8943
intro 8944
intro 8945
gen 8946
gen 8947
gen 8948
gen 8949
gen 8950
mp 848 8128 8951
intro 8952
+ 4111 17
* 600 8954
+ 112 8955
= 8956 1
* 5 112
* 1 8958
* 17 112
* 1 8960
* 112 112
* 17 8962
* 1 8963
+ 17 8960
+ 5 8965
+ 8964 8966
+ 8961 8967
+ 8959 8968
+ 64 8969
* 5 8954
+ 8971 112
* 8972 216
+ 8973 17
= 1 8974
= 8974 1
+ 8964 8965
+ 8961 8977
+ 8959 8978
+ 64 8979
+ 8980 5
* 5 17
* 5 5380
* 112 127
* 5 8984
* 127 127
* 112 8986
* 5 8987
+ 112 8984
+ 8988 8989
+ 8985 8990
+ 8983 8991
+ 8982 8992
+ 8993 17
= 8994 1
+ 8979 5
+ 64 8996
+ 8992 17
+ 8982 8998
+ 8982 1
= 8999 9000
= 8998 1
+ 8978 5
+ 8959 9003
+ 8991 17
+ 8983 9005
+ 8983 1
= 9006 9007
= 9005 1
+ 8977 5
+ 8961 9010
+ 8990 17
+ 8985 9012
+ 8985 1
= 9013 9014
= 9012 1
+ 8965 5
+ 8964 9017
+ 8989 17
+ 8988 9019
+ 8988 1
= 9020 9021
= 9019 1
+ 5 8960
+ 17 9024
+ 112 25
+ 17 113
= 9026 9027
spec 4567 5 4568
spec 9028 8960 9029
+ 8960 5
+ 17 9031
+ 8984 17
+ 112 9033
= 9034 113
+ 8984 1
+ 1 8984
= 9036 9037
spec 15 8960 1355
spec 9038 5 9039
refl 9032
law 9041
subst 9035 9031 9024 9040 9042
+ 8989 1
+ 112 9036
= 9044 9045
spec 4586 8960 4587
spec 9046 5 9047
subst 9023 9032 9025 9043 9048
subst 9023 9025 8966 9030 9049
refl 9018
law 9051
subst 9022 9017 8966 9050 9052
+ 8990 1
+ 8988 9044
= 9054 9055
* 247 247
* 127 9057
* 17 9058
+ 9059 5
+ 9060 1
+ 9059 8
= 9061 9062
all 9063
spec 23 8964 1355
spec 9064 8965 9065
spec 9056 5 9066
subst 9016 9018 8967 9053 9067
refl 9011
law 9069
subst 9015 9010 8967 9068 9070
+ 8991 1
+ 8985 9054
= 9072 9073
* 17 8181
+ 9075 5
+ 9076 1
+ 9075 8
= 9077 9078
all 9079
spec 23 8961 1355
spec 9080 8977 9081
spec 9074 5 9082
subst 9009 9011 8968 9071 9083
refl 9004
law 9085
subst 9008 9003 8968 9084 9086
+ 8992 1
+ 8983 9072
= 9088 9089
* 17 1021
+ 9091 5
+ 9092 1
+ 9091 8
= 9093 9094
all 9095
spec 23 8959 1355
spec 9096 8978 9097
spec 9090 5 9098
subst 9002 9004 8969 9087 9099
refl 8997
law 9101
subst 9001 8996 8969 9100 9102
+ 8993 1
+ 8982 9088
= 9104 9105
+ 9031 1
+ 8960 8
= 9107 9108
all 9109
spec 23 64 1355
spec 9110 8979 9111
spec 9106 5 9112
subst 8995 8997 8970 9103 9113
= 8974 42
= 8973 1
+ 8961 17
+ 64 9117
* 9118 4505
+ 8985 112
+ 8982 9120
* 9121 4559
= 9122 1
+ 64 8959
+ 9124 8978
+ 8982 8983
+ 9126 1
+ 8982 9007
= 9127 9128
spec 9110 8959 9111
spec 9129 8978 9130
* 64 4505
* 9117 4505
+ 9132 9133
* 8982 4559
* 9120 4559
+ 9135 9136
= 9137 1
+ 9124 9133
+ 9126 9136
= 9140 9127
= 9136 1
+ 8961 8964
+ 9143 8965
+ 8985 8988
+ 9145 1
+ 8985 9021
= 9146 9147
spec 9080 8964 9081
spec 9148 8965 9149
* 8961 4505
* 17 4505
+ 9151 9152
* 8985 4559
* 112 4559
+ 9154 9155
= 9156 1
+ 9143 9152
+ 9145 9155
= 9159 9146
= 9155 1
+ 8353 8960
* 112 51
+ 9163 8984
= 9164 9037
spec 53 17 1355
refl 9162
law 9167
subst 9165 8353 17 9166 9168
* 112 222
+ 9163 678
= 9170 9171
* 127 8
+ 2855 3563
= 9173 9174
all 9175
spec 74 17 1355
spec 9176 51 9177
spec 9172 112 9178
subst 9161 9162 8965 9169 9179
refl 9158
law 9181
subst 9160 9152 8965 9180 9182
+ 1 9155
= 9156 9184
= 9154 1
* 8961 51
* 8961 112
+ 9187 9188
* 8985 51
* 8985 127
+ 9190 9191
= 9192 1
+ 8961 9188
+ 8985 9191
= 9195 9014
= 9191 1
* 8960 112
* 1 9198
* 8984 127
* 5 9200
= 9201 59
* 8984 1
* 112 3563
= 9203 9204
all 4447
spec 86 17 1355
spec 9206 112 9207
spec 9205 112 9208
refl 9199
law 9210
subst 9202 9198 8963 9209 9211
* 8985 1
* 5 9203
= 9213 9214
spec 85 8960 4433
spec 9215 112 9216
subst 9197 9199 8964 9212 9217
refl 9194
law 9219
subst 9196 9188 8964 9218 9220
+ 1 9191
= 9192 9222
spec 53 8961 1355
refl 9189
law 9225
subst 9223 9187 8961 9224 9226
subst 9193 9194 9143 9221 9227
* 8985 222
+ 9190 9213
= 9229 9230
* 9075 8
* 9075 5
* 9075 1
+ 9233 9234
= 9232 9235
all 9236
spec 74 8961 1355
spec 9237 51 9238
spec 9231 112 9239
subst 9186 9189 9143 9228 9240
refl 9153
law 9242
subst 9185 9151 9143 9241 9243
subst 9157 9158 9144 9183 9244
* 9120 1
+ 9213 678
= 9246 9247
* 9076 1
+ 9234 59
= 9249 9250
all 9251
spec 80 8961 1355
spec 9252 17 9253
spec 9248 4505 9254
subst 9142 9153 9144 9245 9255
subst 9142 9144 8978 9150 9256
refl 9139
law 9258
subst 9141 9133 8978 9257 9259
+ 1 9136
= 9137 9261
= 9135 1
* 64 51
* 64 112
+ 9264 9265
* 8982 51
* 8982 127
+ 9267 9268
= 9269 1
+ 64 9265
+ 8982 9268
= 9272 9000
* 8982 1
* 5 70
= 9274 9275
spec 85 5 4433
spec 9276 112 9277
refl 9271
law 9279
subst 9273 9265 8959 9278 9280
+ 1 9268
= 9269 9282
spec 53 64 1355
refl 9266
law 9285
subst 9283 9264 64 9284 9286
subst 9270 9271 9124 9281 9287
* 8982 222
+ 9267 9274
= 9289 9290
* 8960 8
* 8960 5
* 8960 1
+ 9293 9294
= 9292 9295
all 9296
spec 74 64 1355
spec 9297 51 9298
spec 9291 112 9299
subst 9263 9266 9124 9288 9300
refl 9134
law 9302
subst 9262 9132 9124 9301 9303
subst 9138 9139 9125 9260 9304
* 9121 1
+ 9274 9246
= 9306 9307
* 9031 1
+ 9294 59
= 9309 9310
all 9311
spec 80 64 1355
spec 9312 9117 9313
spec 9308 4505 9314
subst 9123 9134 9125 9305 9315
subst 9123 9125 8980 9131 9316
* 9118 268
* 9121 216
= 9319 9306
= 216 1
spec 8736 51 8737
= 1 4571
= 4571 1
= 8521 193
add0 112
law 9326
refl 4538
law 9328
subst 9325 4223 112 9327 9329
addS 112 0
law 9331
subst 9324 4538 268 9330 9332
refl 4535
law 9334
subst 9323 4535 268 9333 9335
subst 9321 4535 4505 9322 9336
refl 9318
law 9338
subst 9320 268 4505 9337 9339
* 1 216
= 8973 9341
= 8972 1
+ 64 8961
+ 9344 17
+ 8982 8985
+ 9346 1
+ 8982 9014
= 9347 9348
spec 9110 8961 9111
spec 9349 17 9350
= 8972 4531
= 8971 1
* 1 9024
* 5 25
+ 8982 59
= 9355 9356
spec 73 5 8403
spec 9357 8960 9358
= 8971 59
= 8954 1
= 8954 42
spec 4438 17 4439
refl 817
law 9364
subst 9362 727 8960 9363 9365
subst 9361 9031 9024 9040 9366
refl 820
law 9368
subst 9360 817 9024 9367 9369
subst 9353 9354 9344 9359 9370
refl 821
law 9372
subst 9352 820 9344 9371 9373
subst 9343 9345 9118 9351 9374
refl 822
law 9376
subst 9342 821 9118 9375 9377
subst 9116 9318 9119 9340 9378
subst 9116 9119 8980 9317 9379
refl 823
law 9381
subst 9115 822 8980 9380 9382
subst 8976 8981 8970 9114 9383
subst 8975 823 8970 9384 9382
+ 8964 9024
+ 8961 9386
+ 8959 9387
+ 64 9388
+ 17 9389
+ 17 8984
+ 8988 9391
+ 8985 9392
+ 8983 9393
+ 8982 9394
+ 112 9395
= 9396 1
+ 17 9388
+ 64 9398
+ 112 9394
+ 8982 9400
= 9401 9000
= 9400 1
+ 17 9387
+ 8959 9404
+ 112 9393
+ 8983 9406
= 9407 9007
= 9406 1
+ 17 9386
+ 8961 9410
+ 112 9392
+ 8985 9412
= 9413 9014
= 9412 1
+ 8964 9025
+ 112 9391
+ 8988 9417
= 9418 9021
refl 9416
law 9420
subst 9419 9025 8966 9030 9421
+ 112 9021
+ 8988 113
= 9423 9424
spec 4567 8964 4568
spec 9425 9024 9426
subst 9415 9416 8967 9422 9427
refl 9411
law 9429
subst 9414 9410 8967 9428 9430
+ 112 9014
+ 8985 113
= 9432 9433
spec 4567 8961 4568
spec 9434 9386 9435
subst 9409 9411 8968 9431 9436
refl 9405
law 9438
subst 9408 9404 8968 9437 9439
+ 112 9007
+ 8983 113
= 9441 9442
spec 4567 8959 4568
spec 9443 9387 9444
subst 9403 9405 8969 9440 9445
refl 9399
law 9447
subst 9402 9398 8969 9446 9448
+ 112 9000
+ 8982 113
= 9450 9451
spec 4567 64 4568
spec 9452 9388 9453
subst 9397 9399 8970 9449 9454
= 8956 113
= 8955 1
+ 1 569
+ 51 9458
* 9459 9024
+ 5 2747
+ 51 9461
* 9462 9391
= 9463 1
+ 8959 9143
+ 64 9465
+ 9024 9466
+ 8983 9145
+ 8982 9468
+ 9391 9469
= 9470 1
+ 8964 8960
+ 8961 9472
+ 8959 9473
+ 64 9474
+ 5 9475
+ 8988 8984
+ 8985 9477
+ 8983 9478
+ 8982 9479
+ 17 9480
= 9481 1
+ 5 9474
+ 64 9483
+ 17 9479
+ 8982 9485
= 9486 9000
= 9485 1
+ 5 9473
+ 8959 9489
+ 17 9478
+ 8983 9491
= 9492 9007
= 9491 1
+ 5 9472
+ 8961 9495
+ 17 9477
+ 8985 9497
= 9498 9014
+ 17 9021
+ 8988 25
= 9500 9501
spec 8590 8964 8591
spec 9502 8960 9503
refl 9496
law 9505
subst 9499 9495 9386 9504 9506
+ 17 9014
+ 8985 25
= 9508 9509
spec 8590 8961 8591
spec 9510 9472 9511
subst 9494 9496 9387 9507 9512
refl 9490
law 9514
subst 9493 9489 9387 9513 9515
+ 17 9007
+ 8983 25
= 9517 9518
spec 8590 8959 8591
spec 9519 9473 9520
subst 9488 9490 9388 9516 9521
refl 9484
law 9523
subst 9487 9483 9388 9522 9524
+ 17 9000
+ 8982 25
= 9526 9527
spec 8590 64 8591
spec 9528 9474 9529
subst 9482 9484 9389 9525 9530
+ 8960 9466
+ 5 9532
+ 8984 9469
+ 17 9534
= 9535 25
= 9534 1
+ 8960 9465
+ 64 9538
+ 8984 9468
+ 8982 9540
= 9541 9000
= 9540 1
+ 8960 9143
+ 8959 9544
+ 8984 9145
+ 8983 9546
= 9547 9007
= 9546 1
+ 8960 8964
+ 8961 9550
+ 8984 8988
+ 8985 9552
= 9553 9014
spec 9038 8964 9039
refl 9551
law 9556
subst 9554 9550 9472 9555 9557
+ 8984 9014
+ 8985 9036
= 9559 9560
+ 8181 8
+ 8181 1
+ 5 9563
= 9562 9564
all 9565
spec 34 8960 1355
spec 9566 8961 9567
spec 9561 8964 9568
subst 9549 9551 9473 9558 9569
refl 9545
law 9571
subst 9548 9544 9473 9570 9572
+ 8984 9007
+ 8983 9036
= 9574 9575
spec 9566 8959 9567
spec 9576 9143 9577
subst 9543 9545 9474 9573 9578
refl 9539
law 9580
subst 9542 9538 9474 9579 9581
+ 8984 9000
+ 8982 9036
= 9583 9584
spec 9566 64 9567
spec 9585 9465 9586
subst 9537 9539 9475 9582 9587
refl 9533
law 9589
subst 9536 9532 9475 9588 9590
+ 9391 1
+ 17 9036
= 9592 9593
spec 8255 8960 8256
spec 9594 9466 9595
subst 9471 9533 9476 9591 9596
subst 9471 9476 9389 9531 9597
* 51 9024
* 9458 9024
+ 9599 9600
* 51 9391
* 9461 9391
+ 9602 9603
= 9604 1
+ 9024 9600
+ 9391 9603
= 9607 9592
= 9603 1
+ 8959 8964
+ 9344 9610
+ 8983 8988
+ 9346 9612
= 9613 1
+ 8961 9610
+ 64 9615
+ 8985 9612
+ 8982 9617
= 9618 9000
+ 8985 9007
+ 8983 9014
= 9620 9621
+ 9075 1
+ 5 9623
= 9078 9624
all 9625
spec 34 8961 1355
spec 9626 8959 9627
spec 9622 8964 9628
refl 9616
law 9630
subst 9619 9615 9465 9629 9631
spec 9349 9610 9350
subst 9614 9616 9466 9632 9633
* 569 9024
+ 9354 9635
* 5 9391
* 2747 9391
+ 9637 9638
= 9639 1
+ 9344 9635
+ 9346 9638
= 9642 9347
= 9638 1
* 569 5
* 569 8960
+ 9645 9646
* 2747 17
* 2747 8984
+ 9648 9649
= 9650 1
+ 8959 9646
+ 8983 9649
= 9653 9007
= 9649 1
* 112 8960
* 1 9656
* 127 8984
* 5 9658
= 9659 59
= 9658 1
* 727 112
* 4111 127
= 9663 4437
refl 9662
law 9665
subst 9664 727 8960 9363 9666
= 1 9663
* 4111 1
* 127 678
= 9669 9670
spec 4452 17 4453
spec 9671 112 9672
subst 9668 9662 9656 9673 9666
subst 9661 9662 9198 9667 9674
subst 9661 9198 8963 9209 9675
refl 9657
law 9677
subst 9660 9656 8963 9676 9678
spec 4432 8960 4434
subst 9655 9657 8964 9679 9680
refl 9652
law 9682
subst 9654 9646 8964 9681 9683
+ 1 9649
= 9650 9685
= 9648 1
* 1 148
* 5 146
= 9689 59
spec 4438 5 4439
refl 9688
law 9692
subst 9690 148 8958 9691 9693
spec 4432 5 4434
subst 9687 9688 8959 9694 9695
refl 9647
law 9697
subst 9686 9645 8959 9696 9698
subst 9651 9652 9610 9684 9699
* 2747 25
+ 9648 4430
= 9701 9702
* 2714 8
* 2714 5
* 2714 1
+ 9705 9706
= 9704 9707
all 9708
spec 74 569 1355
spec 9709 5 9710
spec 9703 8960 9711
subst 9644 9647 9610 9700 9712
refl 9641
law 9714
subst 9643 9635 9610 9713 9715
+ 1 9638
= 9639 9717
refl 9636
law 9719
subst 9718 9354 9344 9359 9720
subst 9640 9641 9611 9716 9721
* 9461 1
+ 59 4430
= 9723 9724
spec 79 569 8429
spec 9725 9024 9726
subst 9609 9636 9611 9722 9727
subst 9609 9611 9466 9634 9728
refl 9606
law 9730
subst 9608 9600 9466 9729 9731
+ 1 9603
= 9604 9733
= 9602 1
* 51 8960
+ 365 9736
* 51 8984
+ 2751 9738
= 9739 1
+ 5 9736
+ 17 9738
= 9742 25
spec 56 8960 1355
refl 9741
law 9745
subst 9743 9736 8960 9744 9746
+ 1 9738
= 9739 9748
refl 9737
law 9750
subst 9749 365 5 2808 9751
subst 9740 9741 9024 9747 9752
* 51 25
+ 2751 55
= 9754 9755
* 51 8
+ 365 55
= 9757 9758
all 9759
spec 74 51 1355
spec 9760 5 9761
spec 9756 8960 9762
subst 9735 9737 9024 9753 9763
refl 9601
law 9765
subst 9734 9599 9024 9764 9766
subst 9605 9606 9467 9732 9767
* 9462 1
+ 55 9723
= 9769 9770
spec 2253 9458 2254
spec 9771 9024 9772
subst 9464 9601 9467 9768 9773
subst 9464 9467 9389 9598 9774
* 9459 817
* 9462 8954
= 9777 9769
refl 9776
law 9779
subst 9778 817 9024 9367 9780
* 1 8954
= 8955 9782
= 600 1
+ 9458 51
+ 9461 51
= 9786 1
+ 51 569
+ 1 9788
+ 5 222
= 9790 2093
spec 34 1 1355
spec 33 51 9792
spec 9791 569 9793
+ 569 51
+ 1 9795
+ 2747 51
+ 5 9797
= 9798 8
+ 2747 1
+ 1 2747
= 9800 9801
spec 15 569 1355
spec 9802 51 9803
refl 9796
law 9805
subst 9799 9795 9788 9804 9806
+ 9461 1
+ 5 9800
= 9808 9809
spec 22 569 8298
spec 9810 51 9811
subst 9787 9796 9789 9807 9812
subst 9787 9789 9459 9794 9813
s 9458
= 1 9786
+ 9458 0
s 9817
+ 9461 0
s 9819
= 9820 193
add0 9458
law 9822
refl 9818
law 9824
subst 9821 9817 9458 9823 9825
addS 9458 0
law 9827
subst 9787 9818 9815 9826 9828
refl 9785
law 9830
subst 9816 9785 9815 9829 9831
= 600 193
= 253 1
* 4505 1
* 4559 5
= 9836 1
+ 55 678
+ 365 2855
= 9839 1
+ 1 678
+ 5 2855
= 9842 8
refl 9841
law 9844
subst 9843 678 569 4440 9845
+ 1 2855
= 9839 9847
refl 9838
law 9849
subst 9848 55 1 8889 9850
subst 9840 9841 9458 9846 9851
* 4559 1
+ 55 3563
= 9853 9854
spec 2253 112 2254
spec 9855 1 9856
subst 9837 9838 9458 9852 9857
= 253 64
refl 273
law 9860
subst 9859 268 4505 9337 9861
subst 9834 9835 9458 9858 9862
refl 816
law 9864
subst 9833 273 9458 9863 9865
subst 9784 9815 9785 9832 9866
subst 9784 9785 9459 9814 9867
refl 818
law 9869
subst 9783 816 9459 9868 9870
subst 9457 9776 9460 9781 9871
subst 9457 9460 9389 9775 9872
refl 819
law 9874
subst 9456 818 9389 9873 9875
subst 8957 9390 8970 9455 9876
subst 8957 8970 823 9385 9877
gen 9878
gen 9879
gen 9880
gen 9881
mp 828 8953 9882
intro 9883
imp 797 7694
all 9885
imp 9886 89
all 9887
imp 9888 89
imp 204 9889
all 9890
spec 9890 1 1355
spec 92 1 1355
mp 92 9892 9893
intro 9894
imp 285 7694
all 9896
imp 9897 89
all 9898
imp 9899 89
imp 243 9900
imp 9890 9901
all 9902
= 7 0
imp 9904 89
all 9905
imp 9906 89
imp 9907 806
all 9908
imp 9909 89
all 9910
imp 9911 89
imp 97 9912
ind 9890
* 6 112
s 9915
* 9916 1
* 301 0
s 9918
= 9917 9919
imp 9920 89
all 9921
imp 9922 89
imp 9907 9923
all 9924
spec 9910 0 1355
spec 181 1 1355
imp 97 186
imp 383 9928
imp 108 2481
imp 1359 9930
all 9931
spec 125 193 1355
spec 9932 0 9933
spec 9929 1 9934
mp 9907 9935 1355
spec 97 1 1355
mp 97 9936 9937
mp 180 9927 9938
intro 9939
dne 9940
intro 9941
gen 9942
mp 9925 9926 9943
intro 9944
intro 9945
mp 9913 9914 9946
spec 7628 5 7629
mp 102 9948 7631
mp 243 9949 1355
mp 204 1355 9950
= 7 216
imp 9952 89
all 9953
imp 9954 89
* 7109 17
s 9956
= 7704 9957
imp 9958 89
all 9959
imp 9960 89
imp 9955 9961
all 9962
imp 9963 89
all 9964
imp 9965 89
* 758 5
= 9967 7922
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
= 113 112
imp 9974 89
all 9975
imp 9976 89
* 872 5
= 9978 7934
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 7685 9985
imp 7860 9986
imp 7107 9987
imp 1223 9988
imp 6659 7153
imp 584 9990
all 9991
* 949 5
s 7960
= 9993 9994
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 243 10001
imp 7234 10002
imp 9992 10003
imp 3048 10004
all 10005
= 59 522
imp 10007 89
all 10008
imp 10009 89
imp 742 10010
imp 584 10011
all 10012
* 981 5
* 6348 1
s 10015
= 10014 10016
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 243 10023
imp 753 10024
imp 10013 10025
imp 3125 10026
all 10027
all 10028
spec 774 112 1355
spec 10029 17 10030
spec 10006 17 10031
spec 9989 5 10032
mp 738 10033 1355
mp 749 10034 1355
spec 92 17 1355
mp 9977 10035 10036
mp 1003 10037 1355
= 7 248
imp 10039 89
all 10040
imp 10041 89
* 8064 17
s 10043
= 8096 10044
imp 10045 89
all 10046
imp 10047 89
imp 10042 10048
all 10049
imp 10050 89
all 10051
imp 10052 89
= 7 465
imp 10054 89
all 10055
imp 10056 89
* 7378 1
* 7409 17
s 10059
= 10058 10060
imp 10061 89
all 10062
imp 10063 89
imp 10057 10064
all 10065
imp 10066 89
all 10067
imp 10068 89
* 127 10044
+ 10070 17
* 8064 10071
s 10072
= 8096 10073
imp 10074 89
all 10075
imp 10076 89
imp 10042 10077
all 10078
* 17 7922
+ 10080 1
spec 10067 10081 1355
* 981 1
= 10083 5
imp 10084 89
all 10085
imp 10086 89
s 8173
* 7758 10088
* 112 10088
+ 10090 5
* 7109 10091
s 10092
= 1 10073
* 8064 1
s 10095
* 127 10096
+ 10097 1
* 8064 10098
s 10099
* 8066 10096
= 10100 10101
* 7409 1
s 10103
* 5 10104
+ 10105 1
* 7409 10106
s 10107
* 7409 5
s 10109
* 10110 10104
= 10108 10111
all 10112
spec 785 7109 1355
spec 10113 112 10114
spec 10102 5 10115
refl 10093
law 10117
subst 10094 10093 10089 10116 10118
= 1 127
imp 10120 89
* 8066 10044
= 8096 10122
imp 10123 89
all 10124
imp 10125 89
* 7409 247
s 10127
= 10083 10128
imp 10129 89
all 10130
imp 10131 89
* 10128 5
= 10083 10133
imp 10134 89
all 10135
imp 10136 89
imp 10132 10137
= 8016 17
imp 10139 89
all 10140
imp 10141 89
= 8016 69
imp 10143 89
all 10144
imp 10145 89
imp 10142 10146
all 10147
* 193 384
s 10149
spec 689 10150 1355
spec 10148 7758 10151
spec 10138 10088 10152
= 7 247
imp 10154 89
all 10155
imp 10156 89
= 10058 10128
imp 10158 89
all 10159
imp 10160 89
imp 8093 10161
spec 10162 1 1355
spec 210 1 1355
spec 209 127 10164
spec 692 1 1355
spec 691 127 10166
mp 10042 10167 1355
mp 6499 10165 10168
mp 10121 10169 1355
mp 10157 10163 10170
mp 8100 10153 10171
mp 10126 1355 10172
intro 10173
* 7409 112
s 10175
* 10128 10176
= 10058 10177
imp 10178 89
all 10179
imp 10180 89
subst 3524 1 127 1355 3526
* 465 522
s 10183
* 10184 1
= 10185 5
imp 10186 89
all 10187
imp 10188 89
* 10088 7758
= 1 10122
* 8066 1
* 1 8066
= 10192 10193
spec 66 7758 1355
spec 10194 10088 10195
refl 10089
law 10197
subst 10191 10089 10190 10196 10198
* 6318 1
= 10200 10044
imp 10201 89
all 10202
imp 10203 89
= 10185 10176
imp 10205 89
all 10206
imp 10207 89
* 10176 5
= 10185 10209
imp 10210 89
all 10211
imp 10212 89
imp 10208 10213
* 1270 986
s 10215
* 10216 1
= 10217 17
imp 10218 89
all 10219
imp 10220 89
= 10217 69
imp 10222 89
all 10223
imp 10224 89
imp 10221 10225
all 10226
spec 689 6289 1355
spec 10227 10088 10228
spec 10214 7758 10229
* 6289 17
= 10231 10088
spec 10202 17 1355
mp 10232 10233 1355
intro 10234
mp 10204 10230 10235
subst 10189 10190 10089 10199 10236
subst 10181 127 1 10182 10237
mp 10126 1355 10238
intro 10239
mp 10121 10174 10240
intro 10241
dne 10242
subst 10087 10089 10093 10119 10243
intro 10244
gen 10245
mp 10079 10082 10246
intro 10247
mp 10069 1355 10248
intro 10249
gen 10250
mp 9970 1355 10251
intro 10252
dne 10253
mp 10053 1355 10254
intro 10255
gen 10256
mp 9973 10038 10257
intro 10258
dne 10259
mp 9966 1355 10260
intro 10261
gen 10262
mp 9888 9951 10263
intro 10264
dne 10265
intro 10266
intro 10267
gen 10268
mp 9903 9947 10269
mp 9891 9895 10270
intro 10271
intro 10272
gen 10273
gen 10274
mp 815 9884 10275
intro 10276
s 148
* 17 10278
+ 10279 5
* 112 10280
s 10281
= 10282 1
* 17 17
* 5 10284
* 1 10285
+ 5212 8982
+ 10286 10287
+ 51 10288
s 727
* 10290 10278
= 1 10291
= 10291 1
+ 51 8982
+ 51 5212
* 10294 10295
+ 51 8960
+ 51 8958
* 10297 10298
= 10299 1
+ 10286 8982
+ 10295 10301
* 5 8963
+ 10303 8960
+ 10298 10304
= 10305 1
+ 5212 10301
+ 51 10307
+ 8958 10304
+ 51 10309
= 10310 222
+ 10303 1
+ 8958 10312
+ 8958 1
+ 10303 10314
= 10313 10315
+ 5380 8
+ 5380 1
+ 5 10318
= 10317 10319
all 10320
spec 34 5212 1355
spec 10321 10286 10322
spec 10316 8982 10323
refl 10308
law 10325
subst 10311 10307 10288 10324 10326
+ 10298 1
+ 51 10314
= 10328 10329
spec 2095 5212 2096
spec 10330 10301 10331
subst 10306 10308 10289 10327 10332
* 51 10295
* 8982 10295
+ 10334 10335
* 51 10298
* 8960 10298
+ 10337 10338
= 10339 1
+ 10295 10335
+ 10298 10338
= 10342 10328
= 10338 1
+ 8982 10286
+ 8960 1
+ 1 8960
= 10346 10347
spec 15 8982 1355
spec 10348 10286 10349
* 8982 5212
+ 9267 10351
* 8960 51
* 8960 8958
+ 10353 10354
= 10355 1
+ 8982 10351
+ 8960 10354
= 10358 10346
= 10354 1
* 1 10284
* 5 10361
* 5 8962
* 17 10363
= 10364 1
* 64 10284
spec 9276 10284 9277
* 59 10284
* 69 8962
* 1 8962
= 10369 10370
= 70 5212
spec 66 5 1355
spec 10372 1 10373
refl 10368
law 10375
subst 10371 59 64 10374 10376
= 1 10369
* 148 1
* 112 59
= 10379 10380
all 10381
spec 86 5 1355
spec 10382 1 10383
spec 84 10284 10384
subst 10378 10368 10362 10385 10376
subst 10365 10368 10366 10377 10386
subst 10365 10366 10286 10367 10387
* 17 5212
* 5 10389
* 112 8958
* 17 10391
= 10392 70
= 10391 1
* 5212 17
* 8958 1
* 5 678
= 10396 10397
spec 85 17 4433
spec 10398 17 10399
* 70 17
* 148 112
= 10402 569
= 678 569
spec 66 17 1355
spec 10404 1 10405
refl 10401
law 10407
subst 10403 70 5212 10406 10408
= 1 10402
spec 9206 1 9207
spec 10381 17 10411
subst 10410 10401 10389 10412 10408
subst 10394 10401 10395 10409 10413
subst 10394 10395 10361 10400 10414
refl 10390
law 10416
subst 10393 10389 10361 10415 10417
* 17 678
= 9294 10419
spec 10382 17 10383
spec 10420 5212 10421
subst 10360 10390 10362 10418 10422
subst 10360 10362 10286 10388 10423
refl 10357
law 10425
subst 10359 10351 10286 10424 10426
+ 1 10354
= 10355 10428
spec 53 8982 1355
refl 10352
law 10431
subst 10429 9267 8982 10430 10432
subst 10356 10357 10345 10427 10433
* 8960 222
+ 10353 9294
= 10435 10436
* 8984 8
* 8984 5
+ 10439 9203
= 10438 10440
all 10441
spec 74 8982 1355
spec 10442 51 10443
spec 10437 5212 10444
subst 10344 10352 10345 10434 10445
subst 10344 10345 10301 10350 10446
refl 10341
law 10448
subst 10343 10335 10301 10447 10449
+ 1 10338
= 10339 10451
= 10337 1
* 51 51
* 51 5212
+ 10454 10455
* 51 8958
+ 10454 10457
= 10458 1
+ 51 10455
+ 51 10457
= 10461 222
spec 56 5212 1355
refl 10460
law 10464
subst 10462 10455 5212 10463 10465
+ 1 10457
= 10458 10467
spec 56 51 1355
refl 10456
law 10470
subst 10468 10454 51 10469 10471
subst 10459 10460 10295 10466 10472
* 51 222
+ 10454 55
= 10474 10475
spec 9760 51 9761
spec 10476 5212 10477
subst 10453 10456 10295 10473 10478
refl 10336
law 10480
subst 10452 10334 10295 10479 10481
subst 10340 10341 10302 10450 10482
* 10297 1
+ 55 9294
= 10484 10485
spec 2253 8982 2254
spec 10486 10295 10487
subst 10300 10336 10302 10483 10488
subst 10300 10302 10289 10333 10489
* 10294 776
* 10297 10278
= 10492 10484
= 10278 1
+ 5212 51
+ 1 8958
= 10314 10496
spec 15 5212 1355
spec 10497 51 10498
s 5212
+ 8958 51
= 1 10501
= 10501 1
+ 5212 0
s 10504
+ 8958 0
s 10506
= 10507 193
add0 5212
law 10509
refl 10505
law 10511
subst 10508 10504 5212 10510 10512
addS 5212 0
law 10514
subst 10503 10505 10500 10513 10515
refl 10495
law 10517
subst 10502 10495 10500 10516 10518
= 10278 193
refl 776
law 10521
subst 10520 70 5212 10406 10522
subst 10494 10500 10495 10519 10523
subst 10494 10495 10295 10499 10524
refl 10491
law 10526
subst 10493 776 10295 10525 10527
* 1 10278
= 10291 10529
= 10290 1
+ 8982 51
spec 10348 51 10349
s 8982
+ 8960 51
= 1 10535
= 10535 1
+ 8982 0
s 10538
+ 8960 0
s 10540
= 10541 193
add0 8982
law 10543
refl 10539
law 10545
subst 10542 10538 8982 10544 10546
addS 8982 0
law 10548
subst 10537 10539 10534 10547 10549
refl 10532
law 10551
subst 10536 10532 10534 10550 10552
= 10290 193
spec 10404 5 10405
refl 781
law 10556
subst 10554 69 8982 10555 10557
subst 10531 10534 10532 10553 10558
subst 10531 10532 10294 10533 10559
refl 782
law 10561
subst 10530 781 10294 10560 10562
subst 10293 10491 10296 10528 10563
subst 10293 10296 10289 10490 10564
subst 10292 782 10289 10565 10562
+ 10288 51
+ 8958 8960
+ 10303 10568
+ 10569 51
= 10570 1
+ 51 10287
+ 10286 10572
+ 10303 222
+ 51 10312
= 10574 10575
* 17 8987
+ 10577 8
+ 10577 1
+ 5 10579
= 10578 10580
all 10581
spec 34 10286 1355
spec 10582 51 10583
spec 10576 10287 10584
+ 10287 51
+ 10286 10586
+ 10568 51
+ 10303 10588
= 10589 10312
= 10588 1
+ 5212 10294
+ 8958 222
= 10593 10329
spec 10321 51 10322
spec 10594 8982 10595
+ 5212 10532
+ 8958 10535
= 10598 10314
refl 10597
law 10600
subst 10599 10532 10294 10533 10601
+ 10568 1
+ 8958 10346
= 10603 10604
+ 5380 5
+ 10606 1
= 10607 10317
all 10608
spec 23 5212 1355
spec 10609 8982 10610
spec 10605 51 10611
subst 10591 10597 10592 10602 10612
subst 10591 10592 10572 10596 10613
refl 10587
law 10615
subst 10590 10586 10572 10614 10616
+ 10569 1
+ 10303 10603
= 10618 10619
+ 10577 5
+ 10621 1
= 10622 10578
all 10623
spec 23 10286 1355
spec 10624 10287 10625
spec 10620 51 10626
subst 10571 10587 10573 10617 10627
subst 10571 10573 10289 10585 10628
s 10288
= 1 10570
+ 10288 0
s 10632
+ 10569 0
s 10634
= 10635 193
add0 10288
law 10637
refl 10633
law 10639
subst 10636 10632 10288 10638 10640
addS 10288 0
law 10642
subst 10571 10633 10630 10641 10643
refl 10567
law 10645
subst 10631 10567 10630 10644 10646
= 10282 193
= 10281 1
* 1 8982
+ 10650 5
+ 1 10651
* 17 10652
* 5 8960
+ 10654 17
+ 5 10655
* 112 10656
= 10657 1
* 17 10651
+ 70 10659
* 112 10655
+ 148 10661
= 10662 1
+ 5212 10659
+ 8958 10661
= 10665 10314
= 10661 1
* 17 10650
+ 10668 69
* 112 10654
+ 10670 727
= 10671 1
+ 10286 69
+ 10303 727
= 10674 10312
refl 10673
law 10676
subst 10675 69 8982 10555 10677
+ 1 727
= 10671 10679
= 10670 1
* 17 8982
* 1 10682
* 5 9656
= 10684 59
= 9656 1
* 8982 17
spec 10420 17 10421
* 69 17
= 9662 569
refl 10689
law 10691
subst 10690 69 8982 10555 10692
= 1 9662
* 727 1
* 112 70
= 10695 10696
spec 9206 5 9207
spec 10697 17 10698
subst 10694 10689 10682 10699 10692
subst 10686 10689 10687 10693 10700
subst 10686 10687 10285 10688 10701
refl 10683
law 10703
subst 10685 10682 10285 10702 10704
* 5212 8982
spec 10398 8982 10399
* 70 8982
* 148 8960
= 10709 8961
refl 10708
law 10711
subst 10710 70 5212 10406 10712
= 1 10709
spec 10381 8982 10411
subst 10714 10708 10668 10715 10712
subst 10681 10708 10706 10713 10716
subst 10681 10706 10683 10707 10717
subst 10681 10683 10286 10705 10718
refl 10669
law 10720
subst 10680 10668 10286 10719 10721
subst 10672 10673 10301 10678 10722
+ 10654 1
* 112 10724
+ 10670 678
= 10725 10726
spec 9176 10650 9177
spec 10727 5 10728
subst 10667 10669 10301 10723 10729
refl 10664
law 10731
subst 10666 10659 10301 10730 10732
+ 1 10661
= 10662 10734
refl 10660
law 10736
subst 10735 70 5212 10406 10737
subst 10663 10664 10307 10733 10738
spec 9176 1 9177
spec 8366 10651 10740
subst 10658 10660 10307 10739 10741
subst 10658 10307 10288 10324 10742
= 10281 678
= 10280 1
+ 10651 1
+ 10655 5
= 10747 1
+ 10650 13
+ 10654 8
+ 5 10724
= 10750 10751
* 17 8984
+ 10753 8
+ 10753 1
+ 5 10755
= 10754 10756
all 10757
spec 34 10650 1355
spec 10758 1 10759
spec 10752 5 10760
+ 10650 8
+ 10654 18
= 10763 10724
refl 10762
law 10765
subst 10764 8 13 8548 10766
+ 10655 1
+ 10654 25
= 10768 10769
+ 10753 5
+ 10771 1
= 10772 10754
all 10773
spec 23 10650 1355
spec 10774 5 10775
spec 10770 1 10776
subst 10748 10762 10749 10767 10777
subst 10748 10749 10652 10761 10778
= 10280 13
= 10279 1
* 5 10295
* 17 10298
= 10783 1
+ 5 10650
spec 2785 10650 2786
* 5 5212
+ 8350 10787
* 17 8958
+ 8353 10789
= 10790 1
+ 5 10787
+ 17 10789
= 10793 25
= 10789 1
* 64 17
spec 9276 17 9277
* 59 17
* 69 112
= 10799 569
refl 10798
law 10801
subst 10800 59 64 10374 10802
= 1 10799
spec 84 17 10384
subst 10804 10798 10787 10805 10802
subst 10795 10798 10796 10803 10806
subst 10795 10796 10650 10797 10807
refl 10792
law 10809
subst 10794 10787 10650 10808 10810
+ 1 10789
= 10790 10812
refl 10788
law 10814
subst 10813 8350 5 4204 10815
subst 10791 10792 10785 10811 10816
spec 8382 5212 8383
subst 10784 10788 10785 10817 10818
subst 10784 10785 10651 10786 10819
= 10279 70
refl 777
law 10822
subst 10821 776 10295 10525 10823
subst 10781 10782 10651 10820 10824
refl 778
law 10826
subst 10780 777 10651 10825 10827
subst 10745 10746 10652 10779 10828
refl 779
law 10830
subst 10744 778 10652 10829 10831
subst 10649 10653 10288 10743 10832
refl 780
law 10834
subst 10648 779 10288 10833 10835
subst 10283 10630 10567 10647 10836
subst 10283 10567 10289 10629 10837
subst 10283 10289 782 10566 10838
gen 10839
gen 10840
gen 10841
mp 786 10277 10842
intro 10843
* 5639 5
* 6289 1
s 10846
= 10845 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
= 58 247
imp 10855 89
all 10856
spec 7106 193 1355
spec 440 1 1355
mp 440 10858 10859
= 113 127
imp 10861 89
all 10862
imp 10863 89
imp 918 186
imp 6962 10865
spec 9932 17 9933
spec 10866 112 10867
+ 193 5
= 10869 17
spec 795 5 1355
+ 6 17
= 10872 1
+ 51 13
+ 168 5
= 1 10875
= 10875 1
+ 4503 5
= 10878 1
+ 51 18
= 10880 222
refl 2093
law 10882
subst 10881 8 13 8548 10883
+ 4503 1
+ 51 25
= 10885 10886
spec 2095 5 2096
spec 10887 1 10888
subst 10879 2093 10874 10884 10889
= 10875 13
refl 7
law 10892
subst 10891 6 2091 2815 10893
subst 10877 2092 10874 10890 10894
subst 10876 7 10874 10895 10893
+ 222 5
spec 2095 1 2096
spec 2094 5 10898
= 10872 42
= 6 1
spec 15 1 1355
spec 14 51 10902
= 1 2784
= 2784 1
+ 1 0
s 10906
= 2792 193
add0 1
law 10909
refl 10907
law 10911
subst 10908 10906 1 10910 10912
addS 1 0
law 10914
subst 10905 10907 193 10913 10915
refl 2646
law 10917
subst 10904 2646 193 10916 10918
subst 10901 2646 222 10903 10919
refl 10869
law 10921
subst 10900 193 222 10920 10922
subst 10873 10897 10874 10899 10923
subst 10873 10874 7 10896 10924
subst 10873 7 17 1355 10925
mp 10870 10871 10926
intro 10927
mp 797 10868 10928
mp 10864 10929 1355
mp 7685 10860 10930
* 7256 5
s 10200
= 10932 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
* 5639 1
* 5638 5638
* 5638 10942
s 10943
= 10941 10944
imp 10945 89
all 10946
= 222 5638
imp 10948 89
all 10949
imp 10950 89
spec 725 754 1355
= 222 253
imp 10953 89
all 10954
imp 10955 89
imp 584 10956
imp 7868 10957
spec 591 168 1355
spec 10958 247 10959
mp 7864 10960 7899
mp 3048 10961 1355
mp 10951 10952 10962
* 248 522
s 10964
* 10965 5
s 10185
= 10966 10967
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
* 216 17
* 216 7255
* 10975 10976
+ 10977 5
* 7256 10978
= 10979 10933
imp 10980 89
all 10981
imp 10982 89
* 268 5638
* 1323 10984
+ 10985 1
spec 10972 10986 1355
* 5639 10986
* 6289 10985
s 10989
= 10988 10990
spec 10981 10985 1355
= 10979 1
* 5639 10985
+ 10994 10941
* 7256 10977
+ 10996 10932
= 10997 1
+ 10994 10944
* 7255 7255
* 7255 11000
s 11001
+ 10996 11002
= 11003 1
* 871 10985
s 11005
+ 10994 11006
* 6202 10977
s 11008
+ 10996 11009
= 11010 1
+ 5639 871
* 11012 10985
s 11013
+ 7256 6202
* 11015 10977
s 11016
* 1 10977
s 11018
= 11017 11019
= 1 6318
= 6318 1
+ 268 168
* 11023 384
s 11024
+ 216 268
* 11026 470
s 11027
= 11028 1
+ 5638 871
s 11030
= 1 11015
+ 7256 1
+ 7255 1
s 11034
= 11033 11035
spec 11 5638 1355
spec 11036 871 11037
refl 11012
law 11039
subst 11032 11012 11031 11038 11040
= 11028 193
* 11026 1
+ 256 273
= 11043 11044
+ 248 5
* 11046 1
* 248 1
+ 11048 59
= 11047 11049
all 11050
spec 80 268 1355
spec 11051 168 11052
spec 11045 384 11053
refl 11025
law 11055
subst 11042 11024 11030 11054 11056
subst 11029 11031 11012 11041 11057
s 2288
= 6318 11059
+ 268 17
s 11061
= 1 11026
addS 268 17
law 11064
refl 11023
law 11066
subst 11063 11023 11062 11065 11067
= 248 193
+ 216 112
= 1 11070
refl 11061
law 11072
subst 11071 11061 127 1355 11073
refl 216
law 11075
subst 11069 127 11061 11074 11076
subst 8517 11062 11023 11068 11077
refl 6289
law 11079
subst 11060 216 11023 11078 11080
subst 11022 11025 11012 11058 11081
subst 11021 6289 11012 11082 11080
refl 11014
law 11084
subst 11020 11012 6289 11083 11085
+ 10994 11005
s 11087
+ 10996 11008
s 11089
= 11090 193
= 1 11016
* 11015 1
* 7256 1
* 6202 1
+ 11094 11095
= 11093 11096
+ 10965 5
* 11098 1
* 10965 1
+ 11100 59
= 11099 11101
all 11102
spec 80 5639 1355
spec 11103 871 11104
spec 11097 10985 11105
refl 11013
law 11107
subst 11092 11013 11087 11106 11108
refl 11088
law 11110
subst 11091 11087 11013 11109 11111
addS 10994 11005
law 11113
subst 11011 11088 11014 11112 11114
subst 11011 11014 10990 11086 11115
+ 10996 193
= 11003 11117
= 1 11008
= 11008 1
* 168 1323
* 384 10984
* 11121 11122
* 470 10976
* 1 11124
= 11125 11001
* 268 10975
= 1 11127
= 11127 1
* 168 5
* 268 11130
* 268 17
* 216 11132
= 11133 256
refl 11131
law 11135
subst 11134 11130 384 1355 11136
+ 10654 8958
+ 8982 11138
+ 5 11139
= 1 11133
= 11133 1
+ 5 8982
* 4505 11143
* 4559 8965
= 11145 1
+ 11143 11138
+ 8965 1
+ 17 10346
= 11148 11149
spec 8255 8982 8256
spec 11150 11138 11151
* 51 11143
* 112 11143
+ 11153 11154
* 51 8965
* 127 8965
+ 11156 11157
= 11158 1
+ 11143 11154
+ 8965 11157
= 11161 11148
= 11157 1
+ 8958 10654
+ 1 5380
= 10318 11165
spec 15 8958 1355
spec 11166 10654 11167
* 112 8982
+ 148 11169
* 127 8960
+ 146 11171
= 11172 1
+ 8958 11169
+ 5380 11171
= 11175 10318
= 11171 1
* 5 727
* 17 4111
= 11179 70
refl 11178
law 11181
subst 11180 727 8960 9363 11182
* 8958 17
* 5380 1
* 17 3563
= 11185 11186
spec 10382 112 10383
spec 11187 17 11188
* 148 17
* 146 112
= 11191 569
refl 11190
law 11193
subst 11192 148 8958 9691 11194
= 1 11191
* 146 1
* 127 70
= 11197 11198
spec 4452 5 4453
spec 11199 17 11200
subst 11196 11190 11169 11201 11194
subst 11177 11190 11184 11195 11202
subst 11177 11184 11178 11189 11203
subst 11177 11178 10654 11183 11204
refl 11174
law 11206
subst 11176 11169 10654 11205 11207
+ 1 11171
= 11172 11209
refl 11170
law 11211
subst 11210 148 8958 9691 11212
subst 11173 11174 11164 11208 11213
* 127 25
+ 146 3563
= 11215 11216
* 247 8
+ 4448 2998
= 11218 11219
all 11220
spec 74 112 1355
spec 11221 5 11222
spec 11217 8982 11223
subst 11163 11170 11164 11214 11224
subst 11163 11164 11138 11168 11225
refl 11160
law 11227
subst 11162 11154 11138 11226 11228
+ 1 11157
= 11158 11230
= 11156 1
* 51 8982
+ 365 11233
+ 2751 9736
= 11235 1
+ 5 11233
+ 17 9736
= 11238 25
spec 56 8982 1355
refl 11237
law 11241
subst 11239 11233 8982 11240 11242
+ 1 9736
= 11235 11244
refl 11234
law 11246
subst 11245 365 5 2808 11247
subst 11236 11237 11143 11243 11248
spec 9756 8982 9762
subst 11232 11234 11143 11249 11250
refl 11155
law 11252
subst 11231 11153 11143 11251 11253
subst 11159 11160 11147 11229 11254
spec 9855 11143 9856
subst 11146 11155 11147 11255 11256
subst 11146 11147 11140 11152 11257
* 4505 11130
* 4559 11132
= 11260 9853
= 11132 1
* 4503 5
* 4505 17
= 11264 1
+ 365 69
+ 2751 727
= 11267 1
+ 5 69
+ 17 727
= 11270 25
refl 11269
law 11272
subst 11271 69 8982 10555 11273
= 11267 10679
refl 11266
law 11276
subst 11275 365 5 2808 11277
subst 11268 11269 11143 11274 11278
= 9835 9838
spec 2253 17 2254
spec 11280 5 11281
subst 11265 11266 11143 11279 11282
= 11132 5212
refl 11130
law 11285
subst 11284 168 4503 4549 11286
subst 11262 11263 11143 11283 11287
refl 11259
law 11289
subst 11261 11130 11143 11288 11290
* 1 11132
= 11133 11292
subst 11293 268 4505 9337 11136
subst 11142 11259 11144 11291 11294
subst 11142 11144 11140 11258 11295
subst 11141 11131 11140 11296 11136
+ 5 8958
* 4503 11298
+ 17 5380
* 4505 11300
= 11301 1
+ 8982 10654
+ 11298 11303
+ 8960 10753
+ 11300 11305
= 11306 1
+ 8958 11303
+ 5 11308
+ 5380 11305
+ 17 11310
= 11311 25
= 11310 1
+ 8982 11164
+ 5380 10753
+ 8960 11315
= 11316 10346
refl 11314
law 11318
subst 11317 11164 11138 11168 11319
+ 5380 10346
+ 8960 10318
= 11321 11322
+ 1021 8
+ 1021 1
+ 5 11325
= 11324 11326
all 11327
spec 34 8958 1355
spec 11328 8982 11329
spec 11323 10654 11330
subst 11313 11314 11139 11320 11331
refl 11309
law 11333
subst 11312 11308 11139 11332 11334
+ 11300 1
+ 17 10318
= 11336 11337
spec 8255 8958 8256
spec 11338 11303 11339
subst 11307 11309 11140 11335 11340
* 51 11298
* 17 11298
+ 11342 11343
* 51 11300
* 112 11300
+ 11345 11346
= 11347 1
+ 11298 11343
+ 11300 11346
= 11350 11336
= 11346 1
+ 69 10789
* 112 5380
+ 727 11354
= 11355 1
+ 8982 10789
+ 8960 11354
= 11358 10346
= 11354 1
* 8982 112
spec 10420 112 10421
* 727 127
= 11363 4437
refl 10799
law 11365
subst 11364 69 8982 10555 11366
= 1 11363
spec 10697 112 10698
subst 11368 10799 10789 11369 11366
subst 11360 10799 11361 11367 11370
subst 11360 11361 10654 11362 11371
refl 11357
law 11373
subst 11359 10789 10654 11372 11374
+ 1 11354
= 11355 11376
refl 11353
law 11378
subst 11377 69 8982 10555 11379
subst 11356 11357 11303 11375 11380
* 112 25
+ 727 678
= 11382 11383
spec 9176 5 9177
spec 11384 8958 11385
subst 11352 11353 11303 11381 11386
refl 11349
law 11388
subst 11351 11343 11303 11387 11389
+ 1 11346
= 11347 11391
= 11345 1
+ 365 10457
* 51 5380
+ 2751 11395
= 11396 1
+ 5 10457
+ 17 11395
= 11399 25
spec 56 8958 1355
refl 11398
law 11402
subst 11400 10457 8958 11401 11403
+ 1 11395
= 11396 11405
refl 11394
law 11407
subst 11406 365 5 2808 11408
subst 11397 11398 11298 11404 11409
spec 9756 8958 9762
subst 11393 11394 11298 11410 11411
refl 11344
law 11413
subst 11392 11342 11298 11412 11414
subst 11348 11349 11304 11390 11415
spec 11280 11298 11281
subst 11302 11344 11304 11416 11417
subst 11302 11304 11140 11341 11418
* 4503 1323
* 4505 10975
= 11421 9835
= 10975 1
* 4505 5
* 4559 17
= 11425 1
+ 365 148
+ 2751 146
= 11428 1
+ 5 148
+ 17 146
= 11431 25
refl 11430
law 11433
subst 11432 148 8958 9691 11434
+ 1 146
= 11428 11436
refl 11427
law 11438
subst 11437 365 5 2808 11439
subst 11429 11430 11298 11435 11440
spec 9855 5 9856
subst 11426 11427 11298 11441 11442
= 10975 5212
refl 1323
law 11445
subst 11444 268 4505 9337 11446
subst 11423 11424 11298 11443 11447
refl 11420
law 11449
subst 11422 1323 11298 11448 11450
* 1 10975
= 11127 11452
refl 11121
law 11454
subst 11453 168 4503 4549 11455
subst 11129 11420 11299 11451 11456
subst 11129 11299 11140 11419 11457
subst 11129 11140 11131 11297 11458
subst 11129 11131 5638 11137 11459
subst 11128 11121 5638 11460 11455
* 7255 1
= 11462 11001
= 1 11124
= 11124 1
* 384 268
* 11466 5638
* 470 216
* 11468 7255
* 1 7255
= 11469 11470
* 470 1
= 11472 2288
spec 66 384 1355
spec 11473 268 11474
refl 11467
law 11476
subst 11471 11466 5638 11475 11477
= 1 11469
* 11468 1
* 470 256
= 11480 11481
* 522 5
* 11483 1
* 522 59
= 11484 11485
all 11486
spec 86 384 1355
spec 11487 268 11488
spec 11482 5638 11489
subst 11479 11467 11122 11490 11477
subst 11465 11467 10942 11478 11491
refl 11122
law 11493
subst 11464 11122 10942 11492 11494
refl 10943
law 11496
subst 11463 10942 11122 11495 11497
subst 11126 5638 11121 11461 11498
* 10975 1
* 6202 11500
* 11127 11472
= 11501 11502
* 6248 59
* 522 1
* 253 11505
= 11504 11506
all 11507
* 248 17
* 11509 59
* 542 70
= 11510 11511
all 11512
all 11513
spec 733 168 1355
spec 11514 384 11515
spec 11508 1323 11516
spec 11503 10984 11517
subst 11120 11123 10943 11499 11518
refl 11005
law 11520
subst 11119 11005 10943 11519 11521
refl 10999
law 11523
subst 11118 10943 11005 11522 11524
subst 11004 11007 10990 11116 11525
+ 10996 1
= 10997 11527
refl 10995
law 11529
subst 11528 10941 10944 1355 11530
subst 10998 10999 10990 11526 11531
+ 10977 1
* 7256 11533
+ 10996 11094
= 11534 11535
* 10965 8
+ 10966 11100
= 11537 11538
all 11539
spec 74 5639 1355
spec 11540 10985 11541
spec 11536 1 11542
subst 10993 10995 10990 11532 11543
mp 10991 10992 11544
intro 11545
mp 10983 10987 11546
intro 11547
mp 10974 1355 11548
intro 11549
gen 11550
mp 10947 10963 11551
intro 11552
dne 11553
mp 10940 1355 11554
intro 11555
gen 11556
mp 10857 10931 11557
intro 11558
dne 11559
mp 10854 1355 11560
intro 11561
gen 11562
mp 242 1355 11563
intro 11564
dne 11565
intro 11566
intro 11567
intro 11568
intro 11569
gen 11570
gen 11571
gen 11572
gen 11573
mp 775 10844 11574
intro 11575
* 4111 69
= 11577 1
* 112 83
* 112 69
* 127 11580
= 11581 1
* 112 9275
* 146 148
= 1 11584
spec 11199 70 11200
refl 729
law 11587
subst 11585 729 11583 11586 11588
= 11581 3563
= 11580 1
* 17 148
= 1 11592
= 11592 1
= 11592 70
refl 9275
law 11596
subst 11595 70 5212 10406 11597
subst 11594 10787 10650 10808 11598
subst 11593 9275 10650 11599 11597
* 17 64
= 11169 1
* 1 69
= 11178 59
refl 11603
law 11605
subst 11604 69 8982 10555 11606
* 5212 5
spec 10398 5 10399
* 70 5
= 11190 5212
refl 11610
law 11612
subst 11611 70 5212 10406 11613
= 1 11190
spec 10381 5 10411
subst 11615 11610 11601 11616 11613
subst 11602 11610 11608 11614 11617
subst 11602 11608 11603 11609 11618
subst 11602 11603 10650 11607 11619
= 11580 678
refl 83
law 11622
subst 11621 59 64 10374 11623
subst 11591 11601 10650 11620 11624
subst 11591 10650 9275 11600 11625
refl 11579
law 11627
subst 11590 83 9275 11626 11628
subst 11582 11583 729 11589 11629
spec 9671 59 9672
subst 11578 11579 729 11630 11631
gen 11632
gen 11633
gen 11634
gen 11635
mp 734 11576 11636
intro 11637
spec 716 1 1355
mp 584 11639 1355
* 168 1
* 17 10284
s 11642
= 11641 11643
imp 11644 89
all 11645
imp 11646 89
s 59
* 6 11648
= 11649 720
spec 11645 11648 1355
s 64
* 193 11652
* 1 1
* 1 11654
s 11655
= 11653 11656
subst 4419 5 193 1355 4421
* 6 5
s 11659
* 5880 11660
= 11661 1
+ 11654 11655
+ 11654 11663
+ 11654 11664
+ 1 11665
+ 1 11666
+ 1 11667
+ 51 11668
+ 51 11669
* 193 193
* 193 11671
s 11672
* 6 6
* 6 11674
s 11675
= 1 11676
= 11676 1
+ 11669 51
+ 718 719
+ 718 11680
+ 718 11681
+ 5 11682
+ 5 11683
+ 5 11684
+ 51 11685
+ 11686 51
= 11687 1
+ 11668 51
+ 51 11689
+ 11685 51
+ 51 11691
= 11692 222
= 11691 1
+ 51 11667
+ 1 11695
spec 9791 11667 9793
+ 11667 51
+ 1 11698
+ 11684 51
+ 5 11700
= 11701 8
= 11700 1
+ 51 11666
+ 1 11704
spec 9791 11666 9793
+ 11666 51
+ 1 11707
+ 11683 51
+ 5 11709
= 11710 8
= 11709 1
+ 51 11665
+ 1 11713
spec 9791 11665 9793
+ 11665 51
+ 1 11716
+ 11682 51
+ 5 11718
= 11719 8
= 11718 1
+ 51 11664
+ 11654 11722
+ 718 222
+ 718 1
+ 51 11725
= 11724 11726
+ 10284 8
+ 10284 1
+ 5 11729
= 11728 11730
all 11731
spec 34 11654 1355
spec 11732 51 11733
spec 11727 11664 11734
+ 11664 51
+ 11654 11736
+ 11681 51
+ 718 11738
= 11739 11725
= 11738 1
+ 51 11663
+ 11654 11742
spec 11727 11663 11734
+ 11663 51
+ 11654 11745
+ 11680 51
+ 718 11747
= 11748 11725
= 11747 1
+ 51 11655
+ 11654 11751
spec 11727 11655 11734
+ 11655 51
+ 11654 11754
+ 719 51
+ 718 11756
= 11757 11725
+ 719 1
+ 1 719
= 11759 11760
spec 15 11655 1355
spec 11761 51 11762
refl 11755
law 11764
subst 11758 11754 11751 11763 11765
+ 11680 1
+ 718 11759
= 11767 11768
+ 10284 5
+ 11770 1
= 11771 11728
all 11772
spec 23 11654 1355
spec 11773 11655 11774
spec 11769 51 11775
subst 11750 11755 11752 11766 11776
subst 11750 11752 11742 11753 11777
refl 11746
law 11779
subst 11749 11745 11742 11778 11780
+ 11681 1
+ 718 11767
= 11782 11783
spec 11773 11663 11774
spec 11784 51 11785
subst 11741 11746 11743 11781 11786
subst 11741 11743 11722 11744 11787
refl 11737
law 11789
subst 11740 11736 11722 11788 11790
+ 11682 1
+ 718 11782
= 11792 11793
spec 11773 11664 11774
spec 11794 51 11795
subst 11721 11737 11723 11791 11796
subst 11721 11723 11713 11735 11797
refl 11717
law 11799
subst 11720 11716 11713 11798 11800
+ 11683 1
+ 5 11792
= 11802 11803
spec 22 11665 8298
spec 11804 51 11805
subst 11712 11717 11714 11801 11806
subst 11712 11714 11704 11715 11807
refl 11708
law 11809
subst 11711 11707 11704 11808 11810
+ 11684 1
+ 5 11802
= 11812 11813
spec 22 11666 8298
spec 11814 51 11815
subst 11703 11708 11705 11811 11816
subst 11703 11705 11695 11706 11817
refl 11699
law 11819
subst 11702 11698 11695 11818 11820
+ 11685 1
+ 5 11812
= 11822 11823
spec 22 11667 8298
spec 11824 51 11825
subst 11694 11699 11696 11821 11826
subst 11694 11696 11669 11697 11827
refl 11690
law 11829
subst 11693 11689 11669 11828 11830
+ 11686 1
+ 51 11822
= 11832 11833
spec 2095 11668 2096
spec 11834 51 11835
subst 11688 11690 11670 11831 11836
s 11669
= 1 11687
+ 11669 0
s 11840
+ 11686 0
s 11842
= 11843 193
add0 11669
law 11845
refl 11841
law 11847
subst 11844 11840 11669 11846 11848
addS 11669 0
law 11850
subst 11688 11841 11838 11849 11851
refl 11679
law 11853
subst 11839 11679 11838 11852 11854
= 11676 193
= 11675 1
+ 1 11654
+ 1 11858
+ 51 11859
* 222 11860
+ 5 718
+ 5 11862
+ 51 11863
* 2091 11864
= 11865 1
+ 1 11664
+ 11860 11867
+ 5 11681
+ 11864 11869
= 11870 1
+ 11859 11867
+ 51 11872
+ 11863 11869
+ 51 11874
= 11875 222
= 11874 1
+ 11858 11867
+ 1 11878
+ 11862 11869
+ 5 11880
= 11881 8
= 11880 1
+ 11654 11867
+ 1 11884
+ 718 11869
+ 5 11886
= 11887 8
+ 718 8
+ 5 11725
= 11889 11890
spec 11732 1 11733
spec 11891 11664 11892
refl 11885
law 11894
subst 11888 11884 11666 11893 11895
+ 11862 1
= 11897 11890
spec 22 11654 8298
spec 11898 11867 11899
subst 11883 11885 11667 11896 11900
refl 11879
law 11902
subst 11882 11878 11667 11901 11903
+ 11863 1
+ 5 11897
= 11905 11906
spec 22 11858 8298
spec 11907 11867 11908
subst 11877 11879 11668 11904 11909
refl 11873
law 11911
subst 11876 11872 11668 11910 11912
+ 11864 1
+ 51 11905
= 11914 11915
spec 2095 11859 2096
spec 11916 11867 11917
subst 11871 11873 11669 11913 11918
* 51 11860
* 1 11860
+ 11920 11921
* 51 11864
* 5 11864
+ 11923 11924
= 11925 1
+ 11860 11921
+ 11864 11924
= 11928 11914
= 11924 1
* 1 11859
+ 52 11931
* 5 11863
+ 8350 11933
= 11934 1
+ 1 11931
+ 5 11933
= 11937 8
= 11933 1
* 1 11858
+ 11654 11940
* 5 11862
+ 718 11942
= 11943 11725
* 5 8
+ 718 59
= 11945 11946
spec 73 1 8403
spec 11947 11654 11948
refl 11941
law 11950
subst 11944 11940 11663 11949 11951
spec 11947 11858 11948
subst 11939 11941 11664 11952 11953
refl 11936
law 11955
subst 11938 11931 11664 11954 11956
+ 1 11933
= 11934 11958
refl 11932
law 11960
subst 11959 52 1 8411 11961
subst 11935 11936 11867 11957 11962
spec 8418 11859 8419
subst 11930 11932 11867 11963 11964
refl 11927
law 11966
subst 11929 11921 11867 11965 11967
+ 1 11924
= 11925 11969
= 11923 1
* 51 11859
+ 10454 11972
* 51 11863
+ 10454 11974
= 11975 1
+ 51 11972
+ 51 11974
= 11978 222
= 11974 1
* 51 11858
+ 55 11981
* 51 11862
+ 365 11983
= 11984 1
+ 1 11981
+ 5 11983
= 11987 8
= 11983 1
* 51 11654
+ 55 11990
* 51 718
+ 365 11992
= 11993 1
+ 1 11990
+ 5 11992
= 11996 8
spec 56 11654 1355
refl 11995
law 11999
subst 11997 11990 11654 11998 12000
+ 1 11992
= 11993 12002
refl 11991
law 12004
subst 12003 55 1 8889 12005
subst 11994 11995 11858 12001 12006
spec 9760 1 9761
spec 9759 11654 12008
subst 11989 11991 11858 12007 12009
refl 11986
law 12011
subst 11988 11981 11858 12010 12012
+ 1 11983
= 11984 12014
refl 11982
law 12016
subst 12015 55 1 8889 12017
subst 11985 11986 11859 12013 12018
spec 9759 11858 12008
subst 11980 11982 11859 12019 12020
refl 11977
law 12022
subst 11979 11972 11859 12021 12023
+ 1 11974
= 11975 12025
refl 11973
law 12027
subst 12026 10454 51 10469 12028
subst 11976 11977 11860 12024 12029
spec 10476 11859 10477
subst 11971 11973 11860 12030 12031
refl 11922
law 12033
subst 11970 11920 11860 12032 12034
subst 11926 11927 11868 11968 12035
spec 2253 1 2254
spec 2252 11860 12037
subst 11866 11922 11868 12036 12038
subst 11866 11868 11669 11919 12039
* 222 11671
* 2091 11674
= 12042 2250
= 11674 1
* 222 222
* 2091 2091
= 12046 1
+ 222 11858
spec 2094 11858 10898
* 1 222
+ 10474 12050
* 51 2091
* 5 2091
+ 12052 12053
= 12054 1
+ 222 12050
+ 2091 12053
= 12057 2092
= 12053 1
+ 52 11654
+ 8350 718
+ 1 718
= 12061 12062
refl 12060
law 12064
subst 12063 52 1 8411 12065
spec 8418 1 8419
subst 12059 12060 11858 12066 12067
refl 12056
law 12069
subst 12058 12050 11858 12068 12070
+ 1 12053
= 12054 12072
= 12052 1
+ 10454 365
= 12075 1
+ 51 55
+ 51 365
= 12078 222
refl 12077
law 12080
subst 12079 55 1 8889 12081
+ 1 365
= 12075 12083
refl 10475
law 12085
subst 12084 10454 51 10469 12086
subst 12076 12077 222 12082 12087
spec 10476 1 10477
subst 12074 10475 222 12088 12089
refl 12051
law 12091
subst 12073 10474 222 12090 12092
subst 12055 12056 12048 12071 12093
spec 2252 222 12037
subst 12047 12051 12048 12094 12095
subst 12047 12048 11860 12049 12096
* 222 193
* 2091 6
= 12099 2250
refl 12098
law 12101
subst 12100 193 222 10920 12102
* 1 6
= 11674 12104
refl 11671
law 12106
subst 12105 193 222 10920 12107
subst 12044 12098 12045 12103 12108
subst 12044 12045 11860 12097 12109
refl 12041
law 12111
subst 12043 11671 11860 12110 12112
* 1 11674
= 11675 12114
refl 11672
law 12116
subst 12115 193 222 10920 12117
subst 11857 12041 11861 12113 12118
subst 11857 11861 11669 12040 12119
refl 11673
law 12121
subst 11856 11672 11669 12120 12122
subst 11678 11838 11679 11855 12123
subst 11678 11679 11670 11837 12124
subst 11677 11673 11670 12125 12122
+ 51 11858
* 2089 12127
+ 51 2091
+ 51 11862
* 12129 12130
= 12131 1
+ 1 11867
+ 51 12133
+ 12127 12134
+ 5 11869
+ 51 12136
+ 12130 12137
= 12138 1
+ 11858 12134
+ 51 12140
+ 11862 12137
+ 51 12142
= 12143 222
= 12142 1
+ 11654 12134
+ 1 12146
+ 718 12137
+ 5 12148
= 12149 8
= 12148 1
+ 11654 12133
+ 51 12152
+ 718 12136
+ 51 12154
= 12155 222
= 12154 1
spec 11891 11867 11892
subst 12157 11885 11667 11896 12158
refl 12153
law 12160
subst 12156 12152 11667 12159 12161
spec 11727 12133 11734
subst 12151 12153 11695 12162 12163
refl 12147
law 12165
subst 12150 12146 11695 12164 12166
spec 11898 12134 11899
subst 12145 12147 11696 12167 12168
subst 12145 11696 11669 11697 12169
refl 12141
law 12171
subst 12144 12140 11669 12170 12172
+ 12130 1
+ 51 11897
= 12174 12175
spec 2095 11858 2096
spec 12176 12134 12177
subst 12139 12141 11670 12173 12178
* 51 12127
* 222 12127
+ 12180 12181
* 51 12130
* 2091 12130
+ 12183 12184
= 12185 1
+ 12127 12181
+ 12130 12184
= 12188 12174
= 12184 1
+ 1 11663
+ 12127 12191
+ 5 11680
+ 12130 12193
= 12194 1
+ 11858 12191
+ 51 12196
+ 11862 12193
+ 51 12198
= 12199 222
= 12198 1
+ 11654 12191
+ 1 12202
+ 718 12193
+ 5 12204
= 12205 8
spec 11891 11663 11892
refl 12203
law 12208
subst 12206 12202 11867 12207 12209
spec 11898 12191 11899
subst 12201 12203 12133 12210 12211
refl 12197
law 12213
subst 12200 12196 12133 12212 12214
spec 12176 12191 12177
subst 12195 12197 12134 12215 12216
* 1 12127
+ 12180 12218
* 5 12130
+ 12183 12220
= 12221 1
+ 12127 12218
+ 12130 12220
= 12224 12174
= 12220 1
+ 52 11940
+ 8350 11942
= 12228 1
+ 1 11940
+ 5 11942
= 12231 8
refl 12230
law 12233
subst 12232 11940 11663 11949 12234
+ 1 11942
= 12228 12236
refl 12227
law 12238
subst 12237 52 1 8411 12239
subst 12229 12230 12191 12235 12240
spec 8418 11858 8419
subst 12226 12227 12191 12241 12242
refl 12223
law 12244
subst 12225 12218 12191 12243 12245
+ 1 12220
= 12221 12247
= 12183 1
+ 10454 11981
+ 10454 11983
= 12251 1
+ 51 11981
+ 51 11983
= 12254 222
refl 12253
law 12256
subst 12255 11981 11858 12010 12257
= 12251 12014
refl 12250
law 12260
subst 12259 10454 51 10469 12261
subst 12252 12253 12127 12258 12262
spec 10476 11858 10477
subst 12249 12250 12127 12263 12264
refl 12219
law 12266
subst 12248 12180 12127 12265 12267
subst 12222 12223 12192 12246 12268
spec 2252 12127 12037
subst 12190 12219 12192 12269 12270
subst 12190 12192 12134 12217 12271
refl 12187
law 12273
subst 12189 12181 12134 12272 12274
+ 1 12184
= 12185 12276
refl 12182
law 12278
subst 12277 12180 12127 12265 12279
subst 12186 12187 12135 12275 12280
* 12129 1
+ 55 2250
= 12282 12283
spec 2253 222 2254
spec 12284 12127 12285
subst 12132 12182 12135 12281 12286
subst 12132 12135 11670 12179 12287
* 193 1
s 12289
* 2089 12290
* 12129 11660
= 12292 12282
= 11660 1
+ 11858 51
+ 11862 51
= 12296 1
+ 51 11654
+ 1 12298
spec 9791 11654 9793
+ 11654 51
+ 1 12301
+ 718 51
+ 5 12303
= 12304 8
= 11725 12062
spec 15 11654 1355
spec 12306 51 12307
refl 12302
law 12309
subst 12305 12301 12298 12308 12310
spec 11898 51 11899
subst 12297 12302 12299 12311 12312
subst 12297 12299 12127 12300 12313
s 11858
= 1 12296
+ 11858 0
s 12317
+ 11862 0
s 12319
= 12320 193
add0 11858
law 12322
refl 12318
law 12324
subst 12321 12317 11858 12323 12325
addS 11858 0
law 12327
subst 12297 12318 12315 12326 12328
refl 12295
law 12330
subst 12316 12295 12315 12329 12331
= 11660 193
= 11659 1
* 222 1
* 2091 5
= 12336 1
+ 55 11654
+ 365 718
= 12339 12062
refl 12338
law 12341
subst 12340 55 1 8889 12342
spec 2252 1 12037
subst 12337 12338 11858 12343 12344
= 11659 64
refl 12289
law 12347
subst 12346 193 222 10920 12348
subst 12334 12335 11858 12345 12349
refl 12290
law 12351
subst 12333 12289 11858 12350 12352
subst 12294 12315 12295 12332 12353
subst 12294 12295 12127 12314 12354
refl 12291
law 12356
subst 12293 12290 12127 12355 12357
* 1 11660
= 11661 12359
s 193
= 5880 1
+ 222 51
+ 2091 51
= 12364 1
+ 51 2646
+ 51 2784
= 12367 222
refl 12366
law 12369
subst 12368 2646 222 10903 12370
spec 2094 51 10898
subst 12365 12366 2089 12371 12372
s 222
= 1 12364
+ 222 0
s 12376
+ 2091 0
s 12378
= 12379 193
add0 222
law 12381
refl 12377
law 12383
subst 12380 12376 222 12382 12384
addS 222 0
law 12386
subst 12365 12377 12374 12385 12387
refl 12363
law 12389
subst 12375 12363 12374 12388 12390
= 5880 193
refl 12361
law 12393
subst 12392 193 222 10920 12394
subst 12362 12374 12363 12391 12395
subst 12362 12363 2089 12373 12396
* 12361 12290
refl 12398
law 12399
subst 12360 12361 2089 12397 12400
subst 11662 12291 12128 12358 12401
subst 11662 12128 11670 12288 12402
subst 11662 11670 11673 12126 12403
subst 11657 193 5 11658 12404
mp 11650 11651 12405
intro 12406
mp 11647 1355 12407
intro 12408
gen 12409
mp 196 11640 12410
intro 12411
dne 12412
intro 12413
gen 12414
mp 726 11638 12415
intro 12416
spec 198 1 1355
mp 584 3517 1355
mp 3513 12419 3527
intro 12420
mp 192 12418 12421
intro 12422
gen 12423
mp 717 12417 12424
intro 12425
= 8 268
imp 12427 89
all 12428
imp 12429 89
imp 12430 701
imp 584 12431
all 12432
imp 12433 705
imp 12434 89
imp 12435 89
imp 584 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 713 12441
all 12442
= 8 0
imp 12444 89
all 12445
imp 12446 89
imp 12447 701
imp 584 12448
all 12449
imp 12450 200
imp 12451 89
imp 12452 89
imp 584 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
ind 713
= 59 168
imp 12460 89
all 12461
imp 12462 89
imp 12447 12463
imp 584 12464
all 12465
imp 102 89
imp 12466 12467
imp 12468 89
imp 12469 89
imp 440 12470
imp 12471 89
spec 12456 193 1355
mp 440 1355 10859
= 222 0
imp 12475 89
all 12476
imp 12477 89
spec 181 0 1355
spec 2978 1 2979
spec 2977 0 12480
mp 584 12481 1355
mp 12447 12482 1355
mp 12478 12479 12483
intro 12484
dne 12485
intro 12486
intro 12487
gen 12488
mp 12466 1355 12489
mp 102 12490 7631
intro 12491
mp 12469 12474 12492
intro 12493
mp 12472 12473 12494
intro 12495
mp 12458 12459 12496
= 8 216
imp 12498 89
all 12499
imp 12500 89
imp 12501 701
imp 584 12502
all 12503
imp 918 89
imp 12504 12505
imp 12506 89
imp 12507 89
imp 584 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
* 5 168
= 222 12514
imp 12515 89
all 12516
imp 12517 89
* 17 268
= 59 12519
imp 12520 89
all 12521
imp 12522 89
imp 12430 12523
imp 584 12524
all 12525
= 113 12514
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12526 12531
imp 12532 89
imp 12533 89
imp 12518 12534
imp 12535 89
spec 12511 12104 1355
= 222 168
imp 12538 89
all 12539
imp 12540 89
spec 591 1 1355
spec 590 6 12542
mp 584 12543 1355
spec 440 5 1355
mp 12541 12544 12545
mp 12518 1355 12546
= 1 168
imp 12548 89
= 70 112
imp 12550 89
all 12551
imp 12552 89
= 70 148
imp 12554 89
all 12555
imp 12556 89
imp 12553 12557
spec 689 1 1355
spec 688 5 12559
spec 12558 168 12560
imp 742 790
imp 584 12562
spec 12563 1 1355
mp 584 12564 1355
spec 691 17 10166
spec 209 168 10164
mp 12430 12567 1355
mp 12549 12568 1355
mp 285 12566 12569
mp 697 12565 12570
mp 701 12561 12571
mp 12523 1355 12572
intro 12573
= 64 12514
spec 12521 5 1355
= 5212 12519
subst 3524 1 168 1355 3526
* 1 268
= 273 12579
spec 66 168 1355
spec 12580 5 12581
subst 12577 168 1 12578 12582
mp 12575 12576 12583
intro 12584
mp 12523 1355 12585
intro 12586
mp 12549 12574 12587
intro 12588
dne 12589
intro 12590
intro 12591
gen 12592
mp 12526 1355 12593
= 8 12514
imp 12595 89
all 12596
imp 12597 89
spec 6768 1 6769
spec 7809 12104 12599
mp 121 12600 1355
spec 636 1 1355
spec 635 6 12602
mp 12541 12603 12545
mp 12598 12601 12604
mp 12530 12594 12605
intro 12606
mp 12533 12547 12607
intro 12608
mp 12536 12537 12609
intro 12610
intro 12611
mp 121 1355 1355
intro 12613
intro 12614
mp 706 1355 12615
intro 12616
dne 12617
mp 121 12612 12618
intro 12619
mp 704 1355 1355
intro 12621
intro 12622
mp 706 1355 12623
intro 12624
dne 12625
mp 704 12620 12626
intro 12627
mp 707 1355 1355
intro 12629
intro 12630
mp 709 1355 12631
intro 12632
dne 12633
mp 707 12628 12634
intro 12635
mp 709 1355 6940
intro 12637
dne 12638
mp 584 12636 12639
intro 12640
mp 710 12641 1355
mp 12513 1355 12642
intro 12643
gen 12644
mp 712 1355 12645
intro 12646
dne 12647
intro 12648
gen 12649
mp 12443 12497 12650
gen 12651
mp 715 12426 12652
intro 12653
+ 2788 1
= 12655 2784
imp 12656 89
all 12657
imp 12658 89
= 4584 18
imp 12660 89
all 12661
imp 12662 89
imp 12663 7807
all 12664
spec 166 5 1355
spec 12665 1 12666
spec 164 51 12667
= 169 2784
imp 12669 89
all 12670
imp 12671 89
= 12655 168
imp 12673 89
all 12674
imp 12675 89
+ 4535 1
= 12677 268
imp 12678 89
all 12679
imp 12680 89
= 12677 5
imp 12682 89
all 12683
imp 12684 89
imp 2481 12685
imp 12681 12686
+ 4571 1
= 12688 17
imp 12689 89
all 12690
imp 12691 89
= 12688 5
imp 12693 89
all 12694
imp 12695 89
imp 108 12696
imp 12692 12697
all 12698
spec 125 2784 1355
spec 12699 6 12700
spec 12687 2646 12701
= 2784 6
imp 2790 12685
spec 110 2784 1355
spec 12704 6 12705
refl 6
law 12707
subst 12548 6 2091 2815 12708
subst 2790 2091 6 12709 2787
mp 12703 12706 12710
mp 12676 12702 12711
= 7 2784
imp 12713 89
all 12714
imp 12715 89
= 408 168
imp 12717 89
all 12718
imp 12719 89
imp 186 2481
imp 12720 12721
spec 2746 193 2748
spec 12722 2646 12723
mp 173 12724 1355
= 193 2646
imp 10901 186
spec 110 193 1355
spec 12727 2646 12728
subst 10904 2646 222 10903 10918
subst 10901 222 2646 12730 10920
mp 12726 12729 12731
mp 12716 12725 12732
mp 12672 12712 12733
mp 12659 12668 12734
intro 12735
gen 12736
gen 12737
mp 693 12654 12738
intro 12739
= 3563 727
imp 12741 89
all 12742
imp 12743 89
* 112 64
= 12745 69
spec 12742 64 1355
* 127 8982
= 12748 1
* 678 5
* 2855 17
= 12751 5212
refl 12750
law 12753
subst 12752 678 17 1355 12754
= 1 12751
spec 4447 5 4454
subst 12756 12750 12745 12757 12754
subst 12749 12750 69 12755 12758
mp 12746 12747 12759
intro 12760
mp 12744 1355 12761
intro 12762
gen 12763
mp 681 1355 12764
intro 12765
dne 12766
intro 12767
gen 12768
gen 12769
gen 12770
mp 690 12740 12771
intro 12772
= 51 372
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
imp 370 12778
imp 12779 89
= 51 307
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 305 12785
imp 12786 89
s 2747
+ 12788 1
= 12789 390
imp 12790 89
all 12791
imp 12792 89
+ 395 2747
= 51 12794
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 12793 12799
imp 12800 89
imp 12787 12801
imp 383 12802
all 12803
all 12804
imp 12780 89
imp 12805 12806
imp 12807 89
imp 12808 89
imp 12780 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
spec 674 51 1355
s 10454
= 364 12816
imp 12817 89
all 12818
imp 12819 89
* 1 12816
+ 12821 51
= 51 12822
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
imp 12820 12827
imp 12828 89
* 168 51
s 12830
= 7 12831
imp 12832 89
all 12833
imp 12834 89
* 1 12831
+ 12836 5
= 51 12837
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 12835 12842
imp 12843 89
s 8958
+ 12845 1
* 388 51
s 12847
= 12846 12848
imp 12849 89
all 12850
imp 12851 89
* 1 12848
+ 12853 8958
= 51 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 12852 12859
imp 12860 89
imp 12844 12861
imp 383 12862
all 12863
all 12864
imp 12829 89
imp 12865 12866
imp 12867 89
imp 12868 89
imp 12829 12869
imp 12870 89
spec 12812 51 1355
+ 363 0
= 12873 12816
spec 12818 0 1355
= 12873 1
= 1 12816
= 12816 1
= 12816 193
refl 12816
law 12880
subst 12879 10454 51 10469 12881
subst 12878 363 1783 2186 12882
subst 12877 12816 1783 12883 12881
= 12873 10906
refl 12873
law 12886
subst 12885 363 1783 2186 12887
subst 12876 2156 1783 2160 12888
subst 12876 1783 12816 12884 12889
mp 12874 12875 12890
intro 12891
mp 12820 1355 12892
* 0 12816
+ 12894 51
= 51 12895
spec 12824 0 1355
= 1 12895
= 12895 1
+ 0 51
spec 3 51 1355
= 12895 2646
= 12894 1
* 0 1783
spec 49 1783 1355
= 12894 48
refl 12894
law 12907
subst 12906 12816 1783 12883 12908
subst 12903 12904 0 12905 12909
refl 12895
law 12911
subst 12902 12894 0 12910 12912
subst 12899 12900 51 12901 12913
subst 12898 12895 51 12914 12912
mp 12896 12897 12915
intro 12916
mp 12826 12893 12917
intro 12918
mp 12829 1355 12919
mp 12865 1355 7034
mp 12829 12921 12919
intro 12922
mp 12868 12920 12923
intro 12924
mp 12871 12872 12925
intro 12926
mp 12814 12815 12927
intro 12928
gen 12929
mp 677 12773 12930
intro 12931
+ 148 1
= 12933 17
imp 12934 89
all 12935
imp 12936 89
= 113 148
imp 12938 89
all 12939
imp 12940 89
= 128 146
imp 12942 89
all 12943
imp 12944 89
= 147 5
imp 12946 89
all 12947
imp 12948 89
imp 12949 918
imp 12945 12950
spec 6768 70 6769
spec 12951 5 12952
= 128 2855
imp 12954 89
all 12955
imp 12956 89
imp 584 12957
spec 636 17 1355
spec 12958 1 12959
imp 3514 584
imp 97 12961
spec 210 0 1355
spec 12962 1 12963
mp 97 12964 9937
refl 0
law 12966
subst 191 0 1 1355 12967
mp 191 1355 12968
intro 12969
mp 3514 12965 12970
mp 584 12960 12971
mp 12941 12953 12972
= 148 1
imp 12974 12949
spec 110 70 1355
spec 12975 5 12976
mp 638 12977 1355
mp 12937 12973 12978
intro 12979
= 5 0
* 17 0
mul0 17
law 12983
= 148 678
refl 70
law 12986
subst 12985 1 0 1355 12987
subst 12974 12982 0 12984 12988
= 1 148
subst 12990 70 5 1355 12987
subst 4914 70 0 12989 12991
mp 12981 1355 12992
intro 12993
mp 192 12980 12994
mp 117 1355 12995
intro 12996
gen 12997
mp 640 1355 12998
intro 12999
dne 13000
intro 13001
intro 13002
gen 13003
gen 13004
mp 645 12932 13005
intro 13006
+ 8353 1
= 13008 69
imp 13009 89
all 13010
imp 13011 89
= 25 8353
imp 13013 89
all 13014
imp 13015 89
= 113 9163
imp 13017 89
all 13018
imp 13019 89
+ 9163 1
= 13021 5
imp 13022 89
all 13023
imp 13024 89
imp 13025 121
imp 13020 13026
spec 7810 8350 7811
spec 13027 59 13028
= 5 8350
imp 4914 121
spec 110 5 1355
spec 13031 8350 13032
= 1 8353
refl 8350
law 13035
subst 13034 8350 5 4204 13036
mp 13030 13033 13037
mp 13016 13029 13038
= 13021 148
imp 13040 89
all 13041
imp 13042 89
imp 584 13043
imp 9977 13044
= 147 2855
imp 13046 89
all 13047
imp 13048 89
imp 108 13049
imp 7860 13050
all 13051
= 3407 112
imp 13053 89
all 13054
imp 13055 89
= 2820 148
imp 13057 89
all 13058
imp 13059 89
imp 108 13060
imp 13056 13061
all 13062
all 13063
spec 157 5 1355
spec 13064 5 13065
spec 13052 51 13066
spec 13045 1 13067
mp 2862 13068 2990
mp 584 13069 1355
mp 13012 13039 13070
intro 13071
gen 13072
gen 13073
mp 637 13007 13074
intro 13075
imp 517 584
all 13077
imp 627 13078
all 13079
imp 432 584
all 13081
ind 627
imp 4908 433
spec 435 5 1355
spec 13084 1 13085
mp 432 13086 1355
subst 3524 1 51 13087 3526
spec 92 51 1355
subst 584 51 1 13088 13089
intro 13090
gen 13091
mp 13082 13083 13092
= 5 4437
imp 13094 89
imp 4938 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 4864 13100
imp 4254 89
imp 4047 13102
all 13103
spec 579 17 1355
spec 13104 5 13105
spec 13101 1 13106
mp 517 13107 1355
mp 570 1355 1355
intro 13109
intro 13110
mp 572 1355 13111
intro 13112
dne 13113
subst 4419 5 569 13114 4421
spec 590 112 12542
imp 4938 584
spec 13117 1 1355
mp 568 1355 1355
intro 13119
intro 13120
mp 572 1355 13121
intro 13122
dne 13123
mp 568 13118 13124
mp 584 13116 13125
mp 738 13126 1355
subst 584 569 5 13115 13127
mp 226 1355 13128
intro 13129
gen 13130
mp 575 13108 13131
intro 13132
dne 13133
intro 13134
gen 13135
intro 13136
gen 13137
mp 13080 13093 13138
intro 13139
gen 13140
mp 630 13076 13141
intro 13142
+ 10454 1
= 13144 69
imp 13145 89
all 13146
imp 13147 89
= 222 10454
imp 13149 89
all 13150
imp 13151 89
= 13144 5
imp 13153 89
all 13154
imp 13155 89
imp 13156 584
imp 13152 13157
spec 2978 10454 2979
spec 13158 59 13159
= 51 10454
= 51 1
imp 13162 584
spec 110 51 1355
spec 13163 10454 13164
= 1 10454
refl 10454
law 13167
subst 13166 10454 51 10469 13168
mp 13161 13165 13169
mp 13152 13160 13170
= 13144 148
imp 13172 89
all 13173
imp 13174 89
imp 584 13175
imp 852 13176
= 7879 2855
imp 13178 89
all 13179
imp 13180 89
imp 108 13181
imp 738 13182
all 13183
spec 7894 5 7895
spec 13184 51 13185
spec 13177 1 13186
mp 226 13187 1355
mp 584 13188 1355
mp 13148 13171 13189
intro 13190
intro 13191
gen 13192
gen 13193
mp 592 13143 13194
intro 13195
imp 4944 89
= 112 2999
imp 13198 89
imp 2935 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
s 11509
= 7 13205
imp 13206 89
all 13207
imp 13208 89
* 1 13205
+ 13210 5
= 112 13211
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 13209 13216
imp 13217 89
imp 13218 89
all 13219
imp 5474 89
all 13221
imp 13222 89
all 13223
spec 463 5 1355
spec 13224 1 13225
spec 461 112 13226
= 127 4304
imp 13228 89
imp 5078 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
spec 13232 1 1355
= 127 372
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 370 13240
imp 13241 89
= 384 307
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
imp 305 13247
imp 13248 89
= 384 1094
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
imp 1093 13254
imp 13255 89
imp 13249 13256
imp 1167 13257
all 13258
all 13259
= 169 1172
imp 13261 89
all 13262
imp 13263 89
+ 1177 17
= 127 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13264 13270
imp 13271 89
imp 13272 89
imp 13260 13273
imp 13274 89
imp 13275 89
imp 13242 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
spec 2933 17 1355
= 364 2752
imp 13283 89
all 13284
imp 13285 89
+ 5542 51
= 112 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13286 13292
imp 13293 89
* 388 127
s 13295
= 525 13296
imp 13297 89
all 13298
imp 13299 89
* 1 13296
+ 13301 523
= 247 13302
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 13300 13307
imp 13308 89
imp 1010 13309
imp 521 13310
all 13311
all 13312
imp 13313 13219
imp 13314 89
imp 13315 89
imp 13294 13316
imp 13317 89
spec 13279 5 1355
mp 13294 1355 1355
= 408 2379
imp 13321 89
all 13322
imp 13323 89
* 5581 247
s 13325
= 1089 13326
imp 13327 89
all 13328
imp 13329 89
* 1 13326
+ 13331 1087
= 384 13332
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 13330 13337
imp 13338 89
imp 6287 13339
imp 13324 13340
* 388 384
s 13342
= 2908 13343
imp 13344 89
all 13345
imp 13346 89
* 1 13343
+ 13348 2906
= 470 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 13347 13354
imp 13355 89
imp 885 13356
imp 3056 13357
all 13358
spec 13359 5 1355
spec 13341 1 13360
= 1830 1270
imp 13362 89
all 13363
imp 13364 89
imp 6535 2481
imp 6819 13366
spec 2746 384 2748
spec 13367 465 13368
mp 521 13369 1355
spec 102 384 1355
mp 13365 13370 13371
mp 4258 13361 13372
mp 1010 13373 1355
intro 13374
intro 13375
gen 13376
gen 13377
mp 13313 1355 13378
mp 13218 13379 1355
intro 13380
mp 13315 13320 13381
intro 13382
mp 13318 13319 13383
intro 13384
mp 13281 13282 13385
intro 13386
mp 2935 1355 13387
* 4262 17
s 13389
= 387 13390
imp 13391 89
all 13392
imp 13393 89
* 1 13390
+ 13395 385
= 112 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 13394 13401
imp 13402 89
= 217 13390
imp 13404 89
all 13405
imp 13406 89
+ 13395 127
= 112 13408
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 13407 13413
imp 13414 89
* 3017 112
s 13416
= 1322 13417
imp 13418 89
all 13419
imp 13420 89
* 1 13417
+ 13422 247
= 127 13423
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 13421 13428
imp 13429 89
= 7 13417
imp 13431 89
all 13432
imp 13433 89
+ 13422 5
= 127 13435
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13434 13440
imp 13441 89
imp 13442 5089
imp 13430 13443
* 3063 127
s 13445
= 169 13446
imp 13447 89
all 13448
imp 13449 89
* 1 13446
+ 13451 17
= 247 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13450 13457
imp 13458 89
= 7 13446
imp 13460 89
all 13461
imp 13462 89
+ 13451 5
= 247 13464
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 13463 13469
imp 13470 89
imp 13471 104
imp 13459 13472
all 13473
imp 6287 104
imp 6275 13475
all 13476
all 13477
= 470 336
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 334 13483
imp 13484 89
= 470 348
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 347 13490
imp 13491 89
imp 13492 104
imp 13485 13493
all 13494
all 13495
all 13496
spec 361 17 1355
spec 13497 5 13498
spec 13478 216 13499
spec 13474 112 13500
spec 13444 2999 13501
mp 13415 13502 1355
= 1322 248
imp 13504 89
all 13505
imp 13506 89
= 1401 465
imp 13508 89
all 13509
imp 13510 89
* 465 112
s 13512
= 7 13513
imp 13514 89
all 13515
imp 13516 89
* 1 13513
+ 13518 5
= 127 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13517 13524
imp 13525 89
= 473 13417
imp 13527 89
all 13528
imp 13529 89
+ 13422 471
= 127 13531
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 13530 13536
imp 13537 89
imp 13526 13538
imp 13511 13539
imp 4258 13310
all 13541
spec 13542 127 1355
spec 13540 1 13543
spec 92 216 1355
mp 13507 13544 13545
mp 13218 13546 1355
mp 13403 13503 13547
mp 13198 13388 13548
intro 13549
mp 13201 13235 13550
intro 13551
mp 13234 1355 13552
intro 13553
gen 13554
mp 13220 13227 13555
intro 13556
dne 13557
intro 13558
mp 505 1355 1355
intro 13560
intro 13561
mp 507 1355 13562
intro 13563
dne 13564
mp 505 13559 13565
intro 13566
mp 489 1355 1355
intro 13568
intro 13569
mp 507 1355 13570
intro 13571
dne 13572
mp 489 13567 13573
intro 13574
mp 508 1355 1355
intro 13576
intro 13577
mp 510 1355 13578
intro 13579
dne 13580
mp 508 13575 13581
intro 13582
mp 510 1355 6177
intro 13584
dne 13585
mp 379 13583 13586
intro 13587
mp 511 13588 1355
mp 13204 1355 13589
intro 13590
gen 13591
mp 513 1355 13592
intro 13593
dne 13594
mp 13197 1355 13595
intro 13596
gen 13597
mp 516 1355 13598
intro 13599
dne 13600
intro 13601
gen 13602
gen 13603
gen 13604
mp 580 13196 13605
intro 13606
imp 323 89
all 13608
+ 829 5
= 13610 17
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 347 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
* 193 5
spec 452 13621 1355
spec 13620 17 13622
imp 355 89
all 13624
imp 13625 89
spec 13624 1 1355
= 13610 247
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 347 13632
imp 13633 89
imp 13634 355
* 755 1
+ 13636 5
= 13637 384
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 5345 13642
imp 13643 89
imp 13644 5354
all 13645
= 316 470
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 305 13651
imp 13652 89
= 470 307
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 305 13658
imp 13659 89
imp 13653 13660
all 13661
all 13662
spec 457 112 1355
spec 13663 17 13664
spec 13646 5 13665
spec 13635 1 13666
mp 323 13667 1355
mp 314 13627 13668
intro 13669
mp 13626 1355 13670
intro 13671
gen 13672
mp 13609 13623 13673
intro 13674
dne 13675
gen 13676
gen 13677
gen 13678
mp 464 13607 13679
intro 13680
mp 305 1355 1355
intro 13682
intro 13683
mp 322 1355 13684
intro 13685
dne 13686
mp 305 1355 13687
mp 320 1355 1355
intro 13689
intro 13690
mp 322 1355 13691
intro 13692
dne 13693
spec 338 1 1355
= 247 1
+ 7744 17
= 13697 42
= 829 335
spec 66 301 1355
spec 13699 1 13700
refl 316
law 13702
subst 13698 315 306 13701 13703
= 1 13697
subst 13705 316 127 1355 13703
subst 13696 316 307 13704 13706
mp 308 13695 13707
intro 13708
mp 340 1355 13709
intro 13710
gen 13711
mp 319 13694 13712
intro 13713
dne 13714
mp 311 13688 13715
intro 13716
intro 13717
gen 13718
gen 13719
gen 13720
gen 13721
mp 458 13681 13722
intro 13723
= 286 168
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 285 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 451 13734
all 13735
= 7 168
imp 13737 89
all 13738
imp 13739 89
+ 11641 5
= 13741 0
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 13740 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
ind 451
+ 58 0
= 13753 0
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 440 13758
imp 13759 89
spec 13749 0 1355
* 193 0
+ 13762 0
= 13763 0
spec 13755 0 1355
* 6 0
+ 13766 0
= 13767 1
mul0 193
law 13769
add0 13762
law 13771
subst 13768 13762 0 13770 13772
mp 13764 13765 13773
intro 13774
mp 13757 12474 13775
intro 13776
mp 13760 13761 13777
intro 13778
mp 13751 13752 13779
+ 256 5
= 13781 268
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 9955 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
mp 445 1355 1355
intro 13792
intro 13793
mp 447 1355 13794
intro 13795
dne 13796
+ 11048 5
= 13798 216
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 10042 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
= 6 268
imp 13809 89
= 5576 216
imp 13811 89
all 13812
imp 13813 89
+ 256 168
= 13815 268
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13814 13820
imp 13821 89
spec 13806 6 1355
imp 2778 89
= 5582 5
imp 13825 89
all 13826
imp 13827 89
imp 13824 13828
imp 2481 13829
spec 210 6 1355
spec 13830 268 13831
mp 6978 13832 1355
mp 13810 13833 1355
mp 13814 1355 13834
+ 273 6
= 13836 168
spec 13817 1 1355
+ 253 168
= 13839 1
s 286
+ 253 17
s 13842
= 13843 193
refl 13841
law 13845
subst 13844 286 17 1355 13846
addS 273 5
law 13848
subst 13840 13841 168 13847 13849
mp 13837 13838 13850
intro 13851
mp 13819 13835 13852
intro 13853
mp 13822 13823 13854
intro 13855
mp 13808 1355 13856
intro 13857
+ 256 0
= 13859 268
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 7868 13864
imp 13865 89
spec 13806 0 1355
spec 440 112 1355
mp 7868 1355 13868
* 268 193
+ 13870 0
= 13871 168
spec 13861 193 1355
* 216 6
+ 13874 0
= 13875 1
+ 273 268
+ 253 216
= 13878 1
+ 64 1
+ 64 168
= 13880 13881
= 1 216
subst 12548 6 268 1355 12708
refl 268
law 13885
subst 13883 268 6 13884 13886
+ 58 6
refl 13888
law 13889
subst 13882 6 268 13887 13890
subst 13879 13836 168 13850 13891
mulS 268 1
law 13893
add0 13870
law 13895
subst 13876 13870 13877 13894 13896
subst 13876 13877 168 13892 13897
mp 13872 13873 13898
intro 13899
mp 13863 13869 13900
intro 13901
mp 13866 13867 13902
intro 13903
mp 13808 1355 13904
intro 13905
mp 13810 13858 13906
intro 13907
dne 13908
mp 13808 1355 13909
intro 13910
gen 13911
mp 444 13797 13912
intro 13913
dne 13914
intro 13915
mp 285 1355 1355
intro 13917
intro 13918
mp 447 1355 13919
intro 13920
dne 13921
mp 285 13916 13922
mp 13791 1355 13923
intro 13924
gen 13925
mp 450 1355 13926
intro 13927
dne 13928
intro 13929
gen 13930
mp 13736 13780 13931
gen 13932
mp 453 13724 13933
intro 13934
imp 97 440
spec 175 0 1355
spec 13936 1 13937
mp 97 13938 9937
gen 13939
mp 441 13935 13940
intro 13941
= 5 51
= 17 51
= 217 2752
imp 13945 89
all 13946
imp 13947 89
+ 5542 127
= 112 13949
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 13948 13954
imp 13955 89
= 112 1
imp 5550 13957
imp 13956 13958
= 169 2763
imp 13960 89
all 13961
imp 13962 89
+ 5508 17
= 127 13964
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 13963 13969
imp 13970 89
= 7 2763
imp 13972 89
all 13973
imp 13974 89
+ 5508 5
= 127 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 13975 13981
imp 13982 89
imp 13983 104
imp 13971 13984
all 13985
= 384 336
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 334 13991
imp 13992 89
= 384 348
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
imp 347 13998
imp 13999 89
imp 14000 104
imp 13993 14001
all 14002
all 14003
all 14004
spec 361 5 1355
spec 14005 1 14006
spec 359 0 14007
spec 13986 17 14008
spec 13959 51 14009
mp 420 14010 1355
mp 379 14011 1355
intro 14012
mp 420 1355 1355
intro 14014
intro 14015
mp 422 1355 14016
intro 14017
dne 14018
mp 420 14013 14019
intro 14020
mp 407 1355 1355
intro 14022
intro 14023
mp 422 1355 14024
intro 14025
dne 14026
mp 407 14021 14027
intro 14028
mp 423 1355 1355
intro 14030
intro 14031
mp 425 1355 14032
intro 14033
dne 14034
mp 423 14029 14035
intro 14036
mp 425 1355 6177
intro 14038
dne 14039
mp 379 14037 14040
intro 14041
mp 426 14042 1355
mp 13944 1355 14043
intro 14044
gen 14045
mp 428 1355 14046
intro 14047
dne 14048
mp 13943 1355 14049
intro 14050
gen 14051
mp 431 1355 14052
intro 14053
dne 14054
intro 14055
gen 14056
gen 14057
mp 436 13942 14058
intro 14059
+ 829 17
= 14061 247
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 334 14066
imp 14067 89
+ 7921 112
= 14069 384
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 7725 14074
imp 14075 89
= 7 7078
imp 14077 89
all 14078
imp 14079 89
+ 7921 5
= 14081 384
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 14080 14086
imp 14087 89
imp 14088 4914
imp 14076 14089
+ 7933 17
= 14091 470
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 7113 14096
imp 14097 89
= 7 7109
imp 14099 89
all 14100
imp 14101 89
+ 7933 5
= 14103 470
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 14102 14108
imp 14109 89
imp 14110 104
imp 14098 14111
all 14112
= 274 522
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 272 14118
imp 14119 89
= 286 522
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 285 14125
imp 14126 89
imp 14127 104
imp 14120 14128
all 14129
all 14130
spec 298 127 1355
spec 14131 300 14132
spec 14113 5 14133
spec 14090 1 14134
+ 7083 5
= 384 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14080 14141
imp 14142 89
imp 14143 14088
+ 7955 5
= 14145 470
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 876 14150
imp 14151 89
imp 885 14152
all 14153
= 522 307
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 305 14159
imp 14160 89
= 316 522
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 305 14166
imp 14167 89
imp 14161 14168
all 14169
all 14170
spec 327 127 1355
spec 14171 112 14172
spec 14154 17 14173
spec 14144 5 14174
mp 343 14175 1355
mp 14068 14135 14176
spec 14144 1 14174
mp 355 14178 1355
mp 13634 14177 14179
intro 14180
intro 14181
gen 14182
gen 14183
gen 14184
gen 14185
gen 14186
mp 362 14060 14187
intro 14188
mp 313 1355 13684
intro 14190
dne 14191
mp 305 1355 14192
spec 14063 1 1355
= 13697 1
subst 14195 307 127 7664 13704
mp 317 14194 14196
intro 14197
mp 14065 1355 14198
intro 14199
gen 14200
mp 310 7654 14201
intro 14202
dne 14203
mp 320 14193 14204
intro 14205
intro 14206
gen 14207
gen 14208
gen 14209
gen 14210
mp 328 14189 14211
intro 14212
imp 258 89
all 14214
= 254 13842
= 8302 4531
= 127 112
imp 14217 14218
= 4511 13
= 247 5
imp 14220 14221
all 14222
spec 46 112 1355
spec 14223 17 14224
spec 14219 253 14225
+ 11509 127
= 14227 1
= 384 1
+ 11048 112
+ 11509 112
= 14230 14231
imp 697 4914
imp 121 14233
spec 214 5 1355
spec 14234 1 14235
= 408 248
imp 14237 89
all 14238
imp 14239 89
= 217 465
imp 14241 89
all 14242
imp 14243 89
+ 542 112
= 14245 384
+ 11048 127
= 14247 384
imp 14248 204
imp 14246 14249
imp 14244 14250
= 1322 1270
imp 14252 89
all 14253
imp 14254 89
+ 1171 127
= 14256 470
* 465 1
+ 14258 247
= 14259 470
imp 14260 204
imp 14257 14261
imp 14255 14262
all 14263
= 1401 2379
imp 14265 89
all 14266
imp 14267 89
+ 1271 247
= 14269 522
* 1270 1
+ 14271 17
= 14272 522
imp 14273 204
imp 14270 14274
imp 14268 14275
all 14276
all 14277
= 217 2426
imp 14279 89
all 14280
imp 14281 89
+ 2380 112
= 14283 986
* 2379 1
+ 14285 17
= 14286 986
imp 14287 204
imp 14284 14288
imp 14282 14289
all 14290
all 14291
all 14292
= 254 1299
= 257 1299
imp 14295 204
imp 14294 14296
imp 252 14297
all 14298
all 14299
all 14300
all 14301
spec 266 247 1355
spec 14302 127 14303
spec 14293 17 14304
spec 14278 112 14305
spec 14264 1 14306
spec 14251 5 14307
mp 14240 14308 1355
mp 258 14309 1355
mp 255 14310 1355
mp 108 14236 14311
= 1322 465
imp 14313 89
all 14314
imp 14315 89
= 14227 384
= 14230 384
imp 14318 697
imp 14317 14319
imp 14316 14320
= 1401 1270
imp 14322 89
all 14323
imp 14324 89
+ 1171 247
= 14326 470
+ 14258 127
= 14328 470
imp 14329 204
imp 14327 14330
imp 14325 14331
all 14332
= 1460 2379
imp 14334 89
all 14335
imp 14336 89
+ 1271 384
= 14338 522
imp 14339 14274
imp 14337 14340
all 14341
all 14342
spec 14293 112 14304
spec 14343 17 14344
spec 14333 5 14345
spec 14321 1 14346
mp 252 14347 1355
mp 255 14348 1355
mp 258 14349 1355
mp 204 14312 14350
subst 4419 5 1 14351 4421
subst 3524 1 5 14352 3526
refl 13842
law 14354
subst 14232 5 1 14353 14355
= 1 14245
refl 257
law 14358
subst 14357 257 247 1355 14359
subst 14229 257 13842 14356 14360
subst 14228 247 13842 14361 1355
mp 14216 14226 14362
mp 5088 1355 14363
intro 14364
gen 14365
mp 14215 1355 14366
intro 14367
dne 14368
mp 37 1355 14369
intro 14370
gen 14371
mp 277 1355 14372
intro 14373
dne 14374
intro 14375
mp 290 1355 1355
intro 14377
intro 14378
mp 292 1355 14379
intro 14380
dne 14381
mp 290 14376 14382
intro 14383
mp 292 1355 13919
intro 14385
dne 14386
mp 285 14384 14387
intro 14388
mp 293 14389 1355
intro 14390
mp 278 1355 1355
intro 14392
intro 14393
mp 280 1355 14394
intro 14395
dne 14396
mp 278 14391 14397
intro 14398
mp 272 1355 1355
intro 14400
intro 14401
mp 280 1355 14402
intro 14403
dne 14404
mp 272 14399 14405
intro 14406
mp 281 14407 1355
intro 14408
intro 14409
gen 14410
gen 14411
gen 14412
gen 14413
mp 299 14213 14414
intro 14415
s 14227
+ 14417 1
= 14418 14227
imp 14419 89
all 14420
imp 14421 89
spec 181 254 1355
+ 14245 1
= 14424 14227
imp 14425 89
all 14426
imp 14427 89
= 14418 14245
imp 14429 89
all 14430
imp 14431 89
+ 13512 247
s 14433
+ 14434 1
* 465 17
+ 14436 127
= 14435 14437
imp 14438 89
all 14439
imp 14440 89
+ 14437 1
= 14442 5
imp 14443 89
all 14444
imp 14445 89
= 14435 5
imp 14447 89
all 14448
imp 14449 89
imp 14446 14450
imp 14441 14451
* 1270 127
+ 14453 384
s 14454
+ 14455 1
= 14456 17
imp 14457 89
all 14458
imp 14459 89
= 14456 5
imp 14461 89
all 14462
imp 14463 89
imp 108 14464
imp 14460 14465
all 14466
s 254
spec 125 14468 1355
spec 14467 257 14469
spec 14452 254 14470
+ 11509 248
+ 14472 1
= 14473 14245
imp 14474 89
all 14475
imp 14476 89
= 14418 14472
imp 14478 89
all 14479
imp 14480 89
+ 13512 465
= 14435 14482
imp 14483 89
all 14484
imp 14485 89
+ 14482 1
= 14487 5
imp 14488 89
all 14489
imp 14490 89
imp 14491 14450
imp 14486 14492
spec 14467 13878 14469
spec 14493 257 14494
+ 11509 216
+ 14496 1
= 14497 14472
imp 14498 89
all 14499
imp 14500 89
= 14418 14496
imp 14502 89
all 14503
imp 14504 89
+ 13512 248
= 14435 14506
imp 14507 89
all 14508
imp 14509 89
+ 14506 1
= 14511 5
imp 14512 89
all 14513
imp 14514 89
imp 14515 14450
imp 14510 14516
+ 253 268
spec 14467 14518 14469
spec 14517 13878 14519
= 14468 14518
= 14417 1
imp 14522 14450
spec 110 14468 1355
spec 14523 14518 14524
= 1 14496
addS 253 112
law 14527
refl 14518
law 14529
subst 14526 14518 14468 14528 14530
mp 14521 14525 14531
mp 14505 14520 14532
+ 11509 1
= 14534 11509
imp 14535 89
all 14536
imp 14537 89
+ 13512 1
= 14539 13512
imp 14540 89
all 14541
imp 14542 89
+ 13512 5
= 14511 14544
imp 14545 89
all 14546
imp 14547 89
imp 1502 14548
imp 14543 14549
+ 14453 1
= 14551 14453
imp 14552 89
all 14553
imp 14554 89
+ 14453 17
+ 14556 1
+ 14453 5
= 14557 14558
imp 14559 89
all 14560
imp 14561 89
imp 108 14562
imp 14555 14563
all 14564
+ 6039 1
= 14566 112
imp 14567 89
all 14568
imp 14569 89
+ 6039 17
+ 14571 1
= 14572 135
imp 14573 89
all 14574
imp 14575 89
imp 108 14576
imp 14570 14577
all 14578
all 14579
spec 144 253 1355
spec 14580 253 14581
spec 14565 268 14582
spec 14550 216 14583
spec 92 253 1355
mp 14538 14584 14585
mp 252 14586 1355
mp 14501 14533 14587
mp 14481 14495 14588
+ 542 1
= 14590 14245
imp 14591 89
all 14592
imp 14593 89
= 14473 542
imp 14595 89
all 14596
imp 14597 89
= 14487 14436
imp 14599 89
all 14600
imp 14601 89
+ 14436 1
= 14603 5
imp 14604 89
all 14605
imp 14606 89
imp 14607 14491
imp 14602 14608
+ 14453 1270
+ 14610 1
= 14611 17
imp 14612 89
all 14613
imp 14614 89
= 14611 5
imp 14616 89
all 14617
imp 14618 89
imp 108 14619
imp 14615 14620
all 14621
spec 125 13878 1355
spec 14622 256 14623
spec 14609 257 14624
* 248 168
+ 14626 1
= 14627 542
imp 14628 89
all 14629
imp 14630 89
= 14473 14626
imp 14632 89
all 14633
imp 14634 89
* 465 268
= 14487 14636
imp 14637 89
all 14638
imp 14639 89
+ 14636 1
= 14641 5
imp 14642 89
all 14643
imp 14644 89
imp 14645 14491
imp 14640 14646
spec 14622 13874 14623
spec 14647 256 14648
= 13878 13874
= 14472 1
imp 14651 14491
spec 110 13878 1355
spec 14652 13874 14653
= 1 14626
mulS 216 5
law 14656
refl 13874
law 14658
subst 14655 13874 13878 14657 14659
mp 14650 14654 14660
mp 14635 14649 14661
= 14641 1171
imp 14663 89
all 14664
imp 14665 89
imp 2481 14666
imp 13511 14667
= 1460 1270
imp 14669 89
all 14670
imp 14671 89
* 1270 17
+ 14673 1
= 14674 1271
imp 14675 89
all 14676
imp 14677 89
imp 108 14678
imp 14672 14679
all 14680
= 2486 112
imp 14682 89
all 14683
imp 14684 89
* 2379 17
+ 14686 1
= 14687 148
imp 14688 89
all 14689
imp 14690 89
imp 108 14691
imp 14685 14692
all 14693
all 14694
spec 157 216 1355
spec 14695 216 14696
spec 14681 6 14697
spec 14668 1 14698
mp 13507 14699 13545
mp 186 14700 1355
mp 14631 14662 14701
mp 14598 14625 14702
= 257 257
spec 14592 17 1355
mp 14704 14705 14359
intro 14706
mp 14594 14703 14707
mp 14477 14589 14708
mp 14432 14471 14709
= 257 254
= 14245 1
imp 14712 14446
spec 110 257 1355
spec 14713 254 14714
= 1 14227
refl 254
law 14717
subst 14716 254 247 1355 14718
subst 14712 247 254 14719 1355
mp 14711 14715 14720
mp 14428 14710 14721
mp 14422 14423 14722
intro 14723
imp 204 89
spec 245 1 1355
spec 244 5 14726
mp 14725 14727 1355
mp 186 14724 14728
intro 14729
dne 14730
intro 14731
intro 14732
intro 14733
gen 14734
gen 14735
gen 14736
gen 14737
gen 14738
gen 14739
mp 267 14416 14740
intro 14741
imp 3524 89
spec 209 5 10164
imp 705 697
spec 206 5 1355
spec 14745 1 14746
mp 200 14747 1355
mp 204 14744 14748
spec 13031 1 13032
subst 3524 1 5 1355 3526
mp 104 14750 14751
mp 108 1355 14752
intro 14753
mp 14743 14749 14754
intro 14755
gen 14756
gen 14757
mp 246 14742 14758
intro 14759
+ 10975 1
= 14761 148
imp 14762 89
all 14763
imp 14764 89
= 228 10975
imp 14766 89
all 14767
imp 14768 89
= 1127 6615
imp 14770 89
all 14771
imp 14772 89
+ 6615 1
= 14774 5
imp 14775 89
all 14776
imp 14777 89
= 1127 5
imp 14779 89
all 14780
imp 14781 89
imp 14778 14782
imp 14773 14783
= 4347 17
imp 14785 89
all 14786
imp 14787 89
= 4347 5
imp 14789 89
all 14790
imp 14791 89
imp 108 14792
imp 14788 14793
all 14794
spec 125 10278 1355
spec 14795 1323 14796
spec 14784 70 14797
+ 146 51
+ 14799 1
= 14800 10975
imp 14801 89
all 14802
imp 14803 89
= 228 14799
imp 14805 89
all 14806
imp 14807 89
+ 1125 51
= 1127 14809
imp 14810 89
all 14811
imp 14812 89
+ 14809 1
= 14814 5
imp 14815 89
all 14816
imp 14817 89
imp 14818 14782
imp 14813 14819
+ 148 51
spec 14795 14821 14796
spec 14820 1323 14822
= 10278 14821
= 227 1
imp 14825 14782
spec 110 10278 1355
spec 14826 14821 14827
= 1 14799
= 14799 1
spec 11166 51 11167
= 14799 2646
refl 14821
law 14833
subst 14832 148 8958 9691 14834
subst 14830 10501 10298 14831 14835
subst 14829 14821 10298 14836 14834
+ 5380 51
= 1 14838
= 14838 1
+ 5380 0
s 14841
= 14842 193
add0 8958
law 14844
refl 10507
law 14846
subst 14843 10506 8958 14845 14847
addS 8958 0
law 14849
subst 14840 10507 12845 14848 14850
refl 10501
law 14852
subst 14839 10501 12845 14851 14853
= 227 193
refl 10278
law 14856
subst 14855 148 8958 9691 14857
subst 14825 12845 10501 14854 14858
subst 14825 10501 10298 14831 14859
subst 14825 10298 14821 14837 14860
mp 14824 14828 14861
mp 14808 14823 14862
+ 146 17
+ 14864 1
= 14865 10975
imp 14866 89
all 14867
imp 14868 89
= 14800 14864
imp 14870 89
all 14871
imp 14872 89
+ 1125 112
= 14814 14874
imp 14875 89
all 14876
imp 14877 89
+ 14874 1
= 14879 5
imp 14880 89
all 14881
imp 14882 89
imp 14883 14818
imp 14878 14884
+ 4345 51
+ 14886 1
= 14887 17
imp 14888 89
all 14889
imp 14890 89
= 14887 5
imp 14892 89
all 14893
imp 14894 89
imp 108 14895
imp 14891 14896
all 14897
+ 148 5
spec 125 14821 1355
spec 14898 14899 14900
spec 14885 1323 14901
= 147 146
imp 14903 89
all 14904
imp 14905 89
+ 1125 1
= 14907 1125
imp 14908 89
all 14909
imp 14910 89
+ 1125 5
= 14814 14912
imp 14913 89
all 14914
imp 14915 89
imp 584 14916
imp 14911 14917
+ 4345 1
= 14919 4345
imp 14920 89
all 14921
imp 14922 89
+ 4345 17
+ 14924 1
+ 4345 5
= 14925 14926
imp 14927 89
all 14928
imp 14929 89
imp 108 14930
imp 14923 14931
all 14932
* 470 247
+ 14934 1
= 14935 112
imp 14936 89
all 14937
imp 14938 89
+ 14934 17
+ 14940 1
= 14941 135
imp 14942 89
all 14943
imp 14944 89
imp 108 14945
imp 14939 14946
all 14947
all 14948
spec 144 148 1355
spec 14949 148 14950
spec 14933 51 14951
spec 14918 5 14952
spec 92 148 1355
mp 14906 14953 14954
mp 226 14955 1355
mp 14873 14902 14956
= 14899 1323
= 14864 1
imp 14959 14883
spec 110 14899 1355
spec 14960 1323 14961
= 1 10975
subst 14963 1323 11298 11448 11446
+ 8958 5
spec 11166 5 11167
= 14864 42
refl 14899
law 14968
subst 14967 148 8958 9691 14969
subst 14959 14965 11298 14966 14970
subst 14959 11298 1323 14964 14971
mp 14958 14962 14972
mp 14869 14957 14973
mp 14804 14863 14974
mp 14769 14798 14975
= 14774 2855
imp 14977 89
all 14978
imp 14979 89
imp 121 14980
imp 3052 14981
= 14603 4448
imp 14983 89
all 14984
imp 14985 89
imp 108 14986
imp 2410 14987
all 14988
= 14674 148
imp 14990 89
all 14991
imp 14992 89
imp 108 14993
imp 3187 14994
all 14995
all 14996
spec 157 268 1355
spec 14997 17 14998
spec 14989 5 14999
spec 14982 1 15000
mp 221 15001 1355
mp 108 15002 1355
mp 14765 14976 15003
intro 15004
intro 15005
intro 15006
gen 15007
gen 15008
gen 15009
gen 15010
mp 239 14760 15011
intro 15012
spec 2746 1 2748
spec 9931 5 15014
spec 5861 1 5862
mp 108 15016 1355
mp 187 15017 1355
mp 186 15015 15018
mp 204 15019 1355
mp 7015 7016 15020
intro 15021
dne 15022
intro 15023
intro 15024
gen 15025
gen 15026
mp 215 15013 15027
intro 15028
mp 192 12418 1355
spec 219 1 1355
+ 216 5
= 15032 1
= 1 133
refl 135
law 15035
subst 15034 135 17 1355 15036
subst 5092 17 135 15037 5100
= 15032 128
+ 51 4531
+ 112 193
+ 127 6
= 1 15042
= 15042 1
+ 127 2091
= 15045 1
+ 51 4583
= 15047 222
spec 8736 1 8737
refl 4562
law 15050
subst 15048 113 4531 15049 15051
+ 127 222
+ 51 128
= 15053 15054
spec 8748 51 8749
spec 15055 1 15056
subst 15046 4562 15040 15052 15057
= 15042 128
refl 15041
law 15060
subst 15059 193 222 10920 15061
subst 15044 4561 15040 15058 15062
subst 15043 15041 15040 15063 15061
+ 4505 1
+ 4559 5
= 15066 1
+ 4559 1
= 15068 15054
spec 2095 112 2096
spec 15069 1 15070
subst 15067 4562 15040 15052 15071
= 15032 13
refl 408
law 15074
subst 15073 268 4505 9337 15075
subst 15033 15065 15040 15072 15076
subst 15033 15040 15041 15064 15077
subst 15039 193 5 11658 15078
subst 15033 135 17 15038 15079
mp 1356 15031 15080
intro 15081
mp 221 1355 15082
intro 15083
gen 15084
mp 196 15030 15085
intro 15086
dne 15087
mp 1359 1355 15088
intro 15089
= 112 113
subst 15091 0 1 3527 4229
subst 13957 25 5 1355 15092
mp 37 1355 15093
intro 15094
dne 15095
mp 1359 1355 15096
intro 15097
mp 192 15090 15098
intro 15099
dne 15100
mp 1359 1355 15101
intro 15102
gen 15103
mp 107 1355 15104
intro 15105
dne 15106
intro 15107
intro 15108
gen 15109
gen 15110
mp 211 15029 15111
intro 15112
imp 186 89
= 8 168
imp 15115 89
all 15116
imp 15117 89
imp 15114 15118
all 15119
imp 206 15120
all 15121
imp 97 89
imp 15123 12447
all 15124
ind 206
mp 97 1355 9937
intro 15127
dne 15128
intro 15129
gen 15130
mp 15125 15126 15131
= 25 268
imp 15133 89
all 15134
imp 15135 89
spec 175 1 1355
spec 174 17 15137
imp 12505 742
spec 15139 1 1355
= 217 6
imp 15141 89
all 15142
imp 15143 89
imp 918 15144
spec 175 17 1355
spec 15145 1 15146
mp 121 15147 1355
subst 2743 193 5 11658 15148
mp 1359 1355 15149
intro 15150
mp 705 15140 15151
mp 697 15138 15152
subst 12501 193 5 11658 15153
mp 15136 1355 15154
intro 15155
gen 15156
mp 196 15030 15157
intro 15158
dne 15159
mp 15118 1355 15160
intro 15161
spec 97 6 1355
subst 12430 0 1 3527 15163
mp 15118 1355 15164
intro 15165
mp 192 15162 15166
intro 15167
dne 15168
intro 15169
gen 15170
intro 15171
gen 15172
mp 15122 15132 15173
mp 207 15113 15174
intro 15175
= 193 0
imp 15177 89
= 6 193
imp 15179 89
all 15180
imp 15181 89
imp 15178 15182
imp 198 15183
all 15184
= 0 0
imp 15186 89
= 0 193
imp 15188 89
all 15189
imp 15190 89
imp 15187 15191
ind 198
mp 15186 1355 12967
intro 15194
dne 15195
intro 15196
mp 15192 15193 15197
= 193 193
spec 15180 1 1355
refl 193
law 15201
mp 15199 15200 15202
intro 15203
intro 15204
intro 15205
gen 15206
mp 15185 15198 15207
mp 199 15176 15208
intro 15209
mp 186 15015 1355
spec 110 1 1355
spec 109 5 15212
subst 4419 5 1 1355 4421
mp 3524 15213 15214
mp 204 15211 15215
mp 7015 7016 15216
intro 15217
intro 15218
gen 15219
gen 15220
mp 190 15210 15221
intro 15222
nz 1
law 15224
+ 5 193
= 15226 2791
+ 1 6
= 15228 10906
= 6 0
imp 15229 15230
+ 1 168
= 15232 13
= 168 5
imp 15233 15234
all 15235
spec 46 193 1355
spec 15236 0 15237
spec 15231 5 15238
+ 17 6
= 15240 1
= 1 2793
refl 2791
law 15243
subst 15242 2791 5 2797 15244
subst 10877 5 2791 15245 1355
+ 17 2091
= 15247 1
+ 17 222
= 15249 10886
spec 8590 51 8591
spec 15250 1 15251
subst 15248 2093 10874 10884 15252
= 15240 25
refl 15226
law 15255
subst 15254 193 222 10920 15256
subst 15241 9790 10874 15253 15257
subst 15241 10874 7 10896 15258
subst 15241 7 2791 15246 15259
mp 15227 15239 15260
mp 15177 15225 15261
mp 89 1355 15262
intro 15263
gen 15264
mp 179 1355 15265
intro 15266
dne 15267
intro 15268
gen 15269
mp 182 15223 15270
intro 15271
spec 12718 1 1355
+ 268 5
= 15274 193
= 1 135
refl 25
law 15277
subst 15276 25 5 1355 15278
subst 4419 5 25 15279 4421
= 15274 1
+ 51 42
s 25
s 135
= 1 15284
= 15284 1
+ 42 51
+ 5 112
+ 15288 51
= 15289 1
+ 1 4503
spec 9791 17 9793
+ 1 2788
+ 5 4535
= 15294 8
refl 15293
law 15296
subst 15295 2788 4503 4534 15297
+ 15288 1
= 15299 8588
spec 22 17 8298
spec 15300 51 15301
subst 15290 15293 15291 15298 15302
subst 15290 15291 15282 15292 15303
s 42
= 1 15289
+ 42 0
s 15307
+ 15288 0
s 15309
= 15310 193
add0 42
law 15312
refl 15308
law 15314
subst 15311 15307 42 15313 15315
addS 42 0
law 15317
subst 15290 15308 15305 15316 15318
refl 15287
law 15320
subst 15306 15287 15305 15319 15321
= 15284 193
spec 4532 1 4533
refl 15283
law 15325
subst 15323 25 42 15324 15326
subst 15286 15305 15287 15322 15327
subst 15286 15287 15282 15304 15328
subst 15285 15283 15282 15329 15326
+ 4505 5
= 15331 1
+ 51 135
= 15333 222
refl 10886
law 15335
subst 15334 25 42 15324 15336
= 15065 4562
spec 2095 17 2096
spec 15338 1 15339
subst 15332 10886 15282 15337 15340
= 15274 13
refl 169
law 15343
subst 15342 168 4503 4549 15344
subst 15281 10885 15282 15341 15345
subst 15281 15282 15283 15330 15346
subst 15275 25 5 15280 15347
mp 170 15273 15348
intro 15349
mp 12720 1355 15350
intro 15351
gen 15352
mp 107 1355 15353
intro 15354
dne 15355
intro 15356
gen 15357
gen 15358
mp 176 15272 15359
intro 15360
spec 130 1 1355
+ 113 5
= 15363 18
= 4584 113
= 4583 112
imp 15365 15366
= 6443 8
= 6442 5
imp 15368 15369
all 15370
spec 40 113 1355
spec 15371 17 15372
spec 15367 5 15373
+ 4583 17
= 15375 1
+ 1 15288
+ 133 5
= 1 15378
= 15378 1
+ 4498 5
= 15381 1
+ 5 4531
spec 32 112 8606
+ 17 4583
= 15385 25
refl 8588
law 15387
subst 15386 113 4531 15049 15388
+ 4498 1
+ 17 128
= 15390 15391
spec 8255 112 8256
spec 15392 1 15393
subst 15382 8588 15383 15389 15394
subst 15382 15383 15377 15384 15395
= 15378 13
spec 8736 5 8737
refl 159
law 15399
subst 15397 135 15288 15398 15400
subst 15380 15299 15377 15396 15401
subst 15379 159 15377 15402 15400
+ 4531 5
+ 5 127
+ 15405 17
= 15406 1
+ 1 135
+ 5 133
= 15409 8
refl 15408
law 15411
subst 15410 135 15288 15398 15412
+ 15405 1
= 15414 4565
spec 22 112 8298
spec 15415 5 15416
subst 15407 15408 15377 15413 15417
= 15375 42
refl 15363
law 15420
subst 15419 113 4531 15049 15421
subst 15376 15404 15377 15418 15422
subst 15376 15377 159 15403 15423
subst 15376 159 18 1355 15424
mp 15364 15374 15425
mp 114 15362 15426
intro 15427
mp 132 1355 15428
intro 15429
gen 15430
mp 162 1355 15431
intro 15432
dne 15433
intro 15434
gen 15435
gen 15436
gen 15437
mp 167 15361 15438
intro 15439
= 14907 146
imp 15441 89
all 15442
imp 15443 89
= 14919 1125
imp 15445 89
all 15446
imp 15447 89
+ 8958 3563
+ 1125 15449
= 15450 146
spec 15446 15449 1355
+ 5380 64
+ 4345 15453
= 15454 569
= 1 8142
refl 834
law 15457
subst 15456 834 127 1355 15458
subst 7661 127 834 15459 7663
* 8142 5
+ 5380 15461
+ 4345 15462
* 8142 1
= 15463 15464
= 1 4583
refl 113
law 15467
subst 15466 113 17 1355 15468
subst 5092 17 113 15469 5100
= 15463 1
+ 8958 1021
+ 2999 15472
+ 64 15473
* 834 113
* 8142 4583
= 1 15476
= 15476 1
+ 5 247
* 15479 4531
+ 17 384
* 15481 15405
= 15482 1
+ 64 8958
+ 2999 1021
+ 15484 15485
+ 8982 5380
+ 385 5288
+ 15487 15488
= 15489 1
+ 8958 15485
+ 64 15491
+ 5380 15488
+ 8982 15493
= 15494 9000
+ 5380 8225
+ 385 10318
= 15496 15497
spec 11328 2999 11329
spec 15498 1021 15499
refl 15492
law 15501
subst 15495 15491 15473 15500 15502
+ 15487 1
+ 8982 10318
= 15504 15505
spec 9110 8958 9111
spec 15506 15485 15507
subst 15490 15492 15474 15503 15508
* 5 4531
* 247 4531
+ 15510 15511
* 17 15405
* 384 15405
+ 15513 15514
= 15515 1
+ 15484 15511
+ 15487 15514
= 15518 15504
= 15514 1
+ 2998 1125
+ 2867 4345
= 15522 1
+ 2999 1125
+ 385 4345
= 15525 8225
spec 8819 112 8820
refl 15524
law 15528
subst 15526 1125 1021 15527 15529
+ 1 4345
= 15522 15531
refl 15521
law 15533
subst 15532 2998 2999 8821 15534
subst 15523 15524 15485 15530 15535
* 384 8
+ 2867 8818
= 15537 15538
* 470 8
+ 2879 11472
= 15540 15541
all 15542
spec 74 247 1355
spec 15543 1 15544
spec 15539 112 15545
subst 15520 15521 15485 15536 15546
refl 15517
law 15548
subst 15519 15511 15485 15547 15549
+ 1 15514
= 15515 15551
= 15513 1
+ 59 8958
+ 69 5380
= 15555 11165
refl 15554
law 15557
subst 15556 59 64 10374 15558
spec 8367 1 8368
spec 72 112 15560
subst 15553 15554 15484 15559 15561
refl 15512
law 15563
subst 15552 15510 15484 15562 15564
subst 15516 15517 15486 15550 15565
* 15481 1
+ 70 8818
= 15567 15568
* 135 1
+ 678 59
= 15570 15571
all 15572
spec 80 5 1355
spec 15573 247 15574
spec 15569 4531 15575
subst 15483 15512 15486 15566 15576
subst 15483 15486 15474 15509 15577
* 15479 113
* 15481 4583
= 15580 15567
refl 15579
law 15582
subst 15581 113 4531 15049 15583
* 1 4583
= 15476 15585
spec 8458 5 8459
refl 15475
law 15588
subst 15586 834 15479 15587 15589
subst 15478 15579 15480 15584 15590
subst 15478 15480 15474 15578 15591
subst 15477 15475 15474 15592 15589
+ 2999 8958
+ 64 15594
+ 1021 15595
+ 385 5380
+ 8982 15597
+ 5288 15598
= 15599 1
+ 1021 15594
+ 64 15601
+ 5288 15597
+ 8982 15603
= 15604 9000
= 15603 1
+ 1021 8958
+ 2999 15607
+ 5288 5380
+ 385 15609
= 15610 8225
+ 5288 1
+ 1 5288
= 15612 15613
spec 15 1021 1355
spec 15614 8958 15615
refl 15608
law 15617
subst 15611 15607 15472 15616 15618
+ 5288 8225
+ 385 15612
= 15620 15621
+ 5315 8
+ 5315 1
+ 5 15624
= 15623 15625
all 15626
spec 34 1021 1355
spec 15627 2999 15628
spec 15622 8958 15629
subst 15606 15608 15473 15619 15630
refl 15602
law 15632
subst 15605 15601 15473 15631 15633
+ 5288 9000
+ 8982 15612
= 15635 15636
spec 15627 64 15628
spec 15637 15594 15638
subst 15600 15602 15474 15634 15639
* 834 1
+ 8958 15641
+ 1021 15642
+ 5288 15462
= 15644 15612
= 15462 1
+ 64 2999
+ 8958 15647
+ 8982 385
+ 5380 15649
= 15650 1
+ 8958 2999
+ 64 15652
+ 5380 385
+ 8982 15654
= 15655 9000
spec 11166 2999 11167
refl 15653
law 15658
subst 15656 15652 15594 15657 15659
+ 5380 9000
= 15661 15505
spec 11328 64 11329
spec 15662 2999 15663
subst 15651 15653 15595 15660 15664
= 15462 10318
= 15461 1
* 15479 1
* 15481 5
= 15669 1
+ 59 2998
+ 69 2867
= 15672 1
+ 64 2998
+ 8982 2867
= 15675 9000
refl 15674
law 15677
subst 15676 2998 2999 8821 15678
= 15672 8825
refl 15671
law 15681
subst 15680 59 64 10374 15682
subst 15673 15674 15647 15679 15683
spec 15569 1 15575
subst 15670 15671 15647 15684 15685
= 15461 64
refl 15641
law 15688
subst 15687 834 15479 15587 15689
subst 15667 15668 15647 15686 15690
refl 15642
law 15692
subst 15666 15641 15647 15691 15693
subst 15646 15648 15595 15665 15694
refl 15643
law 15696
subst 15645 15642 15595 15695 15697
+ 1 15462
= 15463 15699
+ 1125 15642
refl 15701
law 15702
subst 15700 1125 1021 15527 15703
subst 15471 15643 15596 15698 15704
subst 15471 15596 15474 15640 15705
subst 15471 15474 15475 15593 15706
subst 15465 113 17 15470 15707
subst 15455 834 127 15460 15708
mp 15451 15452 15709
intro 15710
mp 15448 1355 15711
intro 15712
gen 15713
mp 116 1355 15714
intro 15715
dne 15716
mp 15444 1355 15717
intro 15718
gen 15719
mp 131 1355 15720
intro 15721
dne 15722
intro 15723
intro 15724
gen 15725
gen 15726
gen 15727
gen 15728
mp 158 15440 15729
intro 15730
+ 4495 1
= 15732 133
imp 15733 89
all 15734
imp 15735 89
+ 1128 1
= 15737 4495
imp 15738 89
all 15739
imp 15740 89
+ 4495 8
= 15742 133
spec 15739 8 1355
+ 1128 18
= 15745 4531
+ 8142 1
= 15745 15747
= 15745 1
+ 5 4556
+ 1 15750
+ 834 113
+ 8142 4583
= 1 15753
= 15753 1
+ 15479 4531
+ 15481 15405
= 15757 1
+ 1 4556
+ 5 15759
spec 32 4556 8606
+ 247 4531
+ 5 15762
+ 384 15405
+ 17 15764
= 15765 25
= 15764 1
+ 1 4495
+ 5 1128
= 15769 8
spec 8458 112 8459
refl 15768
law 15772
subst 15770 4495 4556 15771 15773
+ 470 8
+ 5 1830
= 15775 15776
all 15777
spec 34 247 1355
spec 15778 1 15779
spec 4523 112 15780
subst 15767 15768 15759 15774 15781
refl 15763
law 15783
subst 15766 15762 15759 15782 15784
+ 15481 1
+ 17 3439
= 15786 15787
spec 8255 247 8256
spec 15788 4531 15789
subst 15758 15763 15760 15785 15790
subst 15758 15760 15751 15761 15791
+ 15479 113
+ 15481 4583
= 15794 15786
refl 15793
law 15796
subst 15795 113 4531 15049 15797
+ 1 4583
= 15753 15799
refl 15752
law 15801
subst 15800 834 15479 15587 15802
subst 15755 15793 15756 15798 15803
subst 15755 15756 15751 15792 15804
subst 15754 15752 15751 15805 15802
+ 4556 13
+ 127 384
+ 15808 8308
= 15809 1
+ 1 15479
+ 112 15811
+ 5 15481
+ 127 15813
= 15814 1
+ 112 15479
+ 1 15816
+ 127 15481
+ 5 15818
= 15819 8
+ 127 25
= 15821 15391
spec 8748 5 8749
spec 15822 247 15823
refl 15817
law 15825
subst 15820 15816 15750 15824 15826
spec 4566 15479 8756
subst 15815 15817 15751 15827 15828
+ 247 13
+ 112 15830
+ 384 8308
+ 127 15832
= 15833 128
= 15832 1
+ 1 834
+ 5 8142
= 15837 8
refl 15836
law 15839
subst 15838 834 15479 15587 15840
spec 4523 5 15780
subst 15835 15836 15811 15841 15842
refl 15831
law 15844
subst 15834 15830 15811 15843 15845
+ 15808 1
+ 127 3439
= 15847 15848
+ 834 1
= 15850 8745
all 15851
spec 23 112 1355
spec 15852 247 15853
spec 15849 13 15854
subst 15810 15831 15812 15846 15855
subst 15810 15812 15751 15829 15856
+ 4556 8
+ 15808 18
= 15859 15847
refl 15858
law 15861
subst 15860 8 13 8548 15862
+ 1 18
= 15745 15864
refl 15742
law 15866
subst 15865 4495 4556 15771 15867
subst 15749 15858 15807 15863 15868
subst 15749 15807 15751 15857 15869
subst 15749 15751 15752 15806 15870
subst 15748 113 17 15470 15871
subst 15746 834 127 15460 15872
mp 15743 15744 15873
intro 15874
mp 15741 1355 15875
intro 15876
gen 15877
mp 116 1355 15878
intro 15879
dne 15880
mp 15736 1355 15881
intro 15882
gen 15883
mp 131 1355 15884
intro 15885
dne 15886
intro 15887
intro 15888
gen 15889
gen 15890
gen 15891
gen 15892
mp 145 15731 15893
intro 15894
= 4564 17
spec 13054 8 1355
+ 247 18
= 15898 1
= 15898 13
= 1 6442
subst 15901 4583 112 1355 6584
refl 112
law 15903
subst 10120 112 4583 15902 15904
+ 1 15405
+ 6442 5
= 1 15907
= 15907 1
+ 6772 5
= 15910 1
+ 5 8302
spec 32 127 8606
+ 17 834
= 15914 25
spec 4512 1 4513
refl 4565
law 15917
subst 15915 128 8302 15916 15918
+ 6772 1
+ 17 3407
= 15920 15921
spec 8255 127 8256
spec 15922 1 15923
subst 15911 4565 15912 15919 15924
subst 15911 15912 15906 15913 15925
= 15907 13
spec 4512 5 4513
refl 4584
law 15929
subst 15927 4583 15405 15928 15930
subst 15909 15414 15906 15926 15931
subst 15908 4584 15906 15932 15930
+ 127 13
+ 247 8308
= 15935 1
+ 5 6442
= 15937 8
refl 15799
law 15939
subst 15938 4583 15405 15928 15940
spec 4524 1 4525
spec 8747 5 15942
subst 15936 15799 15906 15941 15943
= 15898 3407
refl 4564
law 15946
subst 15945 8 13 8548 15947
subst 15899 15934 15906 15944 15948
subst 15899 15906 4584 15933 15949
subst 15900 4583 112 15905 15950
subst 15899 113 17 15470 15951
mp 15896 15897 15952
intro 15953
mp 13056 1355 15954
intro 15955
gen 15956
mp 116 1355 15957
intro 15958
dne 15959
mp 7807 1355 15960
intro 15961
gen 15962
mp 116 1355 15963
intro 15964
dne 15965
intro 15966
intro 15967
gen 15968
gen 15969
gen 15970
mp 126 15895 15971
intro 15972
= 2791 1
spec 106 0 1355
= 2793 1
subst 15976 5 1 1355 2797
mp 15974 15975 15977
intro 15978
intro 15979
gen 15980
gen 15981
mp 111 15973 15982
intro 15983
= 2646 193
spec 100 51 1355
= 1 6
subst 15987 193 222 10920 15202
subst 10905 222 193 15988 10903
mp 15985 15986 15989
intro 15990
gen 15991
mp 103 15984 15992
intro 15993
spec 95 1 1355
spec 3 1 1355
mp 3 15995 15996
intro 15997
gen 15998
mp 98 15994 15999
intro 16000
= 10906 1
spec 90 0 1355
mp 16002 16003 10910
intro 16004
gen 16005
mp 93 16001 16006
intro 16007
* 69 193
* 5 193
* 17 16010
= 16009 16011
imp 84 16012
all 16013
* 59 0
* 1 0
* 5 16016
= 16015 16017
ind 84
* 69 0
= 16020 1
* 5 0
= 12982 70
= 1 16022
mul0 1
law 16025
refl 16016
law 16027
subst 16024 16016 0 16026 16028
refl 16022
law 16030
subst 16023 0 16016 16029 16031
= 1 12982
mul0 5
law 16034
subst 16033 16022 0 16035 16031
subst 3513 16022 16017 16032 16036
mul0 59
law 16038
subst 16021 0 16017 16037 16039
mp 16018 16019 16040
* 727 6
= 16042 1
+ 82 69
* 727 5
+ 16045 727
= 16046 1
+ 83 69
+ 11580 727
= 16049 1
+ 59 5
* 17 16051
+ 69 17
* 112 16053
= 16054 678
* 17 6
= 1 16056
mulS 5 1
law 16058
refl 16010
law 16060
subst 16057 16010 16051 16059 16061
refl 16052
law 16063
subst 16055 16051 16010 16062 16064
= 1 16054
+ 69 1
* 112 16067
+ 11580 678
= 16068 16069
spec 9176 59 9177
spec 16070 5 16071
subst 16066 16052 16048 16072 16064
subst 16050 16052 16011 16065 16073
= 16046 10679
refl 16044
law 16076
subst 16075 82 83 1355 16077
subst 16047 16048 16011 16074 16078
mulS 69 1
law 16080
subst 16043 16044 16011 16079 16081
intro 16082
gen 16083
mp 16014 16041 16084
gen 16085
gen 16086
mp 87 16008 16087
intro 16088
+ 112 17
* 16090 5
= 16091 1
* 1 18
* 5 16090
= 16094 1
+ 5212 64
+ 8958 8982
= 16097 1
+ 70 64
+ 148 8982
= 16100 12933
spec 66 1 1355
spec 65 5 16102
refl 16099
law 16104
subst 16101 64 59 16103 16105
+ 1 8982
= 16097 16107
spec 65 17 16102
refl 16096
law 16110
subst 16108 5212 70 16109 16111
subst 16098 16099 77 16106 16112
* 5 113
+ 8958 59
= 16114 16115
spec 73 17 8403
spec 16116 5 16117
subst 16095 16096 77 16113 16118
* 16090 1
* 1 16090
= 16120 16121
spec 66 18 1355
spec 16122 1 16123
subst 16092 16093 77 16119 16124
gen 16125
gen 16126
gen 16127
mp 81 16089 16128
intro 16129
* 17 15226
* 17 193
+ 69 16132
= 16131 16133
imp 72 16134
all 16135
* 5 10906
+ 59 16022
= 16137 16138
ind 72
* 17 2791
= 16141 1
= 69 1
+ 59 0
+ 69 0
= 16145 16067
refl 16144
law 16147
subst 16146 0 16022 16036 16148
= 1 16145
add0 59
law 16151
subst 16150 16144 59 16152 16148
subst 16143 16144 16138 16149 16153
= 16141 70
refl 16137
law 16156
subst 16155 10906 1 10910 16157
subst 16142 59 16138 16154 16158
mp 16139 16140 16159
* 112 15240
= 16161 1
* 17 9
s 18
* 112 16164
= 16165 1
+ 68 17
* 112 18
+ 16168 112
= 16169 1
+ 71 17
+ 727 148
+ 16172 112
= 16173 1
+ 70 17
+ 69 16175
+ 148 112
+ 727 16177
+ 727 1
= 16178 16179
* 112 6
= 1 16181
mulS 17 1
law 16183
refl 16132
law 16185
subst 16182 16132 16175 16184 16186
refl 16176
law 16188
subst 16180 16175 16132 16187 16189
+ 16172 1
+ 727 12933
= 16191 16192
+ 4111 5
+ 16194 1
+ 4111 8
= 16195 16196
all 16197
spec 23 69 1355
spec 16198 70 16199
spec 16193 17 16200
subst 16174 16176 16133 16190 16201
= 16169 4531
refl 16167
law 16204
subst 16203 68 71 1355 16205
subst 16170 16171 16133 16202 16206
mulS 17 8
law 16208
subst 16166 16167 16133 16207 16209
= 16161 678
addS 5 1
law 16212
refl 16131
law 16214
subst 16211 15226 9 16213 16215
subst 16162 16163 16133 16210 16216
intro 16217
gen 16218
mp 16136 16160 16219
gen 16220
gen 16221
mp 75 16130 16222
intro 16223
= 16010 13621
imp 65 16225
all 16226
= 16016 48
ind 65
= 16022 1
* 0 5
= 1 16231
spec 49 1 1355
refl 48
law 16234
subst 16232 48 0 16233 16235
subst 16230 0 48 16236 16026
mp 16228 16229 16237
= 16056 1
= 16053 1
+ 64 5
* 6 17
= 1 16242
spec 62 1 1355
spec 61 5 16244
refl 13621
law 16246
subst 16243 13621 16241 16245 16247
= 16053 42
refl 16051
law 16250
subst 16249 59 64 1355 16251
subst 16240 16241 13621 16248 16252
subst 16239 16051 13621 16253 16059
intro 16254
gen 16255
mp 16227 16238 16256
gen 16257
mp 67 16224 16258
intro 16259
* 6 193
+ 16010 193
= 16261 16262
imp 61 16263
all 16264
+ 16016 0
= 13762 16266
ind 61
= 13766 1
+ 16022 0
= 1 16270
add0 16016
law 16272
refl 16266
law 16274
subst 16271 16266 16016 16273 16275
subst 3513 16016 16266 16276 16029
subst 16269 0 16266 16277 13770
mp 16267 16268 16278
* 168 6
= 16280 1
+ 11130 168
= 16282 1
+ 60 6
+ 69 5
+ 16285 168
= 16286 1
+ 60 5
s 16288
+ 16285 17
s 16290
= 16291 1
+ 16051 1
s 16293
+ 16053 5
s 16295
= 16296 1
+ 16051 193
+ 16053 6
= 16299 15228
refl 16298
law 16301
subst 16300 16051 16010 16062 16302
= 1 16299
addS 16051 1
law 16305
subst 16304 16298 16294 16306 16302
subst 16297 16298 16262 16303 16307
= 16291 193
+ 16285 1
+ 16067 5
= 16310 16311
+ 817 1
+ 16179 5
= 16313 16314
all 16315
spec 29 59 1355
spec 16316 1 16317
spec 16312 5 16318
refl 16289
law 16320
subst 16309 16288 16293 16319 16321
subst 16292 16294 16262 16308 16322
addS 60 5
law 16324
subst 16287 16289 16262 16323 16325
= 16282 15232
subst 16327 58 60 1355 13890
subst 16283 16284 16262 16326 16328
mulS 6 1
law 16330
subst 16281 13888 16262 16329 16331
intro 16332
gen 16333
mp 16265 16279 16334
gen 16335
mp 63 16260 16336
intro 16337
* 51 193
= 16339 193
imp 56 16340
all 16341
* 51 0
= 16343 0
ind 56
mul0 51
law 16346
mp 16344 16345 16347
* 51 6
= 16349 1
+ 55 51
+ 365 51
= 16352 1
+ 55 0
s 16354
+ 365 0
s 16356
= 16357 1
s 55
= 366 193
refl 16359
law 16361
subst 16360 55 1 1355 16362
= 16357 193
add0 55
law 16365
refl 16355
law 16367
subst 16364 16354 55 16366 16368
subst 16358 16359 193 16363 16369
addS 55 0
law 16371
subst 16353 16355 193 16370 16372
mulS 51 1
law 16374
subst 16350 16351 193 16373 16375
intro 16376
gen 16377
mp 16342 16348 16378
mp 57 16338 16379
intro 16380
= 8350 1
+ 16016 1
+ 16022 5
= 16384 1
= 16384 13
refl 16383
law 16387
subst 16386 16016 0 16026 16388
subst 16385 2 1 15996 16389
mulS 1 0
law 16391
subst 16382 16383 1 16390 16392
gen 16393
mp 54 16381 16394
intro 16395
* 0 193
= 16397 0
imp 49 16398
all 16399
* 0 0
= 16401 0
ind 49
mul0 0
law 16404
mp 16402 16403 16405
* 0 6
= 16407 1
+ 48 0
+ 16231 0
= 16410 1
add0 48
law 16412
subst 16411 48 0 1355 16413
mulS 0 1
law 16415
subst 16408 16409 0 16414 16416
intro 16417
gen 16418
mp 16400 16406 16419
mp 50 16396 16420
intro 16421
= 113 25
imp 16423 5088
= 128 8
= 127 5
imp 16425 16426
all 16427
spec 40 17 1355
spec 16428 5 16429
spec 16424 1 16430
= 135 1
= 15288 1
spec 14 5 10902
subst 16433 13 8 16434 1355
subst 16432 42 8 16435 15324
mp 36 16431 16436
intro 16437
gen 16438
gen 16439
gen 16440
mp 47 16422 16441
intro 16442
+ 17 193
= 16444 15226
imp 16445 37
imp 38 16446
all 16447
= 2791 10906
imp 16449 104
ind 38
subst 15976 10906 1 10910 1355
subst 4914 2791 1 16452 15245
intro 16453
mp 16450 16451 16454
= 15283 9
inj 25 8
law 16457
+ 112 6
= 16459 1
subst 16460 15226 9 16213 1355
= 1 16459
addS 17 1
law 16463
refl 16444
law 16465
subst 16462 16444 15283 16464 16466
subst 15286 16444 9 16461 16467
mp 16456 16458 16468
mp 36 1355 16469
intro 16470
intro 16471
gen 16472
mp 16448 16455 16473
gen 16474
gen 16475
mp 41 16443 16476
intro 16477
+ 112 18
= 16479 1
+ 16090 5
= 16481 1
+ 8308 1
+ 17 112
+ 16484 1
= 16485 9027
spec 8255 17 8256
spec 16486 1 16487
= 16481 13
spec 4532 5 4533
refl 19
law 16491
subst 16489 18 8308 16490 16492
subst 16482 16483 31 16488 16493
= 1 16481
+ 16090 1
= 16496 9026
spec 4586 5 4587
spec 16497 1 16498
subst 16495 19 20 16499 16492
subst 16480 19 31 16494 16500
gen 16501
gen 16502
gen 16503
mp 35 16478 16504
intro 16505
+ 17 13
+ 135 17
= 1 16508
spec 4586 1 4587
spec 8254 5 16510
refl 26
law 16512
subst 16509 26 16507 16511 16513
= 16479 113
refl 20
law 16516
subst 16515 8 13 8548 16517
subst 16480 16507 26 16514 16518
subst 16482 20 26 16519 16499
gen 16520
gen 16521
gen 16522
mp 30 16506 16523
intro 16524
+ 18 193
+ 17 15226
= 16526 16527
imp 21 16528
all 16529
+ 8 0
+ 5 10906
= 16531 16532
ind 21
+ 18 0
= 16535 1
= 18 25
= 1 2791
refl 10906
law 16539
subst 16538 10906 1 10910 16540
refl 8
law 16542
subst 16537 1 10906 16541 16543
add0 8
law 16545
subst 16536 8 16532 16544 16546
mp 16533 16534 16547
+ 16090 6
= 16549 1
s 19
s 16481
= 16552 1
s 20
s 16479
= 16555 1
+ 17 9
+ 112 16164
= 16558 113
= 1 15240
subst 16560 15226 9 16213 15256
refl 16557
law 16562
subst 16559 9 15226 16561 16563
= 1 16558
addS 17 8
law 16566
subst 16565 16557 16554 16567 16563
subst 16556 16557 16527 16564 16568
= 16552 193
refl 16551
law 16571
subst 16570 19 20 1355 16572
subst 16553 16554 16527 16569 16573
addS 18 1
law 16575
subst 16550 16551 16527 16574 16576
intro 16577
gen 16578
mp 16530 16548 16579
gen 16580
gen 16581
mp 24 16525 16582
intro 16583
= 15226 10869
imp 14 16585
all 16586
= 10906 2
ind 14
+ 0 5
= 1 16590
refl 2
law 16592
subst 16591 2 1 15996 16593
subst 15974 1 2 16594 10910
mp 16588 16589 16595
= 16164 1
s 13
= 1 10872
spec 11 1 1355
spec 10 5 16600
subst 16599 10869 16598 16601 10922
= 16164 193
refl 9
law 16604
subst 16603 8 13 1355 16605
subst 16597 16598 10869 16602 16606
subst 15241 9 10869 16607 16213
intro 16608
gen 16609
mp 16587 16596 16610
gen 16611
mp 16 16584 16612
intro 16613
+ 6 193
s 15226
= 16615 16616
imp 10 16617
all 16618
+ 193 0
= 16620 10907
ind 10
+ 6 0
= 16623 1
subst 15179 1 10906 16541 15202
add0 193
law 16626
subst 16624 193 10907 16625 16627
mp 16621 16622 16628
+ 168 6
= 16630 1
s 7
s 10875
= 16633 1
s 9
s 16164
= 16636 193
refl 16635
law 16638
subst 16637 9 15226 16561 16639
= 16633 193
refl 16632
law 16642
subst 16641 7 9 1355 16643
subst 16634 16635 16616 16640 16644
addS 6 1
law 16646
subst 16631 16632 16616 16645 16647
intro 16648
gen 16649
mp 16619 16629 16650
gen 16651
mp 12 16614 16652
intro 16653
+ 0 193
= 16655 193
imp 3 16656
all 16657
+ 0 0
= 16659 0
ind 3
add0 0
law 16662
mp 16660 16661 16663
+ 0 6
= 16665 1
s 2
s 16590
= 16668 193
refl 16667
law 16670
subst 16669 2 1 1355 16671
addS 0 1
law 16673
subst 16666 16667 193 16672 16674
intro 16675
gen 16676
mp 16658 16664 16677
mp 4 16654 16678"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n3)))))))))) → ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n4)))))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))) :=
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
