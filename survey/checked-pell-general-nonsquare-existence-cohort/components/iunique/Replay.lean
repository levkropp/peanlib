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
s 39
+ 168 3
= 169 136
imp 170 9
all 171
imp 172 9
+ 141 39
= 13 174
imp 175 9
all 176
imp 177 9
imp 178 9
imp 173 179
imp 180 9
imp 181 9
imp 132 182
imp 183 9
imp 184 9
imp 22 185
imp 186 9
imp 187 9
all 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
imp 103 194
imp 195 9
imp 196 9
all 197
imp 198 9
= 5 3
imp 199 200
imp 167 201
all 202
all 203
all 204
all 205"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
+ 51 1
= 403 6
imp 404 89
all 405
imp 406 89
all 407
= 252 17
imp 409 89
all 410
imp 411 89
imp 412 89
imp 251 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
imp 289 280
all 421
all 422
all 423
all 424
imp 280 89
all 426
imp 427 89
all 428
all 429
all 430
s 350
= 160 432
imp 433 89
all 434
imp 435 89
v n7
* 5 437
s 438
+ 439 1
= 440 356
imp 441 89
all 442
imp 443 89
+ 361 438
= 127 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 280 452
imp 436 453
all 454
all 455
s 211
* 457 5
s 458
= 374 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
imp 472 89
imp 456 473
imp 474 89
imp 475 89
imp 345 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
= 160 437
imp 485 89
all 486
imp 487 89
v n8
* 5 489
s 490
+ 491 1
= 492 356
imp 493 89
all 494
imp 495 89
+ 361 490
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 496 502
imp 503 89
imp 280 504
imp 488 505
all 506
all 507
* 214 5
s 509
= 374 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 112
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 508 524
imp 525 89
imp 526 89
imp 345 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
* 1 112
= 5 536
imp 537 89
imp 535 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 484 543
all 544
all 545
all 546
= 212 510
imp 548 89
all 549
imp 550 89
+ 515 127
= 17 552
imp 553 89
all 554
imp 555 89
imp 556 89
imp 551 557
imp 558 89
imp 559 89
imp 508 560
imp 561 89
imp 562 89
imp 345 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 535 104
imp 571 572
all 573
all 574
all 575
all 576
= 160 489
imp 578 89
all 579
imp 580 89
s 329
* 5 582
s 583
+ 584 1
= 585 356
imp 586 89
all 587
imp 588 89
+ 361 583
= 127 590
imp 591 89
all 592
imp 593 89
imp 594 89
imp 589 595
imp 596 89
imp 280 597
imp 581 598
all 599
all 600
* 432 5
s 602
= 374 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 112
= 17 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 616 89
imp 601 617
imp 618 89
imp 619 89
imp 345 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
= 160 213
imp 629 89
all 630
imp 631 89
s 582
v n9
* 633 634
s 633
+ 635 636
* 5 637
s 638
+ 639 1
= 640 356
imp 641 89
all 642
imp 643 89
+ 361 638
= 127 645
imp 646 89
all 647
imp 648 89
imp 649 89
imp 644 650
imp 651 89
imp 280 652
imp 632 653
all 654
all 655
+ 214 1
* 234 5
s 658
= 657 659
imp 660 89
all 661
imp 662 89
* 1 659
+ 664 213
= 17 665
imp 666 89
all 667
imp 668 89
imp 669 89
imp 663 670
imp 671 89
imp 672 89
imp 656 673
imp 674 89
imp 675 89
imp 345 676
imp 677 89
imp 678 89
all 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 684 89
imp 628 685
imp 686 89
imp 687 89
all 688
hyp
= 160 634
imp 691 89
all 692
imp 693 89
imp 694 598
all 695
all 696
s 437
* 698 5
s 699
= 374 700
imp 701 89
all 702
imp 703 89
* 1 700
+ 705 112
= 17 706
imp 707 89
all 708
imp 709 89
imp 710 89
imp 704 711
imp 712 89
imp 713 89
imp 697 714
imp 715 89
imp 716 89
imp 345 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
v n10
* 633 726
+ 727 636
* 5 728
s 729
+ 730 1
= 731 356
imp 732 89
all 733
imp 734 89
+ 361 729
= 127 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 735 741
imp 742 89
imp 280 743
imp 632 744
all 745
all 746
imp 747 673
imp 748 89
imp 749 89
imp 345 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 758 89
imp 725 759
imp 760 89
imp 761 89
all 762
= 112 17
= 160 350
imp 765 89
all 766
imp 767 89
imp 768 744
all 769
all 770
s 219
= 657 772
imp 773 89
all 774
imp 775 89
* 1 772
+ 777 213
= 17 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 776 783
imp 784 89
imp 785 89
imp 771 786
imp 787 89
imp 788 89
imp 345 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
+ 432 1
= 798 772
imp 799 89
all 800
imp 801 89
+ 777 350
= 17 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 802 808
imp 809 89
imp 810 89
imp 771 811
imp 812 89
imp 813 89
imp 345 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
v n11
* 633 823
+ 824 636
* 5 825
s 826
+ 827 1
= 828 356
imp 829 89
all 830
imp 831 89
+ 361 826
= 127 833
imp 834 89
all 835
imp 836 89
imp 837 89
imp 832 838
imp 839 89
imp 280 840
imp 488 841
all 842
all 843
+ 698 1
= 845 510
imp 846 89
all 847
imp 848 89
+ 515 437
= 17 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 849 855
imp 856 89
imp 857 89
imp 844 858
imp 859 89
imp 860 89
imp 345 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 844 524
imp 870 89
imp 871 89
imp 345 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
= 127 1
imp 880 881
imp 869 882
v n12
* 633 884
+ 885 636
* 5 886
s 887
+ 888 1
= 889 356
imp 890 89
all 891
imp 892 89
+ 361 887
= 127 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 280 901
imp 581 902
all 903
all 904
= 212 603
imp 906 89
all 907
imp 908 89
+ 608 127
= 17 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 917 89
imp 905 918
imp 919 89
imp 920 89
imp 345 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 905 617
imp 930 89
imp 931 89
imp 345 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 104
imp 929 941
all 942
v n13
* 633 944
+ 945 636
* 5 946
s 947
+ 948 1
= 949 356
imp 950 89
all 951
imp 952 89
+ 361 947
= 127 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 953 959
imp 960 89
imp 280 961
imp 488 962
all 963
all 964
imp 965 560
imp 966 89
imp 967 89
imp 345 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 965 524
imp 977 89
imp 978 89
imp 345 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 104
imp 976 988
all 989
all 990
* 633 213
+ 992 636
spec 576 993 690
spec 991 5 994
spec 943 112 995
spec 883 17 996
mp 822 997 690
imp 632 841
all 999
all 1000
= 798 659
imp 1002 89
all 1003
imp 1004 89
+ 664 350
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1012 89
imp 1013 89
imp 1001 1014
imp 1015 89
imp 1016 89
imp 345 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
= 212 700
imp 1026 89
all 1027
imp 1028 89
+ 705 127
= 17 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1029 1035
imp 1036 89
imp 1037 89
imp 697 1038
imp 1039 89
imp 1040 89
imp 345 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
= 160 726
imp 1050 89
all 1051
imp 1052 89
imp 1053 598
all 1054
all 1055
s 489
* 1057 5
s 1058
= 212 1059
imp 1060 89
all 1061
imp 1062 89
* 1 1059
+ 1064 127
= 17 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1063 1070
imp 1071 89
imp 1072 89
imp 1056 1073
imp 1074 89
imp 1075 89
imp 345 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
= 374 1059
imp 1085 89
all 1086
imp 1087 89
+ 1064 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
imp 1096 89
imp 1056 1097
imp 1098 89
imp 1099 89
imp 345 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 104
imp 1084 1109
= 160 823
imp 1111 89
all 1112
imp 1113 89
imp 1114 598
all 1115
all 1116
s 634
* 1118 5
s 1119
= 212 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 127
= 17 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1133 89
imp 1117 1134
imp 1135 89
imp 1136 89
imp 345 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
= 374 1120
imp 1146 89
all 1147
imp 1148 89
+ 1125 112
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1149 1155
imp 1156 89
imp 1157 89
imp 1117 1158
imp 1159 89
imp 1160 89
imp 345 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 104
imp 1145 1170
all 1171
imp 488 598
all 1173
all 1174
imp 1175 560
imp 1176 89
imp 1177 89
imp 345 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1175 524
imp 1187 89
imp 1188 89
imp 345 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 104
imp 1186 1198
all 1199
all 1200
spec 576 582 690
spec 1201 127 1202
spec 1172 1 1203
spec 1110 5 1204
mp 725 1205 690
mp 1049 1206 690
subst 1025 1 5 1207 690
mp 797 998 1208
intro 1209
mp 758 690 690
intro 1211
intro 1212
mp 760 690 1213
intro 1214
dne 1215
mp 758 1210 1216
intro 1217
mp 725 690 690
intro 1219
intro 1220
mp 760 690 1221
intro 1222
dne 1223
mp 725 1218 1224
intro 1225
mp 761 1226 690
mp 764 690 1227
intro 1228
gen 1229
mp 763 690 1230
intro 1231
dne 1232
intro 1233
mp 684 690 690
intro 1235
intro 1236
mp 686 690 1237
intro 1238
dne 1239
mp 684 1234 1240
intro 1241
mp 628 690 690
intro 1243
intro 1244
mp 686 690 1245
intro 1246
dne 1247
mp 628 1242 1248
intro 1249
mp 687 1250 690
mp 37 690 1251
intro 1252
gen 1253
mp 689 690 1254
intro 1255
dne 1256
intro 1257
intro 1258
gen 1259
gen 1260
gen 1261
gen 1262
intro 1263
= 160 698
imp 1265 89
all 1266
imp 1267 89
imp 1268 505
all 1269
all 1270
s 214
* 1272 5
s 1273
= 212 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 127
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 89
imp 1271 1288
imp 1289 89
imp 1290 89
imp 345 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
= 374 1274
imp 1300 89
all 1301
imp 1302 89
+ 1279 112
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1303 1309
imp 1310 89
imp 1311 89
imp 1271 1312
imp 1313 89
imp 1314 89
imp 345 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 104
imp 1299 1324
all 1325
all 1326
imp 575 1327
all 1328
imp 349 453
all 1330
all 1331
= 212 332
imp 1333 89
all 1334
imp 1335 89
+ 337 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
imp 1344 89
imp 1332 1345
imp 1346 89
imp 1347 89
imp 345 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1332 387
imp 1357 89
imp 1358 89
imp 345 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 104
imp 1356 1368
all 1369
all 1370
ind 575
= 17 1
= 1 5
imp 349 505
all 1375
all 1376
imp 1377 387
imp 1378 89
imp 1379 89
imp 345 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 399
spec 401 17 690
spec 1389 1 1390
mp 1367 1391 690
refl 1
law 1393
subst 1374 1 51 1392 1394
spec 1389 5 1390
mp 1356 1396 690
subst 1373 51 1 1395 1397
intro 1398
intro 1399
gen 1400
gen 1401
mp 1371 1372 1402
* 5 634
s 1404
+ 1405 1
= 1406 356
imp 1407 89
all 1408
imp 1409 89
+ 361 1404
= 127 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 280 1418
imp 581 1419
all 1420
all 1421
imp 1422 617
imp 1423 89
imp 1424 89
imp 345 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
* 1 127
= 17 1434
imp 1435 89
imp 1433 1436
imp 1437 89
imp 1438 89
all 1439
= 160 1057
imp 1441 89
all 1442
imp 1443 89
imp 1444 1419
all 1445
all 1446
s 432
* 1448 5
s 1449
= 374 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 112
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1447 1464
imp 1465 89
imp 1466 89
imp 345 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
* 5 726
s 1476
+ 1477 1
= 1478 356
imp 1479 89
all 1480
imp 1481 89
+ 361 1476
= 127 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
imp 280 1490
imp 694 1491
all 1492
all 1493
imp 1494 714
imp 1495 89
imp 1496 89
imp 345 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
* 1 213
= 5 1506
imp 1507 89
imp 1505 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1475 1513
imp 436 1491
all 1515
all 1516
imp 1517 473
imp 1518 89
imp 1519 89
imp 345 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
* 5 823
s 1529
+ 1530 1
= 1531 356
imp 1532 89
all 1533
imp 1534 89
+ 361 1529
= 127 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1535 1541
imp 1542 89
imp 280 1543
imp 488 1544
all 1545
all 1546
imp 1547 524
imp 1548 89
imp 1549 89
imp 345 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
* 1 350
= 5 1559
imp 1560 89
imp 1558 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1528 1566
all 1567
spec 546 112 690
spec 1568 17 1569
spec 1514 5 1570
mp 1299 1571 690
= 17 1506
imp 1573 89
imp 1505 1574
imp 1575 89
imp 1576 89
all 1577
= 212 1450
imp 1579 89
all 1580
imp 1581 89
+ 1455 127
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1582 1588
imp 1589 89
imp 1590 89
imp 1447 1591
imp 1592 89
imp 1593 89
imp 345 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
= 160 1118
imp 1603 89
all 1604
imp 1605 89
imp 1606 1491
all 1607
all 1608
s 698
* 1610 5
s 1611
= 374 1612
imp 1613 89
all 1614
imp 1615 89
* 1 1612
+ 1617 112
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1616 1623
imp 1624 89
imp 1625 89
imp 1609 1626
imp 1627 89
imp 1628 89
imp 345 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1053 1544
all 1638
all 1639
imp 1640 1097
imp 1641 89
imp 1642 89
imp 345 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 1561
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1637 1656
imp 436 1544
all 1658
all 1659
imp 1660 473
imp 1661 89
imp 1662 89
imp 345 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
* 5 884
s 1672
+ 1673 1
= 1674 356
imp 1675 89
all 1676
imp 1677 89
+ 361 1672
= 127 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
imp 280 1686
imp 488 1687
all 1688
all 1689
imp 1690 524
imp 1691 89
imp 1692 89
imp 345 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
* 1 437
= 5 1702
imp 1703 89
imp 1701 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1671 1709
all 1710
spec 546 127 690
spec 1711 112 1712
spec 1657 5 1713
mp 1602 1714 690
* 5 213
* 17 350
= 1717 1
= 1 112
mp 1573 690 690
intro 1720
intro 1721
mp 1575 690 1722
intro 1723
dne 1724
refl 17
law 1726
subst 1719 17 1506 1725 1727
= 1717 1559
imp 1494 1038
imp 1730 89
imp 1731 89
imp 345 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
= 657 1059
imp 1741 89
all 1742
imp 1743 89
+ 1064 213
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
imp 1752 89
imp 1640 1753
imp 1754 89
imp 1755 89
imp 345 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1651 1373
imp 1764 1765
imp 1114 1687
all 1767
all 1768
imp 1769 1134
imp 1770 89
imp 1771 89
imp 345 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1769 1158
imp 1781 89
imp 1782 89
imp 345 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 104
imp 1780 1792
all 1793
spec 1794 5 690
spec 1766 1 1795
= 112 1716
imp 1797 89
imp 1740 1798
mp 1740 690 690
intro 1800
intro 1801
mp 1799 690 1802
intro 1803
dne 1804
mp 1740 1796 1805
mp 1505 690 690
intro 1807
intro 1808
mp 1575 690 1809
intro 1810
dne 1811
mp 1505 1806 1812
refl 1716
law 1814
subst 1729 5 1 1813 1815
subst 1718 1506 17 1728 1816
mp 1797 690 690
intro 1818
intro 1819
mp 1799 690 1820
intro 1821
dne 1822
subst 881 1716 17 1817 1823
mp 764 690 1824
intro 1825
gen 1826
mp 1578 1715 1827
intro 1828
dne 1829
mp 37 690 1830
intro 1831
gen 1832
mp 1440 1572 1833
intro 1834
dne 1835
intro 1836
intro 1837
gen 1838
gen 1839
intro 1840
gen 1841
mp 1329 1403 1842
gen 1843
mp 577 1264 1844
intro 1845
imp 1440 89
= 112 1506
imp 1848 89
imp 1505 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
* 214 17
s 1855
= 7 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 5
= 112 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
imp 1869 89
all 1870
= 213 273
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 271 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
all 1881
spec 430 5 690
spec 1882 1 1883
spec 428 112 1884
= 127 1559
imp 1886 89
imp 1651 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
spec 1890 1 690
= 127 338
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 336 1898
imp 1899 89
= 350 273
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 271 1905
imp 1906 89
= 350 1411
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1410 1912
imp 1913 89
imp 1907 1914
imp 581 1915
all 1916
all 1917
= 160 603
imp 1919 89
all 1920
imp 1921 89
+ 608 17
= 127 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 1930 89
imp 1918 1931
imp 1932 89
imp 1933 89
imp 1900 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
spec 1503 17 690
* 51 17
s 1941
= 330 1942
imp 1943 89
all 1944
imp 1945 89
* 1 1942
+ 1947 51
= 112 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1946 1953
imp 1954 89
* 159 127
s 1956
= 7 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 5
= 213 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
* 354 127
s 1971
= 492 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 490
= 213 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
imp 1970 1985
imp 488 1986
all 1987
all 1988
imp 1989 1870
imp 1990 89
imp 1991 89
imp 1955 1992
imp 1993 89
spec 1937 5 690
mp 1955 690 690
= 374 1057
imp 1997 89
all 1998
imp 1999 89
* 234 213
s 2001
= 7 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 5
= 350 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
s 234
* 2016 213
s 2017
= 1406 2018
imp 2019 89
all 2020
imp 2021 89
* 1 2018
+ 2023 1404
= 350 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2022 2029
imp 2030 89
imp 2015 2031
imp 2000 2032
* 159 350
s 2034
= 7 2035
imp 2036 89
all 2037
imp 2038 89
* 1 2035
+ 2040 5
= 437 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2039 2046
imp 2047 89
* 354 350
s 2049
= 1478 2050
imp 2051 89
all 2052
imp 2053 89
* 1 2050
+ 2055 1476
= 437 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2054 2061
imp 2062 89
imp 2048 2063
imp 1606 2064
all 2065
spec 2066 5 690
spec 2033 1 2067
+ 437 1
= 2069 698
imp 2070 89
all 2071
imp 2072 89
= 374 489
imp 2074 89
all 2075
imp 2076 89
+ 489 1
= 2078 5
imp 2079 89
all 2080
imp 2081 89
= 374 5
imp 2083 89
all 2084
imp 2085 89
imp 2082 2086
imp 2077 2087
= 212 17
imp 2089 89
all 2090
imp 2091 89
= 212 5
imp 2093 89
all 2094
imp 2095 89
imp 108 2096
imp 2092 2097
all 2098
spec 125 6 690
spec 2099 350 2100
spec 2088 432 2101
mp 488 2102 690
spec 102 350 690
mp 2073 2103 2104
mp 1268 2068 2105
mp 1970 2106 690
intro 2107
intro 2108
gen 2109
gen 2110
mp 1989 690 2111
mp 1869 2112 690
intro 2113
mp 1991 1996 2114
intro 2115
mp 1994 1995 2116
intro 2117
mp 1939 1940 2118
intro 2119
mp 1505 690 2120
* 1272 17
s 2122
= 353 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 351
= 112 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
= 212 2123
imp 2137 89
all 2138
imp 2139 89
+ 2128 127
= 112 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
* 1448 112
s 2149
= 657 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 213
= 127 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
= 7 2150
imp 2164 89
all 2165
imp 2166 89
+ 2155 5
= 127 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 881
imp 2163 2176
* 1610 127
s 2178
= 160 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 17
= 213 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
= 7 2179
imp 2193 89
all 2194
imp 2195 89
+ 2184 5
= 213 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2196 2202
imp 2203 89
imp 2204 104
imp 2192 2205
all 2206
= 160 2002
imp 2208 89
all 2209
imp 2210 89
+ 2007 17
= 350 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2211 2217
imp 2218 89
imp 2015 104
imp 2219 2220
all 2221
all 2222
= 437 302
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 300 2228
imp 2229 89
= 437 314
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 313 2235
imp 2236 89
imp 2237 104
imp 2230 2238
all 2239
all 2240
all 2241
spec 327 17 690
spec 2242 5 2243
spec 2223 211 2244
spec 2207 112 2245
spec 2177 1506 2246
mp 2148 2247 690
= 657 214
imp 2249 89
all 2250
imp 2251 89
= 798 432
imp 2253 89
all 2254
imp 2255 89
* 432 112
s 2257
= 7 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 5
= 127 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
= 440 2150
imp 2272 89
all 2273
imp 2274 89
+ 2155 438
= 127 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
imp 2271 2283
imp 2256 2284
imp 1268 1986
all 2286
spec 2287 127 690
spec 2285 1 2288
spec 92 211 690
mp 2252 2289 2290
mp 1869 2291 690
mp 2136 2248 2292
mp 1848 2121 2293
intro 2294
mp 1851 1893 2295
intro 2296
mp 1892 690 2297
intro 2298
gen 2299
mp 1871 1885 2300
intro 2301
dne 2302
intro 2303
mp 472 690 690
intro 2305
intro 2306
mp 474 690 2307
intro 2308
dne 2309
mp 472 2304 2310
intro 2311
mp 456 690 690
intro 2313
intro 2314
mp 474 690 2315
intro 2316
dne 2317
mp 456 2312 2318
intro 2319
mp 475 690 690
intro 2321
intro 2322
mp 477 690 2323
intro 2324
dne 2325
mp 475 2320 2326
intro 2327
mp 345 690 690
intro 2329
intro 2330
mp 477 690 2331
intro 2332
dne 2333
mp 345 2328 2334
intro 2335
mp 478 2336 690
mp 1854 690 2337
intro 2338
gen 2339
mp 480 690 2340
intro 2341
dne 2342
mp 1847 690 2343
intro 2344
gen 2345
mp 483 690 2346
intro 2347
dne 2348
intro 2349
gen 2350
gen 2351
gen 2352
mp 547 1846 2353
intro 2354
imp 289 89
all 2356
* 296 1
+ 2358 5
= 2359 17
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 313 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
* 176 5
spec 419 2370 690
spec 2369 17 2371
imp 321 89
all 2373
imp 2374 89
spec 2373 1 690
= 2359 213
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 313 2381
imp 2382 89
imp 2383 321
* 159 213
s 2385
= 7 2386
imp 2387 89
all 2388
imp 2389 89
* 2386 1
+ 2391 5
= 2392 350
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
* 1 2386
+ 2400 5
= 350 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2390 2406
imp 2407 89
imp 2399 2408
all 2409
= 282 437
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 271 2415
imp 2416 89
= 437 273
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 271 2422
imp 2423 89
imp 2417 2424
all 2425
all 2426
spec 424 112 690
spec 2427 17 2428
spec 2410 5 2429
spec 2384 1 2430
mp 289 2431 690
mp 280 2376 2432
intro 2433
mp 2375 690 2434
intro 2435
gen 2436
mp 2357 2372 2437
intro 2438
dne 2439
gen 2440
gen 2441
gen 2442
mp 431 2355 2443
intro 2444
mp 271 690 690
intro 2446
intro 2447
mp 288 690 2448
intro 2449
dne 2450
mp 271 690 2451
mp 286 690 690
intro 2453
intro 2454
mp 288 690 2455
intro 2456
dne 2457
spec 304 1 690
= 213 1
* 296 5
+ 2461 17
= 2462 42
= 2358 301
spec 66 267 690
spec 2464 1 2465
refl 282
law 2467
subst 2463 281 272 2466 2468
= 1 2462
subst 2470 282 127 690 2468
subst 2460 282 273 2469 2471
mp 274 2459 2472
intro 2473
mp 306 690 2474
intro 2475
gen 2476
mp 285 2458 2477
intro 2478
dne 2479
mp 277 2452 2480
intro 2481
intro 2482
gen 2483
gen 2484
gen 2485
gen 2486
mp 425 2445 2487
intro 2488
= 252 159
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 251 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 418 2499
all 2500
= 7 159
imp 2502 89
all 2503
imp 2504 89
* 159 1
+ 2506 5
= 2507 0
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
ind 418
+ 58 0
= 2519 0
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 407 2524
imp 2525 89
spec 2515 0 690
spec 407 1 690
mp 407 690 2528
* 176 0
+ 2530 0
= 2531 0
spec 2521 0 690
* 6 0
+ 2534 0
= 2535 1
mul0 176
law 2537
add0 2530
law 2539
subst 2536 2530 0 2538 2540
mp 2532 2533 2541
intro 2542
mp 2523 2529 2543
intro 2544
mp 2526 2527 2545
intro 2546
mp 2517 2518 2547
= 7 211
imp 2549 89
all 2550
imp 2551 89
+ 222 5
= 2553 234
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2552 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
mp 412 690 690
intro 2564
intro 2565
mp 414 690 2566
intro 2567
dne 2568
= 7 214
imp 2570 89
all 2571
imp 2572 89
* 214 1
+ 2574 5
= 2575 211
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
= 6 234
imp 2586 89
+ 354 1
= 2588 211
imp 2589 89
all 2590
imp 2591 89
+ 222 159
= 2593 234
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2592 2598
imp 2599 89
spec 2583 6 690
= 160 211
imp 2602 89
all 2603
imp 2604 89
= 159 1
imp 2606 89
+ 2016 1
= 2608 5
imp 2609 89
all 2610
imp 2611 89
imp 2607 2612
imp 2086 2613
spec 198 6 690
spec 2614 234 2615
mp 2605 2616 690
mp 2587 2617 690
mp 2592 690 2618
+ 239 6
= 2620 159
spec 2595 1 690
+ 219 159
= 2623 1
s 252
+ 219 17
s 2626
= 2627 176
refl 2625
law 2629
subst 2628 252 17 690 2630
addS 239 5
law 2632
subst 2624 2625 159 2631 2633
mp 2621 2622 2634
intro 2635
mp 2597 2619 2636
intro 2637
mp 2600 2601 2638
intro 2639
mp 2585 690 2640
intro 2641
= 403 211
imp 2643 89
all 2644
imp 2645 89
+ 222 0
= 2647 234
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
spec 2583 0 690
spec 407 112 690
mp 2646 690 2656
* 234 176
+ 2658 0
= 2659 159
spec 2649 176 690
* 211 6
+ 2662 0
= 2663 1
+ 239 234
+ 219 211
= 2666 1
+ 64 1
+ 64 159
= 2668 2669
= 1 211
= 1 159
refl 6
law 2673
subst 2672 6 234 690 2674
refl 234
law 2676
subst 2671 234 6 2675 2677
+ 58 6
refl 2679
law 2680
subst 2670 6 234 2678 2681
subst 2667 2620 159 2634 2682
mulS 234 1
law 2684
add0 2658
law 2686
subst 2664 2658 2665 2685 2687
subst 2664 2665 159 2683 2688
mp 2660 2661 2689
intro 2690
mp 2651 2657 2691
intro 2692
mp 2654 2655 2693
intro 2694
mp 2585 690 2695
intro 2696
mp 2587 2642 2697
intro 2698
dne 2699
mp 2585 690 2700
intro 2701
gen 2702
mp 411 2569 2703
intro 2704
dne 2705
intro 2706
mp 251 690 690
intro 2708
intro 2709
mp 414 690 2710
intro 2711
dne 2712
mp 251 2707 2713
mp 2563 690 2714
intro 2715
gen 2716
mp 417 690 2717
intro 2718
dne 2719
intro 2720
gen 2721
mp 2501 2548 2722
gen 2723
mp 420 2489 2724
intro 2725
imp 97 407
spec 166 0 690
spec 2727 1 2728
spec 97 1 690
mp 97 2729 2730
gen 2731
mp 408 2726 2732
intro 2733
= 5 51
= 17 51
= 212 1942
imp 2737 89
all 2738
imp 2739 89
+ 1947 127
= 112 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2740 2746
imp 2747 89
= 7 1942
imp 2749 89
all 2750
imp 2751 89
+ 1947 5
= 112 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2759 89
= 112 1
imp 2760 2761
imp 2748 2762
* 51 112
s 2764
= 160 2765
imp 2766 89
all 2767
imp 2768 89
* 1 2765
+ 2770 17
= 127 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
= 7 2765
imp 2779 89
all 2780
imp 2781 89
+ 2770 5
= 127 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 104
imp 2778 2791
all 2792
= 350 302
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 300 2798
imp 2799 89
= 350 314
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 313 2805
imp 2806 89
imp 2807 104
imp 2800 2808
all 2809
all 2810
all 2811
spec 327 5 690
spec 2812 1 2813
spec 325 0 2814
spec 2793 17 2815
spec 2763 51 2816
mp 386 2817 690
mp 345 2818 690
intro 2819
mp 386 690 690
intro 2821
intro 2822
mp 388 690 2823
intro 2824
dne 2825
mp 386 2820 2826
intro 2827
mp 373 690 690
intro 2829
intro 2830
mp 388 690 2831
intro 2832
dne 2833
mp 373 2828 2834
intro 2835
mp 389 690 690
intro 2837
intro 2838
mp 391 690 2839
intro 2840
dne 2841
mp 389 2836 2842
intro 2843
mp 391 690 2331
intro 2845
dne 2846
mp 345 2844 2847
intro 2848
mp 392 2849 690
mp 2736 690 2850
intro 2851
gen 2852
mp 394 690 2853
intro 2854
dne 2855
mp 2735 690 2856
intro 2857
gen 2858
mp 397 690 2859
intro 2860
dne 2861
intro 2862
gen 2863
gen 2864
mp 402 2734 2865
intro 2866
+ 2358 17
= 2868 213
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 300 2873
imp 2874 89
* 211 213
s 2876
= 374 2877
imp 2878 89
all 2879
imp 2880 89
* 2877 1
+ 2882 112
= 2883 350
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
= 7 2877
imp 2891 89
all 2892
imp 2893 89
+ 2882 5
= 2895 350
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2894 2900
imp 2901 89
imp 2902 1373
imp 2890 2903
* 214 350
s 2905
= 160 2906
imp 2907 89
all 2908
imp 2909 89
* 2906 1
+ 2911 17
= 2912 437
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
= 7 2906
imp 2920 89
all 2921
imp 2922 89
+ 2911 5
= 2924 437
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 104
imp 2919 2932
all 2933
= 240 489
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 238 2939
imp 2940 89
= 252 489
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 251 2946
imp 2947 89
imp 2948 104
imp 2941 2949
all 2950
all 2951
spec 264 127 690
spec 2952 266 2953
spec 2934 5 2954
spec 2904 1 2955
* 1 2877
+ 2957 5
= 350 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2894 2963
imp 2964 89
imp 2965 2902
* 2035 1
+ 2967 5
= 2968 437
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2039 2973
imp 2974 89
imp 2048 2975
all 2976
= 489 273
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 271 2982
imp 2983 89
= 282 489
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 271 2989
imp 2990 89
imp 2984 2991
all 2992
all 2993
spec 293 127 690
spec 2994 112 2995
spec 2977 17 2996
spec 2966 5 2997
mp 309 2998 690
mp 2875 2956 2999
spec 2966 1 2997
mp 321 3001 690
mp 2383 3000 3002
intro 3003
intro 3004
gen 3005
gen 3006
gen 3007
gen 3008
gen 3009
mp 328 2867 3010
intro 3011
mp 279 690 2448
intro 3013
dne 3014
mp 271 690 3015
mp 277 690 690
intro 3017
intro 3018
mp 279 690 3019
intro 3020
dne 3021
spec 2870 1 690
= 2462 1
= 1 213
refl 127
law 3026
subst 3025 127 273 690 3027
subst 3024 273 127 3028 2469
mp 283 3023 3029
intro 3030
mp 2872 690 3031
intro 3032
gen 3033
mp 276 3022 3034
intro 3035
dne 3036
mp 286 3016 3037
intro 3038
intro 3039
gen 3040
gen 3041
gen 3042
gen 3043
mp 294 3012 3044
intro 3045
imp 224 89
all 3047
= 220 2626
+ 1 127
+ 1 112
= 3050 3051
= 127 112
imp 3052 3053
+ 1 213
= 3055 13
= 213 5
imp 3056 3057
all 3058
spec 46 112 690
spec 3059 17 3060
spec 3054 219 3061
+ 1855 127
= 3063 1
= 350 1
+ 2574 112
+ 1855 112
= 3066 3067
= 1 17
= 8 112
imp 3070 89
all 3071
imp 3072 89
imp 3073 1373
imp 121 3074
spec 202 5 690
spec 3075 1 3076
= 374 214
imp 3078 89
all 3079
imp 3080 89
= 212 432
imp 3082 89
all 3083
imp 3084 89
+ 509 112
= 3086 350
+ 2574 127
= 3088 350
imp 3089 187
imp 3087 3090
imp 3085 3091
= 657 698
imp 3093 89
all 3094
imp 3095 89
+ 602 127
= 3097 437
* 432 1
+ 3099 213
= 3100 437
imp 3101 187
imp 3098 3102
imp 3096 3103
all 3104
= 798 1057
imp 3106 89
all 3107
imp 3108 89
+ 699 213
= 3110 489
* 698 1
+ 3112 17
= 3113 489
imp 3114 187
imp 3111 3115
imp 3109 3116
all 3117
all 3118
= 212 1118
imp 3120 89
all 3121
imp 3122 89
+ 1058 112
= 3124 634
* 1057 1
+ 3126 17
= 3127 634
imp 3128 187
imp 3125 3129
imp 3123 3130
all 3131
all 3132
all 3133
= 220 726
= 223 726
imp 3136 187
imp 3135 3137
imp 218 3138
all 3139
all 3140
all 3141
all 3142
spec 232 213 690
spec 3143 127 3144
spec 3134 17 3145
spec 3119 112 3146
spec 3105 1 3147
spec 3092 5 3148
mp 3081 3149 690
mp 224 3150 690
mp 221 3151 690
mp 108 3077 3152
= 657 432
imp 3154 89
all 3155
imp 3156 89
= 3063 350
= 3066 350
imp 3159 3073
imp 3158 3160
imp 3157 3161
= 798 698
imp 3163 89
all 3164
imp 3165 89
+ 602 213
= 3167 437
+ 3099 127
= 3169 437
imp 3170 187
imp 3168 3171
imp 3166 3172
all 3173
= 845 1057
imp 3175 89
all 3176
imp 3177 89
+ 699 350
= 3179 489
imp 3180 3115
imp 3178 3181
all 3182
all 3183
spec 3134 112 3145
spec 3184 17 3185
spec 3174 5 3186
spec 3162 1 3187
mp 218 3188 690
mp 221 3189 690
mp 224 3190 690
mp 187 3153 3191
refl 5
law 3193
subst 3069 5 1 3192 3194
subst 1374 1 5 3195 1394
refl 2626
law 3197
subst 3068 5 1 3196 3198
= 1 3086
refl 223
law 3201
subst 3200 223 213 690 3202
subst 3065 223 2626 3199 3203
subst 3064 213 2626 3204 690
mp 3049 3062 3205
mp 764 690 3206
intro 3207
gen 3208
mp 3048 690 3209
intro 3210
dne 3211
mp 37 690 3212
intro 3213
gen 3214
mp 243 690 3215
intro 3216
dne 3217
intro 3218
mp 256 690 690
intro 3220
intro 3221
mp 258 690 3222
intro 3223
dne 3224
mp 256 3219 3225
intro 3226
mp 258 690 2710
intro 3228
dne 3229
mp 251 3227 3230
intro 3231
mp 259 3232 690
intro 3233
mp 244 690 690
intro 3235
intro 3236
mp 246 690 3237
intro 3238
dne 3239
mp 244 3234 3240
intro 3241
mp 238 690 690
intro 3243
intro 3244
mp 246 690 3245
intro 3246
dne 3247
mp 238 3242 3248
intro 3249
mp 247 3250 690
intro 3251
intro 3252
gen 3253
gen 3254
gen 3255
gen 3256
mp 265 3046 3257
intro 3258
s 3063
+ 3260 1
= 3261 3063
imp 3262 89
all 3263
imp 3264 89
spec 172 220 690
+ 3086 1
= 3267 3063
imp 3268 89
all 3269
imp 3270 89
= 3261 3086
imp 3272 89
all 3273
imp 3274 89
+ 2257 213
s 3276
+ 3277 1
* 432 17
+ 3279 127
= 3278 3280
imp 3281 89
all 3282
imp 3283 89
+ 3280 1
= 3285 5
imp 3286 89
all 3287
imp 3288 89
= 3278 5
imp 3290 89
all 3291
imp 3292 89
imp 3289 3293
imp 3284 3294
* 698 127
+ 3296 350
s 3297
+ 3298 1
= 3299 17
imp 3300 89
all 3301
imp 3302 89
= 3299 5
imp 3304 89
all 3305
imp 3306 89
imp 108 3307
imp 3303 3308
all 3309
s 220
spec 125 3311 690
spec 3310 223 3312
spec 3295 220 3313
+ 1855 214
+ 3315 1
= 3316 3086
imp 3317 89
all 3318
imp 3319 89
= 3261 3315
imp 3321 89
all 3322
imp 3323 89
+ 2257 432
= 3278 3325
imp 3326 89
all 3327
imp 3328 89
+ 3325 1
= 3330 5
imp 3331 89
all 3332
imp 3333 89
imp 3334 3293
imp 3329 3335
spec 3310 2666 3312
spec 3336 223 3337
+ 1855 211
+ 3339 1
= 3340 3315
imp 3341 89
all 3342
imp 3343 89
= 3261 3339
imp 3345 89
all 3346
imp 3347 89
+ 2257 214
= 3278 3349
imp 3350 89
all 3351
imp 3352 89
+ 3349 1
= 3354 5
imp 3355 89
all 3356
imp 3357 89
imp 3358 3293
imp 3353 3359
+ 219 234
spec 3310 3361 3312
spec 3360 2666 3362
= 3311 3361
= 3260 1
imp 3365 3293
spec 110 3311 690
spec 3366 3361 3367
= 1 3339
addS 219 112
law 3370
refl 3361
law 3372
subst 3369 3361 3311 3371 3373
mp 3364 3368 3374
mp 3348 3363 3375
+ 1855 1
= 3377 1855
imp 3378 89
all 3379
imp 3380 89
+ 2257 1
= 3382 2257
imp 3383 89
all 3384
imp 3385 89
= 657 5
imp 3387 89
all 3388
imp 3389 89
+ 2257 5
= 3354 3391
imp 3392 89
all 3393
imp 3394 89
imp 3390 3395
imp 3386 3396
+ 3296 1
= 3398 3296
imp 3399 89
all 3400
imp 3401 89
+ 3296 17
+ 3403 1
+ 3296 5
= 3404 3405
imp 3406 89
all 3407
imp 3408 89
imp 108 3409
imp 3402 3410
all 3411
* 1057 213
+ 3413 1
= 3414 112
imp 3415 89
all 3416
imp 3417 89
+ 3413 17
+ 3419 1
= 3420 135
imp 3421 89
all 3422
imp 3423 89
imp 108 3424
imp 3418 3425
all 3426
all 3427
spec 144 219 690
spec 3428 219 3429
spec 3412 234 3430
spec 3397 211 3431
spec 92 219 690
mp 3381 3432 3433
mp 218 3434 690
mp 3344 3376 3435
mp 3324 3338 3436
+ 509 1
= 3438 3086
imp 3439 89
all 3440
imp 3441 89
= 3316 509
imp 3443 89
all 3444
imp 3445 89
= 3330 3279
imp 3447 89
all 3448
imp 3449 89
+ 3279 1
= 3451 5
imp 3452 89
all 3453
imp 3454 89
imp 3455 3334
imp 3450 3456
+ 3296 698
+ 3458 1
= 3459 17
imp 3460 89
all 3461
imp 3462 89
= 3459 5
imp 3464 89
all 3465
imp 3466 89
imp 108 3467
imp 3463 3468
all 3469
spec 125 2666 690
spec 3470 222 3471
spec 3457 223 3472
* 214 159
+ 3474 1
= 3475 509
imp 3476 89
all 3477
imp 3478 89
= 3316 3474
imp 3480 89
all 3481
imp 3482 89
* 432 234
= 3330 3484
imp 3485 89
all 3486
imp 3487 89
+ 3484 1
= 3489 5
imp 3490 89
all 3491
imp 3492 89
imp 3493 3334
imp 3488 3494
spec 3470 2662 3471
spec 3495 222 3496
= 2666 2662
= 3315 1
imp 3499 3334
spec 110 2666 690
spec 3500 2662 3501
= 1 3474
mulS 211 5
law 3504
refl 2662
law 3506
subst 3503 2662 2666 3505 3507
mp 3498 3502 3508
mp 3483 3497 3509
= 3489 602
imp 3511 89
all 3512
imp 3513 89
imp 2086 3514
imp 2256 3515
= 845 698
imp 3517 89
all 3518
imp 3519 89
* 698 17
+ 3521 1
= 3522 699
imp 3523 89
all 3524
imp 3525 89
imp 108 3526
imp 3520 3527
all 3528
+ 1057 1
= 3530 112
imp 3531 89
all 3532
imp 3533 89
* 1057 17
+ 3535 1
= 3536 148
imp 3537 89
all 3538
imp 3539 89
imp 108 3540
imp 3534 3541
all 3542
all 3543
spec 157 211 690
spec 3544 211 3545
spec 3529 6 3546
spec 3516 1 3547
mp 2252 3548 2290
mp 195 3549 690
mp 3479 3510 3550
mp 3446 3473 3551
= 223 223
spec 3440 17 690
mp 3553 3554 3202
intro 3555
mp 3442 3552 3556
mp 3320 3437 3557
mp 3275 3314 3558
= 223 220
= 3086 1
imp 3561 3289
spec 110 223 690
spec 3562 220 3563
= 1 3063
refl 220
law 3566
subst 3565 220 213 690 3567
subst 3561 213 220 3568 690
mp 3560 3564 3569
mp 3271 3559 3570
mp 3265 3266 3571
intro 3572
imp 187 89
spec 209 1 690
spec 208 5 3575
mp 3574 3576 690
mp 195 3573 3577
intro 3578
dne 3579
intro 3580
intro 3581
intro 3582
gen 3583
gen 3584
gen 3585
gen 3586
gen 3587
gen 3588
mp 233 3259 3589
intro 3590
imp 1374 89
spec 198 1 690
spec 197 5 3593
imp 121 89
imp 3595 3073
spec 189 5 690
spec 3596 1 3597
mp 183 3598 690
mp 187 3594 3599
imp 1373 121
spec 110 5 690
spec 3601 1 3602
subst 1374 1 5 690 1394
mp 104 3603 3604
mp 108 690 3605
intro 3606
mp 3592 3600 3607
intro 3608
gen 3609
gen 3610
mp 210 3591 3611
intro 3612
= 160 17
imp 3614 89
all 3615
imp 3616 89
spec 172 5 690
= 374 17
imp 3619 89
all 3620
imp 3621 89
imp 108 2086
imp 3622 3623
spec 2099 1 2100
spec 3624 5 3625
imp 1373 89
imp 3627 2086
imp 121 3628
spec 198 5 690
spec 3629 1 3630
mp 108 3631 690
mp 191 3632 690
mp 195 3626 3633
mp 187 3634 690
mp 3617 3618 3635
intro 3636
dne 3637
intro 3638
intro 3639
gen 3640
gen 3641
mp 203 3613 3642
intro 3643
spec 181 1 690
mp 175 3645 690
= 212 112
imp 3647 89
all 3648
imp 3649 89
spec 3648 1 690
+ 211 5
= 3652 1
= 1 133
refl 135
law 3655
subst 3654 135 17 690 3656
subst 1719 17 135 3657 1727
= 3652 128
subst 3069 5 176 690 3194
+ 51 3051
+ 112 176
+ 127 6
= 1 3663
= 3663 1
+ 112 403
+ 51 5
+ 127 3667
= 3668 1
+ 51 113
+ 127 5
+ 51 3671
= 3672 403
= 128 3050
spec 15 112 690
spec 3674 1 3675
refl 3670
law 3677
subst 3673 113 3051 3676 3678
+ 127 403
+ 51 128
= 3680 3681
+ 213 8
+ 213 1
+ 5 3684
= 3683 3685
all 3686
spec 34 112 690
spec 3687 51 3688
spec 3682 1 3689
subst 3669 3670 3661 3679 3690
= 3663 128
= 6 1
+ 1 51
spec 15 1 690
spec 14 51 3695
+ 5 51
= 1 3697
= 3697 1
+ 1 0
s 3700
+ 5 0
s 3702
= 3703 176
add0 1
law 3705
refl 3701
law 3707
subst 3704 3700 1 3706 3708
addS 1 0
law 3710
subst 3699 3701 176 3709 3711
refl 3694
law 3713
subst 3698 3694 176 3712 3714
subst 3693 3694 403 3696 3715
refl 3662
law 3717
subst 3692 176 403 3716 3718
subst 3665 3666 3661 3691 3719
subst 3664 3662 3661 3720 3718
+ 51 112
+ 3722 1
+ 51 127
+ 3724 5
= 3725 1
+ 3724 1
= 3727 3681
+ 3667 1
+ 51 8
= 3729 3730
all 3731
spec 23 51 690
spec 3732 112 3733
spec 3728 1 3734
subst 3726 3670 3661 3679 3735
= 3652 13
= 211 1
+ 112 51
spec 3674 51 3675
+ 127 51
= 1 3741
= 3741 1
+ 112 0
s 3744
+ 127 0
s 3746
= 3747 176
add0 112
law 3749
refl 3745
law 3751
subst 3748 3744 112 3750 3752
addS 112 0
law 3754
subst 3743 3745 234 3753 3755
refl 3739
law 3757
subst 3742 3739 234 3756 3758
subst 3738 3739 3722 3740 3759
refl 374
law 3761
subst 3737 234 3722 3760 3762
subst 3653 3723 3661 3736 3763
subst 3653 3661 3662 3721 3764
subst 3659 176 5 3660 3765
subst 3653 135 17 3658 3766
mp 3619 3651 3767
intro 3768
mp 3650 690 3769
intro 3770
gen 3771
mp 179 3646 3772
intro 3773
dne 3774
mp 3622 690 3775
intro 3776
= 112 113
subst 1374 1 0 690 1394
= 1 3744
+ 17 0
add0 17
law 3782
refl 3781
law 3784
subst 3780 3781 17 3783 3785
subst 3778 0 1 3779 3786
subst 2761 25 5 690 3787
mp 37 690 3788
intro 3789
dne 3790
mp 3622 690 3791
intro 3792
mp 175 3777 3793
intro 3794
dne 3795
mp 3622 690 3796
intro 3797
gen 3798
mp 107 690 3799
intro 3800
dne 3801
intro 3802
intro 3803
gen 3804
gen 3805
mp 199 3644 3806
intro 3807
imp 195 89
= 8 159
imp 3810 89
all 3811
imp 3812 89
imp 3809 3813
all 3814
imp 189 3815
all 3816
imp 97 89
= 8 0
imp 3819 89
all 3820
imp 3821 89
imp 3818 3822
all 3823
ind 189
mp 97 690 2730
intro 3826
dne 3827
intro 3828
gen 3829
mp 3824 3825 3830
= 25 234
imp 3832 89
all 3833
imp 3834 89
= 8 211
imp 3836 89
all 3837
imp 3838 89
spec 166 1 690
spec 165 17 3840
= 128 5
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
= 8 127
imp 3847 89
all 3848
imp 3849 89
imp 3846 3850
spec 3851 1 690
= 212 6
imp 3853 89
all 3854
imp 3855 89
imp 3845 3856
spec 166 17 690
spec 3857 1 3858
mp 121 3859 690
subst 2096 176 5 3660 3860
mp 3622 690 3861
intro 3862
mp 3595 3852 3863
mp 3073 3841 3864
subst 3839 176 5 3660 3865
mp 3835 690 3866
intro 3867
gen 3868
mp 179 3646 3869
intro 3870
dne 3871
mp 3813 690 3872
intro 3873
= 8 234
imp 3875 89
all 3876
imp 3877 89
spec 97 6 690
subst 3878 0 1 3779 3879
mp 3813 690 3880
intro 3881
mp 175 3874 3882
intro 3883
dne 3884
intro 3885
gen 3886
intro 3887
gen 3888
mp 3817 3831 3889
mp 190 3808 3890
intro 3891
= 176 0
imp 3893 89
= 6 176
imp 3895 89
all 3896
imp 3897 89
imp 3894 3898
imp 181 3899
all 3900
= 0 0
imp 3902 89
= 0 176
imp 3904 89
all 3905
imp 3906 89
imp 3903 3907
ind 181
refl 0
law 3910
mp 3902 690 3911
intro 3912
dne 3913
intro 3914
mp 3908 3909 3915
= 176 176
spec 3896 1 690
refl 176
law 3919
mp 3917 3918 3920
intro 3921
intro 3922
intro 3923
gen 3924
mp 3901 3916 3925
mp 182 3892 3926
intro 3927
nz 1
law 3929
+ 5 176
= 3931 3702
+ 1 6
= 3933 3700
= 6 0
imp 3934 3935
+ 1 159
= 3937 13
= 159 5
imp 3938 3939
all 3940
spec 46 176 690
spec 3941 0 3942
spec 3936 5 3943
+ 17 6
= 3945 1
+ 159 5
= 3947 1
= 1 3781
add0 5
law 3950
refl 3702
law 3952
subst 3949 3702 5 3951 3953
subst 3948 5 3702 3954 690
+ 51 13
= 1 3947
+ 51 17
+ 3958 5
= 3959 1
+ 51 18
= 3961 403
= 25 42
spec 15 5 690
spec 3963 1 3964
refl 3730
law 3966
subst 3962 8 13 3965 3967
+ 3958 1
+ 51 25
= 3969 3970
spec 3732 5 3733
spec 3971 1 3972
subst 3960 3730 3956 3968 3973
= 3947 13
spec 3963 51 3964
+ 17 51
= 1 3977
= 3977 1
s 3781
= 3980 176
refl 3703
law 3982
subst 3981 3702 5 3951 3983
addS 5 0
law 3985
subst 3979 3703 6 3984 3986
refl 3697
law 3988
subst 3978 3697 6 3987 3989
subst 2606 3697 3667 3976 3990
refl 7
law 3992
subst 3975 6 3667 3991 3993
subst 3948 3729 3956 3974 3994
subst 3957 7 3956 3995 3993
+ 5 403
+ 17 3667
= 3998 1
+ 17 403
= 4000 3970
+ 112 8
+ 5 113
= 4002 4003
all 4004
spec 34 5 690
spec 4005 51 4006
spec 4001 1 4007
subst 3999 3730 3956 3968 4008
= 3945 25
refl 3931
law 4011
subst 4010 176 403 3716 4012
subst 3946 3997 3956 4009 4013
subst 3946 3956 7 3996 4014
subst 3946 7 3702 3955 4015
mp 3932 3944 4016
mp 3893 3930 4017
mp 89 690 4018
intro 4019
gen 4020
mp 170 690 4021
intro 4022
dne 4023
intro 4024
gen 4025
mp 173 3928 4026
intro 4027
= 374 159
imp 4029 89
all 4030
imp 4031 89
spec 4030 1 690
+ 234 5
= 4034 176
= 1 135
refl 25
law 4037
subst 4036 25 5 690 4038
subst 3069 5 25 4039 3194
= 4034 1
+ 51 42
s 25
s 135
= 1 4044
= 4044 1
+ 42 51
+ 5 112
+ 4048 51
= 4049 1
+ 1 3958
= 3997 3730
spec 34 1 690
spec 33 51 4053
spec 4052 17 4054
+ 1 3977
+ 5 3739
= 4057 8
= 113 3051
spec 15 17 690
spec 4059 51 4060
refl 4056
law 4062
subst 4058 3977 3958 4061 4063
+ 4048 1
= 4065 4003
spec 23 1 690
spec 22 17 4067
spec 4066 51 4068
subst 4050 4056 4051 4064 4069
subst 4050 4051 4042 4055 4070
s 42
= 1 4049
+ 42 0
s 4074
+ 4048 0
s 4076
= 4077 176
add0 42
law 4079
refl 4075
law 4081
subst 4078 4074 42 4080 4082
addS 42 0
law 4084
subst 4050 4075 4072 4083 4085
refl 4047
law 4087
subst 4073 4047 4072 4086 4088
= 4044 176
spec 4059 1 4060
refl 4043
law 4092
subst 4090 25 42 4091 4093
subst 4046 4072 4047 4089 4094
subst 4046 4047 4042 4071 4095
subst 4045 4043 4042 4096 4093
+ 3722 5
= 4098 1
+ 51 135
= 4100 403
refl 3970
law 4102
subst 4101 25 42 4091 4103
= 3723 3670
spec 3732 17 3733
spec 4105 1 4106
subst 4099 3970 4042 4104 4107
= 4034 13
= 234 1
= 1 3739
= 3739 1
= 3745 176
refl 3980
law 4114
subst 4113 3781 17 3783 4115
addS 17 0
law 4117
subst 4112 3980 159 4116 4118
refl 3977
law 4120
subst 4111 3977 159 4119 4121
subst 4110 3977 3958 4061 4122
refl 160
law 4124
subst 4109 159 3958 4123 4125
subst 4041 3969 4042 4108 4126
subst 4041 4042 4043 4097 4127
subst 4035 25 5 4040 4128
mp 161 4033 4129
intro 4130
mp 4032 690 4131
intro 4132
gen 4133
mp 107 690 4134
intro 4135
dne 4136
intro 4137
gen 4138
gen 4139
mp 167 4028 4140
intro 4141
* 213 112
+ 4143 1
= 4144 146
imp 4145 89
all 4146
imp 4147 89
* 350 127
+ 4149 1
= 4150 4143
imp 4151 89
all 4152
imp 4153 89
* 5 112
* 127 1
+ 4155 4156
+ 4143 4157
= 4158 146
spec 4152 4157 690
* 17 127
+ 4161 64
+ 4149 4162
= 4163 536
+ 213 5
+ 350 17
= 1 4166
refl 4165
law 4168
subst 4167 4165 127 690 4169
subst 3025 127 4165 4170 3027
* 4166 5
+ 4161 4172
+ 4149 4173
* 4166 1
= 4174 4175
= 1 3671
refl 113
law 4178
subst 4177 113 17 690 4179
subst 1719 17 113 4180 1727
= 4174 1
* 112 213
+ 4155 4183
+ 1506 4184
+ 64 4185
* 4165 113
* 4166 3671
= 1 4188
= 4188 1
+ 5 213
* 4191 3051
+ 17 350
+ 5 127
* 4193 4194
= 4195 1
+ 64 4155
+ 1506 4183
+ 4197 4198
* 5 17
+ 4200 4161
* 127 350
+ 351 4202
+ 4201 4203
= 4204 1
+ 4155 4198
+ 64 4206
+ 4161 4203
+ 4200 4208
+ 4200 1
= 4209 4210
+ 351 1
+ 4161 4212
+ 4161 1
+ 351 4214
= 4213 4215
+ 4183 8
+ 4183 1
+ 5 4218
= 4217 4219
all 4220
spec 34 4155 690
spec 4221 1506 4222
spec 4216 4183 4223
refl 4207
law 4225
subst 4211 4206 4185 4224 4226
+ 4201 1
+ 4200 4214
= 4228 4229
* 17 112
+ 4231 5
+ 4232 1
+ 4231 8
= 4233 4234
all 4235
spec 23 64 690
spec 4236 4155 4237
spec 4230 4198 4238
subst 4205 4207 4186 4227 4239
* 5 3051
* 213 3051
+ 4241 4242
* 17 4194
* 350 4194
+ 4244 4245
= 4246 1
+ 4197 4242
+ 4201 4245
= 4249 4228
= 4245 1
* 213 1
+ 4252 4143
* 350 5
+ 4254 4149
= 4255 1
+ 1506 4143
+ 351 4149
= 4258 4212
* 350 1
= 4260 1559
spec 66 213 690
spec 4261 112 4262
refl 4257
law 4264
subst 4259 4143 4183 4263 4265
+ 1 4149
= 4255 4267
spec 4261 1 4262
refl 4253
law 4270
subst 4268 4252 1506 4269 4271
subst 4256 4257 4198 4266 4272
* 350 8
+ 4254 4260
= 4274 4275
* 437 8
* 437 5
* 437 1
+ 4278 4279
= 4277 4280
all 4281
spec 74 213 690
spec 4282 1 4283
spec 4276 112 4284
subst 4251 4253 4198 4273 4285
refl 4248
law 4287
subst 4250 4242 4198 4286 4288
+ 1 4245
= 4246 4290
= 4244 1
+ 59 4155
+ 69 4161
+ 1 4161
= 4294 4295
* 1 17
= 70 4297
spec 66 5 690
spec 4298 1 4299
refl 4293
law 4301
subst 4296 59 64 4300 4302
* 112 8
* 112 1
+ 148 4305
= 4304 4306
all 4307
spec 74 5 690
spec 4308 1 4309
spec 72 112 4310
subst 4292 4293 4197 4303 4311
refl 4243
law 4313
subst 4291 4241 4197 4312 4314
subst 4247 4248 4199 4289 4315
* 4193 1
+ 70 4260
= 4317 4318
* 135 1
+ 4305 59
= 4320 4321
all 4322
spec 80 5 690
spec 4323 213 4324
spec 4319 3051 4325
subst 4196 4243 4199 4316 4326
subst 4196 4199 4186 4240 4327
* 4191 113
* 4193 3671
= 4330 4317
refl 4329
law 4332
subst 4331 113 3051 3676 4333
* 1 3671
= 4188 4335
+ 350 1
+ 1 350
= 4337 4338
spec 15 213 690
spec 4339 5 4340
refl 4187
law 4342
subst 4336 4165 4191 4341 4343
subst 4190 4329 4192 4334 4344
subst 4190 4192 4186 4328 4345
subst 4189 4187 4186 4346 4343
+ 1506 4155
+ 64 4348
+ 4183 4349
+ 351 4161
+ 4200 4351
+ 4202 4352
= 4353 1
+ 4183 4348
+ 64 4355
+ 4202 4351
+ 4200 4357
= 4358 4210
= 4357 1
+ 4183 4155
+ 1506 4361
+ 4202 4161
+ 351 4363
= 4364 4212
+ 4202 1
+ 1 4202
= 4366 4367
spec 15 4183 690
spec 4368 4155 4369
refl 4362
law 4371
subst 4365 4361 4184 4370 4372
+ 4202 4212
+ 351 4366
= 4374 4375
* 213 437
+ 4377 8
+ 4377 1
+ 5 4379
= 4378 4380
all 4381
spec 34 4183 690
spec 4382 1506 4383
spec 4376 4155 4384
subst 4360 4362 4185 4373 4385
refl 4356
law 4387
subst 4359 4355 4185 4386 4388
+ 4202 4210
+ 4200 4366
= 4390 4391
spec 4382 64 4383
spec 4392 4348 4393
subst 4354 4356 4186 4389 4394
* 4165 1
+ 4155 4396
+ 4183 4397
+ 4202 4173
= 4399 4366
= 4173 1
+ 64 1506
+ 4155 4402
+ 4200 351
+ 4161 4404
= 4405 1
+ 4155 1506
+ 64 4407
+ 4161 351
+ 4200 4409
= 4410 4210
= 4214 4295
spec 15 4155 690
spec 4412 1506 4413
refl 4408
law 4415
subst 4411 4407 4348 4414 4416
+ 4161 4210
= 4418 4229
spec 4221 64 4222
spec 4419 1506 4420
subst 4406 4408 4349 4417 4421
= 4173 4214
= 4172 1
* 4191 1
* 4193 5
= 4426 1
+ 59 4252
+ 69 4254
= 4429 1
+ 64 4252
+ 4200 4254
= 4432 4210
refl 4431
law 4434
subst 4433 4252 1506 4269 4435
+ 1 4254
= 4429 4437
refl 4428
law 4439
subst 4438 59 64 4300 4440
subst 4430 4431 4402 4436 4441
spec 4319 1 4325
subst 4427 4428 4402 4442 4443
= 4172 64
refl 4396
law 4446
subst 4445 4165 4191 4341 4447
subst 4424 4425 4402 4444 4448
refl 4397
law 4450
subst 4423 4396 4402 4449 4451
subst 4401 4403 4349 4422 4452
refl 4398
law 4454
subst 4400 4397 4349 4453 4455
+ 1 4173
= 4174 4457
+ 4143 4397
refl 4459
law 4460
subst 4458 4143 4183 4263 4461
subst 4182 4398 4350 4456 4462
subst 4182 4350 4186 4395 4463
subst 4182 4186 4187 4347 4464
subst 4176 113 17 4181 4465
subst 4164 4165 127 4171 4466
mp 4159 4160 4467
intro 4468
mp 4154 690 4469
intro 4470
gen 4471
mp 116 690 4472
intro 4473
dne 4474
mp 4148 690 4475
intro 4476
gen 4477
mp 131 690 4478
intro 4479
dne 4480
intro 4481
intro 4482
gen 4483
gen 4484
gen 4485
gen 4486
mp 158 4142 4487
intro 4488
+ 213 112
+ 4490 1
= 4491 133
imp 4492 89
all 4493
imp 4494 89
+ 350 127
+ 4496 1
= 4497 4490
imp 4498 89
all 4499
imp 4500 89
+ 4490 8
= 4502 133
spec 4499 8 690
+ 4496 18
= 4505 3051
+ 4166 1
= 4505 4507
= 4505 1
+ 112 213
+ 5 4510
+ 1 4511
+ 4165 113
+ 4166 3671
= 1 4514
= 4514 1
+ 4191 3051
+ 4193 4194
= 4518 1
+ 1 4510
+ 5 4520
spec 4005 1 4006
spec 32 4510 4522
+ 213 3051
+ 5 4524
+ 350 4194
+ 17 4526
= 4527 25
= 4526 1
+ 1 4490
+ 5 4496
= 4531 8
spec 4339 112 4340
refl 4530
law 4534
subst 4532 4490 4510 4533 4535
+ 350 8
+ 5 4337
= 4537 4538
+ 437 8
+ 5 2069
= 4540 4541
all 4542
spec 34 213 690
spec 4543 1 4544
spec 4539 112 4545
subst 4529 4530 4520 4536 4546
refl 4525
law 4548
subst 4528 4524 4520 4547 4549
+ 4193 1
+ 17 4337
= 4551 4552
+ 135 1
= 4554 4002
all 4555
spec 23 5 690
spec 4556 213 4557
spec 4553 3051 4558
subst 4519 4525 4521 4550 4559
subst 4519 4521 4512 4523 4560
+ 4191 113
+ 4193 3671
= 4563 4551
refl 4562
law 4565
subst 4564 113 3051 3676 4566
+ 1 3671
= 4514 4568
refl 4513
law 4570
subst 4569 4165 4191 4341 4571
subst 4516 4562 4517 4567 4572
subst 4516 4517 4512 4561 4573
subst 4515 4513 4512 4574 4571
+ 4510 13
+ 127 350
+ 5 17
+ 4577 4578
= 4579 1
+ 1 4191
+ 112 4581
+ 5 4193
+ 127 4583
= 4584 1
+ 112 4191
+ 1 4586
+ 127 4193
+ 5 4588
= 4589 8
+ 127 25
+ 17 128
= 4591 4592
spec 3687 5 3688
spec 4593 213 4594
refl 4587
law 4596
subst 4590 4586 4511 4595 4597
+ 127 8
+ 5 128
= 4599 4600
spec 3687 1 3688
spec 4601 4191 4602
subst 4585 4587 4512 4598 4603
+ 213 13
+ 112 4605
+ 350 4578
+ 127 4607
= 4608 128
= 4607 1
+ 1 4165
+ 5 4166
= 4612 8
refl 4611
law 4614
subst 4613 4165 4191 4341 4615
spec 4539 5 4545
subst 4610 4611 4581 4616 4617
refl 4606
law 4619
subst 4609 4605 4581 4618 4620
+ 4577 1
+ 127 4337
= 4622 4623
+ 4165 1
= 4625 3683
all 4626
spec 23 112 690
spec 4627 213 4628
spec 4624 13 4629
subst 4580 4606 4582 4621 4630
subst 4580 4582 4512 4604 4631
+ 4510 8
+ 4577 18
= 4634 4622
refl 4633
law 4636
subst 4635 8 13 3965 4637
+ 1 18
= 4505 4639
refl 4502
law 4641
subst 4640 4490 4510 4533 4642
subst 4509 4633 4576 4638 4643
subst 4509 4576 4512 4632 4644
subst 4509 4512 4513 4575 4645
subst 4508 113 17 4181 4646
subst 4506 4165 127 4171 4647
mp 4503 4504 4648
intro 4649
mp 4501 690 4650
intro 4651
gen 4652
mp 116 690 4653
intro 4654
dne 4655
mp 4495 690 4656
intro 4657
gen 4658
mp 131 690 4659
intro 4660
dne 4661
intro 4662
intro 4663
gen 4664
gen 4665
gen 4666
gen 4667
mp 145 4489 4668
intro 4669
= 128 17
imp 4671 89
all 4672
imp 4673 89
= 3684 112
imp 4675 89
all 4676
imp 4677 89
= 4599 17
spec 4676 8 690
+ 213 18
= 4681 1
= 4681 13
= 1 127
+ 213 17
= 1 4685
refl 3671
law 4687
subst 4686 3671 112 690 4688
refl 112
law 4690
subst 4684 112 3671 4689 4691
+ 1 4194
+ 3671 1
+ 4685 5
= 1 4695
= 4695 1
+ 4194 1
+ 17 213
+ 4699 5
= 4700 1
+ 5 3050
spec 32 127 4522
+ 17 4165
= 4704 25
= 3684 3055
spec 15 127 690
spec 4706 1 4707
refl 4600
law 4709
subst 4705 128 3050 4708 4710
+ 4699 1
+ 17 3684
= 4712 4713
spec 4556 127 4557
spec 4714 1 4715
subst 4701 4600 4702 4711 4716
subst 4701 4702 4693 4703 4717
= 4695 13
spec 4706 5 4707
refl 4694
law 4721
subst 4719 3671 4194 4720 4722
subst 4697 4698 4693 4718 4723
subst 4696 4694 4693 4724 4722
+ 127 13
+ 213 4578
= 4727 1
+ 5 4685
= 4729 8
refl 4568
law 4731
subst 4730 3671 4194 4720 4732
all 4539
spec 34 127 690
spec 4734 1 4735
spec 3686 5 4736
subst 4728 4568 4693 4733 4737
= 4681 3684
refl 4599
law 4740
subst 4739 8 13 3965 4741
subst 4682 4726 4693 4738 4742
subst 4682 4693 4694 4725 4743
subst 4683 3671 112 4692 4744
subst 4682 113 17 4181 4745
mp 4679 4680 4746
intro 4747
mp 4678 690 4748
intro 4749
gen 4750
mp 116 690 4751
intro 4752
dne 4753
mp 4674 690 4754
intro 4755
gen 4756
mp 116 690 4757
intro 4758
dne 4759
intro 4760
intro 4761
gen 4762
gen 4763
gen 4764
mp 126 4670 4765
intro 4766
= 3702 1
spec 106 0 690
= 3781 1
subst 4770 5 1 690 3951
mp 4768 4769 4771
intro 4772
intro 4773
gen 4774
gen 4775
mp 111 4767 4776
intro 4777
= 3694 176
spec 100 51 690
= 1 6
subst 4781 176 403 3716 3920
subst 3699 403 176 4782 3696
mp 4779 4780 4783
intro 4784
gen 4785
mp 103 4778 4786
intro 4787
spec 95 1 690
spec 3 1 690
mp 3 4789 4790
intro 4791
gen 4792
mp 98 4788 4793
intro 4794
= 3700 1
spec 90 0 690
mp 4796 4797 3706
intro 4798
gen 4799
mp 93 4795 4800
intro 4801
* 69 176
* 5 176
* 17 4804
= 4803 4805
imp 84 4806
all 4807
* 59 0
* 1 0
* 5 4810
= 4809 4811
ind 84
* 69 0
= 4814 1
= 0 1
* 5 0
* 17 0
= 4818 70
= 1 4817
mul0 1
law 4821
refl 4810
law 4823
subst 4820 4810 0 4822 4824
refl 4817
law 4826
subst 4819 0 4810 4825 4827
= 1 4818
mul0 5
law 4830
subst 4829 4817 0 4831 4827
subst 4816 4817 4811 4828 4832
mul0 59
law 4834
subst 4815 0 4811 4833 4835
mp 4812 4813 4836
* 112 17
* 4838 6
= 4839 1
+ 82 69
* 4838 5
+ 4842 4838
= 4843 1
+ 83 69
* 112 69
+ 4846 4838
= 4847 1
+ 59 5
* 17 4849
+ 69 17
* 112 4851
= 4852 4305
* 17 6
= 1 4854
mulS 5 1
law 4856
refl 4804
law 4858
subst 4855 4804 4849 4857 4859
refl 4850
law 4861
subst 4853 4849 4804 4860 4862
= 1 4852
+ 69 1
* 112 4865
+ 4846 4305
= 4866 4867
* 127 8
* 127 5
+ 4870 4156
= 4869 4871
all 4872
spec 74 17 690
spec 4873 59 4874
spec 4868 5 4875
subst 4864 4850 4845 4876 4862
subst 4848 4850 4805 4863 4877
+ 1 4838
= 4843 4879
refl 4841
law 4881
subst 4880 82 83 690 4882
subst 4844 4845 4805 4878 4883
mulS 69 1
law 4885
subst 4840 4841 4805 4884 4886
intro 4887
gen 4888
mp 4808 4837 4889
gen 4890
gen 4891
mp 87 4802 4892
intro 4893
+ 112 17
* 4895 5
= 4896 1
* 1 18
* 5 4895
= 4899 1
+ 4297 64
+ 4155 4200
= 4902 1
+ 70 64
+ 148 4200
+ 148 1
= 4905 4906
spec 66 1 690
spec 65 5 4908
refl 4904
law 4910
subst 4907 64 59 4909 4911
+ 1 4200
= 4902 4913
spec 65 17 4908
refl 4901
law 4916
subst 4914 4297 70 4915 4917
subst 4903 4904 77 4912 4918
* 5 113
+ 4155 59
= 4920 4921
spec 74 1 690
spec 73 17 4923
spec 4922 5 4924
subst 4900 4901 77 4919 4925
* 4895 1
* 1 4895
= 4927 4928
spec 66 18 690
spec 4929 1 4930
subst 4897 4898 77 4926 4931
gen 4932
gen 4933
gen 4934
mp 81 4894 4935
intro 4936
* 17 3931
* 17 176
+ 69 4939
= 4938 4940
imp 72 4941
all 4942
* 5 3700
+ 59 4817
= 4944 4945
ind 72
* 17 3702
= 4948 1
= 69 1
+ 59 0
+ 69 0
= 4952 4865
refl 4951
law 4954
subst 4953 0 4817 4832 4955
= 1 4952
add0 59
law 4958
subst 4957 4951 59 4959 4955
subst 4950 4951 4945 4956 4960
= 4948 70
refl 4944
law 4963
subst 4962 3700 1 3706 4964
subst 4949 59 4945 4961 4965
mp 4946 4947 4966
* 112 3945
= 4968 1
* 17 9
s 18
* 112 4971
= 4972 1
+ 68 17
* 112 18
+ 4975 112
= 4976 1
+ 71 17
+ 4838 148
+ 4979 112
= 4980 1
+ 70 17
+ 69 4982
+ 148 112
+ 4838 4984
+ 4838 1
= 4985 4986
* 112 6
= 1 4988
mulS 17 1
law 4990
refl 4939
law 4992
subst 4989 4939 4982 4991 4993
refl 4983
law 4995
subst 4987 4982 4939 4994 4996
+ 4979 1
+ 4838 4906
= 4998 4999
* 127 112
+ 5001 5
+ 5002 1
+ 5001 8
= 5003 5004
all 5005
spec 23 69 690
spec 5006 70 5007
spec 5000 17 5008
subst 4981 4983 4940 4997 5009
= 4976 3051
refl 4974
law 5012
subst 5011 68 71 690 5013
subst 4977 4978 4940 5010 5014
mulS 17 8
law 5016
subst 4973 4974 4940 5015 5017
= 4968 4305
addS 5 1
law 5020
refl 4938
law 5022
subst 5019 3931 9 5021 5023
subst 4969 4970 4940 5018 5024
intro 5025
gen 5026
mp 4943 4967 5027
gen 5028
gen 5029
mp 75 4937 5030
intro 5031
= 4804 2370
imp 65 5033
all 5034
= 4810 48
ind 65
= 4817 1
* 0 5
= 1 5039
spec 49 1 690
refl 48
law 5042
subst 5040 48 0 5041 5043
subst 5038 0 48 5044 4822
mp 5036 5037 5045
= 4854 1
= 4851 1
+ 64 5
* 6 17
= 1 5050
spec 62 1 690
spec 61 5 5052
refl 2370
law 5054
subst 5051 2370 5049 5053 5055
= 4851 42
refl 4849
law 5058
subst 5057 59 64 690 5059
subst 5048 5049 2370 5056 5060
subst 5047 4849 2370 5061 4857
intro 5062
gen 5063
mp 5035 5046 5064
gen 5065
mp 67 5032 5066
intro 5067
* 6 176
+ 4804 176
= 5069 5070
imp 61 5071
all 5072
+ 4810 0
= 2530 5074
ind 61
= 2534 1
+ 4817 0
= 1 5078
add0 4810
law 5080
refl 5074
law 5082
subst 5079 5074 4810 5081 5083
subst 4816 4810 5074 5084 4825
subst 5077 0 5074 5085 2538
mp 5075 5076 5086
* 159 6
= 5088 1
* 159 5
+ 5090 159
= 5091 1
+ 60 6
+ 69 5
+ 5094 159
= 5095 1
+ 60 5
s 5097
+ 5094 17
s 5099
= 5100 1
+ 4849 1
s 5102
+ 4851 5
s 5104
= 5105 1
+ 4849 176
+ 4851 6
= 5108 3933
refl 5107
law 5110
subst 5109 4849 4804 4860 5111
= 1 5108
addS 4849 1
law 5114
subst 5113 5107 5103 5115 5111
subst 5106 5107 5070 5112 5116
= 5100 176
+ 5094 1
+ 4865 5
= 5119 5120
+ 4838 5
+ 5122 1
+ 4986 5
= 5123 5124
all 5125
spec 29 59 690
spec 5126 1 5127
spec 5121 5 5128
refl 5098
law 5130
subst 5118 5097 5102 5129 5131
subst 5101 5103 5070 5117 5132
addS 60 5
law 5134
subst 5096 5098 5070 5133 5135
= 5091 3937
subst 5137 58 60 690 2681
subst 5092 5093 5070 5136 5138
mulS 6 1
law 5140
subst 5089 2679 5070 5139 5141
intro 5142
gen 5143
mp 5073 5087 5144
gen 5145
mp 63 5068 5146
intro 5147
* 51 176
= 5149 176
imp 56 5150
all 5151
* 51 0
= 5153 0
ind 56
mul0 51
law 5156
mp 5154 5155 5157
* 51 6
= 5159 1
+ 55 51
+ 331 51
= 5162 1
+ 55 0
s 5164
+ 331 0
s 5166
= 5167 1
s 55
= 332 176
refl 5169
law 5171
subst 5170 55 1 690 5172
= 5167 176
add0 55
law 5175
refl 5165
law 5177
subst 5174 5164 55 5176 5178
subst 5168 5169 176 5173 5179
addS 55 0
law 5181
subst 5163 5165 176 5180 5182
mulS 51 1
law 5184
subst 5160 5161 176 5183 5185
intro 5186
gen 5187
mp 5152 5158 5188
mp 57 5148 5189
intro 5190
* 5 51
= 5192 1
+ 4810 1
+ 4817 5
= 5195 1
= 5195 13
refl 5194
law 5198
subst 5197 4810 0 4822 5199
subst 5196 2 1 4790 5200
mulS 1 0
law 5202
subst 5193 5194 1 5201 5203
gen 5204
mp 54 5191 5205
intro 5206
* 0 176
= 5208 0
imp 49 5209
all 5210
* 0 0
= 5212 0
ind 49
mul0 0
law 5215
mp 5213 5214 5216
* 0 6
= 5218 1
+ 48 0
+ 5039 0
= 5221 1
add0 48
law 5223
subst 5222 48 0 690 5224
mulS 0 1
law 5226
subst 5219 5220 0 5225 5227
intro 5228
gen 5229
mp 5211 5217 5230
mp 50 5207 5231
intro 5232
= 113 25
imp 5234 764
= 128 8
= 127 5
imp 5236 5237
all 5238
spec 40 17 690
spec 5239 5 5240
spec 5235 1 5241
= 135 1
= 4048 1
spec 14 5 3695
subst 5244 13 8 5245 690
subst 5243 42 8 5246 4091
mp 36 5242 5247
intro 5248
gen 5249
gen 5250
gen 5251
mp 47 5233 5252
intro 5253
+ 17 176
= 5255 3931
imp 5256 37
imp 38 5257
all 5258
= 3702 3700
imp 5260 104
ind 38
subst 4770 3700 1 3706 690
subst 1373 3702 1 5263 3954
intro 5264
mp 5261 5262 5265
= 4043 9
inj 25 8
law 5268
+ 112 6
= 5270 1
subst 5271 3931 9 5021 690
= 1 5270
addS 17 1
law 5274
refl 5255
law 5276
subst 5273 5255 4043 5275 5277
subst 4046 5255 9 5272 5278
mp 5267 5269 5279
mp 36 690 5280
intro 5281
intro 5282
gen 5283
mp 5259 5266 5284
gen 5285
gen 5286
mp 41 5254 5287
intro 5288
+ 112 18
= 5290 1
+ 4895 5
= 5292 1
+ 4578 1
+ 17 112
+ 5295 1
+ 17 113
= 5296 5297
spec 4556 17 4557
spec 5298 1 5299
= 5292 13
spec 4059 5 4060
refl 19
law 5303
subst 5301 18 4578 5302 5304
subst 5293 5294 31 5300 5305
= 1 5292
+ 4895 1
+ 112 25
= 5308 5309
= 4694 4599
all 5311
spec 23 17 690
spec 5312 5 5313
spec 5310 1 5314
subst 5307 19 20 5315 5304
subst 5291 19 31 5306 5316
gen 5317
gen 5318
gen 5319
mp 35 5289 5320
intro 5321
+ 17 13
+ 135 17
= 1 5324
spec 5312 1 5313
spec 4555 5 5326
refl 26
law 5328
subst 5325 26 5323 5327 5329
= 5290 113
refl 20
law 5332
subst 5331 8 13 3965 5333
subst 5291 5323 26 5330 5334
subst 5293 20 26 5335 5315
gen 5336
gen 5337
gen 5338
mp 30 5322 5339
intro 5340
+ 18 176
+ 17 3931
= 5342 5343
imp 21 5344
all 5345
+ 8 0
+ 5 3700
= 5347 5348
ind 21
+ 18 0
= 5351 1
= 18 25
= 1 3702
refl 3700
law 5355
subst 5354 3700 1 3706 5356
refl 8
law 5358
subst 5353 1 3700 5357 5359
add0 8
law 5361
subst 5352 8 5348 5360 5362
mp 5349 5350 5363
+ 4895 6
= 5365 1
s 19
s 5292
= 5368 1
s 20
s 5290
= 5371 1
+ 17 9
+ 112 4971
= 5374 113
= 1 3945
subst 5376 3931 9 5021 4012
refl 5373
law 5378
subst 5375 9 3931 5377 5379
= 1 5374
addS 17 8
law 5382
subst 5381 5373 5370 5383 5379
subst 5372 5373 5343 5380 5384
= 5368 176
refl 5367
law 5387
subst 5386 19 20 690 5388
subst 5369 5370 5343 5385 5389
addS 18 1
law 5391
subst 5366 5367 5343 5390 5392
intro 5393
gen 5394
mp 5346 5364 5395
gen 5396
gen 5397
mp 24 5341 5398
intro 5399
+ 176 5
= 3931 5401
imp 14 5402
all 5403
= 3700 2
ind 14
+ 0 5
= 1 5407
refl 2
law 5409
subst 5408 2 1 4790 5410
subst 4768 1 2 5411 3706
mp 5405 5406 5412
= 4971 1
s 13
+ 6 17
= 1 5416
spec 11 1 690
spec 10 5 5418
refl 5401
law 5420
subst 5417 5401 5415 5419 5421
= 4971 176
refl 9
law 5424
subst 5423 8 13 690 5425
subst 5414 5415 5401 5422 5426
subst 3946 9 5401 5427 5021
intro 5428
gen 5429
mp 5404 5413 5430
gen 5431
mp 16 5400 5432
intro 5433
+ 6 176
s 3931
= 5435 5436
imp 10 5437
all 5438
+ 176 0
= 5440 3701
ind 10
+ 6 0
= 5443 1
subst 3895 1 3700 5357 3920
add0 176
law 5446
subst 5444 176 3701 5445 5447
mp 5441 5442 5448
+ 159 6
= 5450 1
s 7
s 3947
= 5453 1
s 9
s 4971
= 5456 176
refl 5455
law 5458
subst 5457 9 3931 5377 5459
= 5453 176
refl 5452
law 5462
subst 5461 7 9 690 5463
subst 5454 5455 5436 5460 5464
addS 6 1
law 5466
subst 5451 5452 5436 5465 5467
intro 5468
gen 5469
mp 5439 5449 5470
gen 5471
mp 12 5434 5472
intro 5473
+ 0 176
= 5475 176
imp 3 5476
all 5477
+ 0 0
= 5479 0
ind 3
add0 0
law 5482
mp 5480 5481 5483
+ 0 6
= 5485 1
s 2
s 5407
= 5488 176
refl 5487
law 5490
subst 5489 2 1 690 5491
addS 0 1
law 5493
subst 5486 5487 176 5492 5494
intro 5495
gen 5496
mp 5478 5484 5497
mp 4 5474 5498"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n2)))))))))) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)))))))))) → (n2 = n3))))))) :=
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
