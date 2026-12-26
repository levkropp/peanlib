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
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n4
* 17 0
v n2
+ 18 19
* 17 10
+ 21 2
= 20 22
= 0 10
= 19 2
imp 25 6
imp 24 26
imp 27 6
imp 23 28
imp 16 29
imp 9 30
all 31
all 32
all 33
all 34
all 35"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
= 256 256
imp 274 89
imp 254 275
imp 276 89
= 246 256
imp 278 89
imp 244 279
imp 280 89
v n6
= 217 282
imp 283 89
all 284
imp 285 89
* 218 122
+ 287 107
* 218 17
+ 289 5
= 288 290
imp 291 89
imp 286 292
imp 293 89
= 7 282
imp 295 89
all 296
imp 297 89
+ 289 1
= 299 290
imp 300 89
imp 298 301
imp 302 89
= 122 17
= 107 1
imp 305 89
imp 304 306
imp 307 89
imp 303 308
imp 294 309
+ 219 1
v n7
= 311 312
imp 313 89
all 314
imp 315 89
* 282 218
+ 317 122
* 282 107
+ 319 17
= 318 320
imp 321 89
imp 316 322
imp 323 89
= 7 312
imp 325 89
all 326
imp 327 89
* 282 5
+ 329 1
= 330 320
imp 331 89
imp 328 332
imp 333 89
= 218 5
= 122 1
imp 336 89
imp 335 337
imp 338 89
imp 334 339
imp 324 340
all 341
v n8
= 240 343
imp 344 89
all 345
imp 346 89
* 312 282
+ 348 17
* 312 122
+ 350 107
= 349 351
imp 352 89
imp 347 353
imp 354 89
= 7 343
imp 356 89
all 357
imp 358 89
* 312 5
+ 360 1
= 361 351
imp 362 89
imp 359 363
imp 364 89
= 282 5
imp 366 263
imp 367 89
imp 365 368
imp 355 369
all 370
all 371
v n9
= 240 373
imp 374 89
all 375
imp 376 89
* 343 107
+ 378 17
* 343 218
+ 380 122
= 379 381
imp 382 89
imp 377 383
imp 384 89
= 7 373
imp 386 89
all 387
imp 388 89
* 343 5
+ 390 1
= 391 381
imp 392 89
imp 389 393
imp 394 89
imp 395 265
imp 385 396
all 397
all 398
all 399
* 373 282
+ 401 218
= 246 402
imp 403 89
imp 244 404
imp 405 89
= 256 402
imp 407 89
imp 254 408
imp 409 89
imp 410 265
imp 406 411
all 412
all 413
all 414
all 415
hyp
spec 272 256 417
spec 416 122 418
spec 400 107 419
spec 372 17 420
spec 342 5 421
spec 310 1 422
mp 244 417 417
mp 278 424 417
intro 425
mp 281 423 426
mp 254 417 417
refl 256
law 429
mp 274 428 430
intro 431
mp 277 427 432
intro 433
intro 434
intro 435
gen 436
gen 437
gen 438
gen 439
gen 440
intro 441
= 218 179
imp 443 89
all 444
= 202 218
imp 446 89
all 447
imp 448 89
spec 207 122 417
= 202 239
imp 451 89
all 452
imp 453 89
= 202 216
imp 455 89
all 456
imp 457 89
= 217 5
imp 459 89
all 460
imp 461 89
imp 462 206
imp 458 463
= 202 17
imp 465 89
all 466
imp 467 89
imp 103 206
imp 468 469
all 470
spec 120 51 417
spec 471 154 472
spec 464 122 473
= 2 107
imp 475 89
all 476
imp 477 89
= 202 6
imp 479 89
all 480
imp 481 89
imp 97 482
spec 161 0 417
spec 483 17 484
spec 97 17 417
mp 478 485 486
mp 454 474 487
intro 424
intro 489
mp 249 417 490
intro 491
dne 492
mp 244 488 493
mp 449 450 494
imp 261 89
imp 304 496
imp 497 89
= 217 6
imp 499 89
all 500
imp 501 89
* 179 122
+ 503 107
= 504 282
imp 505 89
imp 502 506
imp 507 89
* 179 17
+ 509 5
= 510 282
imp 511 89
imp 159 512
imp 513 89
= 108 218
imp 515 89
all 516
imp 517 89
+ 218 1
= 519 107
imp 520 89
all 521
imp 522 89
+ 282 1
= 524 5
imp 525 89
all 526
imp 527 89
= 8 282
imp 529 89
all 530
imp 531 89
= 218 1
imp 532 533
imp 528 534
spec 200 122 417
spec 535 17 536
= 240 154
imp 538 89
all 539
imp 540 89
* 6 107
+ 542 17
= 543 312
+ 58 122
= 545 312
= 8 122
imp 547 89
all 548
imp 549 89
imp 546 550
imp 544 551
imp 541 552
= 217 239
imp 554 89
all 555
imp 556 89
* 154 5
+ 558 107
= 559 343
* 154 1
+ 561 218
= 562 343
imp 563 190
imp 560 564
imp 557 565
all 566
= 311 216
imp 568 89
all 569
imp 570 89
* 239 5
+ 572 122
= 573 373
* 239 1
+ 575 17
= 576 373
imp 577 190
imp 574 578
imp 571 579
all 580
all 581
v n10
= 225 583
= 228 583
imp 585 190
imp 584 586
imp 223 587
all 588
all 589
all 590
v n11
= 225 592
= 228 592
imp 594 190
imp 593 595
imp 223 596
all 597
all 598
all 599
all 600
spec 237 282 417
spec 601 1 602
spec 591 5 603
spec 582 107 604
spec 567 17 605
spec 553 122 606
mp 159 607 417
mp 511 608 417
mp 505 609 417
mp 523 537 610
= 311 154
imp 612 89
all 613
imp 614 89
* 6 218
+ 616 122
= 617 312
+ 58 17
= 619 312
imp 620 532
imp 618 621
imp 615 622
s 282
+ 624 1
= 625 239
imp 626 89
all 627
imp 628 89
+ 558 218
= 630 343
+ 561 107
= 632 343
imp 633 190
imp 631 634
imp 629 635
all 636
s 312
+ 638 1
= 639 216
imp 640 89
all 641
imp 642 89
+ 572 282
= 644 373
imp 645 578
imp 643 646
all 647
all 648
spec 591 107 603
spec 649 5 650
spec 637 122 651
spec 623 17 652
mp 502 653 417
mp 505 654 417
mp 511 655 417
mp 518 611 656
mp 304 417 657
+ 503 5
= 504 659
+ 1 122
= 661 42
imp 662 304
+ 1 218
= 664 13
imp 665 335
all 666
spec 46 107 417
spec 667 5 668
spec 663 503 669
= 617 1
= 312 1
= 543 619
= 1 218
refl 122
law 675
subst 674 122 17 657 676
refl 510
law 678
subst 673 17 122 677 679
= 1 543
subst 681 510 282 417 679
subst 672 510 659 680 682
subst 671 282 659 683 417
mp 660 670 684
mp 261 658 685
intro 686
intro 687
mp 511 417 417
intro 689
intro 690
mp 513 417 691
intro 692
dne 693
mp 511 688 694
intro 695
mp 159 417 417
intro 697
intro 698
mp 513 417 699
intro 700
dne 701
mp 159 696 702
intro 703
= 240 5
imp 705 89
all 706
imp 707 89
* 1 107
+ 709 17
= 710 312
imp 711 89
imp 708 712
imp 713 89
subst 714 218 179 417 417
mp 514 704 715
intro 716
mp 505 417 417
intro 718
intro 719
mp 507 417 720
intro 721
dne 722
mp 505 717 723
intro 724
mp 502 417 417
intro 726
intro 727
mp 507 417 728
intro 729
dne 730
mp 502 725 731
intro 732
= 311 5
imp 734 89
all 735
imp 736 89
* 1 218
+ 738 122
= 739 312
imp 740 89
imp 737 741
imp 742 89
subst 743 218 179 417 417
mp 508 733 744
mp 498 417 745
intro 746
gen 747
mp 445 495 748
intro 749
dne 750
intro 751
intro 752
gen 753
gen 754
gen 755
gen 756
gen 757
gen 758
mp 273 442 759
intro 760
* 219 17
+ 762 122
s 763
+ 764 1
= 765 763
imp 766 89
all 767
imp 768 89
spec 167 225 417
* 219 5
+ 771 107
+ 772 1
= 773 763
imp 774 89
all 775
imp 776 89
= 765 772
imp 778 89
all 779
imp 780 89
* 624 107
+ 782 218
s 783
+ 784 1
* 624 17
+ 786 122
= 785 787
imp 788 89
all 789
imp 790 89
+ 787 1
= 792 5
imp 793 89
all 794
imp 795 89
= 785 5
imp 797 89
all 798
imp 799 89
imp 796 800
imp 791 801
* 638 122
+ 803 282
s 804
+ 805 1
= 806 17
imp 807 89
all 808
imp 809 89
= 806 5
imp 811 89
all 812
imp 813 89
imp 103 814
imp 810 815
all 816
s 225
spec 120 818 417
spec 817 228 819
spec 802 225 820
+ 762 219
+ 822 1
= 823 772
imp 824 89
all 825
imp 826 89
= 765 822
imp 828 89
all 829
imp 830 89
+ 782 624
= 785 832
imp 833 89
all 834
imp 835 89
+ 832 1
= 837 5
imp 838 89
all 839
imp 840 89
imp 841 800
imp 836 842
+ 224 216
spec 817 844 819
spec 843 228 845
+ 762 216
+ 847 1
= 848 822
imp 849 89
all 850
imp 851 89
= 765 847
imp 853 89
all 854
imp 855 89
+ 782 219
= 785 857
imp 858 89
all 859
imp 860 89
+ 857 1
= 862 5
imp 863 89
all 864
imp 865 89
imp 866 800
imp 861 867
+ 224 239
spec 817 869 819
spec 868 844 870
= 818 869
= 764 1
imp 873 800
spec 105 818 417
spec 874 869 875
= 1 847
addS 224 107
law 878
refl 869
law 880
subst 877 869 818 879 881
mp 872 876 882
mp 856 871 883
+ 762 1
= 885 762
imp 886 89
all 887
imp 888 89
+ 782 1
= 890 782
imp 891 89
all 892
imp 893 89
+ 782 5
= 862 895
imp 896 89
all 897
imp 898 89
imp 737 899
imp 894 900
+ 803 1
= 902 803
imp 903 89
all 904
imp 905 89
+ 803 17
+ 907 1
+ 803 5
= 908 909
imp 910 89
all 911
imp 912 89
imp 103 913
imp 906 914
all 915
s 343
* 917 218
+ 918 1
= 919 107
imp 920 89
all 921
imp 922 89
+ 918 17
+ 924 1
= 925 130
imp 926 89
all 927
imp 928 89
imp 103 929
imp 923 930
all 931
all 932
spec 139 224 417
spec 933 224 934
spec 916 239 935
spec 901 216 936
spec 92 224 417
mp 889 937 938
mp 223 939 417
mp 852 884 940
mp 831 846 941
+ 771 1
= 943 772
imp 944 89
all 945
imp 946 89
= 823 771
imp 948 89
all 949
imp 950 89
= 837 786
imp 952 89
all 953
imp 954 89
+ 786 1
= 956 5
imp 957 89
all 958
imp 959 89
imp 960 841
imp 955 961
+ 803 638
+ 963 1
= 964 17
imp 965 89
all 966
imp 967 89
= 964 5
imp 969 89
all 970
imp 971 89
imp 103 972
imp 968 973
all 974
spec 120 844 417
spec 975 227 976
spec 962 228 977
* 219 154
+ 979 1
= 980 771
imp 981 89
all 982
imp 983 89
= 823 979
imp 985 89
all 986
imp 987 89
* 624 239
= 837 989
imp 990 89
all 991
imp 992 89
+ 989 1
= 994 5
imp 995 89
all 996
imp 997 89
imp 998 841
imp 993 999
* 216 6
spec 975 1001 976
spec 1000 227 1002
= 844 1001
= 822 1
imp 1005 841
spec 105 844 417
spec 1006 1001 1007
= 1 979
mulS 216 5
law 1010
refl 1001
law 1012
subst 1009 1001 844 1011 1013
mp 1004 1008 1014
mp 988 1003 1015
= 311 219
imp 1017 89
all 1018
imp 1019 89
= 625 624
imp 1021 89
all 1022
imp 1023 89
* 624 5
= 994 1025
imp 1026 89
all 1027
imp 1028 89
imp 708 1029
imp 1024 1030
= 639 638
imp 1032 89
all 1033
imp 1034 89
* 638 17
+ 1036 1
* 638 5
= 1037 1038
imp 1039 89
all 1040
imp 1041 89
imp 103 1042
imp 1035 1043
all 1044
+ 917 1
= 1046 107
imp 1047 89
all 1048
imp 1049 89
* 917 17
+ 1051 1
= 1052 143
imp 1053 89
all 1054
imp 1055 89
imp 103 1056
imp 1050 1057
all 1058
all 1059
spec 152 216 417
spec 1060 216 1061
spec 1045 6 1062
spec 1031 1 1063
spec 92 216 417
mp 1020 1064 1065
mp 172 1066 417
mp 984 1016 1067
mp 951 978 1068
= 228 228
spec 945 17 417
refl 228
law 1072
mp 1070 1071 1073
intro 1074
mp 947 1069 1075
mp 827 942 1076
mp 781 821 1077
= 228 225
= 772 1
imp 1080 796
spec 105 228 417
spec 1081 225 1082
= 1 763
refl 225
law 1085
subst 1084 225 218 417 1086
subst 1080 218 225 1087 417
mp 1079 1083 1088
mp 777 1078 1089
mp 769 770 1090
intro 1091
imp 190 89
spec 214 1 417
spec 213 5 1094
mp 1093 1095 417
mp 172 1092 1096
intro 1097
dne 1098
intro 1099
intro 1100
intro 1101
gen 1102
gen 1103
gen 1104
gen 1105
gen 1106
gen 1107
mp 238 761 1108
intro 1109
= 1 5
imp 1111 89
spec 196 1 417
spec 195 5 1113
imp 116 89
= 8 107
imp 1116 89
all 1117
imp 1118 89
imp 1115 1119
spec 192 5 417
spec 1120 1 1121
mp 186 1122 417
mp 190 1114 1123
imp 262 116
spec 105 5 417
spec 1125 1 1126
refl 1
law 1128
subst 1111 1 5 417 1129
mp 99 1127 1130
mp 103 417 1131
intro 1132
mp 1112 1124 1133
intro 1134
gen 1135
gen 1136
mp 215 1110 1137
intro 1138
spec 184 1 417
= 0 1
imp 1141 89
imp 206 1142
spec 175 0 417
spec 1143 1 1144
mp 206 1145 417
subst 1111 1 0 417 1129
mp 1141 1146 1147
intro 1148
mp 178 1140 1149
intro 1150
gen 1151
mp 208 1139 1152
intro 1153
= 155 17
imp 1155 89
all 1156
imp 1157 89
spec 167 5 417
= 240 17
imp 1160 89
all 1161
imp 1162 89
imp 103 708
imp 1163 1164
= 217 17
imp 1166 89
all 1167
imp 1168 89
imp 103 462
imp 1169 1170
all 1171
spec 120 6 417
spec 1172 1 1173
spec 1165 5 1174
imp 263 708
imp 116 1176
spec 196 5 417
spec 1177 1 1178
mp 103 1179 417
mp 173 1180 417
mp 172 1175 1181
mp 190 1182 417
mp 1158 1159 1183
intro 1184
dne 1185
intro 1186
intro 1187
gen 1188
gen 1189
mp 201 1154 1190
intro 1191
mp 178 1140 417
= 217 107
imp 1194 89
all 1195
imp 1196 89
spec 1195 1 417
+ 216 5
= 1199 1
= 1 107
= 1 128
refl 130
law 1203
subst 1202 130 17 417 1204
refl 17
law 1206
subst 1201 17 130 1205 1207
= 1199 123
= 1 17
refl 5
law 1211
subst 1210 5 179 417 1212
+ 1 107
+ 51 1214
+ 107 179
+ 122 6
= 1 1217
= 1217 1
+ 107 202
+ 51 5
+ 122 1221
= 1222 1
+ 51 108
+ 122 5
+ 51 1225
= 1226 202
= 123 661
spec 15 107 417
spec 1228 1 1229
refl 1224
law 1231
subst 1227 108 1214 1230 1232
+ 122 202
+ 51 123
= 1234 1235
+ 218 8
+ 5 519
= 1237 1238
all 1239
spec 34 107 417
spec 1240 51 1241
spec 1236 1 1242
subst 1223 1224 1215 1233 1243
= 1217 123
= 6 1
+ 1 51
spec 15 1 417
spec 14 51 1248
+ 5 51
= 1 1250
= 1250 1
+ 1 0
s 1253
+ 5 0
s 1255
= 1256 179
add0 1
law 1258
refl 1254
law 1260
subst 1257 1253 1 1259 1261
addS 1 0
law 1263
subst 1252 1254 179 1262 1264
refl 1247
law 1266
subst 1251 1247 179 1265 1267
subst 1246 1247 202 1249 1268
refl 1216
law 1270
subst 1245 179 202 1269 1271
subst 1219 1220 1215 1244 1272
subst 1218 1216 1215 1273 1271
+ 51 107
+ 1275 1
+ 51 122
+ 1277 5
= 1278 1
+ 1277 1
= 1280 1235
+ 1221 1
+ 51 8
= 1282 1283
all 1284
spec 23 51 417
spec 1285 107 1286
spec 1281 1 1287
subst 1279 1224 1215 1233 1288
= 1199 13
= 216 1
+ 107 51
spec 1228 51 1229
+ 122 51
= 1 1294
= 1294 1
+ 107 0
s 1297
+ 122 0
s 1299
= 1300 179
add0 107
law 1302
refl 1298
law 1304
subst 1301 1297 107 1303 1305
addS 107 0
law 1307
subst 1296 1298 239 1306 1308
refl 1292
law 1310
subst 1295 1292 239 1309 1311
subst 1291 1292 1275 1293 1312
refl 240
law 1314
subst 1290 239 1275 1313 1315
subst 1200 1276 1215 1289 1316
subst 1200 1215 1216 1274 1317
subst 1209 179 5 1213 1318
subst 1200 130 17 1208 1319
mp 1160 1198 1320
intro 1321
mp 1197 417 1322
intro 1323
gen 1324
mp 182 1193 1325
intro 1326
dne 1327
mp 1163 417 1328
intro 1329
= 107 108
= 1 1297
+ 17 0
add0 17
law 1334
refl 1333
law 1336
subst 1332 1333 17 1335 1337
subst 1331 0 1 1147 1338
subst 305 25 5 417 1339
mp 37 417 1340
intro 1341
dne 1342
mp 1163 417 1343
intro 1344
mp 178 1330 1345
intro 1346
dne 1347
mp 1163 417 1348
intro 1349
gen 1350
mp 102 417 1351
intro 1352
dne 1353
intro 1354
intro 1355
gen 1356
gen 1357
mp 197 1192 1358
intro 1359
imp 172 89
= 8 154
imp 1362 89
all 1363
imp 1364 89
imp 1361 1365
all 1366
imp 192 1367
all 1368
imp 97 89
= 8 0
imp 1371 89
all 1372
imp 1373 89
imp 1370 1374
all 1375
ind 192
spec 97 1 417
mp 97 417 1378
intro 1379
dne 1380
intro 1381
gen 1382
mp 1376 1377 1383
= 25 239
imp 1385 89
all 1386
imp 1387 89
= 8 216
imp 1389 89
all 1390
imp 1391 89
spec 161 1 417
spec 160 17 1393
= 123 5
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1399 550
spec 1400 1 417
imp 1398 502
spec 161 17 417
spec 1402 1 1403
mp 116 1404 417
subst 462 179 5 1213 1405
mp 1163 417 1406
intro 1407
mp 1115 1401 1408
mp 1119 1394 1409
subst 1392 179 5 1213 1410
mp 1388 417 1411
intro 1412
gen 1413
mp 182 1193 1414
intro 1415
dne 1416
mp 1365 417 1417
intro 1418
= 8 239
imp 1420 89
all 1421
imp 1422 89
spec 97 6 417
subst 1423 0 1 1147 1424
mp 1365 417 1425
intro 1426
mp 178 1419 1427
intro 1428
dne 1429
intro 1430
gen 1431
intro 1432
gen 1433
mp 1369 1384 1434
mp 193 1360 1435
intro 1436
= 179 0
imp 1438 89
= 6 179
imp 1440 89
all 1441
imp 1442 89
imp 1439 1443
imp 184 1444
all 1445
= 0 0
imp 1447 89
= 0 179
imp 1449 89
all 1450
imp 1451 89
imp 1448 1452
ind 184
refl 0
law 1455
mp 1447 417 1456
intro 1457
dne 1458
intro 1459
mp 1453 1454 1460
= 179 179
spec 1441 1 417
refl 179
law 1464
mp 1462 1463 1465
intro 1466
intro 1467
intro 1468
gen 1469
mp 1446 1461 1470
mp 185 1437 1471
intro 1472
mp 172 1175 417
spec 105 1 417
spec 104 5 1475
subst 1210 5 1 417 1212
mp 1111 1476 1477
mp 190 1474 1478
mp 1158 1159 1479
intro 1480
intro 1481
gen 1482
gen 1483
mp 176 1473 1484
intro 1485
nz 1
law 1487
+ 5 179
= 1489 1255
+ 1 6
= 1491 1253
= 6 0
imp 1492 1493
+ 1 154
= 1495 13
= 154 5
imp 1496 1497
all 1498
spec 46 179 417
spec 1499 0 1500
spec 1494 5 1501
+ 17 6
= 1503 1
+ 154 5
= 1505 1
= 1 1333
add0 5
law 1508
refl 1255
law 1510
subst 1507 1255 5 1509 1511
subst 1506 5 1255 1512 417
+ 51 13
= 1 1505
+ 51 17
+ 1516 5
= 1517 1
+ 51 18
= 1519 202
= 25 42
spec 15 5 417
spec 1521 1 1522
refl 1283
law 1524
subst 1520 8 13 1523 1525
+ 1516 1
+ 51 25
= 1527 1528
spec 1285 5 1286
spec 1529 1 1530
subst 1518 1283 1514 1526 1531
= 1505 13
= 154 1
spec 1521 51 1522
+ 17 51
= 1 1536
= 1536 1
s 1333
= 1539 179
refl 1256
law 1541
subst 1540 1255 5 1509 1542
addS 5 0
law 1544
subst 1538 1256 6 1543 1545
refl 1250
law 1547
subst 1537 1250 6 1546 1548
subst 1534 1250 1221 1535 1549
refl 7
law 1551
subst 1533 6 1221 1550 1552
subst 1506 1282 1514 1532 1553
subst 1515 7 1514 1554 1552
+ 5 202
+ 17 1221
= 1557 1
+ 17 202
= 1559 1528
+ 107 8
+ 5 108
= 1561 1562
all 1563
spec 34 5 417
spec 1564 51 1565
spec 1560 1 1566
subst 1558 1283 1514 1526 1567
= 1503 25
refl 1489
law 1570
subst 1569 179 202 1269 1571
subst 1504 1556 1514 1568 1572
subst 1504 1514 7 1555 1573
subst 1504 7 1255 1513 1574
mp 1490 1502 1575
mp 1438 1488 1576
mp 89 417 1577
intro 1578
gen 1579
mp 165 417 1580
intro 1581
dne 1582
intro 1583
gen 1584
mp 168 1486 1585
intro 1586
spec 539 1 417
+ 239 5
= 1589 179
= 1 130
refl 25
law 1592
subst 1591 25 5 417 1593
subst 1210 5 25 1594 1212
= 1589 1
+ 51 42
s 25
s 130
= 1 1599
= 1599 1
+ 42 51
+ 5 107
+ 1603 51
= 1604 1
+ 1 1516
= 1556 1283
spec 34 1 417
spec 33 51 1608
spec 1607 17 1609
+ 1 1536
+ 5 1292
= 1612 8
= 108 1214
spec 15 17 417
spec 1614 51 1615
refl 1611
law 1617
subst 1613 1536 1516 1616 1618
+ 1603 1
= 1620 1562
spec 23 1 417
spec 22 17 1622
spec 1621 51 1623
subst 1605 1611 1606 1619 1624
subst 1605 1606 1597 1610 1625
s 42
= 1 1604
+ 42 0
s 1629
+ 1603 0
s 1631
= 1632 179
add0 42
law 1634
refl 1630
law 1636
subst 1633 1629 42 1635 1637
addS 42 0
law 1639
subst 1605 1630 1627 1638 1640
refl 1602
law 1642
subst 1628 1602 1627 1641 1643
= 1599 179
spec 1614 1 1615
refl 1598
law 1647
subst 1645 25 42 1646 1648
subst 1601 1627 1602 1644 1649
subst 1601 1602 1597 1626 1650
subst 1600 1598 1597 1651 1648
+ 1275 5
= 1653 1
+ 51 130
= 1655 202
refl 1528
law 1657
subst 1656 25 42 1646 1658
= 1276 1224
spec 1285 17 1286
spec 1660 1 1661
subst 1654 1528 1597 1659 1662
= 1589 13
= 239 1
= 1 1292
= 1292 1
= 1298 179
refl 1539
law 1669
subst 1668 1333 17 1335 1670
addS 17 0
law 1672
subst 1667 1539 154 1671 1673
refl 1536
law 1675
subst 1666 1536 154 1674 1676
subst 1665 1536 1516 1616 1677
refl 155
law 1679
subst 1664 154 1516 1678 1680
subst 1596 1527 1597 1663 1681
subst 1596 1597 1598 1652 1682
subst 1590 25 5 1595 1683
mp 156 1588 1684
intro 1685
mp 541 417 1686
intro 1687
gen 1688
mp 102 417 1689
intro 1690
dne 1691
intro 1692
gen 1693
gen 1694
mp 162 1587 1695
intro 1696
* 218 107
+ 1698 1
= 1699 141
imp 1700 89
all 1701
imp 1702 89
* 282 122
+ 1704 1
= 1705 1698
imp 1706 89
all 1707
imp 1708 89
* 5 107
* 122 1
+ 1710 1711
+ 1698 1712
= 1713 141
spec 1707 1712 417
* 17 122
+ 1716 64
+ 1704 1717
= 1718 709
+ 218 5
+ 282 17
= 1 1721
refl 1720
law 1723
subst 1722 1720 122 417 1724
subst 674 122 1720 1725 676
* 1721 5
+ 1716 1727
+ 1704 1728
* 1721 1
= 1729 1730
= 1 1225
refl 108
law 1733
subst 1732 108 17 417 1734
subst 1201 17 108 1735 1207
= 1729 1
* 107 218
+ 1710 1738
+ 738 1739
+ 64 1740
* 1720 108
* 1721 1225
= 1 1743
= 1743 1
+ 5 218
* 1746 1214
+ 17 282
+ 5 122
* 1748 1749
= 1750 1
+ 64 1710
+ 738 1738
+ 1752 1753
* 5 17
+ 1755 1716
* 5 282
* 122 282
+ 1757 1758
+ 1756 1759
= 1760 1
+ 1710 1753
+ 64 1762
+ 1716 1759
+ 1755 1764
+ 1755 1
= 1765 1766
+ 1757 1
+ 1716 1768
+ 1716 1
+ 1757 1770
= 1769 1771
+ 1738 8
+ 1738 1
+ 5 1774
= 1773 1775
all 1776
spec 34 1710 417
spec 1777 738 1778
spec 1772 1738 1779
refl 1763
law 1781
subst 1767 1762 1740 1780 1782
+ 1756 1
+ 1755 1770
= 1784 1785
* 17 107
+ 1787 5
+ 1788 1
+ 1787 8
= 1789 1790
all 1791
spec 23 64 417
spec 1792 1710 1793
spec 1786 1753 1794
subst 1761 1763 1741 1783 1795
* 5 1214
* 218 1214
+ 1797 1798
* 17 1749
* 282 1749
+ 1800 1801
= 1802 1
+ 1752 1798
+ 1756 1801
= 1805 1784
= 1801 1
* 218 1
+ 1808 1698
+ 329 1704
= 1810 1
+ 738 1698
+ 1757 1704
= 1813 1768
* 282 1
* 1 282
= 1815 1816
spec 66 218 417
spec 1817 107 1818
refl 1812
law 1820
subst 1814 1698 1738 1819 1821
+ 1 1704
= 1810 1823
spec 1817 1 1818
refl 1809
law 1826
subst 1824 1808 738 1825 1827
subst 1811 1812 1753 1822 1828
* 282 8
+ 329 1815
= 1830 1831
* 312 8
* 312 1
+ 360 1834
= 1833 1835
all 1836
spec 74 218 417
spec 1837 1 1838
spec 1832 107 1839
subst 1807 1809 1753 1829 1840
refl 1804
law 1842
subst 1806 1798 1753 1841 1843
+ 1 1801
= 1802 1845
= 1800 1
+ 59 1710
+ 69 1716
+ 1 1716
= 1849 1850
* 1 17
= 70 1852
spec 66 5 417
spec 1853 1 1854
refl 1848
law 1856
subst 1851 59 64 1855 1857
* 107 8
* 107 1
+ 143 1860
= 1859 1861
all 1862
spec 74 5 417
spec 1863 1 1864
spec 72 107 1865
subst 1847 1848 1752 1858 1866
refl 1799
law 1868
subst 1846 1797 1752 1867 1869
subst 1803 1804 1754 1844 1870
* 1748 1
+ 70 1815
= 1872 1873
* 130 1
+ 1860 59
= 1875 1876
all 1877
spec 80 5 417
spec 1878 218 1879
spec 1874 1214 1880
subst 1751 1799 1754 1871 1881
subst 1751 1754 1741 1796 1882
* 1746 108
* 1748 1225
= 1885 1872
refl 1884
law 1887
subst 1886 108 1214 1230 1888
* 1 1225
= 1743 1890
+ 1 282
= 524 1892
spec 15 218 417
spec 1893 5 1894
refl 1742
law 1896
subst 1891 1720 1746 1895 1897
subst 1745 1884 1747 1889 1898
subst 1745 1747 1741 1883 1899
subst 1744 1742 1741 1900 1897
+ 738 1710
+ 64 1902
+ 1738 1903
+ 1757 1716
+ 1755 1905
+ 1758 1906
= 1907 1
+ 1738 1902
+ 64 1909
+ 1758 1905
+ 1755 1911
= 1912 1766
= 1911 1
+ 1738 1710
+ 738 1915
+ 1758 1716
+ 1757 1917
= 1918 1768
+ 1758 1
+ 1 1758
= 1920 1921
spec 15 1738 417
spec 1922 1710 1923
refl 1916
law 1925
subst 1919 1915 1739 1924 1926
+ 1758 1768
+ 1757 1920
= 1928 1929
* 218 312
+ 1931 8
+ 1931 1
+ 5 1933
= 1932 1934
all 1935
spec 34 1738 417
spec 1936 738 1937
spec 1930 1710 1938
subst 1914 1916 1740 1927 1939
refl 1910
law 1941
subst 1913 1909 1740 1940 1942
+ 1758 1766
+ 1755 1920
= 1944 1945
spec 1936 64 1937
spec 1946 1902 1947
subst 1908 1910 1741 1943 1948
* 1720 1
+ 1710 1950
+ 1738 1951
+ 1758 1728
= 1953 1920
= 1728 1
+ 64 738
+ 1710 1956
+ 1755 1757
+ 1716 1958
= 1959 1
+ 1710 738
+ 64 1961
+ 1716 1757
+ 1755 1963
= 1964 1766
= 1770 1850
spec 15 1710 417
spec 1966 738 1967
refl 1962
law 1969
subst 1965 1961 1902 1968 1970
+ 1716 1766
= 1972 1785
spec 1777 64 1778
spec 1973 738 1974
subst 1960 1962 1903 1971 1975
= 1728 1770
= 1727 1
* 1746 1
* 1748 5
= 1980 1
+ 59 1808
+ 69 329
= 1983 1
+ 64 1808
+ 1755 329
= 1986 1766
refl 1985
law 1988
subst 1987 1808 738 1825 1989
+ 1 329
= 1983 1991
refl 1982
law 1993
subst 1992 59 64 1855 1994
subst 1984 1985 1956 1990 1995
spec 1874 1 1880
subst 1981 1982 1956 1996 1997
= 1727 64
refl 1950
law 2000
subst 1999 1720 1746 1895 2001
subst 1978 1979 1956 1998 2002
refl 1951
law 2004
subst 1977 1950 1956 2003 2005
subst 1955 1957 1903 1976 2006
refl 1952
law 2008
subst 1954 1951 1903 2007 2009
+ 1 1728
= 1729 2011
+ 1698 1951
refl 2013
law 2014
subst 2012 1698 1738 1819 2015
subst 1737 1952 1904 2010 2016
subst 1737 1904 1741 1949 2017
subst 1737 1741 1742 1901 2018
subst 1731 108 17 1736 2019
subst 1719 1720 122 1726 2020
mp 1714 1715 2021
intro 2022
mp 1709 417 2023
intro 2024
gen 2025
mp 111 417 2026
intro 2027
dne 2028
mp 1703 417 2029
intro 2030
gen 2031
mp 126 417 2032
intro 2033
dne 2034
intro 2035
intro 2036
gen 2037
gen 2038
gen 2039
gen 2040
mp 153 1697 2041
intro 2042
+ 218 107
+ 2044 1
= 2045 128
imp 2046 89
all 2047
imp 2048 89
+ 282 122
+ 2050 1
= 2051 2044
imp 2052 89
all 2053
imp 2054 89
+ 2044 8
= 2056 128
spec 2053 8 417
+ 2050 18
= 2059 1214
+ 1721 1
= 2059 2061
= 2059 1
+ 107 218
+ 5 2064
+ 1 2065
+ 1720 108
+ 1721 1225
= 1 2068
= 2068 1
+ 1746 1214
+ 1748 1749
= 2072 1
+ 1 2064
+ 5 2074
spec 1564 1 1565
spec 32 2064 2076
+ 218 1214
+ 5 2078
+ 282 1749
+ 17 2080
= 2081 25
= 2080 1
+ 1 2044
+ 5 2050
= 2085 8
spec 1893 107 1894
refl 2084
law 2088
subst 2086 2044 2064 2087 2089
+ 282 8
+ 5 524
= 2091 2092
+ 312 8
+ 312 1
+ 5 2095
= 2094 2096
all 2097
spec 34 218 417
spec 2098 1 2099
spec 2093 107 2100
subst 2083 2084 2074 2090 2101
refl 2079
law 2103
subst 2082 2078 2074 2102 2104
+ 1748 1
+ 17 524
= 2106 2107
+ 130 1
= 2109 1561
all 2110
spec 23 5 417
spec 2111 218 2112
spec 2108 1214 2113
subst 2073 2079 2075 2105 2114
subst 2073 2075 2066 2077 2115
+ 1746 108
+ 1748 1225
= 2118 2106
refl 2117
law 2120
subst 2119 108 1214 1230 2121
+ 1 1225
= 2068 2123
refl 2067
law 2125
subst 2124 1720 1746 1895 2126
subst 2070 2117 2071 2122 2127
subst 2070 2071 2066 2116 2128
subst 2069 2067 2066 2129 2126
+ 2064 13
+ 122 282
+ 5 17
+ 2132 2133
= 2134 1
+ 1 1746
+ 107 2136
+ 5 1748
+ 122 2138
= 2139 1
+ 107 1746
+ 1 2141
+ 122 1748
+ 5 2143
= 2144 8
+ 122 25
+ 17 123
= 2146 2147
spec 1240 5 1241
spec 2148 218 2149
refl 2142
law 2151
subst 2145 2141 2065 2150 2152
+ 122 8
+ 5 123
= 2154 2155
spec 1240 1 1241
spec 2156 1746 2157
subst 2140 2142 2066 2153 2158
+ 218 13
+ 107 2160
+ 282 2133
+ 122 2162
= 2163 123
= 2162 1
+ 1 1720
+ 5 1721
= 2167 8
refl 2166
law 2169
subst 2168 1720 1746 1895 2170
spec 2093 5 2100
subst 2165 2166 2136 2171 2172
refl 2161
law 2174
subst 2164 2160 2136 2173 2175
+ 2132 1
+ 122 524
= 2177 2178
+ 1720 1
= 2180 1237
all 2181
spec 23 107 417
spec 2182 218 2183
spec 2179 13 2184
subst 2135 2161 2137 2176 2185
subst 2135 2137 2066 2159 2186
+ 2064 8
+ 2132 18
= 2189 2177
refl 2188
law 2191
subst 2190 8 13 1523 2192
+ 1 18
= 2059 2194
refl 2056
law 2196
subst 2195 2044 2064 2087 2197
subst 2063 2188 2131 2193 2198
subst 2063 2131 2066 2187 2199
subst 2063 2066 2067 2130 2200
subst 2062 108 17 1736 2201
subst 2060 1720 122 1726 2202
mp 2057 2058 2203
intro 2204
mp 2055 417 2205
intro 2206
gen 2207
mp 111 417 2208
intro 2209
dne 2210
mp 2049 417 2211
intro 2212
gen 2213
mp 126 417 2214
intro 2215
dne 2216
intro 2217
intro 2218
gen 2219
gen 2220
gen 2221
gen 2222
mp 140 2043 2223
intro 2224
= 123 17
imp 2226 89
all 2227
imp 2228 89
= 2154 17
spec 521 8 417
+ 218 18
= 2232 1
= 2232 13
= 1 122
+ 218 17
= 1 2236
refl 1225
law 2238
subst 2237 1225 107 417 2239
refl 107
law 2241
subst 2235 107 1225 2240 2242
+ 1 1749
+ 1225 1
+ 2236 5
= 1 2246
= 2246 1
+ 1749 1
+ 17 218
+ 2250 5
= 2251 1
+ 5 661
spec 32 122 2076
+ 17 1720
= 2255 25
= 519 664
spec 15 122 417
spec 2257 1 2258
refl 2155
law 2260
subst 2256 123 661 2259 2261
+ 2250 1
+ 17 519
= 2263 2264
spec 2111 122 2112
spec 2265 1 2266
subst 2252 2155 2253 2262 2267
subst 2252 2253 2244 2254 2268
= 2246 13
spec 2257 5 2258
refl 2245
law 2272
subst 2270 1225 1749 2271 2273
subst 2248 2249 2244 2269 2274
subst 2247 2245 2244 2275 2273
+ 122 13
+ 218 2133
= 2278 1
+ 5 2236
= 2280 8
refl 2123
law 2282
subst 2281 1225 1749 2271 2283
all 2093
spec 34 122 417
spec 2285 1 2286
spec 1239 5 2287
subst 2279 2123 2244 2284 2288
= 2232 519
refl 2154
law 2291
subst 2290 8 13 1523 2292
subst 2233 2277 2244 2289 2293
subst 2233 2244 2245 2276 2294
subst 2234 1225 107 2243 2295
subst 2233 108 17 1736 2296
mp 2230 2231 2297
intro 2298
mp 523 417 2299
intro 2300
gen 2301
mp 111 417 2302
intro 2303
dne 2304
mp 2229 417 2305
intro 2306
gen 2307
mp 111 417 2308
intro 2309
dne 2310
intro 2311
intro 2312
gen 2313
gen 2314
gen 2315
mp 121 2225 2316
intro 2317
= 1255 1
spec 101 0 417
= 1333 1
subst 2321 5 1 417 1509
mp 2319 2320 2322
intro 2323
intro 2324
gen 2325
gen 2326
mp 106 2318 2327
intro 2328
spec 95 1 417
spec 3 1 417
mp 3 2330 2331
intro 2332
gen 2333
mp 98 2329 2334
intro 2335
= 1253 1
spec 90 0 417
mp 2337 2338 1259
intro 2339
gen 2340
mp 93 2336 2341
intro 2342
* 69 179
* 5 179
* 17 2345
= 2344 2346
imp 84 2347
all 2348
* 59 0
* 1 0
* 5 2351
= 2350 2352
ind 84
* 69 0
= 2355 1
* 5 0
* 17 0
= 2358 70
= 1 2357
mul0 1
law 2361
refl 2351
law 2363
subst 2360 2351 0 2362 2364
refl 2357
law 2366
subst 2359 0 2351 2365 2367
= 1 2358
mul0 5
law 2370
subst 2369 2357 0 2371 2367
subst 1141 2357 2352 2368 2372
mul0 59
law 2374
subst 2356 0 2352 2373 2375
mp 2353 2354 2376
* 107 17
* 2378 6
= 2379 1
+ 82 69
* 2378 5
+ 2382 2378
= 2383 1
+ 83 69
* 107 69
+ 2386 2378
= 2387 1
+ 59 5
* 17 2389
+ 69 17
* 107 2391
= 2392 1860
* 17 6
= 1 2394
mulS 5 1
law 2396
refl 2345
law 2398
subst 2395 2345 2389 2397 2399
refl 2390
law 2401
subst 2393 2389 2345 2400 2402
= 1 2392
+ 69 1
* 107 2405
+ 2386 1860
= 2406 2407
* 122 8
+ 255 1711
= 2409 2410
all 2411
spec 74 17 417
spec 2412 59 2413
spec 2408 5 2414
subst 2404 2390 2385 2415 2402
subst 2388 2390 2346 2403 2416
+ 1 2378
= 2383 2418
refl 2381
law 2420
subst 2419 82 83 417 2421
subst 2384 2385 2346 2417 2422
mulS 69 1
law 2424
subst 2380 2381 2346 2423 2425
intro 2426
gen 2427
mp 2349 2377 2428
gen 2429
gen 2430
mp 87 2343 2431
intro 2432
+ 107 17
* 2434 5
= 2435 1
* 1 18
* 5 2434
= 2438 1
+ 1852 64
+ 1710 1755
= 2441 1
+ 70 64
+ 143 1755
+ 143 1
= 2444 2445
spec 66 1 417
spec 65 5 2447
refl 2443
law 2449
subst 2446 64 59 2448 2450
+ 1 1755
= 2441 2452
spec 65 17 2447
refl 2440
law 2455
subst 2453 1852 70 2454 2456
subst 2442 2443 77 2451 2457
* 5 108
+ 1710 59
= 2459 2460
spec 74 1 417
spec 73 17 2462
spec 2461 5 2463
subst 2439 2440 77 2458 2464
* 2434 1
* 1 2434
= 2466 2467
spec 66 18 417
spec 2468 1 2469
subst 2436 2437 77 2465 2470
gen 2471
gen 2472
gen 2473
mp 81 2433 2474
intro 2475
* 17 1489
* 17 179
+ 69 2478
= 2477 2479
imp 72 2480
all 2481
* 5 1253
+ 59 2357
= 2483 2484
ind 72
* 17 1255
= 2487 1
= 69 1
+ 59 0
+ 69 0
= 2491 2405
refl 2490
law 2493
subst 2492 0 2357 2372 2494
= 1 2491
add0 59
law 2497
subst 2496 2490 59 2498 2494
subst 2489 2490 2484 2495 2499
= 2487 70
refl 2483
law 2502
subst 2501 1253 1 1259 2503
subst 2488 59 2484 2500 2504
mp 2485 2486 2505
* 107 1503
= 2507 1
* 17 9
s 18
* 107 2510
= 2511 1
+ 68 17
* 107 18
+ 2514 107
= 2515 1
+ 71 17
+ 2378 143
+ 2518 107
= 2519 1
+ 70 17
+ 69 2521
+ 143 107
+ 2378 2523
+ 2378 1
= 2524 2525
* 107 6
= 1 2527
mulS 17 1
law 2529
refl 2478
law 2531
subst 2528 2478 2521 2530 2532
refl 2522
law 2534
subst 2526 2521 2478 2533 2535
+ 2518 1
+ 2378 2445
= 2537 2538
+ 245 5
+ 2540 1
+ 245 8
= 2541 2542
all 2543
spec 23 69 417
spec 2544 70 2545
spec 2539 17 2546
subst 2520 2522 2479 2536 2547
= 2515 1214
refl 2513
law 2550
subst 2549 68 71 417 2551
subst 2516 2517 2479 2548 2552
mulS 17 8
law 2554
subst 2512 2513 2479 2553 2555
= 2507 1860
addS 5 1
law 2558
refl 2477
law 2560
subst 2557 1489 9 2559 2561
subst 2508 2509 2479 2556 2562
intro 2563
gen 2564
mp 2482 2506 2565
gen 2566
gen 2567
mp 75 2476 2568
intro 2569
* 179 5
= 2345 2571
imp 65 2572
all 2573
= 2351 48
ind 65
= 2357 1
* 0 5
= 1 2578
spec 49 1 417
refl 48
law 2581
subst 2579 48 0 2580 2582
subst 2577 0 48 2583 2362
mp 2575 2576 2584
= 2394 1
= 2391 1
+ 64 5
* 6 17
= 1 2589
spec 62 1 417
spec 61 5 2591
refl 2571
law 2593
subst 2590 2571 2588 2592 2594
= 2391 42
refl 2389
law 2597
subst 2596 59 64 417 2598
subst 2587 2588 2571 2595 2599
subst 2586 2389 2571 2600 2397
intro 2601
gen 2602
mp 2574 2585 2603
gen 2604
mp 67 2570 2605
intro 2606
* 6 179
+ 2345 179
= 2608 2609
imp 61 2610
all 2611
* 179 0
+ 2351 0
= 2613 2614
ind 61
* 6 0
= 2617 1
+ 2357 0
= 1 2619
add0 2351
law 2621
refl 2614
law 2623
subst 2620 2614 2351 2622 2624
subst 1141 2351 2614 2625 2365
mul0 179
law 2627
subst 2618 0 2614 2626 2628
mp 2615 2616 2629
* 154 6
= 2631 1
+ 58 6
+ 558 154
= 2634 1
+ 60 6
+ 69 5
+ 2637 154
= 2638 1
+ 60 5
s 2640
+ 2637 17
s 2642
= 2643 1
+ 2389 1
s 2645
+ 2391 5
s 2647
= 2648 1
+ 2389 179
+ 2391 6
= 2651 1491
refl 2650
law 2653
subst 2652 2389 2345 2400 2654
= 1 2651
addS 2389 1
law 2657
subst 2656 2650 2646 2658 2654
subst 2649 2650 2609 2655 2659
= 2643 179
+ 2637 1
+ 2405 5
= 2662 2663
+ 2378 5
+ 2665 1
+ 2525 5
= 2666 2667
all 2668
spec 29 59 417
spec 2669 1 2670
spec 2664 5 2671
refl 2641
law 2673
subst 2661 2640 2645 2672 2674
subst 2644 2646 2609 2660 2675
addS 60 5
law 2677
subst 2639 2641 2609 2676 2678
= 2634 1495
refl 2633
law 2681
subst 2680 58 60 417 2682
subst 2635 2636 2609 2679 2683
mulS 6 1
law 2685
subst 2632 2633 2609 2684 2686
intro 2687
gen 2688
mp 2612 2630 2689
gen 2690
mp 63 2607 2691
intro 2692
* 51 179
= 2694 179
imp 56 2695
all 2696
* 51 0
= 2698 0
ind 56
mul0 51
law 2701
mp 2699 2700 2702
* 51 6
= 2704 1
+ 55 51
* 51 5
+ 2707 51
= 2708 1
+ 55 0
s 2710
+ 2707 0
s 2712
= 2713 1
s 55
s 2707
= 2716 179
refl 2715
law 2718
subst 2717 55 1 417 2719
= 2713 179
add0 55
law 2722
refl 2711
law 2724
subst 2721 2710 55 2723 2725
subst 2714 2715 179 2720 2726
addS 55 0
law 2728
subst 2709 2711 179 2727 2729
mulS 51 1
law 2731
subst 2705 2706 179 2730 2732
intro 2733
gen 2734
mp 2697 2703 2735
mp 57 2693 2736
intro 2737
* 5 51
= 2739 1
+ 2351 1
+ 2357 5
= 2742 1
= 2742 13
refl 2741
law 2745
subst 2744 2351 0 2362 2746
subst 2743 2 1 2331 2747
mulS 1 0
law 2749
subst 2740 2741 1 2748 2750
gen 2751
mp 54 2738 2752
intro 2753
* 0 179
= 2755 0
imp 49 2756
all 2757
* 0 0
= 2759 0
ind 49
mul0 0
law 2762
mp 2760 2761 2763
* 0 6
= 2765 1
+ 48 0
+ 2578 0
= 2768 1
add0 48
law 2770
subst 2769 48 0 417 2771
mulS 0 1
law 2773
subst 2766 2767 0 2772 2774
intro 2775
gen 2776
mp 2758 2764 2777
mp 50 2754 2778
intro 2779
= 108 25
= 107 17
imp 2781 2782
= 123 8
= 122 5
imp 2784 2785
all 2786
spec 40 17 417
spec 2787 5 2788
spec 2783 1 2789
= 130 1
= 1603 1
spec 14 5 1248
subst 2792 13 8 2793 417
subst 2791 42 8 2794 1646
mp 36 2790 2795
intro 2796
gen 2797
gen 2798
gen 2799
mp 47 2780 2800
intro 2801
+ 17 179
= 2803 1489
imp 2804 37
imp 38 2805
all 2806
= 1255 1253
imp 2808 99
ind 38
subst 2321 1253 1 1259 417
subst 262 1255 1 2811 1512
intro 2812
mp 2809 2810 2813
= 1598 9
inj 25 8
law 2816
+ 107 6
= 2818 1
subst 2819 1489 9 2559 417
= 1 2818
addS 17 1
law 2822
refl 2803
law 2824
subst 2821 2803 1598 2823 2825
subst 1601 2803 9 2820 2826
mp 2815 2817 2827
mp 36 417 2828
intro 2829
intro 2830
gen 2831
mp 2807 2814 2832
gen 2833
gen 2834
mp 41 2802 2835
intro 2836
+ 107 18
= 2838 1
+ 2434 5
= 2840 1
+ 2133 1
+ 17 107
+ 2843 1
+ 17 108
= 2844 2845
spec 2111 17 2112
spec 2846 1 2847
= 2840 13
spec 1614 5 1615
refl 19
law 2851
subst 2849 18 2133 2850 2852
subst 2841 2842 31 2848 2853
= 1 2840
+ 2434 1
+ 107 25
= 2856 2857
= 2245 2154
all 2859
spec 23 17 417
spec 2860 5 2861
spec 2858 1 2862
subst 2855 19 20 2863 2852
subst 2839 19 31 2854 2864
gen 2865
gen 2866
gen 2867
mp 35 2837 2868
intro 2869
+ 17 13
+ 130 17
= 1 2872
spec 2860 1 2861
spec 2110 5 2874
refl 26
law 2876
subst 2873 26 2871 2875 2877
= 2838 108
refl 20
law 2880
subst 2879 8 13 1523 2881
subst 2839 2871 26 2878 2882
subst 2841 20 26 2883 2863
gen 2884
gen 2885
gen 2886
mp 30 2870 2887
intro 2888
+ 18 179
+ 17 1489
= 2890 2891
imp 21 2892
all 2893
+ 8 0
+ 5 1253
= 2895 2896
ind 21
+ 18 0
= 2899 1
= 18 25
= 1 1255
refl 1253
law 2903
subst 2902 1253 1 1259 2904
refl 8
law 2906
subst 2901 1 1253 2905 2907
add0 8
law 2909
subst 2900 8 2896 2908 2910
mp 2897 2898 2911
+ 2434 6
= 2913 1
s 19
s 2840
= 2916 1
s 20
s 2838
= 2919 1
+ 17 9
+ 107 2510
= 2922 108
= 1 1503
subst 2924 1489 9 2559 1571
refl 2921
law 2926
subst 2923 9 1489 2925 2927
= 1 2922
addS 17 8
law 2930
subst 2929 2921 2918 2931 2927
subst 2920 2921 2891 2928 2932
= 2916 179
refl 2915
law 2935
subst 2934 19 20 417 2936
subst 2917 2918 2891 2933 2937
addS 18 1
law 2939
subst 2914 2915 2891 2938 2940
intro 2941
gen 2942
mp 2894 2912 2943
gen 2944
gen 2945
mp 24 2889 2946
intro 2947
+ 179 5
= 1489 2949
imp 14 2950
all 2951
= 1253 2
ind 14
+ 0 5
= 1 2955
refl 2
law 2957
subst 2956 2 1 2331 2958
subst 2319 1 2 2959 1259
mp 2953 2954 2960
= 2510 1
s 13
+ 6 17
= 1 2964
spec 11 1 417
spec 10 5 2966
refl 2949
law 2968
subst 2965 2949 2963 2967 2969
= 2510 179
refl 9
law 2972
subst 2971 8 13 417 2973
subst 2962 2963 2949 2970 2974
subst 1504 9 2949 2975 2559
intro 2976
gen 2977
mp 2952 2961 2978
gen 2979
mp 16 2948 2980
intro 2981
+ 6 179
s 1489
= 2983 2984
imp 10 2985
all 2986
+ 179 0
= 2988 1254
ind 10
+ 6 0
= 2991 1
subst 1440 1 1253 2905 1465
add0 179
law 2994
subst 2992 179 1254 2993 2995
mp 2989 2990 2996
+ 154 6
= 2998 1
s 7
s 1505
= 3001 1
s 9
s 2510
= 3004 179
refl 3003
law 3006
subst 3005 9 1489 2925 3007
= 3001 179
refl 3000
law 3010
subst 3009 7 9 417 3011
subst 3002 3003 2984 3008 3012
addS 6 1
law 3014
subst 2999 3000 2984 3013 3015
intro 3016
gen 3017
mp 2987 2997 3018
gen 3019
mp 12 2982 3020
intro 3021
+ 0 179
= 3023 179
imp 3 3024
all 3025
+ 0 0
= 3027 0
ind 3
add0 0
law 3030
mp 3028 3029 3031
+ 0 6
= 3033 1
s 2
s 2955
= 3036 179
refl 3035
law 3038
subst 3037 2 1 417 3039
addS 0 1
law 3041
subst 3034 3035 179 3040 3042
intro 3043
gen 3044
mp 3026 3032 3045
mp 4 3022 3046"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n1) + n2) = ((n0 * n3) + n4)) → (((n1 = n3) → ((n2 = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) → ((((n0 * n1) + n2) = ((n0 * n3) + n4)) → ((n1 = n3) ∧ (n2 = n4)))))))))) :=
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
