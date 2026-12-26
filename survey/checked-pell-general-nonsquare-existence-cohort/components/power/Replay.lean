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
v n6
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
v n7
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
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 24 0
imp 108 9
all 109
imp 110 9
* 5 25
s 112
+ 113 3
= 114 55
imp 115 9
all 116
imp 117 9
+ 60 112
= 39 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 118 124
imp 125 9
imp 48 126
imp 111 127
all 128
all 129
= 74 7
imp 131 9
all 132
imp 133 9
+ 14 32
= 13 135
imp 136 9
all 137
imp 138 9
imp 139 9
imp 134 140
imp 141 9
imp 142 9
imp 130 143
imp 144 9
imp 145 9
imp 22 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 151 9
all 152
imp 153 9
= 3 1
imp 154 155
all 156
all 157
= 24 49
imp 159 9
all 160
imp 161 9
v n8
* 5 163
s 164
+ 165 3
= 166 55
imp 167 9
all 168
imp 169 9
+ 60 164
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 48 178
imp 162 179
all 180
all 181
+ 75 3
v n5
s 184
* 185 5
s 186
= 183 187
imp 188 9
all 189
imp 190 9
* 3 187
+ 192 39
= 13 193
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 182 201
imp 202 9
imp 203 9
imp 22 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
s 49
= 24 213
imp 214 9
all 215
imp 216 9
imp 217 179
all 218
all 219
s 185
* 221 5
s 222
= 74 223
imp 224 9
all 225
imp 226 9
* 3 223
+ 228 32
= 13 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 227 234
imp 235 9
imp 236 9
imp 220 237
imp 238 9
imp 239 9
imp 22 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
* 5 32
= 3 249
imp 248 250
imp 212 251
all 252
all 253
all 254
all 255
imp 256 9
imp 158 257
imp 258 9
imp 259 9
imp 107 260
imp 261 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
= 619 989
imp 1027 89
all 1028
imp 1029 89
+ 994 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 232 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1014 104
imp 1050 1051
all 1052
all 1053
all 1054
all 1055
s 576
= 169 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 984
all 1062
all 1063
s 620
* 1065 5
s 1066
= 722 1067
imp 1068 89
all 1069
imp 1070 89
* 1 1067
+ 1072 112
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1071 1078
imp 1079 89
imp 1080 89
imp 1064 1081
imp 1082 89
imp 1083 89
imp 232 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
* 5 112
= 1 1093
imp 1092 1094
imp 1050 1095
all 1096
all 1097
all 1098
all 1099
imp 1100 89
imp 940 1101
imp 1102 89
hyp
mp 893 1104 1104
mp 940 1104 1104
mp 1100 1106 1104
intro 1107
mp 1103 1105 1108
intro 1109
intro 1110
* 127 569
s 1112
+ 1113 1
= 1114 1067
imp 1115 89
all 1116
imp 1117 89
+ 1072 1112
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1118 1124
imp 1125 89
imp 1126 89
imp 1064 1127
imp 1128 89
imp 1129 89
imp 232 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
s 747
= 169 1139
imp 1140 89
all 1141
imp 1142 89
* 5 780
s 1144
+ 1145 1
= 1146 258
imp 1147 89
all 1148
imp 1149 89
+ 263 1144
= 127 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1157 89
imp 251 1158
imp 1143 1159
all 1160
all 1161
s 846
* 1163 5
s 1164
= 619 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 127
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1162 1179
imp 1180 89
imp 1181 89
imp 232 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
= 722 1165
imp 1191 89
all 1192
imp 1193 89
+ 1170 112
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1162 1203
imp 1204 89
imp 1205 89
imp 232 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 104
imp 1190 1215
s 780
= 169 1217
imp 1218 89
all 1219
imp 1220 89
v n10
* 5 1222
s 1223
+ 1224 1
= 1225 258
imp 1226 89
all 1227
imp 1228 89
+ 263 1223
= 127 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 251 1237
imp 1221 1238
all 1239
all 1240
s 1057
* 1242 5
s 1243
= 619 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 127
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
imp 1257 89
imp 1241 1258
imp 1259 89
imp 1260 89
imp 232 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 722 1244
imp 1270 89
all 1271
imp 1272 89
+ 1249 112
= 17 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1273 1279
imp 1280 89
imp 1281 89
imp 1241 1282
imp 1283 89
imp 1284 89
imp 232 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 104
imp 1269 1294
all 1295
v n11
* 5 1297
s 1298
+ 1299 1
= 1300 258
imp 1301 89
all 1302
imp 1303 89
+ 263 1298
= 127 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1304 1310
imp 1311 89
imp 251 1312
imp 968 1313
all 1314
all 1315
imp 1316 1039
imp 1317 89
imp 1318 89
imp 232 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1316 1003
imp 1328 89
imp 1329 89
imp 232 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 104
imp 1327 1339
all 1340
all 1341
spec 1055 112 1104
spec 1342 168 1343
spec 1296 1 1344
spec 1216 1093 1345
mp 1092 1346 1104
= 169 747
imp 1348 89
all 1349
imp 1350 89
imp 1351 1159
all 1352
all 1353
* 846 5
s 1355
= 722 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 112
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 89
imp 1354 1370
imp 1371 89
imp 1372 89
imp 232 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
* 112 576
s 1382
+ 1383 1
= 1384 1165
imp 1385 89
all 1386
imp 1387 89
+ 1170 1382
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1388 1394
imp 1395 89
imp 1396 89
imp 1162 1397
imp 1398 89
imp 1399 89
imp 232 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1381 1408
imp 740 1238
all 1410
all 1411
imp 1412 834
imp 1413 89
imp 1414 89
imp 232 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 850 1238
all 1424
all 1425
* 112 747
s 1427
+ 1428 1
= 1429 859
imp 1430 89
all 1431
imp 1432 89
+ 864 1427
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1441 89
imp 1426 1442
imp 1443 89
imp 1444 89
imp 232 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1423 1453
all 1454
spec 887 112 1104
spec 1455 17 1456
spec 1409 5 1457
mp 1050 1458 1104
mp 1138 1347 1459
intro 1460
intro 1461
gen 1462
gen 1463
gen 1464
gen 1465
mp 1100 1111 1466
intro 1467
= 619 1067
imp 1469 89
all 1470
imp 1471 89
+ 1072 127
= 17 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
imp 1480 89
imp 1064 1481
imp 1482 89
imp 1483 89
imp 232 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1092 104
imp 1492 1493
all 1494
all 1495
imp 1054 1496
all 1497
imp 236 830
all 1499
all 1500
= 619 219
imp 1502 89
all 1503
imp 1504 89
+ 224 127
= 17 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 1513 89
imp 1501 1514
imp 1515 89
imp 1516 89
imp 232 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1501 925
imp 1526 89
imp 1527 89
imp 232 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 104
imp 1525 1537
all 1538
all 1539
ind 1054
= 17 1
= 1 5
imp 236 984
all 1544
all 1545
imp 1546 925
imp 1547 89
imp 1548 89
imp 232 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 937
spec 939 17 1104
spec 1558 1 1559
mp 1536 1560 1104
refl 1
law 1562
subst 1543 1 51 1561 1563
spec 1558 5 1559
mp 1525 1565 1104
subst 1542 51 1 1564 1566
intro 1567
intro 1568
gen 1569
gen 1570
mp 1540 1541 1571
* 1 127
= 17 1573
imp 1574 89
imp 1381 1575
imp 1576 89
imp 1577 89
all 1578
= 169 780
imp 1580 89
all 1581
imp 1582 89
imp 1583 1238
all 1584
all 1585
* 1057 5
s 1587
= 722 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 112
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 1586 1602
imp 1603 89
imp 1604 89
imp 232 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
* 1 252
= 5 1614
imp 1615 89
imp 1613 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1214 1621
imp 1426 953
imp 1623 89
imp 1624 89
imp 232 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
* 1 569
= 5 1634
imp 1635 89
imp 1338 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1633 1641
all 1642
spec 1025 112 1104
spec 1643 17 1644
spec 1622 5 1645
mp 1492 1646 1104
= 17 1614
imp 1648 89
imp 1613 1649
imp 1650 89
imp 1651 89
all 1652
= 169 1222
imp 1654 89
all 1655
imp 1656 89
imp 1657 1313
all 1658
all 1659
* 1139 5
s 1661
= 722 1662
imp 1663 89
all 1664
imp 1665 89
* 1 1662
+ 1667 112
= 17 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1666 1673
imp 1674 89
imp 1675 89
imp 1660 1676
imp 1677 89
imp 1678 89
imp 232 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 1636
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1293 1692
imp 850 1313
all 1694
all 1695
imp 1696 953
imp 1697 89
imp 1698 89
imp 232 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
v n12
* 5 1708
s 1709
+ 1710 1
= 1711 258
imp 1712 89
all 1713
imp 1714 89
+ 263 1709
= 127 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1715 1721
imp 1722 89
imp 251 1723
imp 968 1724
all 1725
all 1726
imp 1727 1003
imp 1728 89
imp 1729 89
imp 232 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
* 1 576
= 5 1739
imp 1740 89
imp 1738 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1707 1746
all 1747
spec 1025 127 1104
spec 1748 112 1749
spec 1693 5 1750
mp 1190 1751 1104
= 112 17
= 127 1
* 17 569
= 1755 1
= 1 112
mp 1648 1104 1104
intro 1758
intro 1759
mp 1650 1104 1760
intro 1761
dne 1762
refl 17
law 1764
subst 1757 17 1614 1763 1765
= 1755 1634
= 619 1588
imp 1768 89
all 1769
imp 1770 89
+ 1593 127
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 89
imp 1586 1780
imp 1781 89
imp 1782 89
imp 232 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
+ 620 1
= 1792 1662
imp 1793 89
all 1794
imp 1795 89
+ 1667 252
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
imp 1804 89
imp 1660 1805
imp 1806 89
imp 1807 89
imp 232 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1687 1542
imp 1816 1817
= 169 1297
imp 1819 89
all 1820
imp 1821 89
imp 1822 1724
all 1823
all 1824
* 1217 5
s 1826
= 619 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 127
= 17 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
imp 1840 89
imp 1825 1841
imp 1842 89
imp 1843 89
imp 232 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
= 722 1827
imp 1853 89
all 1854
imp 1855 89
+ 1832 112
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 1864 89
imp 1825 1865
imp 1866 89
imp 1867 89
imp 232 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 104
imp 1852 1877
all 1878
spec 1879 5 1104
spec 1818 1 1880
= 112 253
imp 1882 89
imp 1791 1883
mp 1791 1104 1104
intro 1885
intro 1886
mp 1884 1104 1887
intro 1888
dne 1889
mp 1791 1881 1890
mp 1613 1104 1104
intro 1892
intro 1893
mp 1650 1104 1894
intro 1895
dne 1896
mp 1613 1891 1897
refl 253
law 1899
subst 1767 5 1 1898 1900
subst 1756 1614 17 1766 1901
mp 1882 1104 1104
intro 1903
intro 1904
mp 1884 1104 1905
intro 1906
dne 1907
subst 1754 253 17 1902 1908
mp 1753 1104 1909
intro 1910
gen 1911
mp 1653 1752 1912
intro 1913
dne 1914
mp 37 1104 1915
intro 1916
gen 1917
mp 1579 1647 1918
intro 1919
dne 1920
intro 1921
intro 1922
gen 1923
gen 1924
intro 1925
gen 1926
mp 1498 1572 1927
gen 1928
mp 1056 1468 1929
intro 1930
imp 1579 89
= 112 1614
imp 1933 89
imp 1613 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
* 620 17
s 1940
= 7 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 5
= 112 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
imp 1954 89
all 1955
= 252 244
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 242 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
all 1966
spec 393 5 1104
spec 1967 1 1968
spec 391 112 1969
= 127 1634
imp 1971 89
imp 1687 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
spec 1975 1 1104
= 127 225
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 223 1983
imp 1984 89
= 569 244
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 242 1990
imp 1991 89
= 569 1151
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1150 1997
imp 1998 89
imp 1992 1999
imp 1351 2000
all 2001
all 2002
= 169 1356
imp 2004 89
all 2005
imp 2006 89
+ 1361 17
= 127 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 2015 89
imp 2003 2016
imp 2017 89
imp 2018 89
imp 1985 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
spec 1611 17 1104
* 51 17
s 2026
= 217 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 51
= 112 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
* 256 127
s 2041
= 971 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 969
= 252 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
imp 804 2055
imp 968 2056
all 2057
all 2058
imp 2059 1955
imp 2060 89
imp 2061 89
imp 2040 2062
imp 2063 89
spec 2022 5 1104
mp 2040 1104 1104
= 722 1139
imp 2067 89
all 2068
imp 2069 89
= 7 441
imp 2071 89
all 2072
imp 2073 89
* 1 441
+ 2075 5
= 569 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2074 2081
imp 2082 89
s 356
* 2084 252
s 2085
= 1146 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 1144
= 569 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
imp 2083 2099
imp 2070 2100
* 256 569
s 2102
= 1225 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 1223
= 576 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
imp 585 2116
imp 1221 2117
all 2118
spec 2119 5 1104
spec 2101 1 2120
+ 576 1
= 2122 1057
imp 2123 89
all 2124
imp 2125 89
= 722 747
imp 2127 89
all 2128
imp 2129 89
+ 747 1
= 2131 5
imp 2132 89
all 2133
imp 2134 89
= 722 5
imp 2136 89
all 2137
imp 2138 89
imp 2135 2139
imp 2130 2140
= 619 17
imp 2142 89
all 2143
imp 2144 89
= 619 5
imp 2146 89
all 2147
imp 2148 89
imp 108 2149
imp 2145 2150
all 2151
spec 125 6 1104
spec 2152 569 2153
spec 2141 846 2154
mp 968 2155 1104
spec 102 569 1104
mp 2126 2156 2157
mp 1061 2121 2158
mp 804 2159 1104
intro 2160
intro 2161
gen 2162
gen 2163
mp 2059 1104 2164
mp 1954 2165 1104
intro 2166
mp 2061 2066 2167
intro 2168
mp 2064 2065 2169
intro 2170
mp 2024 2025 2171
intro 2172
mp 1613 1104 2173
* 1065 17
s 2175
= 896 2176
imp 2177 89
all 2178
imp 2179 89
* 1 2176
+ 2181 894
= 112 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2180 2187
imp 2188 89
= 619 2176
imp 2190 89
all 2191
imp 2192 89
+ 2181 127
= 112 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
* 1163 112
s 2202
= 1792 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 252
= 127 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
= 7 2203
imp 2217 89
all 2218
imp 2219 89
+ 2208 5
= 127 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 1754
imp 2216 2229
* 1242 127
s 2231
= 169 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 17
= 252 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
= 7 2232
imp 2246 89
all 2247
imp 2248 89
+ 2237 5
= 252 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2249 2255
imp 2256 89
imp 2257 104
imp 2245 2258
all 2259
= 169 441
imp 2261 89
all 2262
imp 2263 89
+ 2075 17
= 569 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2264 2270
imp 2271 89
imp 2083 104
imp 2272 2273
all 2274
all 2275
= 576 519
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 517 2281
imp 2282 89
= 576 674
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 673 2288
imp 2289 89
imp 2290 104
imp 2283 2291
all 2292
all 2293
all 2294
spec 687 17 1104
spec 2295 5 2296
spec 2276 618 2297
spec 2260 112 2298
spec 2230 1614 2299
mp 2201 2300 1104
= 1792 620
imp 2302 89
all 2303
imp 2304 89
+ 846 1
= 2306 846
imp 2307 89
all 2308
imp 2309 89
* 846 112
s 2311
= 7 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 5
= 127 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
= 817 2203
imp 2326 89
all 2327
imp 2328 89
+ 2208 815
= 127 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2329 2335
imp 2336 89
imp 2325 2337
imp 2310 2338
imp 1061 2056
all 2340
spec 2341 127 1104
spec 2339 1 2342
spec 92 618 1104
mp 2305 2343 2344
mp 1954 2345 1104
mp 2189 2301 2346
mp 1933 2174 2347
intro 2348
mp 1936 1978 2349
intro 2350
mp 1977 1104 2351
intro 2352
gen 2353
mp 1956 1970 2354
intro 2355
dne 2356
intro 2357
mp 952 1104 1104
intro 2359
intro 2360
mp 954 1104 2361
intro 2362
dne 2363
mp 952 2358 2364
intro 2365
mp 853 1104 1104
intro 2367
intro 2368
mp 954 1104 2369
intro 2370
dne 2371
mp 853 2366 2372
intro 2373
mp 955 1104 1104
intro 2375
intro 2376
mp 957 1104 2377
intro 2378
dne 2379
mp 955 2374 2380
intro 2381
mp 232 1104 1104
intro 2383
intro 2384
mp 957 1104 2385
intro 2386
dne 2387
mp 232 2382 2388
intro 2389
mp 958 2390 1104
mp 1939 1104 2391
intro 2392
gen 2393
mp 960 1104 2394
intro 2395
dne 2396
mp 1932 1104 2397
intro 2398
gen 2399
mp 963 1104 2400
intro 2401
dne 2402
intro 2403
gen 2404
gen 2405
gen 2406
mp 1026 1931 2407
intro 2408
= 5 51
= 17 51
= 619 2027
imp 2412 89
all 2413
imp 2414 89
+ 2032 127
= 112 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
= 7 2027
imp 2424 89
all 2425
imp 2426 89
+ 2032 5
= 112 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
= 112 1
imp 2435 2436
imp 2423 2437
* 51 112
s 2439
= 169 2440
imp 2441 89
all 2442
imp 2443 89
* 1 2440
+ 2445 17
= 127 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2444 2451
imp 2452 89
= 7 2440
imp 2454 89
all 2455
imp 2456 89
+ 2445 5
= 127 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
imp 2465 104
imp 2453 2466
all 2467
= 569 519
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 517 2473
imp 2474 89
= 569 674
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 673 2480
imp 2481 89
imp 2482 104
imp 2475 2483
all 2484
all 2485
all 2486
spec 687 5 1104
spec 2487 1 2488
spec 685 0 2489
spec 2468 17 2490
spec 2438 51 2491
mp 924 2492 1104
mp 232 2493 1104
intro 2494
mp 924 1104 1104
intro 2496
intro 2497
mp 926 1104 2498
intro 2499
dne 2500
mp 924 2495 2501
intro 2502
mp 912 1104 1104
intro 2504
intro 2505
mp 926 1104 2506
intro 2507
dne 2508
mp 912 2503 2509
intro 2510
mp 927 1104 1104
intro 2512
intro 2513
mp 929 1104 2514
intro 2515
dne 2516
mp 927 2511 2517
intro 2518
mp 929 1104 2385
intro 2520
dne 2521
mp 232 2519 2522
intro 2523
mp 930 2524 1104
mp 2411 1104 2525
intro 2526
gen 2527
mp 932 1104 2528
intro 2529
dne 2530
mp 2410 1104 2531
intro 2532
gen 2533
mp 935 1104 2534
intro 2535
dne 2536
intro 2537
gen 2538
gen 2539
mp 940 2409 2540
intro 2541
imp 964 89
all 2543
imp 2544 89
imp 891 2545
all 2546
imp 936 89
all 2548
imp 2549 89
ind 891
spec 2548 51 1104
spec 287 1 1104
mp 287 2552 2553
intro 2554
mp 2550 2551 2555
imp 1092 89
all 2557
imp 2558 89
* 1 17
spec 2557 2560 1104
* 112 569
s 2562
+ 2563 1
= 2564 1067
imp 2565 89
all 2566
imp 2567 89
+ 1072 2562
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2568 2574
imp 2575 89
imp 2576 89
imp 1064 2577
imp 2578 89
imp 2579 89
imp 232 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 1014 2588
imp 740 1159
all 2590
all 2591
imp 2592 834
imp 2593 89
imp 2594 89
imp 232 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 850 1159
all 2604
all 2605
= 1384 859
imp 2607 89
all 2608
imp 2609 89
+ 864 1382
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 2618 89
imp 2606 2619
imp 2620 89
imp 2621 89
imp 232 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2603 2630
all 2631
spec 887 17 1104
spec 2632 5 2633
spec 2589 1 2634
mp 845 2635 1104
mp 884 2561 2636
intro 2637
mp 2559 1104 2638
intro 2639
gen 2640
mp 890 1104 2641
intro 2642
dne 2643
intro 2644
gen 2645
mp 2547 2556 2646
gen 2647
mp 893 2542 2648
intro 2649
* 252 576
s 2651
+ 2652 1
= 2653 1165
imp 2654 89
all 2655
imp 2656 89
+ 1170 2651
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2657 2663
imp 2664 89
imp 2665 89
imp 1162 2666
imp 2667 89
imp 2668 89
imp 232 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 7 438
imp 2678 89
all 2679
imp 2680 89
* 1 438
+ 2682 5
= 569 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
imp 2690 251
imp 1143 2691
all 2692
all 2693
imp 2694 89
imp 2665 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 585 251
imp 1221 2703
all 2704
all 2705
imp 2706 89
imp 1281 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
* 17 127
= 780 749
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 746 2721
imp 2722 89
imp 2723 251
imp 740 2724
all 2725
all 2726
imp 2727 89
imp 736 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
all 2736
all 2737
spec 772 5 1104
spec 2738 1 2739
spec 770 356 2740
spec 2715 2716 2741
* 569 747
s 2743
+ 2744 1
= 2745 1244
imp 2746 89
all 2747
imp 2748 89
+ 1249 2743
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 89
imp 1241 2758
imp 2759 89
imp 2760 89
imp 232 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
s 1222
= 169 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 1313
all 2775
all 2776
* 576 780
s 2778
+ 2779 1
s 1139
* 2781 5
s 2782
= 2780 2783
imp 2784 89
all 2785
imp 2786 89
* 1 2783
+ 2788 2778
= 17 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
imp 2796 89
imp 2777 2797
imp 2798 89
imp 2799 89
imp 232 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
= 112 225
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 223 2813
imp 2814 89
= 252 1230
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 1229 2820
imp 2821 89
imp 1963 2822
imp 1221 2823
all 2824
all 2825
= 112 2750
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2749 2831
imp 2832 89
imp 2833 89
imp 2826 2834
imp 2835 89
imp 2836 89
imp 2815 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
spec 2806 5 1104
spec 2840 1 1104
= 217 2440
imp 2845 89
all 2846
imp 2847 89
+ 2445 51
= 127 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2848 2854
imp 2855 89
= 289 846
imp 2857 89
all 2858
imp 2859 89
= 289 1057
imp 2861 89
all 2862
imp 2863 89
* 51 127
s 2865
= 7 2866
imp 2867 89
all 2868
imp 2869 89
* 1 2866
+ 2871 5
= 252 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2870 2877
imp 2878 89
imp 2879 2435
imp 2864 2880
spec 2693 0 1104
spec 2881 51 2882
spec 293 252 1104
mp 2860 2883 2884
mp 2856 2885 1104
mp 232 1104 2886
= 5 576
imp 2888 89
* 256 252
s 2890
= 1146 2891
imp 2892 89
all 2893
imp 2894 89
* 1 2891
+ 2896 1144
= 569 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
+ 256 1
= 2905 1139
imp 2906 89
all 2907
imp 2908 89
+ 2084 1
= 2910 1217
imp 2911 89
all 2912
imp 2913 89
* 2084 569
s 2915
= 7 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 5
= 576 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
* 2084 127
s 2930
= 7 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 5
= 252 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2929 2944
imp 2914 2945
* 1 747
imp 756 2690
imp 2774 2948
all 2949
spec 2950 6 1104
spec 2946 2947 2951
= 2910 6
imp 2953 89
all 2954
imp 2955 89
imp 2139 2956
spec 175 6 1104
spec 2957 576 2958
mp 1351 2959 1104
mp 2909 2952 2960
= 722 780
imp 2962 89
all 2963
imp 2964 89
* 356 569
s 2966
= 7 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 5
= 576 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
= 1225 2916
imp 2981 89
all 2982
imp 2983 89
+ 2921 1223
= 576 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2980 2992
imp 2965 2993
* 256 576
s 2995
= 1300 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 1298
= 747 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
imp 756 3009
imp 1657 3010
all 3011
spec 3012 5 1104
spec 2994 1 3013
mp 1351 3014 1104
all 2950
s 1297
= 169 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 790
all 3022
all 3023
= 722 1217
imp 3025 89
all 3026
imp 3027 89
imp 681 2980
imp 3028 3029
imp 3024 3030
s 1708
= 169 3032
imp 3033 89
all 3034
imp 3035 89
* 168 780
s 3037
= 7 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 5
= 1222 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 756
imp 3036 3052
all 3053
all 3054
imp 2690 756
imp 2774 3056
imp 3055 3057
all 3058
* 168 1222
s 3060
= 7 3061
imp 3062 89
all 3063
imp 3064 89
* 1 3061
+ 3066 5
= 1297 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3065 3072
imp 3073 89
imp 3074 789
imp 568 3075
all 3076
all 3077
imp 585 789
imp 797 3079
imp 3078 3080
all 3081
all 3082
* 168 1297
s 3084
= 7 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 5
= 1708 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
= 1222 578
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 575 3103
imp 3104 89
imp 3098 3105
imp 568 3106
all 3107
all 3108
= 747 700
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 698 3114
imp 3115 89
imp 3116 3051
imp 797 3117
imp 3109 3118
all 3119
all 3120
all 3121
* 168 1708
s 3123
= 7 3124
imp 3125 89
all 3126
imp 3127 89
v n13
* 1 3124
+ 3130 5
= 3129 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3128 3136
imp 3137 89
imp 3138 585
imp 568 3139
all 3140
all 3141
imp 804 3074
imp 797 3143
imp 3142 3144
all 3145
all 3146
all 3147
all 3148
v n14
= 3150 782
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 779 3155
imp 3156 89
imp 3157 585
imp 568 3158
all 3159
all 3160
= 1708 578
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 575 3166
imp 3167 89
imp 804 3168
imp 797 3169
imp 3161 3170
all 3171
all 3172
all 3173
all 3174
all 3175
spec 813 252 1104
spec 3176 127 3177
spec 3149 112 3178
spec 3122 17 3179
spec 3083 1057 3180
spec 3059 5 3181
spec 3031 1 3182
mp 3016 3183 1104
mp 1143 3184 1104
mp 251 3185 1104
mp 2690 3015 3186
mp 2904 2961 3187
intro 3188
= 25 747
imp 3190 89
all 3191
imp 3192 89
imp 1542 89
imp 3194 2139
imp 121 3195
spec 210 5 1104
spec 3196 576 3197
= 722 6
imp 3199 89
all 3200
imp 3201 89
imp 3202 121
spec 325 5 1104
spec 3203 576 3204
mp 1143 3205 1104
mp 3193 3198 3206
mp 2889 3207 1104
mp 1351 3189 3208
mp 1158 1104 3209
intro 3210
* 17 1222
s 3212
+ 3213 1
s 6
* 3215 127
s 3216
= 3214 3217
imp 3218 89
all 3219
imp 3220 89
* 1 3217
+ 3222 3212
= 252 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
= 1 17
refl 5
law 3232
subst 3231 5 576 1104 3233
s 1217
* 3235 127
s 3236
= 1225 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 1223
= 252 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
* 1139 112
s 3251
= 7 3252
imp 3253 89
all 3254
imp 3255 89
* 1 3252
+ 3257 5
= 127 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3256 3263
imp 3264 89
+ 1057 1
= 3266 3252
imp 3267 89
all 3268
imp 3269 89
+ 3257 576
= 127 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
+ 1139 1
* 1217 127
s 3280
= 3279 3281
imp 3282 89
all 3283
imp 3284 89
* 1 3281
+ 3286 747
= 252 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3285 3292
imp 3293 89
= 7 3281
imp 3295 89
all 3296
imp 3297 89
+ 3286 5
= 252 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
= 576 1
imp 3306 3307
imp 3294 3308
* 2770 252
s 3310
= 169 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 17
= 569 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
= 7 3311
imp 3325 89
all 3326
imp 3327 89
+ 3316 5
= 569 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 3336 104
imp 3324 3337
all 3338
= 169 2967
imp 3340 89
all 3341
imp 3342 89
+ 2972 17
= 576 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3343 3349
imp 3350 89
imp 2980 104
imp 3351 3352
all 3353
all 3354
= 747 519
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 517 3360
imp 3361 89
= 747 674
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 673 3367
imp 3368 89
imp 3369 104
imp 3362 3370
all 3371
all 3372
all 3373
spec 687 112 1104
spec 3374 17 3375
spec 3355 576 3376
spec 3339 569 3377
spec 3309 1 3378
* 1139 252
s 3380
= 3266 3381
imp 3382 89
all 3383
imp 3384 89
* 1 3381
+ 3386 576
= 569 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3385 3392
imp 3393 89
= 3279 1139
imp 3395 89
all 3396
imp 3397 89
+ 1217 1
= 3399 1217
imp 3400 89
all 3401
imp 3402 89
* 1217 569
s 3404
= 7 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 5
= 576 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 3306
imp 3403 3419
spec 2950 576 1104
spec 3420 569 3421
spec 92 1057 1104
mp 3398 3422 3423
mp 3394 3424 1104
mp 3278 3379 3425
= 169 482
imp 3427 89
all 3428
imp 3429 89
* 1 482
+ 3431 17
= 252 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3430 3437
imp 3438 89
subst 3439 5 576 1104 1104
mp 3265 3426 3440
subst 3250 569 1 3441 1104
subst 3230 576 5 3234 3442
mp 1158 1104 3443
intro 3444
mp 2889 3211 3445
intro 3446
dne 3447
intro 3448
intro 3449
gen 3450
gen 3451
mp 1162 1104 3452
mp 2665 3453 1104
intro 3454
mp 2668 2887 3455
intro 3456
mp 2671 2844 3457
intro 3458
mp 2842 2843 3459
intro 3460
intro 3461
mp 2694 1104 1104
intro 3463
intro 3464
mp 2696 1104 3465
intro 3466
dne 3467
mp 2694 3462 3468
intro 3469
mp 2665 1104 1104
intro 3471
intro 3472
mp 2696 1104 3473
intro 3474
dne 3475
mp 2665 3470 3476
intro 3477
mp 2697 3478 1104
mp 2808 1104 3479
intro 3480
gen 3481
mp 2699 1104 3482
intro 3483
dne 3484
mp 2769 1104 3485
intro 3486
gen 3487
mp 2702 2742 3488
intro 3489
dne 3490
intro 3491
mp 736 1104 1104
intro 3493
intro 3494
mp 835 1104 3495
intro 3496
dne 3497
mp 736 3492 3498
intro 3499
mp 833 1104 1104
intro 3501
intro 3502
mp 835 1104 3503
intro 3504
dne 3505
mp 833 3500 3506
intro 3507
mp 836 1104 1104
intro 3509
intro 3510
mp 838 1104 3511
intro 3512
dne 3513
mp 836 3508 3514
intro 3515
mp 838 1104 2385
intro 3517
dne 3518
mp 232 3516 3519
intro 3520
mp 839 3521 1104
mp 2677 1104 3522
intro 3523
gen 3524
mp 841 1104 3525
intro 3526
dne 3527
mp 1138 1104 3528
intro 3529
gen 3530
mp 844 1104 3531
intro 3532
dne 3533
intro 3534
gen 3535
gen 3536
gen 3537
mp 888 2650 3538
intro 3539
* 356 576
s 3541
= 7 3542
imp 3543 89
all 3544
imp 3545 89
* 1 3542
+ 3547 5
= 747 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
imp 3555 89
all 3556
imp 789 89
all 3558
imp 3559 89
= 1222 244
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 242 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
all 3570
spec 393 569 1104
spec 3571 252 3572
spec 3560 5 3573
= 169 3542
imp 3575 89
all 3576
imp 3577 89
+ 3547 17
= 747 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3578 3584
imp 3585 89
* 618 747
s 3587
= 7 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 5
= 780 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
* 618 569
s 3602
= 169 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 17
= 576 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
= 7 3603
imp 3617 89
all 3618
imp 3619 89
+ 3608 5
= 576 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3620 3626
imp 3627 89
imp 3628 104
imp 3616 3629
* 620 576
s 3631
= 169 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 17
= 747 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
= 7 3632
imp 3646 89
all 3647
imp 3648 89
+ 3637 5
= 747 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 104
imp 3645 3658
all 3659
* 356 747
s 3661
= 169 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 17
= 780 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
= 7 3662
imp 3676 89
all 3677
imp 3678 89
+ 3667 5
= 780 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 104
imp 3675 3688
all 3689
all 3690
= 1222 519
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 517 3696
imp 3697 89
= 1222 674
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 673 3703
imp 3704 89
imp 3705 104
imp 3698 3706
all 3707
all 3708
all 3709
spec 687 252 1104
spec 3710 127 3711
spec 3691 17 3712
spec 3660 1 3713
spec 3630 5 3714
= 722 127
imp 3716 89
all 3717
imp 3718 89
= 619 252
imp 3720 89
all 3721
imp 3722 89
imp 3601 3628
imp 3723 3724
imp 740 3052
all 3726
spec 3727 17 1104
spec 3725 1 3728
mp 3719 3729 1104
mp 3555 3730 1104
mp 2083 3715 3731
mp 2272 3732 1104
subst 3601 1 5 3733 1104
mp 3586 1104 3734
intro 3735
gen 3736
mp 3557 3574 3737
intro 3738
dne 3739
intro 3740
intro 3741
intro 3742
gen 3743
gen 3744
gen 3745
gen 3746
gen 3747
gen 3748
gen 3749
mp 814 3540 3750
intro 3751
imp 421 341
imp 302 3753
all 3754
+ 252 17
+ 3756 1
= 3757 5
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3764 89
imp 302 3765
imp 3766 89
imp 3767 89
all 3768
+ 569 112
+ 3770 1
= 3771 5
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 344 3776
imp 3777 89
imp 3778 89
imp 302 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
spec 354 113 1104
spec 3784 5 3785
imp 789 251
imp 968 3787
all 3788
all 3789
imp 3790 89
imp 1038 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 756 707
imp 740 3800
all 3801
all 3802
imp 3803 89
all 3804
+ 252 1
= 3806 5
imp 3807 89
all 3808
imp 3809 89
= 8 252
imp 3811 89
all 3812
imp 3813 89
imp 3814 341
imp 302 3815
all 3816
+ 569 1
= 3818 5
imp 3819 89
all 3820
imp 3821 89
imp 789 707
imp 968 3823
all 3824
all 3825
imp 3826 89
all 3827
imp 3828 89
imp 3822 3829
imp 3817 3830
imp 302 3831
= 2122 5
imp 3833 89
all 3834
imp 3835 89
imp 3051 707
imp 568 3837
all 3838
all 3839
imp 3840 89
all 3841
imp 3842 89
imp 3836 3843
imp 344 3844
imp 302 3845
all 3846
= 1297 578
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 575 3852
imp 3853 89
imp 3854 707
imp 568 3855
all 3856
all 3857
imp 3858 89
all 3859
imp 3860 89
imp 2135 3861
imp 344 3862
imp 302 3863
all 3864
all 3865
spec 720 127 1104
spec 3866 112 3867
spec 3847 17 3868
spec 3832 1 3869
mp 302 3870 1104
mp 3755 3871 1104
= 3806 3756
imp 3873 89
all 3874
imp 3875 89
= 3818 3770
imp 3877 89
all 3878
imp 3879 89
imp 3775 3822
imp 3880 3881
= 2122 17
imp 3883 89
all 3884
imp 3885 89
imp 108 3836
imp 3886 3887
all 3888
+ 127 5
spec 125 127 1104
spec 3889 3890 3891
spec 3882 1 3892
= 3890 3890
spec 3874 5 1104
refl 3890
law 3896
mp 3894 3895 3897
intro 3898
mp 3876 3893 3899
mp 3761 3900 1104
mp 3810 3872 3901
= 1792 1356
imp 3903 89
all 3904
imp 3905 89
+ 1361 252
= 17 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3906 3912
imp 3913 89
imp 3051 251
imp 1351 3915
all 3916
all 3917
imp 3918 89
imp 3914 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
* 620 112
s 3928
= 619 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 127
= 5 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
= 127 2683
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 2681 3947
imp 3948 89
= 112 2683
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 2681 3954
imp 3955 89
imp 3949 3956
imp 968 3957
all 3958
all 3959
imp 3960 89
imp 3942 3961
imp 3962 89
imp 3963 89
all 3964
imp 3814 473
imp 302 3966
all 3967
= 8 569
imp 3969 89
all 3970
imp 3971 89
imp 3972 554
imp 302 3973
all 3974
* 846 127
s 3976
= 169 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 17
= 5 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
= 252 578
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 575 3995
imp 3996 89
imp 3997 592
imp 1351 3998
all 3999
all 4000
imp 4001 89
imp 3990 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 337 4007
imp 3975 4008
imp 550 4009
imp 337 425
imp 302 4011
all 4012
= 5 2265
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 2264 4018
imp 4019 89
= 569 749
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 746 4025
imp 4026 89
= 112 749
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 746 4032
imp 4033 89
imp 4027 4034
imp 568 4035
all 4036
all 4037
imp 4038 89
imp 4020 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 421 4044
imp 4013 4045
imp 417 4046
all 4047
spec 608 1 1104
spec 607 5 4049
spec 4048 112 4050
spec 4010 17 4051
mp 298 4052 1104
mp 3968 4053 1104
= 3771 17
imp 4055 89
all 4056
imp 4057 89
= 113 3770
imp 4059 89
all 4060
imp 4061 89
+ 576 127
= 128 4063
imp 4064 89
all 4065
imp 4066 89
+ 4063 1
= 4068 5
imp 4069 89
all 4070
imp 4071 89
imp 4072 692
imp 4067 4073
= 3806 17
imp 4075 89
all 4076
imp 4077 89
imp 108 3810
imp 4078 4079
all 4080
spec 125 17 1104
spec 4081 3756 4082
spec 4074 5 4083
+ 17 252
= 4085 3756
spec 4060 252 1104
+ 1 112
= 113 4088
spec 15 17 1104
spec 4089 252 4090
mp 4086 4087 4091
intro 4092
mp 4062 4084 4093
mp 4058 4094 1104
mp 117 4054 4095
= 2306 1588
imp 4097 89
all 4098
imp 4099 89
+ 1593 569
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4100 4106
imp 4107 89
imp 3074 251
imp 1583 4109
all 4110
all 4111
imp 4112 89
imp 4108 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
spec 4119 1 1104
imp 789 3956
imp 968 4123
all 4124
all 4125
imp 4126 89
imp 3942 4127
imp 4128 89
spec 3922 17 1104
mp 3942 1104 1104
= 252 2973
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 2971 4136
imp 4137 89
= 127 2973
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 2971 4143
imp 4144 89
imp 4138 4145
imp 2130 4146
= 252 749
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 746 4152
imp 4153 89
imp 4027 4154
imp 1583 4155
all 4156
spec 4157 5 1104
spec 4147 1 4158
mp 968 4159 1104
* 356 780
s 4161
= 7 4162
imp 4163 89
all 4164
imp 4165 89
* 1 4162
+ 4167 5
= 1222 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4166 4173
imp 4174 89
imp 4175 4138
imp 2130 4176
imp 3074 4027
imp 1583 4178
all 4179
spec 4180 5 1104
spec 4177 1 4181
mp 968 4182 1104
mp 789 4183 1104
mp 3949 4160 4184
intro 4185
intro 4186
gen 4187
gen 4188
mp 4126 4131 4189
intro 4190
mp 4129 4130 4191
intro 4192
mp 3924 4122 4193
intro 4194
intro 4195
mp 3960 1104 1104
intro 4197
intro 4198
mp 3962 1104 4199
intro 4200
dne 4201
mp 3960 4196 4202
intro 4203
intro 4131
intro 4205
mp 3962 1104 4206
intro 4207
dne 4208
mp 3942 4204 4209
intro 4210
mp 3963 4211 1104
mp 4121 1104 4212
intro 4213
gen 4214
mp 3965 4096 4215
intro 4216
dne 4217
mp 3927 1104 4218
intro 4219
gen 4220
mp 3805 3902 4221
intro 4222
dne 4223
intro 4224
mp 3761 1104 1104
intro 4226
intro 4227
mp 3763 1104 4228
intro 4229
dne 4230
mp 3761 4225 4231
intro 4232
mp 3755 1104 1104
intro 4234
intro 4235
mp 3763 1104 4236
intro 4237
dne 4238
mp 3755 4233 4239
intro 4240
mp 3764 1104 1104
intro 4242
intro 4243
mp 3766 1104 4244
intro 4245
dne 4246
mp 3764 4241 4247
intro 4248
mp 302 1104 1104
intro 4250
intro 4251
mp 3766 1104 4252
intro 4253
dne 4254
mp 302 4249 4255
intro 4256
mp 3767 4257 1104
mp 3799 1104 4258
intro 4259
gen 4260
mp 3769 3786 4261
intro 4262
dne 4263
gen 4264
gen 4265
gen 4266
gen 4267
mp 773 3752 4268
intro 4269
= 169 127
imp 4271 89
all 4272
imp 4273 89
imp 756 3956
imp 4274 4275
all 4276
all 4277
imp 4278 89
all 4279
imp 4280 89
imp 337 4281
all 4282
= 25 17
imp 4284 89
all 4285
imp 4286 89
spec 4282 5 1104
spec 92 5 1104
mp 4287 4288 4289
intro 4290
= 169 618
imp 4292 89
all 4293
imp 4294 89
imp 4295 4275
all 4296
all 4297
imp 4298 89
all 4299
imp 4300 89
imp 480 4301
imp 4282 4302
all 4303
= 2 17
imp 4305 89
all 4306
imp 4307 89
imp 236 708
all 4309
all 4310
imp 4311 89
all 4312
imp 4313 89
imp 4308 4314
ind 4282
= 0 244
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 242 4321
imp 4322 89
imp 2690 4323
imp 236 4324
all 4325
all 4326
spec 4312 0 1104
= 169 17
imp 4329 89
all 4330
imp 4331 89
spec 181 5 1104
= 722 0
imp 4334 89
all 4335
imp 4336 89
imp 97 2139
imp 4337 4338
spec 2152 0 2153
spec 4339 5 4340
mp 236 4341 1104
spec 97 5 1104
mp 4308 4342 4343
mp 4332 4333 4344
intro 4345
dne 4346
intro 4347
intro 4348
gen 4349
gen 4350
mp 4327 4328 4351
intro 4352
intro 4353
mp 4315 4316 4354
mp 337 1104 1104
= 169 620
imp 4357 89
all 4358
imp 4359 89
imp 789 592
imp 4360 4361
all 4362
all 4363
imp 4364 89
all 4365
imp 4366 89
imp 2980 89
all 4368
imp 756 89
all 4370
imp 4371 89
= 780 244
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 242 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
all 4382
spec 393 252 1104
spec 4383 127 4384
spec 4372 5 4385
imp 3051 4034
imp 850 4387
all 4388
all 4389
imp 4390 89
all 4391
imp 4392 89
* 618 252
s 4394
= 169 4395
imp 4396 89
all 4397
imp 4398 89
* 1 4395
+ 4400 17
= 5 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4399 4406
imp 4407 89
imp 4154 4034
imp 740 4409
all 4410
all 4411
imp 4412 89
imp 4408 4413
imp 4414 89
imp 4415 89
all 4416
= 289 252
imp 4418 89
all 4419
imp 4420 89
= 59 569
imp 4422 89
all 4423
imp 4424 89
imp 3814 4425
imp 302 4426
all 4427
* 620 569
s 4429
= 169 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 17
= 5 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
= 569 782
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 779 4448
imp 4449 89
= 112 782
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 779 4455
imp 4456 89
imp 4450 4457
imp 968 4458
all 4459
all 4460
imp 4461 89
imp 4443 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 3814 4467
imp 4428 4468
imp 4421 4469
= 289 569
imp 4471 89
all 4472
imp 4473 89
= 59 576
imp 4475 89
all 4476
imp 4477 89
imp 337 4478
imp 302 4479
all 4480
= 5 3579
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 3578 4486
imp 4487 89
= 576 3044
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 3042 4493
imp 4494 89
= 112 3044
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 3042 4500
imp 4501 89
imp 4495 4502
imp 568 4503
all 4504
all 4505
imp 4506 89
imp 4488 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 3972 4512
imp 4481 4513
imp 4474 4514
all 4515
= 747 578
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 575 4521
imp 4522 89
imp 4523 592
imp 568 4524
all 4525
all 4526
imp 4527 89
imp 564 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 337 4533
imp 557 4534
imp 550 4535
all 4536
all 4537
spec 608 5 1104
spec 4538 112 4539
spec 4516 17 4540
spec 4470 1 4541
mp 417 4542 1104
= 8 576
imp 4544 89
all 4545
imp 4546 89
imp 4547 4425
imp 302 4548
spec 4549 1 1104
mp 302 4550 1104
= 128 569
imp 4552 89
all 4553
imp 4554 89
= 25 252
imp 4556 89
all 4557
imp 4558 89
imp 3810 108
imp 4559 4560
spec 125 1 1104
spec 124 112 4562
spec 4561 252 4563
mp 421 4564 1104
mp 4555 4565 1104
mp 3972 4551 4566
intro 4567
intro 4568
gen 4569
mp 428 4543 4570
= 2122 127
imp 4572 89
all 4573
imp 4574 89
imp 2135 108
imp 3193 4576
spec 124 569 4562
spec 4577 112 4578
* 618 576
s 4580
= 7 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 5
= 747 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
= 8 747
imp 4595 89
all 4596
imp 4597 89
imp 4594 4598
= 8 780
imp 4600 89
all 4601
imp 4602 89
imp 789 4603
all 4604
= 8 1222
imp 4606 89
all 4607
imp 4608 89
imp 3567 4609
all 4610
all 4611
spec 613 569 1104
spec 4612 252 4613
spec 4605 17 4614
spec 4599 1 4615
mp 2980 4616 1104
mp 4547 4579 4617
mp 4575 4618 1104
mp 421 4571 4619
imp 3074 4457
imp 1061 4621
all 4622
all 4623
imp 4624 89
all 4625
imp 4626 89
spec 4625 1 1104
= 5 252
imp 4629 89
= 722 576
imp 4631 89
all 4632
imp 4633 89
= 569 3680
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 3679 4639
imp 4640 89
= 127 3680
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 3679 4646
imp 4647 89
imp 4641 4648
imp 4634 4649
= 252 3044
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 3042 4655
imp 4656 89
imp 4495 4657
imp 1351 4658
all 4659
spec 4660 5 1104
spec 4650 1 4661
mp 740 4662 1104
* 356 1222
s 4664
= 7 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 5
= 1297 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
imp 4678 4641
imp 4634 4679
imp 3098 4495
imp 1351 4681
all 4682
spec 4683 5 1104
spec 4680 1 4684
mp 740 4685 1104
mp 3051 4686 1104
mp 4154 4663 4687
intro 4688
= 25 569
imp 4690 89
all 4691
imp 4692 89
spec 3196 252 3197
spec 3203 252 3204
mp 850 4695 1104
mp 4693 4694 4696
mp 4630 4697 1104
mp 740 4689 4698
mp 4034 1104 4699
intro 4700
* 6 747
s 4702
= 169 4703
imp 4704 89
all 4705
imp 4706 89
* 1 4703
+ 4708 17
= 127 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4707 4714
imp 4715 89
subst 3231 5 252 1104 3233
* 846 780
s 4718
= 7 4719
imp 4720 89
all 4721
imp 4722 89
* 1 4719
+ 4724 5
= 1222 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4723 4730
imp 4731 89
* 1057 747
s 4733
= 7 4734
imp 4735 89
all 4736
imp 4737 89
* 1 4734
+ 4739 5
= 127 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4738 4745
imp 4746 89
= 619 4719
imp 4748 89
all 4749
imp 4750 89
+ 4724 127
= 1222 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
* 1057 1222
s 4760
= 1792 4761
imp 4762 89
all 4763
imp 4764 89
* 1 4761
+ 4766 252
= 1297 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4765 4772
imp 4773 89
= 7 4761
imp 4775 89
all 4776
imp 4777 89
+ 4766 5
= 1297 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 4786 1754
imp 4774 4787
* 1139 1297
s 4789
= 169 4790
imp 4791 89
all 4792
imp 4793 89
* 1 4790
+ 4795 17
= 1708 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4794 4801
imp 4802 89
= 7 4790
imp 4804 89
all 4805
imp 4806 89
+ 4795 5
= 1708 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
imp 4815 104
imp 4803 4816
all 4817
* 356 1708
s 4819
= 169 4820
imp 4821 89
all 4822
imp 4823 89
* 1 4820
+ 4825 17
= 3129 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
= 7 4820
imp 4834 89
all 4835
imp 4836 89
+ 4825 5
= 3129 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 104
imp 4833 4846
all 4847
all 4848
= 3150 519
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 517 4854
imp 4855 89
= 3150 674
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 673 4861
imp 4862 89
imp 4863 104
imp 4856 4864
all 4865
all 4866
all 4867
spec 687 780 1104
spec 4868 747 4869
spec 4849 252 4870
spec 4818 112 4871
spec 4788 1 4872
mp 4759 4873 1104
mp 4732 4874 1104
subst 4747 112 1 4875 1104
intro 4876
* 6 1222
s 4878
= 169 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 17
= 1297 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
= 1 569
refl 252
law 4894
subst 4893 252 5 4717 4895
subst 4892 5 252 4896 1104
mp 4732 4877 4897
subst 4716 252 5 4717 4898
mp 4034 1104 4899
intro 4900
mp 4630 4701 4901
intro 4902
dne 4903
intro 4904
intro 4905
gen 4906
gen 4907
mp 4390 4628 4908
intro 4909
intro 4910
mp 4412 1104 1104
intro 4912
intro 4913
mp 4414 1104 4914
intro 4915
dne 4916
mp 4412 4911 4917
intro 4918
mp 4408 1104 1104
intro 4920
intro 4921
mp 4414 1104 4922
intro 4923
dne 4924
mp 4408 4919 4925
intro 4926
mp 4415 4927 1104
mp 4627 1104 4928
intro 4929
gen 4930
mp 4417 4620 4931
intro 4932
dne 4933
mp 4393 1104 4934
intro 4935
gen 4936
mp 4369 4386 4937
intro 4938
dne 4939
mp 4367 1104 4940
intro 4941
gen 4942
mp 4280 4356 4943
intro 4944
dne 4945
intro 4946
= 25 168
imp 4948 89
all 4949
imp 4950 89
imp 186 108
imp 4951 4952
spec 124 193 4562
spec 4953 17 4954
spec 102 1 1104
mp 102 4955 4956
mp 480 4957 1104
mp 337 4947 4958
intro 4959
intro 4960
gen 4961
mp 4304 4355 4962
mp 4283 4291 4963
intro 4964
intro 4965
intro 4966
gen 4967
gen 4968
gen 4969
gen 4970
mp 721 4270 4971
intro 4972
+ 527 5
= 4974 252
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 673 4979
imp 4980 89
+ 527 17
= 4982 252
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 517 4987
imp 4988 89
= 722 4395
imp 4990 89
all 4991
imp 4992 89
* 4395 1
+ 4994 112
= 4995 569
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
= 7 4395
imp 5003 89
all 5004
imp 5005 89
+ 4994 5
= 5007 569
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5006 5012
imp 5013 89
imp 5014 1542
imp 5002 5015
* 4430 1
+ 5017 17
= 5018 576
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 4434 5023
imp 5024 89
= 7 4430
imp 5026 89
all 5027
imp 5028 89
+ 5017 5
= 5030 576
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5029 5035
imp 5036 89
imp 5037 104
imp 5025 5038
all 5039
= 644 747
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 643 5045
imp 5046 89
= 362 747
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 360 5052
imp 5053 89
imp 5054 104
imp 5047 5055
all 5056
all 5057
spec 663 127 1104
spec 5058 237 5059
spec 5040 5 5060
spec 5016 1 5061
+ 4400 5
= 569 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5006 5068
imp 5069 89
imp 5070 5014
* 571 1
+ 5072 5
= 5073 576
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 575 5078
imp 5079 89
imp 585 5080
all 5081
= 747 244
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 242 5087
imp 5088 89
= 376 747
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 242 5094
imp 5095 89
imp 5089 5096
all 5097
all 5098
spec 668 127 1104
spec 5099 112 5100
spec 5082 17 5101
spec 5071 5 5102
mp 526 5103 1104
mp 4989 5062 5104
spec 5071 1 5102
mp 681 5106 1104
mp 4981 5105 5107
intro 5108
intro 5109
gen 5110
gen 5111
gen 5112
gen 5113
gen 5114
mp 688 4973 5115
intro 5116
mp 242 1104 1104
intro 5118
intro 5119
mp 250 1104 5120
intro 5121
dne 5122
mp 242 1104 5123
mp 248 1104 1104
intro 5125
intro 5126
mp 250 1104 5127
intro 5128
dne 5129
spec 4984 1 1104
* 485 5
+ 5132 17
= 5133 1
= 1 252
refl 127
law 5136
subst 5135 127 244 1104 5137
= 5133 42
= 527 518
spec 66 238 1104
spec 5140 1 5141
refl 376
law 5143
subst 5139 375 243 5142 5144
subst 5134 244 127 5138 5145
mp 377 5131 5146
intro 5147
mp 4986 1104 5148
intro 5149
gen 5150
mp 247 5130 5151
intro 5152
dne 5153
mp 380 5124 5154
intro 5155
intro 5156
gen 5157
gen 5158
gen 5159
gen 5160
mp 669 5117 5161
intro 5162
imp 630 89
all 5164
+ 625 17
= 626 5166
+ 1 127
= 5168 4088
= 127 112
imp 5169 5170
+ 1 252
= 5172 13
= 252 5
imp 5173 5174
all 5175
spec 46 112 1104
spec 5176 17 5177
spec 5171 625 5178
+ 1940 127
= 5180 1
= 569 1
* 620 1
+ 5183 112
+ 1940 112
= 5184 5185
imp 337 1542
imp 121 5187
spec 214 5 1104
spec 5188 1 5189
= 722 620
imp 5191 89
all 5192
imp 5193 89
= 619 846
imp 5195 89
all 5196
imp 5197 89
+ 988 112
= 5199 569
+ 5183 127
= 5201 569
imp 5202 204
imp 5200 5203
imp 5198 5204
= 1792 1057
imp 5206 89
all 5207
imp 5208 89
+ 1355 127
= 5210 576
* 846 1
+ 5212 252
= 5213 576
imp 5214 204
imp 5211 5215
imp 5209 5216
all 5217
= 2306 1139
imp 5219 89
all 5220
imp 5221 89
+ 1587 252
= 5223 747
* 1057 1
+ 5225 17
= 5226 747
imp 5227 204
imp 5224 5228
imp 5222 5229
all 5230
all 5231
= 619 1217
imp 5233 89
all 5234
imp 5235 89
+ 1661 112
= 5237 780
* 1139 1
+ 5239 17
= 5240 780
imp 5241 204
imp 5238 5242
imp 5236 5243
all 5244
all 5245
all 5246
= 626 1222
= 629 1222
imp 5249 204
imp 5248 5250
imp 624 5251
all 5252
all 5253
all 5254
all 5255
spec 638 252 1104
spec 5256 127 5257
spec 5247 17 5258
spec 5232 112 5259
spec 5218 1 5260
spec 5205 5 5261
mp 5194 5262 1104
mp 630 5263 1104
mp 627 5264 1104
mp 108 5190 5265
= 1792 846
imp 5267 89
all 5268
imp 5269 89
= 5180 569
= 5184 569
imp 5272 337
imp 5271 5273
imp 5270 5274
= 2306 1057
imp 5276 89
all 5277
imp 5278 89
+ 1355 252
= 5280 576
+ 5212 127
= 5282 576
imp 5283 204
imp 5281 5284
imp 5279 5285
all 5286
= 3266 1139
imp 5288 89
all 5289
imp 5290 89
+ 1587 569
= 5292 747
imp 5293 5228
imp 5291 5294
all 5295
all 5296
spec 5247 112 5258
spec 5297 17 5298
spec 5287 5 5299
spec 5275 1 5300
mp 624 5301 1104
mp 627 5302 1104
mp 630 5303 1104
mp 204 5266 5304
subst 3231 5 1 5305 3233
subst 1543 1 5 5306 1563
refl 5166
law 5308
subst 5186 5 1 5307 5309
= 1 5199
refl 629
law 5312
subst 5311 629 252 1104 5313
subst 5182 629 5166 5310 5314
subst 5181 252 5166 5315 1104
mp 5167 5179 5316
mp 1753 1104 5317
intro 5318
gen 5319
mp 5165 1104 5320
intro 5321
dne 5322
mp 37 1104 5323
intro 5324
gen 5325
mp 647 1104 5326
intro 5327
dne 5328
intro 5329
mp 655 1104 1104
intro 5331
intro 5332
mp 657 1104 5333
intro 5334
dne 5335
mp 655 5330 5336
intro 5337
mp 360 1104 1104
intro 5339
intro 5340
mp 657 1104 5341
intro 5342
dne 5343
mp 360 5338 5344
intro 5345
mp 658 5346 1104
intro 5347
mp 648 1104 1104
intro 5349
intro 5350
mp 650 1104 5351
intro 5352
dne 5353
mp 648 5348 5354
intro 5355
mp 643 1104 1104
intro 5357
intro 5358
mp 650 1104 5359
intro 5360
dne 5361
mp 643 5356 5362
intro 5363
mp 651 5364 1104
intro 5365
intro 5366
gen 5367
gen 5368
gen 5369
gen 5370
mp 664 5163 5371
intro 5372
s 5180
+ 5374 1
= 5375 5180
imp 5376 89
all 5377
imp 5378 89
spec 181 626 1104
+ 5199 1
= 5381 5180
imp 5382 89
all 5383
imp 5384 89
= 5375 5199
imp 5386 89
all 5387
imp 5388 89
+ 2311 252
s 5390
+ 5391 1
* 846 17
+ 5393 127
= 5392 5394
imp 5395 89
all 5396
imp 5397 89
+ 5394 1
= 5399 5
imp 5400 89
all 5401
imp 5402 89
= 5392 5
imp 5404 89
all 5405
imp 5406 89
imp 5403 5407
imp 5398 5408
* 1057 127
+ 5410 569
s 5411
+ 5412 1
= 5413 17
imp 5414 89
all 5415
imp 5416 89
= 5413 5
imp 5418 89
all 5419
imp 5420 89
imp 108 5421
imp 5417 5422
all 5423
s 626
spec 125 5425 1104
spec 5424 629 5426
spec 5409 626 5427
+ 1940 620
+ 5429 1
= 5430 5199
imp 5431 89
all 5432
imp 5433 89
= 5375 5429
imp 5435 89
all 5436
imp 5437 89
+ 2311 846
= 5392 5439
imp 5440 89
all 5441
imp 5442 89
+ 5439 1
= 5444 5
imp 5445 89
all 5446
imp 5447 89
imp 5448 5407
imp 5443 5449
+ 625 618
spec 5424 5451 5426
spec 5450 629 5452
+ 1940 618
+ 5454 1
= 5455 5429
imp 5456 89
all 5457
imp 5458 89
= 5375 5454
imp 5460 89
all 5461
imp 5462 89
+ 2311 620
= 5392 5464
imp 5465 89
all 5466
imp 5467 89
+ 5464 1
= 5469 5
imp 5470 89
all 5471
imp 5472 89
imp 5473 5407
imp 5468 5474
+ 625 356
spec 5424 5476 5426
spec 5475 5451 5477
= 5425 5476
= 5374 1
imp 5480 5407
spec 110 5425 1104
spec 5481 5476 5482
= 1 5454
addS 625 112
law 5485
refl 5476
law 5487
subst 5484 5476 5425 5486 5488
mp 5479 5483 5489
mp 5463 5478 5490
+ 1940 1
= 5492 1940
imp 5493 89
all 5494
imp 5495 89
+ 2311 1
= 5497 2311
imp 5498 89
all 5499
imp 5500 89
= 1792 5
imp 5502 89
all 5503
imp 5504 89
+ 2311 5
= 5469 5506
imp 5507 89
all 5508
imp 5509 89
imp 5505 5510
imp 5501 5511
+ 5410 1
= 5513 5410
imp 5514 89
all 5515
imp 5516 89
+ 5410 17
+ 5518 1
+ 5410 5
= 5519 5520
imp 5521 89
all 5522
imp 5523 89
imp 108 5524
imp 5517 5525
all 5526
+ 3380 1
= 5528 112
imp 5529 89
all 5530
imp 5531 89
+ 3380 17
+ 5533 1
= 5534 135
imp 5535 89
all 5536
imp 5537 89
imp 108 5538
imp 5532 5539
all 5540
all 5541
spec 144 625 1104
spec 5542 625 5543
spec 5527 356 5544
spec 5512 618 5545
spec 92 625 1104
mp 5496 5546 5547
mp 624 5548 1104
mp 5459 5491 5549
mp 5438 5453 5550
+ 988 1
= 5552 5199
imp 5553 89
all 5554
imp 5555 89
= 5430 988
imp 5557 89
all 5558
imp 5559 89
= 5444 5393
imp 5561 89
all 5562
imp 5563 89
+ 5393 1
= 5565 5
imp 5566 89
all 5567
imp 5568 89
imp 5569 5448
imp 5564 5570
+ 5410 1057
+ 5572 1
= 5573 17
imp 5574 89
all 5575
imp 5576 89
= 5573 5
imp 5578 89
all 5579
imp 5580 89
imp 108 5581
imp 5577 5582
all 5583
spec 125 5451 1104
spec 5584 628 5585
spec 5571 629 5586
* 620 168
+ 5588 1
= 5589 988
imp 5590 89
all 5591
imp 5592 89
= 5430 5588
imp 5594 89
all 5595
imp 5596 89
* 846 356
= 5444 5598
imp 5599 89
all 5600
imp 5601 89
+ 5598 1
= 5603 5
imp 5604 89
all 5605
imp 5606 89
imp 5607 5448
imp 5602 5608
* 618 6
spec 5584 5610 5585
spec 5609 628 5611
= 5451 5610
= 5429 1
imp 5614 5448
spec 110 5451 1104
spec 5615 5610 5616
= 1 5588
mulS 618 5
law 5619
refl 5610
law 5621
subst 5618 5610 5451 5620 5622
mp 5613 5617 5623
mp 5597 5612 5624
= 5603 1355
imp 5626 89
all 5627
imp 5628 89
imp 2139 5629
imp 2310 5630
= 3266 1057
imp 5632 89
all 5633
imp 5634 89
* 1057 17
+ 5636 1
= 5637 1587
imp 5638 89
all 5639
imp 5640 89
imp 108 5641
imp 5635 5642
all 5643
= 3279 112
imp 5645 89
all 5646
imp 5647 89
* 1139 17
+ 5649 1
= 5650 148
imp 5651 89
all 5652
imp 5653 89
imp 108 5654
imp 5648 5655
all 5656
all 5657
spec 157 618 1104
spec 5658 618 5659
spec 5644 6 5660
spec 5631 1 5661
mp 2305 5662 2344
mp 186 5663 1104
mp 5593 5625 5664
mp 5560 5587 5665
= 629 629
spec 5554 17 1104
mp 5667 5668 5313
intro 5669
mp 5556 5666 5670
mp 5434 5551 5671
mp 5389 5428 5672
= 629 626
= 5199 1
imp 5675 5403
spec 110 629 1104
spec 5676 626 5677
= 1 5180
refl 626
law 5680
subst 5679 626 252 1104 5681
subst 5675 252 626 5682 1104
mp 5674 5678 5683
mp 5385 5673 5684
mp 5379 5380 5685
intro 5686
imp 204 89
spec 616 1 1104
spec 615 5 5689
mp 5688 5690 1104
mp 186 5687 5691
intro 5692
dne 5693
intro 5694
intro 5695
intro 5696
gen 5697
gen 5698
gen 5699
gen 5700
gen 5701
gen 5702
mp 639 5373 5703
intro 5704
imp 1543 89
spec 210 1 1104
spec 209 5 5707
imp 345 337
spec 206 5 1104
spec 5709 1 5710
mp 200 5711 1104
mp 204 5708 5712
imp 1542 121
spec 110 5 1104
spec 5714 1 5715
subst 1543 1 5 1104 1563
mp 104 5716 5717
mp 108 1104 5718
intro 5719
mp 5706 5713 5720
intro 5721
gen 5722
gen 5723
mp 617 5705 5724
intro 5725
+ 5 243
= 5727 127
spec 4557 243 1104
* 5 485
+ 17 5730
= 5731 1
= 25 42
spec 15 5 1104
spec 5733 243 5734
subst 5732 244 127 5138 5735
mp 5728 5729 5736
intro 5737
mp 4559 1104 5738
intro 5739
gen 5740
mp 247 5130 5741
intro 5742
dne 5743
intro 5744
gen 5745
gen 5746
gen 5747
gen 5748
mp 614 5726 5749
intro 5750
= 7 127
imp 5752 89
all 5753
imp 5754 89
* 6 252
s 5756
* 5757 1
* 4395 17
s 5759
= 5758 5760
imp 5761 89
all 5762
imp 5763 89
imp 5755 5764
all 5765
imp 5766 89
all 5767
imp 204 425
imp 302 5769
all 5770
* 6 569
s 5772
* 5773 1
* 2967 17
s 5775
= 5774 5776
imp 5777 89
all 5778
imp 5779 89
imp 480 5780
all 5781
imp 5782 89
all 5783
imp 5784 89
imp 5771 5785
imp 417 5786
spec 499 17 1104
spec 5787 5 5788
mp 550 5789 1104
mp 557 5790 1104
+ 4400 112
= 5 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 4993 5797
imp 5798 89
imp 756 4034
imp 740 5800
all 5801
all 5802
imp 5803 89
imp 5799 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
s 5132
* 484 252
+ 5811 17
* 5810 5812
+ 252 5813
= 5814 519
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 517 5819
imp 5820 89
* 4430 112
s 5822
* 4429 576
+ 5824 127
* 5823 5825
+ 576 5826
= 5827 578
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 575 5832
imp 5833 89
imp 585 5834
imp 568 5835
all 5836
all 5837
imp 5838 89
imp 5821 5839
imp 5840 89
s 375
* 237 127
+ 5843 5
* 5842 5844
+ 127 5845
spec 5807 5846 1104
= 25 484
imp 5848 89
all 5849
imp 5850 89
imp 121 3202
spec 175 5 1104
spec 5852 237 5853
= 128 484
imp 5855 89
all 5856
imp 5857 89
= 25 127
imp 5859 89
all 5860
imp 5861 89
= 113 252
imp 5863 89
all 5864
imp 5865 89
imp 3810 121
imp 5866 5867
= 128 17
imp 5869 89
all 5870
imp 5871 89
imp 108 692
imp 5872 5873
all 5874
spec 125 5 1104
spec 5875 112 5876
spec 5868 237 5877
mp 5862 5878 1104
+ 2865 1
= 5880 484
imp 5881 89
all 5882
imp 5883 89
= 128 2865
imp 5885 89
all 5886
imp 5887 89
* 51 252
= 3806 5889
imp 5890 89
all 5891
imp 5892 89
+ 5889 1
= 5894 5
imp 5895 89
all 5896
imp 5897 89
imp 5898 3810
imp 5893 5899
= 3818 17
imp 5901 89
all 5902
imp 5903 89
imp 108 3822
imp 5904 5905
all 5906
spec 125 112 1104
spec 5907 2439 5908
spec 5900 237 5909
= 112 2439
imp 1754 3810
spec 110 112 1104
spec 5912 2439 5913
= 1 2865
spec 56 112 1104
refl 2439
law 5917
subst 5915 2439 112 5916 5918
mp 5911 5914 5919
mp 5888 5910 5920
= 128 127
imp 5922 89
all 5923
imp 5924 89
= 289 356
imp 5926 89
all 5927
imp 5928 89
= 289 618
imp 5930 89
all 5931
imp 5932 89
= 5894 625
imp 5934 89
all 5935
imp 5936 89
imp 3810 5937
imp 5933 5938
= 289 620
imp 5940 89
all 5941
imp 5942 89
+ 2026 1
= 5944 988
imp 5945 89
all 5946
imp 5947 89
imp 108 5948
imp 5943 5949
all 5950
= 5944 148
imp 5952 89
all 5953
imp 5954 89
imp 108 5955
imp 550 5956
all 5957
all 5958
spec 157 51 1104
spec 5959 168 5960
spec 5951 112 5961
spec 5939 112 5962
spec 293 17 1104
mp 5929 5963 5964
spec 92 112 1104
mp 5925 5965 5966
mp 5884 5921 5967
mp 5858 5879 5968
mp 5851 5854 5969
mp 517 1104 5970
* 1 5844
+ 5972 127
* 5973 238
+ 5974 5
= 5846 5975
spec 5816 5973 1104
s 527
* 5978 5812
+ 252 5979
* 1 5812
+ 5981 252
* 5982 485
+ 5983 17
= 5980 5984
s 4994
* 4394 569
+ 5987 5
* 5986 5988
+ 569 5989
* 1 5988
+ 5991 569
* 5992 4395
+ 5993 5
= 5990 5994
all 5995
s 5017
* 4429 17
+ 5998 5
* 5997 5999
+ 17 6000
* 1 5999
+ 6002 17
* 6003 4430
+ 6004 5
= 6001 6005
all 6006
all 6007
spec 512 237 1104
spec 6008 127 6009
spec 5996 5 6010
spec 5985 1 6011
mp 5976 5977 6012
intro 6013
mp 5818 5971 6014
intro 6015
mp 5821 1104 6016
= 5072 5826
imp 6018 89
all 6019
imp 6020 89
* 3542 1
= 6022 5
imp 6023 89
all 6024
imp 6025 89
+ 747 5
= 6027 3579
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 3578 6032
imp 6033 89
imp 6026 6034
imp 3586 6035
+ 5987 112
* 5760 6037
= 169 3588
imp 6039 89
all 6040
imp 6041 89
+ 3593 17
= 780 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6042 6048
imp 6049 89
* 3588 1
= 6051 5
imp 6052 89
all 6053
imp 6054 89
+ 780 5
= 6056 6043
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6042 6061
imp 6062 89
imp 6055 6063
imp 6050 6064
all 6065
= 169 4162
imp 6067 89
all 6068
imp 6069 89
+ 4167 17
= 1222 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
* 4162 1
= 6079 5
imp 6080 89
all 6081
imp 6082 89
+ 1222 5
= 6084 6071
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6070 6089
imp 6090 89
imp 6083 6091
imp 6078 6092
all 6093
all 6094
= 1297 519
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 517 6100
imp 6101 89
+ 1297 5
= 6103 519
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 517 6108
imp 6109 89
imp 531 6110
imp 6102 6111
all 6112
all 6113
all 6114
spec 545 569 1104
spec 6115 252 6116
spec 6095 5 6117
spec 6066 1 6118
spec 6036 6038 6119
mp 585 6120 1104
= 5072 5823
imp 6122 89
all 6123
imp 6124 89
* 846 576
s 6126
* 6127 127
s 6128
= 6022 6129
imp 6130 89
all 6131
imp 6132 89
* 6129 5
= 6022 6134
imp 6135 89
all 6136
imp 6137 89
imp 6133 6138
= 6051 17
imp 6140 89
all 6141
imp 6142 89
= 6051 69
imp 6144 89
all 6145
imp 6146 89
imp 6143 6147
all 6148
spec 322 5757 1104
spec 6149 5760 6150
spec 6139 6037 6151
= 7 569
imp 6153 89
all 6154
imp 6155 89
* 6 576
s 6157
* 6158 1
= 6159 6129
imp 6160 89
all 6161
imp 6162 89
imp 6156 6163
spec 6164 5 1104
mp 568 6165 1104
mp 6125 6152 6166
mp 6021 6121 6167
intro 6168
intro 6169
gen 6170
gen 6171
mp 5838 6017 6172
intro 6173
mp 5841 5847 6174
intro 6175
mp 5809 1104 6176
intro 6177
gen 6178
mp 5768 5791 6179
intro 6180
dne 6181
intro 6182
intro 6183
intro 6184
gen 6185
gen 6186
gen 6187
gen 6188
mp 609 5751 6189
intro 6190
mp 517 1104 1104
intro 6192
intro 6193
mp 525 1104 6194
intro 6195
dne 6196
mp 517 1104 6197
mp 523 1104 1104
intro 6199
intro 6200
mp 525 1104 6201
intro 6202
dne 6203
+ 569 17
= 6205 5792
imp 6206 89
all 6207
imp 6208 89
= 4994 17
imp 6210 89
all 6211
+ 576 112
+ 4435 127
= 6213 6214
imp 6215 89
all 6216
imp 6217 89
* 8 4395
+ 6219 112
= 6205 6220
spec 6216 8 1104
* 18 4430
+ 6223 127
= 4088 6224
* 5 4395
+ 6226 112
= 1 576
refl 569
law 6229
subst 6228 569 6227 1104 6230
* 17 4430
+ 6232 127
+ 6233 1
= 6234 6224
* 4430 5
= 1 6236
refl 4994
law 6238
subst 6237 4994 17 1104 6239
subst 1757 17 4994 6240 1765
+ 6233 6236
= 6242 1
* 127 252
* 1 6244
* 5 6244
+ 253 112
+ 6246 6247
+ 5 6248
+ 1614 6249
+ 6245 6250
+ 1 6251
= 1 6224
= 6224 1
+ 6246 253
+ 5 6255
+ 1614 6256
+ 6245 6257
+ 1 6258
+ 6259 112
* 252 569
* 5 6261
* 17 6261
+ 6263 1755
+ 17 6264
+ 894 6265
+ 6262 6266
+ 5 6267
+ 6268 127
= 6269 1
+ 6258 112
+ 1 6271
+ 6267 127
+ 5 6273
= 6274 8
= 6273 1
+ 6257 112
+ 6245 6277
+ 6266 127
+ 6262 6279
+ 6262 1
= 6280 6281
= 6279 1
+ 6256 112
+ 1614 6284
+ 6265 127
+ 894 6286
+ 894 1
= 6287 6288
= 6286 1
+ 6255 112
+ 5 6291
+ 6264 127
+ 17 6293
= 6294 25
+ 6264 1
+ 1755 1
+ 6263 6297
= 6296 6298
* 569 576
* 112 6300
+ 6301 5
+ 6302 1
+ 6301 8
= 6303 6304
all 6305
spec 23 6246 1104
spec 6306 253 6307
spec 6299 112 6308
refl 6292
law 6310
subst 6295 6291 6248 6309 6311
+ 6265 1
+ 17 6296
= 6313 6314
+ 112 8
= 159 6316
all 6317
spec 23 5 1104
spec 6318 6255 6319
spec 6315 112 6320
subst 6290 6292 6249 6312 6321
refl 6285
law 6323
subst 6289 6284 6249 6322 6324
+ 6266 1
+ 894 6313
= 6326 6327
* 17 576
+ 6329 5
+ 6330 1
+ 6329 8
= 6331 6332
all 6333
spec 23 1614 1104
spec 6334 6256 6335
spec 6328 112 6336
subst 6283 6285 6250 6325 6337
refl 6278
law 6339
subst 6282 6277 6250 6338 6340
+ 6267 1
+ 6262 6326
= 6342 6343
* 17 6300
+ 6345 5
+ 6346 1
+ 6345 8
= 6347 6348
all 6349
spec 23 6245 1104
spec 6350 6257 6351
spec 6344 112 6352
subst 6276 6278 6251 6341 6353
refl 6272
law 6355
subst 6275 6271 6251 6354 6356
+ 6268 1
+ 5 6342
= 6358 6359
spec 23 1 1104
spec 22 6258 6361
spec 6360 112 6362
subst 6270 6272 6252 6357 6363
= 6224 5168
= 6223 1
+ 6244 252
+ 51 6367
* 13 6368
+ 5 17
+ 6261 569
+ 51 6371
* 6370 6372
= 6373 1
+ 6245 1614
+ 1 6375
+ 6376 6256
+ 6262 894
+ 5 6378
+ 6379 6265
= 6380 1
+ 6375 6256
+ 1 6382
+ 6378 6265
+ 5 6384
= 6385 8
+ 6378 1
+ 6262 6288
= 6387 6388
spec 6350 1614 6351
spec 6389 6256 6390
refl 6383
law 6392
subst 6386 6382 6258 6391 6393
+ 6379 1
+ 5 6387
= 6395 6396
spec 22 6375 6361
spec 6397 6256 6398
subst 6381 6383 6259 6394 6399
* 1 6368
* 5 6368
+ 6401 6402
* 5 6372
* 17 6372
+ 6404 6405
= 6406 1
+ 6376 6402
+ 6379 6405
= 6409 6395
= 6405 1
* 5 51
* 5 6367
+ 6412 6413
* 17 51
* 17 6371
+ 6415 6416
= 6417 1
+ 5 6413
+ 17 6416
= 6420 25
+ 6261 1
* 17 6422
+ 6263 70
= 6423 6424
* 112 8
+ 148 311
= 6426 6427
all 6428
spec 74 5 1104
spec 6429 6244 6430
spec 6425 252 6431
refl 6419
law 6433
subst 6421 6413 6255 6432 6434
+ 1 6416
= 6417 6436
spec 53 5 1104
refl 6414
law 6439
subst 6437 6412 5 6438 6440
subst 6418 6419 6256 6435 6441
* 17 289
+ 6415 70
= 6443 6444
spec 6429 51 6430
spec 6445 6367 6446
subst 6411 6414 6256 6442 6447
refl 6408
law 6449
subst 6410 6402 6256 6448 6450
+ 1 6405
= 6406 6452
= 6404 1
* 1 6367
+ 52 6455
* 5 6371
+ 6412 6457
= 6458 1
+ 1 6455
+ 5 6457
= 6461 8
* 5 6422
+ 6262 59
= 6463 6464
spec 74 1 1104
spec 73 6244 6466
spec 6465 252 6467
refl 6460
law 6469
subst 6462 6455 6375 6468 6470
+ 1 6457
= 6458 6472
spec 53 1 1104
refl 6456
law 6475
subst 6473 52 1 6474 6476
subst 6459 6460 6376 6471 6477
* 5 289
+ 6412 59
= 6479 6480
spec 73 51 6466
spec 6481 6367 6482
subst 6454 6456 6376 6478 6483
refl 6403
law 6485
subst 6453 6401 6376 6484 6486
subst 6407 6408 6377 6451 6487
* 6370 1
+ 59 70
= 6489 6490
spec 80 1 1104
spec 79 5 6492
spec 6491 6368 6493
subst 6374 6403 6377 6488 6494
subst 6374 6377 6259 6400 6495
* 13 4395
* 6370 4430
= 6498 6489
= 4430 1
+ 6367 51
+ 6371 51
= 6502 1
+ 51 252
+ 6244 6504
+ 6261 289
+ 51 6422
= 6506 6507
+ 6300 8
+ 6300 1
+ 5 6510
= 6509 6511
all 6512
spec 34 6244 1104
spec 6513 51 6514
spec 6508 252 6515
+ 252 51
+ 6244 6517
+ 569 51
+ 6261 6519
= 6520 6422
+ 1 569
= 3818 6522
spec 15 252 1104
spec 6523 51 6524
refl 6518
law 6526
subst 6521 6517 6504 6525 6527
+ 6371 1
+ 6261 3818
= 6529 6530
+ 6300 5
+ 6532 1
= 6533 6509
all 6534
spec 23 6244 1104
spec 6535 252 6536
spec 6531 51 6537
subst 6503 6518 6505 6528 6538
subst 6503 6505 6368 6516 6539
s 6367
= 1 6502
+ 6367 0
s 6543
+ 6371 0
s 6545
= 6546 193
add0 6367
law 6548
refl 6544
law 6550
subst 6547 6543 6367 6549 6551
addS 6367 0
law 6553
subst 6503 6544 6541 6552 6554
refl 6501
law 6556
subst 6542 6501 6541 6555 6557
= 4430 193
= 4429 1
+ 51 127
* 6561 252
* 6504 569
= 6563 1
+ 252 6244
spec 6523 6244 6524
+ 5889 6244
* 51 569
+ 6568 6261
+ 1 6261
= 6569 6570
spec 56 252 1104
refl 6567
law 6573
subst 6571 5889 252 6572 6574
* 6504 1
* 252 1
+ 55 6577
= 6576 6578
+ 51 5
* 6580 1
+ 55 59
= 6581 6582
all 6583
spec 80 51 1104
spec 6584 127 6585
spec 6579 252 6586
subst 6564 6567 6565 6575 6587
subst 6564 6565 6367 6566 6588
= 4429 1634
= 620 1
+ 127 51
= 3806 5172
spec 15 127 1104
spec 6593 51 6594
= 1 6517
= 6517 1
+ 127 0
s 6598
+ 252 0
s 6600
= 6601 193
add0 127
law 6603
refl 6599
law 6605
subst 6602 6598 127 6604 6606
addS 127 0
law 6608
subst 6597 6599 618 6607 6609
refl 6592
law 6611
subst 6596 6592 618 6610 6612
subst 6591 6592 6561 6595 6613
refl 4394
law 6615
subst 6590 618 6561 6614 6616
subst 6560 6562 6367 6589 6617
refl 4395
law 6619
subst 6559 4394 6367 6618 6620
subst 6500 6541 6501 6558 6621
subst 6500 6501 6368 6540 6622
refl 6497
law 6624
subst 6499 4395 6368 6623 6625
= 6223 4435
spec 5733 1 5734
refl 6219
law 6629
subst 6627 8 13 6628 6630
subst 6366 6497 6369 6626 6631
subst 6366 6369 6259 6496 6632
refl 6220
law 6634
subst 6365 6219 6259 6633 6635
subst 6254 6260 6252 6364 6636
subst 6253 6220 6252 6637 6635
+ 6249 6376
+ 1755 127
+ 6263 6640
+ 17 6641
+ 6642 6379
= 6643 1
+ 1614 6248
+ 6245 6645
+ 1 6646
+ 5 6647
+ 894 6641
+ 6262 6649
+ 5 6650
+ 17 6651
= 6652 1
+ 5 6646
+ 1 6654
+ 17 6650
+ 5 6656
= 6657 8
= 6656 1
+ 5 6645
+ 6245 6660
+ 17 6649
+ 6262 6662
= 6663 6281
+ 17 6288
+ 894 25
= 6665 6666
+ 5 113
= 6316 6668
all 6669
spec 34 5 1104
spec 6670 1614 6671
spec 6667 6248 6672
refl 6661
law 6674
subst 6664 6660 6250 6673 6675
+ 17 6281
+ 6262 25
= 6677 6678
spec 6670 6245 6671
spec 6679 6645 6680
subst 6659 6661 6251 6676 6681
refl 6655
law 6683
subst 6658 6654 6251 6682 6684
spec 6670 1 6671
spec 32 6646 6686
subst 6653 6655 6252 6685 6687
+ 6248 6376
+ 5 6689
+ 6641 6379
+ 17 6691
= 6692 25
= 6691 1
+ 1614 6247
+ 6245 6695
+ 1 6696
+ 6246 6697
+ 894 6640
+ 6262 6699
+ 5 6700
+ 6263 6701
= 6702 1
+ 6246 6696
+ 1 6704
+ 6263 6700
+ 5 6706
= 6707 8
= 6706 1
+ 6246 6695
+ 6245 6710
+ 6263 6699
+ 6262 6712
= 6713 6281
+ 6263 6288
+ 6263 1
+ 894 6716
= 6715 6717
+ 6301 1
+ 5 6719
= 6304 6720
all 6721
spec 34 6246 1104
spec 6722 1614 6723
spec 6718 6247 6724
refl 6711
law 6726
subst 6714 6710 6645 6725 6727
+ 6263 6281
+ 6262 6716
= 6729 6730
spec 6722 6245 6723
spec 6731 6695 6732
subst 6709 6711 6646 6728 6733
refl 6705
law 6735
subst 6708 6704 6646 6734 6736
+ 6263 8
+ 5 6716
= 6738 6739
spec 6722 1 6723
spec 6740 6696 6741
subst 6703 6705 6647 6737 6742
+ 6247 6376
+ 6246 6744
+ 6640 6379
+ 6263 6746
= 6747 6716
= 6746 1
+ 1614 112
+ 6245 6750
+ 1 6751
+ 253 6752
+ 894 127
+ 6262 6754
+ 5 6755
+ 1755 6756
= 6757 1
+ 253 6751
+ 1 6759
+ 1755 6755
+ 5 6761
= 6762 8
= 6761 1
+ 253 6750
+ 6245 6765
+ 1755 6754
+ 6262 6767
= 6768 6281
+ 1755 6288
+ 894 6297
= 6770 6771
+ 1382 8
+ 1382 1
+ 5 6774
= 6773 6775
all 6776
spec 34 253 1104
spec 6777 1614 6778
spec 6772 112 6779
refl 6766
law 6781
subst 6769 6765 6695 6780 6782
+ 1755 6281
+ 6262 6297
= 6784 6785
spec 6777 6245 6778
spec 6786 6750 6787
subst 6764 6766 6696 6783 6788
refl 6760
law 6790
subst 6763 6759 6696 6789 6791
+ 1755 8
+ 5 6297
= 6793 6794
spec 6777 1 6778
spec 6795 6751 6796
subst 6758 6760 6697 6792 6797
+ 112 6376
+ 253 6799
+ 127 6379
+ 1755 6801
= 6802 6297
= 6801 1
+ 112 6375
+ 1 6805
+ 127 6378
+ 5 6807
= 6808 8
= 6807 1
+ 112 1614
+ 6245 6811
+ 127 894
+ 6262 6813
= 6814 6281
= 128 5168
spec 15 112 1104
spec 6816 1614 6817
refl 6812
law 6819
subst 6815 6811 6750 6818 6820
+ 127 6281
+ 6262 128
= 6822 6823
+ 252 8
+ 5 3806
= 6825 6826
all 6827
spec 34 112 1104
spec 6828 6245 6829
spec 6824 1614 6830
subst 6810 6812 6751 6821 6831
refl 6806
law 6833
subst 6809 6805 6751 6832 6834
+ 127 8
+ 5 128
= 6836 6837
spec 6828 1 6829
spec 6838 6375 6839
subst 6804 6806 6752 6835 6840
refl 6800
law 6842
subst 6803 6799 6752 6841 6843
+ 6640 1
+ 1755 128
= 6845 6846
+ 1382 5
+ 6848 1
= 6849 6773
all 6850
spec 23 253 1104
spec 6851 112 6852
spec 6847 6376 6853
subst 6749 6800 6753 6844 6854
subst 6749 6753 6697 6798 6855
refl 6745
law 6857
subst 6748 6744 6697 6856 6858
+ 6641 1
+ 6263 6845
= 6860 6861
spec 6306 6247 6307
spec 6862 6376 6863
subst 6694 6745 6698 6859 6864
subst 6694 6698 6647 6743 6865
refl 6690
law 6867
subst 6693 6689 6647 6866 6868
+ 6642 1
+ 17 6860
= 6870 6871
spec 6318 6248 6319
spec 6872 6376 6873
subst 6644 6690 6648 6869 6874
subst 6644 6648 6252 6688 6875
+ 6249 4994
+ 6642 6236
= 6878 6870
= 6236 1
* 6368 1
* 6372 5
= 6882 1
* 6367 1
+ 55 6884
* 6371 5
+ 218 6886
= 6887 1
+ 1 6884
+ 5 6886
= 6890 8
= 6886 1
* 6244 1
+ 6893 6577
* 6261 5
* 569 5
+ 6895 6896
= 6897 1
+ 6245 6577
+ 6262 6896
= 6900 6281
* 569 1
= 6902 1634
spec 66 252 1104
spec 6903 1 6904
refl 6899
law 6906
subst 6901 6577 1614 6905 6907
+ 1 6896
= 6897 6909
= 6895 1
* 127 1614
* 252 894
= 6913 1
* 1573 252
* 253 1
* 5 6577
= 6916 6917
spec 86 1 1104
spec 85 127 6919
spec 6918 252 6920
* 127 1
* 6922 252
* 252 5
* 6924 569
= 6925 1634
= 6577 1614
spec 66 127 1104
spec 6927 1 6928
refl 6923
law 6930
subst 6926 6922 1573 6929 6931
= 1 6925
* 6924 1
* 252 59
= 6934 6935
* 6896 1
* 569 59
= 6937 6938
all 6939
spec 86 127 1104
spec 6940 1 6941
spec 6936 252 6942
subst 6933 6923 6912 6943 6931
subst 6914 6923 6915 6932 6944
subst 6914 6915 6245 6921 6945
* 127 6577
* 252 6896
= 6948 6577
refl 6947
law 6950
subst 6949 6577 1614 6905 6951
* 6261 1
* 252 6902
= 6953 6954
spec 6940 252 6941
spec 6955 1 6956
subst 6911 6947 6912 6952 6957
subst 6911 6912 6245 6946 6958
refl 6894
law 6960
subst 6910 6893 6245 6959 6961
subst 6898 6899 6375 6908 6962
* 6371 1
+ 6953 6902
= 6964 6965
* 6532 1
* 6300 1
+ 6968 59
= 6967 6969
all 6970
spec 80 6244 1104
spec 6971 252 6972
spec 6966 1 6973
subst 6892 6894 6375 6963 6974
refl 6889
law 6976
subst 6891 6884 6375 6975 6977
+ 1 6886
= 6887 6979
spec 56 1 1104
refl 6885
law 6982
subst 6980 55 1 6981 6983
subst 6888 6889 6376 6978 6984
* 6372 1
+ 55 6964
= 6986 6987
spec 6584 6367 6585
spec 6988 1 6989
subst 6883 6885 6376 6985 6990
= 6236 64
subst 6992 4395 6368 6623 6239
subst 6880 6881 6376 6991 6993
refl 6877
law 6995
subst 6879 4994 6376 6994 6996
+ 1 6236
= 6242 6998
= 6233 1
= 6233 5168
= 6232 1
= 6232 70
refl 6226
law 7004
subst 7003 4395 6368 6623 7005
subst 7002 6402 6256 6448 7006
refl 6227
law 7008
subst 7001 6226 6256 7007 7009
subst 7000 6284 6249 6322 7010
+ 6227 4994
refl 7012
law 7013
subst 6999 6227 6249 7011 7014
subst 6243 6877 6639 6997 7015
subst 6243 6639 6252 6876 7016
subst 6243 6252 6220 6638 7017
subst 6235 4994 17 6241 7018
subst 6225 6227 569 6231 7019
mp 6221 6222 7020
intro 7021
mp 6218 1104 7022
intro 7023
gen 7024
mp 6212 1104 7025
intro 7026
dne 7027
mp 6209 1104 7028
intro 7029
gen 7030
mp 522 6204 7031
intro 7032
dne 7033
mp 536 6198 7034
intro 7035
intro 7036
intro 7037
gen 7038
gen 7039
gen 7040
gen 7041
gen 7042
mp 546 6191 7043
intro 7044
* 127 112
+ 7046 17
* 723 7047
+ 112 7048
= 7049 1
* 1 1093
* 17 112
* 1 7052
* 112 112
* 17 7054
* 1 7055
+ 17 7052
+ 5 7057
+ 7056 7058
+ 7053 7059
+ 7051 7060
+ 64 7061
* 5 7047
+ 7063 112
* 7064 618
+ 7065 17
= 1 7066
= 7066 1
+ 7056 7057
+ 7053 7069
+ 7051 7070
+ 64 7071
+ 7072 5
* 5 17
* 5 2716
* 112 127
* 5 7076
* 127 127
* 112 7078
* 5 7079
+ 112 7076
+ 7080 7081
+ 7077 7082
+ 7075 7083
+ 7074 7084
+ 7085 17
= 7086 1
+ 7071 5
+ 64 7088
+ 7084 17
+ 7074 7090
+ 7074 1
= 7091 7092
= 7090 1
+ 7070 5
+ 7051 7095
+ 7083 17
+ 7075 7097
+ 7075 1
= 7098 7099
= 7097 1
+ 7069 5
+ 7053 7102
+ 7082 17
+ 7077 7104
+ 7077 1
= 7105 7106
= 7104 1
+ 7057 5
+ 7056 7109
+ 7081 17
+ 7080 7111
+ 7080 1
= 7112 7113
= 7111 1
+ 5 7052
+ 17 7116
+ 112 25
+ 17 113
= 7118 7119
all 6838
spec 34 17 1104
spec 7121 5 7122
spec 7120 7052 7123
+ 7052 5
+ 17 7125
+ 7076 17
+ 112 7127
= 7128 113
+ 7076 1
+ 1 7076
= 7130 7131
spec 15 7052 1104
spec 7132 5 7133
refl 7126
law 7135
subst 7129 7125 7116 7134 7136
+ 7081 1
+ 112 7130
= 7138 7139
+ 3890 1
= 7141 6836
all 7142
spec 23 17 1104
spec 7143 7052 7144
spec 7140 5 7145
subst 7115 7126 7117 7137 7146
subst 7115 7117 7058 7124 7147
refl 7110
law 7149
subst 7114 7109 7058 7148 7150
+ 7082 1
+ 7080 7138
= 7152 7153
* 252 252
* 127 7155
* 17 7156
+ 7157 5
+ 7158 1
+ 7157 8
= 7159 7160
all 7161
spec 23 7056 1104
spec 7162 7057 7163
spec 7154 5 7164
subst 7108 7110 7059 7151 7165
refl 7103
law 7167
subst 7107 7102 7059 7166 7168
+ 7083 1
+ 7077 7152
= 7170 7171
* 17 6244
+ 7173 5
+ 7174 1
+ 7173 8
= 7175 7176
all 7177
spec 23 7053 1104
spec 7178 7069 7179
spec 7172 5 7180
subst 7101 7103 7060 7169 7181
refl 7096
law 7183
subst 7100 7095 7060 7182 7184
+ 7084 1
+ 7075 7170
= 7186 7187
* 17 854
+ 7189 5
+ 7190 1
+ 7189 8
= 7191 7192
all 7193
spec 23 7051 1104
spec 7194 7070 7195
spec 7188 5 7196
subst 7094 7096 7061 7185 7197
refl 7089
law 7199
subst 7093 7088 7061 7198 7200
+ 7085 1
+ 7074 7186
= 7202 7203
+ 7125 1
+ 7052 8
= 7205 7206
all 7207
spec 23 64 1104
spec 7208 7071 7209
spec 7204 5 7210
subst 7087 7089 7062 7201 7211
= 7066 42
= 7065 1
+ 7053 17
+ 64 7215
+ 51 112
* 7216 7217
+ 7077 112
+ 7074 7219
* 7220 6561
= 7221 1
+ 64 7051
+ 7223 7070
+ 7074 7075
+ 7225 1
+ 7074 7099
= 7226 7227
spec 7208 7051 7209
spec 7228 7070 7229
* 64 7217
* 7215 7217
+ 7231 7232
* 7074 6561
* 7219 6561
+ 7234 7235
= 7236 1
+ 7223 7232
+ 7225 7235
= 7239 7226
= 7235 1
+ 7053 7056
+ 7242 7057
+ 7077 7080
+ 7244 1
+ 7077 7113
= 7245 7246
spec 7178 7056 7179
spec 7247 7057 7248
* 7053 7217
* 17 7217
+ 7250 7251
* 7077 6561
* 112 6561
+ 7253 7254
= 7255 1
+ 7242 7251
+ 7244 7254
= 7258 7245
= 7254 1
+ 6415 7052
* 112 51
+ 7262 7076
= 7263 7131
spec 53 17 1104
refl 7261
law 7266
subst 7264 6415 17 7265 7267
* 112 289
+ 7262 311
= 7269 7270
* 127 8
* 127 5
+ 7273 6922
= 7272 7274
all 7275
spec 74 17 1104
spec 7276 51 7277
spec 7271 112 7278
subst 7260 7261 7057 7268 7279
refl 7257
law 7281
subst 7259 7251 7057 7280 7282
+ 1 7254
= 7255 7284
= 7253 1
* 7053 51
* 7053 112
+ 7287 7288
* 7077 51
* 7077 127
+ 7290 7291
= 7292 1
+ 7053 7288
+ 7077 7291
= 7295 7106
= 7291 1
* 7052 112
* 1 7298
* 7076 127
* 5 7300
= 7301 59
* 7076 1
* 112 6922
= 7303 7304
* 7273 1
* 127 59
= 7306 7307
all 7308
spec 86 17 1104
spec 7309 112 7310
spec 7305 112 7311
refl 7299
law 7313
subst 7302 7298 7055 7312 7314
* 7077 1
* 5 7303
= 7316 7317
spec 85 7052 6919
spec 7318 112 7319
subst 7297 7299 7056 7315 7320
refl 7294
law 7322
subst 7296 7288 7056 7321 7323
+ 1 7291
= 7292 7325
spec 53 7053 1104
refl 7289
law 7328
subst 7326 7287 7053 7327 7329
subst 7293 7294 7242 7324 7330
* 7077 289
+ 7290 7316
= 7332 7333
* 7173 8
* 7173 5
* 7173 1
+ 7336 7337
= 7335 7338
all 7339
spec 74 7053 1104
spec 7340 51 7341
spec 7334 112 7342
subst 7286 7289 7242 7331 7343
refl 7252
law 7345
subst 7285 7250 7242 7344 7346
subst 7256 7257 7243 7283 7347
* 7219 1
+ 7316 311
= 7349 7350
* 7174 1
+ 7337 59
= 7352 7353
all 7354
spec 80 7053 1104
spec 7355 17 7356
spec 7351 7217 7357
subst 7241 7252 7243 7348 7358
subst 7241 7243 7070 7249 7359
refl 7238
law 7361
subst 7240 7232 7070 7360 7362
+ 1 7235
= 7236 7364
= 7234 1
* 64 51
* 64 112
+ 7367 7368
* 7074 51
* 7074 127
+ 7370 7371
= 7372 1
+ 64 7368
+ 7074 7371
= 7375 7092
* 7074 1
* 5 70
= 7377 7378
spec 85 5 6919
spec 7379 112 7380
refl 7374
law 7382
subst 7376 7368 7051 7381 7383
+ 1 7371
= 7372 7385
spec 53 64 1104
refl 7369
law 7388
subst 7386 7367 64 7387 7389
subst 7373 7374 7223 7384 7390
* 7074 289
+ 7370 7377
= 7392 7393
* 7052 8
* 7052 5
* 7052 1
+ 7396 7397
= 7395 7398
all 7399
spec 74 64 1104
spec 7400 51 7401
spec 7394 112 7402
subst 7366 7369 7223 7391 7403
refl 7233
law 7405
subst 7365 7231 7223 7404 7406
subst 7237 7238 7224 7363 7407
* 7220 1
+ 7377 7349
= 7409 7410
* 7125 1
+ 7397 59
= 7412 7413
all 7414
spec 80 64 1104
spec 7415 7215 7416
spec 7411 7217 7417
subst 7222 7233 7224 7408 7418
subst 7222 7224 7072 7230 7419
* 7216 356
* 7220 618
= 7422 7409
= 618 1
+ 112 51
spec 6816 51 6817
= 1 6592
= 6592 1
+ 112 0
s 7429
= 6599 193
add0 112
law 7432
refl 7430
law 7434
subst 7431 7429 112 7433 7435
addS 112 0
law 7437
subst 7428 7430 356 7436 7438
refl 7425
law 7440
subst 7427 7425 356 7439 7441
subst 7424 7425 7217 7426 7442
refl 7421
law 7444
subst 7423 356 7217 7443 7445
* 1 618
= 7065 7447
= 7064 1
+ 64 7053
+ 7450 17
+ 7074 7077
+ 7452 1
+ 7074 7106
= 7453 7454
spec 7208 7053 7209
spec 7455 17 7456
= 7064 4088
= 7063 1
* 1 7116
* 5 25
+ 7074 59
= 7461 7462
spec 73 5 6466
spec 7463 7052 7464
= 7063 59
= 7047 1
= 7047 42
= 6922 1573
spec 66 112 1104
spec 7469 17 7470
refl 502
law 7472
subst 7468 406 7052 7471 7473
subst 7467 7125 7116 7134 7474
refl 505
law 7476
subst 7466 502 7116 7475 7477
subst 7459 7460 7450 7465 7478
refl 506
law 7480
subst 7458 505 7450 7479 7481
subst 7449 7451 7216 7457 7482
refl 507
law 7484
subst 7448 506 7216 7483 7485
subst 7214 7421 7218 7446 7486
subst 7214 7218 7072 7420 7487
refl 508
law 7489
subst 7213 507 7072 7488 7490
subst 7068 7073 7062 7212 7491
subst 7067 508 7062 7492 7490
+ 7056 7116
+ 7053 7494
+ 7051 7495
+ 64 7496
+ 17 7497
+ 17 7076
+ 7080 7499
+ 7077 7500
+ 7075 7501
+ 7074 7502
+ 112 7503
= 7504 1
+ 17 7496
+ 64 7506
+ 112 7502
+ 7074 7508
= 7509 7092
= 7508 1
+ 17 7495
+ 7051 7512
+ 112 7501
+ 7075 7514
= 7515 7099
= 7514 1
+ 17 7494
+ 7053 7518
+ 112 7500
+ 7077 7520
= 7521 7106
= 7520 1
+ 7056 7117
+ 112 7499
+ 7080 7525
= 7526 7113
refl 7524
law 7528
subst 7527 7117 7058 7124 7529
+ 112 7113
+ 7080 113
= 7531 7532
spec 7121 7056 7122
spec 7533 7116 7534
subst 7523 7524 7059 7530 7535
refl 7519
law 7537
subst 7522 7518 7059 7536 7538
+ 112 7106
+ 7077 113
= 7540 7541
spec 7121 7053 7122
spec 7542 7494 7543
subst 7517 7519 7060 7539 7544
refl 7513
law 7546
subst 7516 7512 7060 7545 7547
+ 112 7099
+ 7075 113
= 7549 7550
spec 7121 7051 7122
spec 7551 7495 7552
subst 7511 7513 7061 7548 7553
refl 7507
law 7555
subst 7510 7506 7061 7554 7556
+ 112 7092
+ 7074 113
= 7558 7559
spec 7121 64 7122
spec 7560 7496 7561
subst 7505 7507 7062 7557 7562
= 7049 113
= 7048 1
+ 1 1015
+ 51 7566
* 7567 7116
* 5 127
+ 5 7569
+ 51 7570
* 7571 7499
= 7572 1
+ 7051 7242
+ 64 7574
+ 7116 7575
+ 7075 7244
+ 7074 7577
+ 7499 7578
= 7579 1
+ 7056 7052
+ 7053 7581
+ 7051 7582
+ 64 7583
+ 5 7584
+ 7080 7076
+ 7077 7586
+ 7075 7587
+ 7074 7588
+ 17 7589
= 7590 1
+ 5 7583
+ 64 7592
+ 17 7588
+ 7074 7594
= 7595 7092
= 7594 1
+ 5 7582
+ 7051 7598
+ 17 7587
+ 7075 7600
= 7601 7099
= 7600 1
+ 5 7581
+ 7053 7604
+ 17 7586
+ 7077 7606
= 7607 7106
+ 17 7113
+ 7080 25
= 7609 7610
spec 6670 7056 6671
spec 7611 7052 7612
refl 7605
law 7614
subst 7608 7604 7494 7613 7615
+ 17 7106
+ 7077 25
= 7617 7618
spec 6670 7053 6671
spec 7619 7581 7620
subst 7603 7605 7495 7616 7621
refl 7599
law 7623
subst 7602 7598 7495 7622 7624
+ 17 7099
+ 7075 25
= 7626 7627
spec 6670 7051 6671
spec 7628 7582 7629
subst 7597 7599 7496 7625 7630
refl 7593
law 7632
subst 7596 7592 7496 7631 7633
+ 17 7092
+ 7074 25
= 7635 7636
spec 6670 64 6671
spec 7637 7583 7638
subst 7591 7593 7497 7634 7639
+ 7052 7575
+ 5 7641
+ 7076 7578
+ 17 7643
= 7644 25
= 7643 1
+ 7052 7574
+ 64 7647
+ 7076 7577
+ 7074 7649
= 7650 7092
= 7649 1
+ 7052 7242
+ 7051 7653
+ 7076 7244
+ 7075 7655
= 7656 7099
= 7655 1
+ 7052 7056
+ 7053 7659
+ 7076 7080
+ 7077 7661
= 7662 7106
spec 7132 7056 7133
refl 7660
law 7665
subst 7663 7659 7581 7664 7666
+ 7076 7106
+ 7077 7130
= 7668 7669
+ 6244 8
+ 6244 1
+ 5 7672
= 7671 7673
all 7674
spec 34 7052 1104
spec 7675 7053 7676
spec 7670 7056 7677
subst 7658 7660 7582 7667 7678
refl 7654
law 7680
subst 7657 7653 7582 7679 7681
+ 7076 7099
+ 7075 7130
= 7683 7684
spec 7675 7051 7676
spec 7685 7242 7686
subst 7652 7654 7583 7682 7687
refl 7648
law 7689
subst 7651 7647 7583 7688 7690
+ 7076 7092
+ 7074 7130
= 7692 7693
spec 7675 64 7676
spec 7694 7574 7695
subst 7646 7648 7584 7691 7696
refl 7642
law 7698
subst 7645 7641 7584 7697 7699
+ 7499 1
+ 17 7130
= 7701 7702
spec 6318 7052 6319
spec 7703 7575 7704
subst 7580 7642 7585 7700 7705
subst 7580 7585 7497 7640 7706
* 51 7116
* 7566 7116
+ 7708 7709
* 51 7499
* 7570 7499
+ 7711 7712
= 7713 1
+ 7116 7709
+ 7499 7712
= 7716 7701
= 7712 1
+ 7051 7056
+ 7450 7719
+ 7075 7080
+ 7452 7721
= 7722 1
+ 7053 7719
+ 64 7724
+ 7077 7721
+ 7074 7726
= 7727 7092
+ 7077 7099
+ 7075 7106
= 7729 7730
+ 7173 1
+ 5 7732
= 7176 7733
all 7734
spec 34 7053 1104
spec 7735 7051 7736
spec 7731 7056 7737
refl 7725
law 7739
subst 7728 7724 7574 7738 7740
spec 7455 7719 7456
subst 7723 7725 7575 7741 7742
* 1015 7116
+ 7460 7744
* 5 7499
* 7569 7499
+ 7746 7747
= 7748 1
+ 7450 7744
+ 7452 7747
= 7751 7453
= 7747 1
* 1015 5
* 1015 7052
+ 7754 7755
* 7569 17
* 7569 7076
+ 7757 7758
= 7759 1
+ 7051 7755
+ 7075 7758
= 7762 7099
= 7758 1
* 112 7052
* 1 7765
* 127 7076
* 5 7767
= 7768 59
= 7767 1
* 406 112
* 7046 127
= 7772 1573
refl 7771
law 7774
subst 7773 406 7052 7471 7775
= 1 7772
* 7046 1
* 127 311
= 7778 7779
all 6936
spec 86 112 1104
spec 7781 17 7782
spec 7780 112 7783
subst 7777 7771 7765 7784 7775
subst 7770 7771 7298 7776 7785
subst 7770 7298 7055 7312 7786
refl 7766
law 7788
subst 7769 7765 7055 7787 7789
* 7569 1
* 5 6922
= 7791 7792
spec 85 112 6919
spec 7793 7052 7794
subst 7764 7766 7056 7790 7795
refl 7761
law 7797
subst 7763 7755 7056 7796 7798
+ 1 7758
= 7759 7800
= 7757 1
* 1 148
* 5 146
= 7804 59
spec 7469 5 7470
refl 7803
law 7807
subst 7805 148 1093 7806 7808
spec 7793 5 7794
subst 7802 7803 7051 7809 7810
refl 7756
law 7812
subst 7801 7754 7051 7811 7813
subst 7760 7761 7719 7799 7814
* 7569 25
+ 7757 7791
= 7816 7817
* 17 252
* 7819 8
* 7819 5
* 7819 1
+ 7821 7822
= 7820 7823
all 7824
spec 74 1015 1104
spec 7825 5 7826
spec 7818 7052 7827
subst 7753 7756 7719 7815 7828
refl 7750
law 7830
subst 7752 7744 7719 7829 7831
+ 1 7747
= 7748 7833
refl 7745
law 7835
subst 7834 7460 7450 7465 7836
subst 7749 7750 7720 7832 7837
* 7570 1
+ 59 7791
= 7839 7840
spec 79 1015 6492
spec 7841 7116 7842
subst 7718 7745 7720 7838 7843
subst 7718 7720 7575 7743 7844
refl 7715
law 7846
subst 7717 7709 7575 7845 7847
+ 1 7712
= 7713 7849
= 7711 1
* 51 7052
+ 218 7852
* 51 7076
+ 2026 7854
= 7855 1
+ 5 7852
+ 17 7854
= 7858 25
spec 56 7052 1104
refl 7857
law 7861
subst 7859 7852 7052 7860 7862
+ 1 7854
= 7855 7864
spec 56 5 1104
refl 7853
law 7867
subst 7865 218 5 7866 7868
subst 7856 7857 7116 7863 7869
* 51 25
+ 2026 55
= 7871 7872
* 51 8
+ 218 55
= 7874 7875
all 7876
spec 74 51 1104
spec 7877 5 7878
spec 7873 7052 7879
subst 7851 7853 7116 7870 7880
refl 7710
law 7882
subst 7850 7708 7116 7881 7883
subst 7714 7715 7576 7848 7884
* 7571 1
+ 55 7839
= 7886 7887
spec 6584 7566 6585
spec 7888 7116 7889
subst 7573 7710 7576 7885 7890
subst 7573 7576 7497 7707 7891
* 7567 502
* 7571 7047
= 7894 7886
refl 7893
law 7896
subst 7895 502 7116 7475 7897
* 1 7047
= 7048 7899
= 723 1
+ 7566 51
+ 7570 51
= 7903 1
+ 51 1015
+ 1 7905
+ 5 289
+ 51 8
= 7907 7908
spec 34 1 1104
spec 33 51 7910
spec 7909 1015 7911
+ 1015 51
+ 1 7913
+ 7569 51
+ 5 7915
= 7916 8
+ 7569 1
+ 1 7569
= 7918 7919
spec 15 1015 1104
spec 7920 51 7921
refl 7914
law 7923
subst 7917 7913 7905 7922 7924
+ 7570 1
+ 5 7918
= 7926 7927
spec 22 1015 6361
spec 7928 51 7929
subst 7904 7914 7906 7925 7930
subst 7904 7906 7567 7912 7931
s 7566
= 1 7903
+ 7566 0
s 7935
+ 7570 0
s 7937
= 7938 193
add0 7566
law 7940
refl 7936
law 7942
subst 7939 7935 7566 7941 7943
addS 7566 0
law 7945
subst 7904 7936 7933 7944 7946
refl 7902
law 7948
subst 7934 7902 7933 7947 7949
= 723 193
= 625 1
* 7217 1
* 6561 5
= 7954 1
+ 55 311
+ 218 7273
= 7957 1
+ 1 311
+ 5 7273
= 7960 8
spec 7469 1 7470
refl 7959
law 7963
subst 7961 311 1015 7962 7964
+ 1 7273
= 7957 7966
refl 7956
law 7968
subst 7967 55 1 6981 7969
subst 7958 7959 7566 7965 7970
* 6561 1
+ 55 6922
= 7972 7973
spec 6584 112 6585
spec 7974 1 7975
subst 7955 7956 7566 7971 7976
= 625 64
refl 361
law 7979
subst 7978 356 7217 7443 7980
subst 7952 7953 7566 7977 7981
refl 501
law 7983
subst 7951 361 7566 7982 7984
subst 7901 7933 7902 7950 7985
subst 7901 7902 7567 7932 7986
refl 503
law 7988
subst 7900 501 7567 7987 7989
subst 7565 7893 7568 7898 7990
subst 7565 7568 7497 7892 7991
refl 504
law 7993
subst 7564 503 7497 7992 7994
subst 7050 7498 7062 7563 7995
subst 7050 7062 508 7493 7996
gen 7997
gen 7998
gen 7999
gen 8000
mp 513 7045 8001
intro 8002
imp 480 5764
all 8004
imp 8005 89
all 8006
imp 8007 89
imp 204 8008
all 8009
spec 8009 1 1104
spec 92 1 1104
mp 92 8011 8012
intro 8013
imp 360 5764
all 8015
imp 8016 89
all 8017
imp 8018 89
imp 436 8019
imp 8009 8020
all 8021
= 7 0
imp 8023 89
all 8024
imp 8025 89
imp 8026 491
all 8027
imp 8028 89
all 8029
imp 8030 89
imp 97 8031
ind 8009
* 6 112
s 8034
* 8035 1
* 238 0
s 8037
= 8036 8038
imp 8039 89
all 8040
imp 8041 89
imp 8026 8042
all 8043
spec 8029 0 1104
spec 181 1 1104
imp 97 186
imp 236 8047
= 722 17
imp 8049 89
all 8050
imp 8051 89
imp 108 2139
imp 8052 8053
all 8054
spec 125 193 1104
spec 8055 0 8056
spec 8048 1 8057
mp 8026 8058 1104
spec 97 1 1104
mp 97 8059 8060
mp 180 8046 8061
intro 8062
dne 8063
intro 8064
gen 8065
mp 8044 8045 8066
intro 8067
intro 8068
mp 8032 8033 8069
spec 4953 5 4954
mp 102 8071 4956
mp 436 8072 1104
mp 204 1104 8073
= 7 618
imp 8075 89
all 8076
imp 8077 89
* 4430 17
s 8079
= 5774 8080
imp 8081 89
all 8082
imp 8083 89
imp 8078 8084
all 8085
imp 8086 89
all 8087
imp 8088 89
* 441 5
= 8090 5986
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
= 113 112
imp 8097 89
all 8098
imp 8099 89
* 571 5
= 8101 5997
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 5755 8108
imp 5925 8109
imp 4428 8110
imp 4421 8111
imp 3972 4478
imp 302 8113
all 8114
* 742 5
s 6022
= 8116 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 436 8124
imp 4559 8125
imp 8115 8126
imp 4474 8127
all 8128
= 289 576
imp 8130 89
all 8131
imp 8132 89
= 59 747
imp 8134 89
all 8135
imp 8136 89
imp 421 8137
imp 302 8138
all 8139
* 775 5
* 3662 1
s 8142
= 8141 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 436 8150
imp 432 8151
imp 8140 8152
imp 8133 8153
all 8154
all 8155
spec 457 112 1104
spec 8156 17 8157
spec 8129 17 8158
spec 8112 5 8159
mp 417 8160 1104
mp 428 8161 1104
spec 92 17 1104
mp 8100 8162 8163
mp 797 8164 1104
= 7 620
imp 8166 89
all 8167
imp 8168 89
* 6127 17
s 8170
= 6159 8171
imp 8172 89
all 8173
imp 8174 89
imp 8169 8175
all 8176
imp 8177 89
all 8178
imp 8179 89
= 7 846
imp 8181 89
all 8182
imp 8183 89
* 4703 1
* 4734 17
s 8186
= 8185 8187
imp 8188 89
all 8189
imp 8190 89
imp 8184 8191
all 8192
imp 8193 89
all 8194
imp 8195 89
* 127 8171
+ 8197 17
* 6127 8198
s 8199
= 6159 8200
imp 8201 89
all 8202
imp 8203 89
imp 8169 8204
all 8205
* 17 5986
+ 8207 1
spec 8194 8208 1104
* 775 1
= 8210 5
imp 8211 89
all 8212
imp 8213 89
s 6236
* 5823 8215
* 112 8215
+ 8217 5
* 4430 8218
s 8219
= 1 8200
* 6127 1
s 8222
* 127 8223
+ 8224 1
* 6127 8225
s 8226
* 6129 8223
= 8227 8228
* 4734 1
s 8230
* 5 8231
+ 8232 1
* 4734 8233
s 8234
* 4734 5
s 8236
* 8237 8231
= 8235 8238
all 8239
spec 468 4430 1104
spec 8240 112 8241
spec 8229 5 8242
refl 8220
law 8244
subst 8221 8220 8216 8243 8245
= 1 127
imp 8247 89
* 6129 8171
= 6159 8249
imp 8250 89
all 8251
imp 8252 89
* 4734 252
s 8254
= 8210 8255
imp 8256 89
all 8257
imp 8258 89
* 8255 5
= 8210 8260
imp 8261 89
all 8262
imp 8263 89
imp 8259 8264
= 6079 17
imp 8266 89
all 8267
imp 8268 89
= 6079 69
imp 8270 89
all 8271
imp 8272 89
imp 8269 8273
all 8274
* 193 569
s 8276
spec 322 8277 1104
spec 8275 5823 8278
spec 8265 8215 8279
= 7 252
imp 8281 89
all 8282
imp 8283 89
= 8185 8255
imp 8285 89
all 8286
imp 8287 89
imp 6156 8288
spec 8289 1 1104
spec 209 127 5707
spec 325 1 1104
spec 324 127 8292
mp 8169 8293 1104
mp 3814 8291 8294
mp 8248 8295 1104
mp 8284 8290 8296
mp 6163 8280 8297
mp 8253 1104 8298
intro 8299
* 4734 112
s 8301
* 8255 8302
= 8185 8303
imp 8304 89
all 8305
imp 8306 89
subst 1543 1 127 1104 1563
* 846 747
s 8309
* 8310 1
= 8311 5
imp 8312 89
all 8313
imp 8314 89
* 8215 5823
= 1 8249
* 6129 1
* 1 6129
= 8318 8319
spec 66 5823 1104
spec 8320 8215 8321
refl 8216
law 8323
subst 8317 8216 8316 8322 8324
* 3632 1
= 8326 8171
imp 8327 89
all 8328
imp 8329 89
= 8311 8302
imp 8331 89
all 8332
imp 8333 89
* 8302 5
= 8311 8335
imp 8336 89
all 8337
imp 8338 89
imp 8334 8339
* 1057 780
s 8341
* 8342 1
= 8343 17
imp 8344 89
all 8345
imp 8346 89
= 8343 69
imp 8348 89
all 8349
imp 8350 89
imp 8347 8351
all 8352
spec 322 3603 1104
spec 8353 8215 8354
spec 8340 5823 8355
* 3603 17
= 8357 8215
spec 8328 17 1104
mp 8358 8359 1104
intro 8360
mp 8330 8356 8361
subst 8315 8316 8216 8325 8362
subst 8307 127 1 8308 8363
mp 8253 1104 8364
intro 8365
mp 8248 8300 8366
intro 8367
dne 8368
subst 8214 8216 8220 8246 8369
intro 8370
gen 8371
mp 8206 8209 8372
intro 8373
mp 8196 1104 8374
intro 8375
gen 8376
mp 8093 1104 8377
intro 8378
dne 8379
mp 8180 1104 8380
intro 8381
gen 8382
mp 8096 8165 8383
intro 8384
dne 8385
mp 8089 1104 8386
intro 8387
gen 8388
mp 8007 8074 8389
intro 8390
dne 8391
intro 8392
intro 8393
gen 8394
mp 8022 8070 8395
mp 8010 8014 8396
intro 8397
intro 8398
gen 8399
gen 8400
mp 500 8003 8401
intro 8402
s 148
* 17 8404
+ 8405 5
* 112 8406
s 8407
= 8408 1
* 17 17
* 5 8410
* 1 8411
+ 2560 7074
+ 8412 8413
+ 51 8414
s 406
* 8416 8404
= 1 8417
= 8417 1
+ 51 7074
+ 51 2560
* 8420 8421
+ 51 7052
+ 51 1093
* 8423 8424
= 8425 1
+ 8412 7074
+ 8421 8427
* 5 7055
+ 8429 7052
+ 8424 8430
= 8431 1
+ 2560 8427
+ 51 8433
+ 1093 8430
+ 51 8435
= 8436 289
+ 8429 1
+ 1093 8438
+ 1093 1
+ 8429 8440
= 8439 8441
+ 2716 8
+ 2716 1
+ 5 8444
= 8443 8445
all 8446
spec 34 2560 1104
spec 8447 8412 8448
spec 8442 7074 8449
refl 8434
law 8451
subst 8437 8433 8414 8450 8452
+ 8424 1
+ 51 8440
= 8454 8455
+ 6580 1
= 8457 7908
all 8458
spec 23 51 1104
spec 8459 2560 8460
spec 8456 8427 8461
subst 8432 8434 8415 8453 8462
* 51 8421
* 7074 8421
+ 8464 8465
* 51 8424
* 7052 8424
+ 8467 8468
= 8469 1
+ 8421 8465
+ 8424 8468
= 8472 8454
= 8468 1
+ 7074 8412
+ 7052 1
+ 1 7052
= 8476 8477
spec 15 7074 1104
spec 8478 8412 8479
* 7074 2560
+ 7370 8481
* 7052 51
* 7052 1093
+ 8483 8484
= 8485 1
+ 7074 8481
+ 7052 8484
= 8488 8476
= 8484 1
* 1 8410
* 5 8491
* 5 7054
* 17 8493
= 8494 1
* 64 8410
spec 7379 8410 7380
* 59 8410
* 69 7054
* 1 7054
= 8499 8500
= 70 2560
spec 66 5 1104
spec 8502 1 8503
refl 8498
law 8505
subst 8501 59 64 8504 8506
= 1 8499
* 148 1
* 112 59
= 8509 8510
all 8511
spec 86 5 1104
spec 8512 1 8513
spec 84 8410 8514
subst 8508 8498 8492 8515 8506
subst 8495 8498 8496 8507 8516
subst 8495 8496 8412 8497 8517
* 17 2560
* 5 8519
* 112 1093
* 17 8521
= 8522 70
= 8521 1
* 2560 17
* 1093 1
* 5 311
= 8526 8527
spec 85 17 6919
spec 8528 17 8529
* 70 17
* 148 112
= 8532 1015
= 311 1015
spec 66 17 1104
spec 8534 1 8535
refl 8531
law 8537
subst 8533 70 2560 8536 8538
= 1 8532
spec 7309 1 7310
spec 8511 17 8541
subst 8540 8531 8519 8542 8538
subst 8524 8531 8525 8539 8543
subst 8524 8525 8491 8530 8544
refl 8520
law 8546
subst 8523 8519 8491 8545 8547
* 17 311
= 7397 8549
spec 8512 17 8513
spec 8550 2560 8551
subst 8490 8520 8492 8548 8552
subst 8490 8492 8412 8518 8553
refl 8487
law 8555
subst 8489 8481 8412 8554 8556
+ 1 8484
= 8485 8558
spec 53 7074 1104
refl 8482
law 8561
subst 8559 7370 7074 8560 8562
subst 8486 8487 8475 8557 8563
* 7052 289
+ 8483 7397
= 8565 8566
* 7076 8
* 7076 5
+ 8569 7303
= 8568 8570
all 8571
spec 74 7074 1104
spec 8572 51 8573
spec 8567 2560 8574
subst 8474 8482 8475 8564 8575
subst 8474 8475 8427 8480 8576
refl 8471
law 8578
subst 8473 8465 8427 8577 8579
+ 1 8468
= 8469 8581
= 8467 1
* 51 51
* 51 2560
+ 8584 8585
* 51 1093
+ 8584 8587
= 8588 1
+ 51 8585
+ 51 8587
= 8591 289
spec 56 2560 1104
refl 8590
law 8594
subst 8592 8585 2560 8593 8595
+ 1 8587
= 8588 8597
spec 56 51 1104
refl 8586
law 8600
subst 8598 8584 51 8599 8601
subst 8589 8590 8421 8596 8602
* 51 289
+ 8584 55
= 8604 8605
spec 7877 51 7878
spec 8606 2560 8607
subst 8583 8586 8421 8603 8608
refl 8466
law 8610
subst 8582 8464 8421 8609 8611
subst 8470 8471 8428 8580 8612
* 8423 1
+ 55 7397
= 8614 8615
spec 6584 7074 6585
spec 8616 8421 8617
subst 8426 8466 8428 8613 8618
subst 8426 8428 8415 8463 8619
* 8420 459
* 8423 8404
= 8622 8614
= 8404 1
+ 2560 51
+ 1 1093
= 8440 8626
spec 15 2560 1104
spec 8627 51 8628
s 2560
+ 1093 51
= 1 8631
= 8631 1
+ 2560 0
s 8634
+ 1093 0
s 8636
= 8637 193
add0 2560
law 8639
refl 8635
law 8641
subst 8638 8634 2560 8640 8642
addS 2560 0
law 8644
subst 8633 8635 8630 8643 8645
refl 8625
law 8647
subst 8632 8625 8630 8646 8648
= 8404 193
refl 459
law 8651
subst 8650 70 2560 8536 8652
subst 8624 8630 8625 8649 8653
subst 8624 8625 8421 8629 8654
refl 8621
law 8656
subst 8623 459 8421 8655 8657
* 1 8404
= 8417 8659
= 8416 1
+ 7074 51
spec 8478 51 8479
s 7074
+ 7052 51
= 1 8665
= 8665 1
+ 7074 0
s 8668
+ 7052 0
s 8670
= 8671 193
add0 7074
law 8673
refl 8669
law 8675
subst 8672 8668 7074 8674 8676
addS 7074 0
law 8678
subst 8667 8669 8664 8677 8679
refl 8662
law 8681
subst 8666 8662 8664 8680 8682
= 8416 193
spec 8534 5 8535
refl 464
law 8686
subst 8684 69 7074 8685 8687
subst 8661 8664 8662 8683 8688
subst 8661 8662 8420 8663 8689
refl 465
law 8691
subst 8660 464 8420 8690 8692
subst 8419 8621 8422 8658 8693
subst 8419 8422 8415 8620 8694
subst 8418 465 8415 8695 8692
+ 8414 51
+ 1093 7052
+ 8429 8698
+ 8699 51
= 8700 1
+ 51 8413
+ 8412 8702
+ 8429 289
+ 51 8438
= 8704 8705
* 17 7079
+ 8707 8
+ 8707 1
+ 5 8709
= 8708 8710
all 8711
spec 34 8412 1104
spec 8712 51 8713
spec 8706 8413 8714
+ 8413 51
+ 8412 8716
+ 8698 51
+ 8429 8718
= 8719 8438
= 8718 1
+ 2560 8420
+ 1093 289
= 8723 8455
spec 8447 51 8448
spec 8724 7074 8725
+ 2560 8662
+ 1093 8665
= 8728 8440
refl 8727
law 8730
subst 8729 8662 8420 8663 8731
+ 8698 1
+ 1093 8476
= 8733 8734
+ 2716 5
+ 8736 1
= 8737 8443
all 8738
spec 23 2560 1104
spec 8739 7074 8740
spec 8735 51 8741
subst 8721 8727 8722 8732 8742
subst 8721 8722 8702 8726 8743
refl 8717
law 8745
subst 8720 8716 8702 8744 8746
+ 8699 1
+ 8429 8733
= 8748 8749
+ 8707 5
+ 8751 1
= 8752 8708
all 8753
spec 23 8412 1104
spec 8754 8413 8755
spec 8750 51 8756
subst 8701 8717 8703 8747 8757
subst 8701 8703 8415 8715 8758
s 8414
= 1 8700
+ 8414 0
s 8762
+ 8699 0
s 8764
= 8765 193
add0 8414
law 8767
refl 8763
law 8769
subst 8766 8762 8414 8768 8770
addS 8414 0
law 8772
subst 8701 8763 8760 8771 8773
refl 8697
law 8775
subst 8761 8697 8760 8774 8776
= 8408 193
= 8407 1
* 1 7074
+ 8780 5
+ 1 8781
* 17 8782
* 5 7052
+ 8784 17
+ 5 8785
* 112 8786
= 8787 1
* 17 8781
+ 70 8789
* 112 8785
+ 148 8791
= 8792 1
+ 2560 8789
+ 1093 8791
= 8795 8440
= 8791 1
* 17 8780
+ 8798 69
* 112 8784
+ 8800 406
= 8801 1
+ 8412 69
+ 8429 406
= 8804 8438
refl 8803
law 8806
subst 8805 69 7074 8685 8807
+ 1 406
= 8801 8809
= 8800 1
* 17 7074
* 1 8812
* 5 7765
= 8814 59
= 7765 1
* 7074 17
spec 8550 17 8551
* 69 17
= 7771 1015
refl 8819
law 8821
subst 8820 69 7074 8685 8822
= 1 7771
* 406 1
* 112 70
= 8825 8826
spec 7309 5 7310
spec 8827 17 8828
subst 8824 8819 8812 8829 8822
subst 8816 8819 8817 8823 8830
subst 8816 8817 8411 8818 8831
refl 8813
law 8833
subst 8815 8812 8411 8832 8834
* 2560 7074
spec 8528 7074 8529
* 70 7074
* 148 7052
= 8839 7053
refl 8838
law 8841
subst 8840 70 2560 8536 8842
= 1 8839
spec 8511 7074 8541
subst 8844 8838 8798 8845 8842
subst 8811 8838 8836 8843 8846
subst 8811 8836 8813 8837 8847
subst 8811 8813 8412 8835 8848
refl 8799
law 8850
subst 8810 8798 8412 8849 8851
subst 8802 8803 8427 8808 8852
+ 8784 1
* 112 8854
+ 8800 311
= 8855 8856
spec 7276 8780 7277
spec 8857 5 8858
subst 8797 8799 8427 8853 8859
refl 8794
law 8861
subst 8796 8789 8427 8860 8862
+ 1 8791
= 8792 8864
refl 8790
law 8866
subst 8865 70 2560 8536 8867
subst 8793 8794 8433 8863 8868
spec 7276 1 7277
spec 6428 8781 8870
subst 8788 8790 8433 8869 8871
subst 8788 8433 8414 8450 8872
= 8407 311
= 8406 1
+ 8781 1
+ 8785 5
= 8877 1
+ 8780 13
+ 8784 8
+ 5 8854
= 8880 8881
* 17 7076
+ 8883 8
+ 8883 1
+ 5 8885
= 8884 8886
all 8887
spec 34 8780 1104
spec 8888 1 8889
spec 8882 5 8890
+ 8780 8
+ 8784 18
= 8893 8854
refl 8892
law 8895
subst 8894 8 13 6628 8896
+ 8785 1
+ 8784 25
= 8898 8899
+ 8883 5
+ 8901 1
= 8902 8884
all 8903
spec 23 8780 1104
spec 8904 5 8905
spec 8900 1 8906
subst 8878 8892 8879 8897 8907
subst 8878 8879 8782 8891 8908
= 8406 13
= 8405 1
* 5 8421
* 17 8424
= 8913 1
+ 5 8780
spec 5733 8780 5734
* 5 2560
+ 6412 8917
* 17 1093
+ 6415 8919
= 8920 1
+ 5 8917
+ 17 8919
= 8923 25
= 8919 1
* 64 17
spec 7379 17 7380
* 59 17
* 69 112
= 8929 1015
refl 8928
law 8931
subst 8930 59 64 8504 8932
= 1 8929
spec 84 17 8514
subst 8934 8928 8917 8935 8932
subst 8925 8928 8926 8933 8936
subst 8925 8926 8780 8927 8937
refl 8922
law 8939
subst 8924 8917 8780 8938 8940
+ 1 8919
= 8920 8942
refl 8918
law 8944
subst 8943 6412 5 6438 8945
subst 8921 8922 8915 8941 8946
spec 6445 2560 6446
subst 8914 8918 8915 8947 8948
subst 8914 8915 8781 8916 8949
= 8405 70
refl 460
law 8952
subst 8951 459 8421 8655 8953
subst 8911 8912 8781 8950 8954
refl 461
law 8956
subst 8910 460 8781 8955 8957
subst 8875 8876 8782 8909 8958
refl 462
law 8960
subst 8874 461 8782 8959 8961
subst 8779 8783 8414 8873 8962
refl 463
law 8964
subst 8778 462 8414 8963 8965
subst 8409 8760 8697 8777 8966
subst 8409 8697 8415 8759 8967
subst 8409 8415 465 8696 8968
gen 8969
gen 8970
gen 8971
mp 469 8403 8972
intro 8973
* 2967 5
* 3603 1
s 8976
= 8975 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
= 58 252
imp 8985 89
all 8986
spec 4427 193 1104
spec 293 1 1104
mp 293 8988 8989
= 113 127
imp 8991 89
all 8992
imp 8993 89
imp 692 186
imp 4274 8995
spec 8055 17 8056
spec 8996 112 8997
+ 193 5
= 8999 17
spec 478 5 1104
+ 6 17
= 9002 1
+ 51 13
+ 168 5
= 1 9005
= 9005 1
+ 51 17
+ 9008 5
= 9009 1
+ 51 18
= 9011 289
refl 7908
law 9013
subst 9012 8 13 6628 9014
+ 9008 1
+ 51 25
= 9016 9017
spec 8459 5 8460
spec 9018 1 9019
subst 9010 7908 9004 9015 9020
= 9005 13
= 168 1
+ 5 51
spec 5733 51 5734
+ 17 51
= 1 9026
= 9026 1
+ 5 0
s 9029
+ 17 0
s 9031
= 9032 193
add0 5
law 9034
refl 9030
law 9036
subst 9033 9029 5 9035 9037
addS 5 0
law 9039
subst 9028 9030 6 9038 9040
refl 9024
law 9042
subst 9027 9024 6 9041 9043
subst 9023 9024 6580 9025 9044
refl 7
law 9046
subst 9022 6 6580 9045 9047
subst 9007 8457 9004 9021 9048
subst 9006 7 9004 9049 9047
+ 289 5
spec 8459 1 8460
spec 8458 5 9052
= 9002 42
= 6 1
+ 1 51
spec 15 1 1104
spec 14 51 9057
= 1 9024
= 9024 1
+ 1 0
s 9061
= 9030 193
add0 1
law 9064
refl 9062
law 9066
subst 9063 9061 1 9065 9067
addS 1 0
law 9069
subst 9060 9062 193 9068 9070
refl 9056
law 9072
subst 9059 9056 193 9071 9073
subst 9055 9056 289 9058 9074
refl 8999
law 9076
subst 9054 193 289 9075 9077
subst 9003 9051 9004 9053 9078
subst 9003 9004 7 9050 9079
subst 9003 7 17 1104 9080
mp 9000 9001 9081
intro 9082
mp 480 8998 9083
mp 8994 9084 1104
mp 5755 8990 9085
* 4581 5
s 8326
= 9087 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
* 2967 1
* 2966 2966
* 2966 9097
s 9098
= 9096 9099
imp 9100 89
all 9101
= 289 2966
imp 9103 89
all 9104
imp 9105 89
spec 404 437 1104
= 289 625
imp 9108 89
all 9109
imp 9110 89
imp 302 9111
imp 5933 9112
spec 309 168 1104
spec 9113 252 9114
mp 5929 9115 5964
mp 4474 9116 1104
mp 9106 9107 9117
* 620 747
s 9119
* 9120 5
s 8311
= 9121 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
* 618 17
* 618 4580
* 9130 9131
+ 9132 5
* 4581 9133
= 9134 9088
imp 9135 89
all 9136
imp 9137 89
* 356 5
* 356 2966
* 9139 9140
+ 9141 1
spec 9127 9142 1104
* 2967 9142
* 3603 9141
s 9145
= 9144 9146
spec 9136 9141 1104
= 9134 1
* 2967 9141
+ 9150 9096
* 4581 9132
+ 9152 9087
= 9153 1
+ 9150 9099
* 4580 4580
* 4580 9156
s 9157
+ 9152 9158
= 9159 1
* 570 9141
s 9161
+ 9150 9162
* 3541 9132
s 9164
+ 9152 9165
= 9166 1
+ 2967 570
* 9168 9141
s 9169
+ 4581 3541
* 9171 9132
s 9172
* 1 9132
s 9174
= 9173 9175
= 1 3632
= 3632 1
+ 356 168
* 9179 569
s 9180
+ 618 356
* 9182 576
s 9183
= 9184 1
+ 2966 570
s 9186
= 1 9171
+ 4581 1
+ 4580 1
s 9190
= 9189 9191
spec 11 2966 1104
spec 9192 570 9193
refl 9168
law 9195
subst 9188 9168 9187 9194 9196
= 9184 193
* 9182 1
+ 628 361
= 9199 9200
+ 620 5
* 9202 1
+ 5183 59
= 9203 9204
all 9205
spec 80 356 1104
spec 9206 168 9207
spec 9201 569 9208
refl 9181
law 9210
subst 9198 9180 9186 9209 9211
subst 9185 9187 9168 9197 9212
s 1739
= 3632 9214
+ 356 17
s 9216
= 1 9182
addS 356 17
law 9219
refl 9179
law 9221
subst 9218 9179 9217 9220 9222
= 620 193
+ 618 112
= 1 9225
refl 9216
law 9227
subst 9226 9216 127 1104 9228
refl 618
law 9230
subst 9224 127 9216 9229 9231
subst 6591 9217 9179 9223 9232
refl 3603
law 9234
subst 9215 618 9179 9233 9235
subst 9178 9181 9168 9213 9236
subst 9177 3603 9168 9237 9235
refl 9170
law 9239
subst 9176 9168 3603 9238 9240
+ 9150 9161
s 9242
+ 9152 9164
s 9244
= 9245 193
= 1 9172
* 9171 1
* 4581 1
* 3541 1
+ 9249 9250
= 9248 9251
+ 9120 5
* 9253 1
* 9120 1
+ 9255 59
= 9254 9256
all 9257
spec 80 2967 1104
spec 9258 570 9259
spec 9252 9141 9260
refl 9169
law 9262
subst 9247 9169 9242 9261 9263
refl 9243
law 9265
subst 9246 9242 9169 9264 9266
addS 9150 9161
law 9268
subst 9167 9243 9170 9267 9269
subst 9167 9170 9146 9241 9270
+ 9152 193
= 9159 9272
= 1 9164
= 9164 1
* 168 9139
* 569 9140
* 9276 9277
* 576 9131
* 1 9279
= 9280 9157
* 356 9130
= 1 9282
= 9282 1
* 168 5
* 356 9285
* 356 17
* 618 9287
= 9288 628
refl 9286
law 9290
subst 9289 9285 569 1104 9291
+ 8784 1093
+ 7074 9293
+ 5 9294
= 1 9288
= 9288 1
+ 5 7074
* 7217 9298
* 6561 7057
= 9300 1
+ 9298 9293
+ 7057 1
+ 17 8476
= 9303 9304
spec 6318 7074 6319
spec 9305 9293 9306
* 51 9298
* 112 9298
+ 9308 9309
* 51 7057
* 127 7057
+ 9311 9312
= 9313 1
+ 9298 9309
+ 7057 9312
= 9316 9303
= 9312 1
+ 1093 8784
+ 1 2716
= 8444 9320
spec 15 1093 1104
spec 9321 8784 9322
* 112 7074
+ 148 9324
* 127 7052
+ 146 9326
= 9327 1
+ 1093 9324
+ 2716 9326
= 9330 8444
= 9326 1
* 5 406
* 17 7046
= 9334 70
refl 9333
law 9336
subst 9335 406 7052 7471 9337
* 1093 17
* 2716 1
* 17 6922
= 9340 9341
spec 8512 112 8513
spec 9342 17 9343
* 148 17
* 146 112
= 9346 1015
refl 9345
law 9348
subst 9347 148 1093 7806 9349
= 1 9346
* 146 1
* 127 70
= 9352 9353
spec 7781 5 7782
spec 9354 17 9355
subst 9351 9345 9324 9356 9349
subst 9332 9345 9339 9350 9357
subst 9332 9339 9333 9344 9358
subst 9332 9333 8784 9338 9359
refl 9329
law 9361
subst 9331 9324 8784 9360 9362
+ 1 9326
= 9327 9364
refl 9325
law 9366
subst 9365 148 1093 7806 9367
subst 9328 9329 9319 9363 9368
* 127 25
+ 146 6922
= 9370 9371
* 252 8
+ 6924 6577
= 9373 9374
all 9375
spec 74 112 1104
spec 9376 5 9377
spec 9372 7074 9378
subst 9318 9325 9319 9369 9379
subst 9318 9319 9293 9323 9380
refl 9315
law 9382
subst 9317 9309 9293 9381 9383
+ 1 9312
= 9313 9385
= 9311 1
* 51 7074
+ 218 9388
+ 2026 7852
= 9390 1
+ 5 9388
+ 17 7852
= 9393 25
spec 56 7074 1104
refl 9392
law 9396
subst 9394 9388 7074 9395 9397
+ 1 7852
= 9390 9399
refl 9389
law 9401
subst 9400 218 5 7866 9402
subst 9391 9392 9298 9398 9403
spec 7873 7074 7879
subst 9387 9389 9298 9404 9405
refl 9310
law 9407
subst 9386 9308 9298 9406 9408
subst 9314 9315 9302 9384 9409
spec 7974 9298 7975
subst 9301 9310 9302 9410 9411
subst 9301 9302 9295 9307 9412
* 7217 9285
* 6561 9287
= 9415 7972
= 9287 1
* 9008 5
* 7217 17
= 9419 1
+ 218 69
+ 2026 406
= 9422 1
+ 5 69
+ 17 406
= 9425 25
refl 9424
law 9427
subst 9426 69 7074 8685 9428
= 9422 8809
refl 9421
law 9431
subst 9430 218 5 7866 9432
subst 9423 9424 9298 9429 9433
= 7953 7956
spec 6584 17 6585
spec 9435 5 9436
subst 9420 9421 9298 9434 9437
= 9287 2560
= 356 1
spec 4089 51 4090
= 1 7425
= 7425 1
= 7430 193
add0 17
law 9445
refl 9032
law 9447
subst 9444 9031 17 9446 9448
addS 17 0
law 9450
subst 9443 9032 168 9449 9451
refl 9026
law 9453
subst 9442 9026 168 9452 9454
subst 9440 9026 9008 9441 9455
refl 9285
law 9457
subst 9439 168 9008 9456 9458
subst 9417 9418 9298 9438 9459
refl 9414
law 9461
subst 9416 9285 9298 9460 9462
* 1 9287
= 9288 9464
subst 9465 356 7217 7443 9291
subst 9297 9414 9299 9463 9466
subst 9297 9299 9295 9413 9467
subst 9296 9286 9295 9468 9291
+ 5 1093
* 9008 9470
+ 17 2716
* 7217 9472
= 9473 1
+ 7074 8784
+ 9470 9475
+ 7052 8883
+ 9472 9477
= 9478 1
+ 1093 9475
+ 5 9480
+ 2716 9477
+ 17 9482
= 9483 25
= 9482 1
+ 7074 9319
+ 2716 8883
+ 7052 9487
= 9488 8476
refl 9486
law 9490
subst 9489 9319 9293 9323 9491
+ 2716 8476
+ 7052 8444
= 9493 9494
+ 854 8
+ 854 1
+ 5 9497
= 9496 9498
all 9499
spec 34 1093 1104
spec 9500 7074 9501
spec 9495 8784 9502
subst 9485 9486 9294 9492 9503
refl 9481
law 9505
subst 9484 9480 9294 9504 9506
+ 9472 1
+ 17 8444
= 9508 9509
spec 6318 1093 6319
spec 9510 9475 9511
subst 9479 9481 9295 9507 9512
* 51 9470
* 17 9470
+ 9514 9515
* 51 9472
* 112 9472
+ 9517 9518
= 9519 1
+ 9470 9515
+ 9472 9518
= 9522 9508
= 9518 1
+ 69 8919
* 112 2716
+ 406 9526
= 9527 1
+ 7074 8919
+ 7052 9526
= 9530 8476
= 9526 1
* 7074 112
spec 8550 112 8551
* 406 127
= 9535 1573
refl 8929
law 9537
subst 9536 69 7074 8685 9538
= 1 9535
spec 8827 112 8828
subst 9540 8929 8919 9541 9538
subst 9532 8929 9533 9539 9542
subst 9532 9533 8784 9534 9543
refl 9529
law 9545
subst 9531 8919 8784 9544 9546
+ 1 9526
= 9527 9548
refl 9525
law 9550
subst 9549 69 7074 8685 9551
subst 9528 9529 9475 9547 9552
* 112 25
+ 406 311
= 9554 9555
spec 7276 5 7277
spec 9556 1093 9557
subst 9524 9525 9475 9553 9558
refl 9521
law 9560
subst 9523 9515 9475 9559 9561
+ 1 9518
= 9519 9563
= 9517 1
+ 218 8587
* 51 2716
+ 2026 9567
= 9568 1
+ 5 8587
+ 17 9567
= 9571 25
spec 56 1093 1104
refl 9570
law 9574
subst 9572 8587 1093 9573 9575
+ 1 9567
= 9568 9577
refl 9566
law 9579
subst 9578 218 5 7866 9580
subst 9569 9570 9470 9576 9581
spec 7873 1093 7879
subst 9565 9566 9470 9582 9583
refl 9516
law 9585
subst 9564 9514 9470 9584 9586
subst 9520 9521 9476 9562 9587
spec 9435 9470 9436
subst 9474 9516 9476 9588 9589
subst 9474 9476 9295 9513 9590
* 9008 9139
* 7217 9130
= 9593 7953
= 9130 1
* 7217 5
* 6561 17
= 9597 1
+ 218 148
+ 2026 146
= 9600 1
+ 5 148
+ 17 146
= 9603 25
refl 9602
law 9605
subst 9604 148 1093 7806 9606
+ 1 146
= 9600 9608
refl 9599
law 9610
subst 9609 218 5 7866 9611
subst 9601 9602 9470 9607 9612
spec 7974 5 7975
subst 9598 9599 9470 9613 9614
= 9130 2560
refl 9139
law 9617
subst 9616 356 7217 7443 9618
subst 9595 9596 9470 9615 9619
refl 9592
law 9621
subst 9594 9139 9470 9620 9622
* 1 9130
= 9282 9624
refl 9276
law 9626
subst 9625 168 9008 9456 9627
subst 9284 9592 9471 9623 9628
subst 9284 9471 9295 9591 9629
subst 9284 9295 9286 9469 9630
subst 9284 9286 2966 9292 9631
subst 9283 9276 2966 9632 9627
* 4580 1
= 9634 9157
= 1 9279
= 9279 1
* 569 356
* 9638 2966
* 576 618
* 9640 4580
* 1 4580
= 9641 9642
* 576 1
= 9644 1739
spec 66 569 1104
spec 9645 356 9646
refl 9639
law 9648
subst 9643 9638 2966 9647 9649
= 1 9641
* 9640 1
* 576 628
= 9652 9653
* 747 5
* 9655 1
* 747 59
= 9656 9657
all 9658
spec 86 569 1104
spec 9659 356 9660
spec 9654 2966 9661
subst 9651 9639 9277 9662 9649
subst 9637 9639 9097 9650 9663
refl 9277
law 9665
subst 9636 9277 9097 9664 9666
refl 9098
law 9668
subst 9635 9097 9277 9667 9669
subst 9281 2966 9276 9633 9670
* 9130 1
* 3541 9672
* 9282 9644
= 9673 9674
* 3587 59
* 747 1
* 625 9677
= 9676 9678
all 9679
* 1940 59
* 988 70
= 9681 9682
all 9683
all 9684
spec 412 168 1104
spec 9685 569 9686
spec 9680 9139 9687
spec 9675 9140 9688
subst 9275 9278 9098 9671 9689
refl 9161
law 9691
subst 9274 9161 9098 9690 9692
refl 9155
law 9694
subst 9273 9098 9161 9693 9695
subst 9160 9163 9146 9271 9696
+ 9152 1
= 9153 9698
refl 9151
law 9700
subst 9699 9096 9099 1104 9701
subst 9154 9155 9146 9697 9702
+ 9132 1
* 4581 9704
+ 9152 9249
= 9705 9706
* 9120 8
+ 9121 9255
= 9708 9709
all 9710
spec 74 2967 1104
spec 9711 9141 9712
spec 9707 1 9713
subst 9149 9151 9146 9703 9714
mp 9147 9148 9715
intro 9716
mp 9138 9143 9717
intro 9718
mp 9129 1104 9719
intro 9720
gen 9721
mp 9102 9118 9722
intro 9723
dne 9724
mp 9095 1104 9725
intro 9726
gen 9727
mp 8987 9086 9728
intro 9729
dne 9730
mp 8984 1104 9731
intro 9732
gen 9733
mp 435 1104 9734
intro 9735
dne 9736
intro 9737
intro 9738
intro 9739
intro 9740
gen 9741
gen 9742
gen 9743
gen 9744
mp 458 8974 9745
intro 9746
* 7046 69
= 9748 1
* 112 83
* 112 69
* 127 9751
= 9752 1
* 112 7378
* 146 148
= 1 9755
spec 9354 70 9355
refl 408
law 9758
subst 9756 408 9754 9757 9759
= 9752 6922
= 9751 1
* 17 148
= 1 9763
= 9763 1
= 9763 70
refl 7378
law 9767
subst 9766 70 2560 8536 9768
subst 9765 8917 8780 8938 9769
subst 9764 7378 8780 9770 9768
* 17 64
= 9324 1
* 1 69
= 9333 59
refl 9774
law 9776
subst 9775 69 7074 8685 9777
* 2560 5
spec 8528 5 8529
* 70 5
= 9345 2560
refl 9781
law 9783
subst 9782 70 2560 8536 9784
= 1 9345
spec 8511 5 8541
subst 9786 9781 9772 9787 9784
subst 9773 9781 9779 9785 9788
subst 9773 9779 9774 9780 9789
subst 9773 9774 8780 9778 9790
= 9751 311
refl 83
law 9793
subst 9792 59 64 8504 9794
subst 9762 9772 8780 9791 9795
subst 9762 8780 7378 9771 9796
refl 9750
law 9798
subst 9761 83 7378 9797 9799
subst 9753 9754 408 9760 9800
spec 7780 59 7783
subst 9749 9750 408 9801 9802
gen 9803
gen 9804
gen 9805
gen 9806
mp 413 9747 9807
intro 9808
spec 395 1 1104
mp 302 9810 1104
* 168 1
* 17 8410
s 9813
= 9812 9814
imp 9815 89
all 9816
imp 9817 89
s 59
* 6 9819
= 9820 399
spec 9816 9819 1104
s 64
* 193 9823
* 1 1
* 1 9825
s 9826
= 9824 9827
subst 3231 5 193 1104 3233
* 6 5
s 9830
* 3215 9831
= 9832 1
+ 9825 9826
+ 9825 9834
+ 9825 9835
+ 1 9836
+ 1 9837
+ 1 9838
+ 51 9839
+ 51 9840
* 193 193
* 193 9842
s 9843
* 6 6
* 6 9845
s 9846
= 1 9847
= 9847 1
+ 9840 51
+ 397 398
+ 397 9851
+ 397 9852
+ 5 9853
+ 5 9854
+ 5 9855
+ 51 9856
+ 9857 51
= 9858 1
+ 9839 51
+ 51 9860
+ 9856 51
+ 51 9862
= 9863 289
= 9862 1
+ 51 9838
+ 1 9866
spec 7909 9838 7911
+ 9838 51
+ 1 9869
+ 9855 51
+ 5 9871
= 9872 8
= 9871 1
+ 51 9837
+ 1 9875
spec 7909 9837 7911
+ 9837 51
+ 1 9878
+ 9854 51
+ 5 9880
= 9881 8
= 9880 1
+ 51 9836
+ 1 9884
spec 7909 9836 7911
+ 9836 51
+ 1 9887
+ 9853 51
+ 5 9889
= 9890 8
= 9889 1
+ 51 9835
+ 9825 9893
+ 397 289
+ 397 1
+ 51 9896
= 9895 9897
+ 8410 8
+ 8410 1
+ 5 9900
= 9899 9901
all 9902
spec 34 9825 1104
spec 9903 51 9904
spec 9898 9835 9905
+ 9835 51
+ 9825 9907
+ 9852 51
+ 397 9909
= 9910 9896
= 9909 1
+ 51 9834
+ 9825 9913
spec 9898 9834 9905
+ 9834 51
+ 9825 9916
+ 9851 51
+ 397 9918
= 9919 9896
= 9918 1
+ 51 9826
+ 9825 9922
spec 9898 9826 9905
+ 9826 51
+ 9825 9925
+ 398 51
+ 397 9927
= 9928 9896
+ 398 1
+ 1 398
= 9930 9931
spec 15 9826 1104
spec 9932 51 9933
refl 9926
law 9935
subst 9929 9925 9922 9934 9936
+ 9851 1
+ 397 9930
= 9938 9939
+ 8410 5
+ 9941 1
= 9942 9899
all 9943
spec 23 9825 1104
spec 9944 9826 9945
spec 9940 51 9946
subst 9921 9926 9923 9937 9947
subst 9921 9923 9913 9924 9948
refl 9917
law 9950
subst 9920 9916 9913 9949 9951
+ 9852 1
+ 397 9938
= 9953 9954
spec 9944 9834 9945
spec 9955 51 9956
subst 9912 9917 9914 9952 9957
subst 9912 9914 9893 9915 9958
refl 9908
law 9960
subst 9911 9907 9893 9959 9961
+ 9853 1
+ 397 9953
= 9963 9964
spec 9944 9835 9945
spec 9965 51 9966
subst 9892 9908 9894 9962 9967
subst 9892 9894 9884 9906 9968
refl 9888
law 9970
subst 9891 9887 9884 9969 9971
+ 9854 1
+ 5 9963
= 9973 9974
spec 22 9836 6361
spec 9975 51 9976
subst 9883 9888 9885 9972 9977
subst 9883 9885 9875 9886 9978
refl 9879
law 9980
subst 9882 9878 9875 9979 9981
+ 9855 1
+ 5 9973
= 9983 9984
spec 22 9837 6361
spec 9985 51 9986
subst 9874 9879 9876 9982 9987
subst 9874 9876 9866 9877 9988
refl 9870
law 9990
subst 9873 9869 9866 9989 9991
+ 9856 1
+ 5 9983
= 9993 9994
spec 22 9838 6361
spec 9995 51 9996
subst 9865 9870 9867 9992 9997
subst 9865 9867 9840 9868 9998
refl 9861
law 10000
subst 9864 9860 9840 9999 10001
+ 9857 1
+ 51 9993
= 10003 10004
spec 8459 9839 8460
spec 10005 51 10006
subst 9859 9861 9841 10002 10007
s 9840
= 1 9858
+ 9840 0
s 10011
+ 9857 0
s 10013
= 10014 193
add0 9840
law 10016
refl 10012
law 10018
subst 10015 10011 9840 10017 10019
addS 9840 0
law 10021
subst 9859 10012 10009 10020 10022
refl 9850
law 10024
subst 10010 9850 10009 10023 10025
= 9847 193
= 9846 1
+ 1 9825
+ 1 10029
+ 51 10030
* 289 10031
+ 5 397
+ 5 10033
+ 51 10034
* 6580 10035
= 10036 1
+ 1 9835
+ 10031 10038
+ 5 9852
+ 10035 10040
= 10041 1
+ 10030 10038
+ 51 10043
+ 10034 10040
+ 51 10045
= 10046 289
= 10045 1
+ 10029 10038
+ 1 10049
+ 10033 10040
+ 5 10051
= 10052 8
= 10051 1
+ 9825 10038
+ 1 10055
+ 397 10040
+ 5 10057
= 10058 8
+ 397 8
+ 5 9896
= 10060 10061
spec 9903 1 9904
spec 10062 9835 10063
refl 10056
law 10065
subst 10059 10055 9837 10064 10066
+ 10033 1
= 10068 10061
spec 22 9825 6361
spec 10069 10038 10070
subst 10054 10056 9838 10067 10071
refl 10050
law 10073
subst 10053 10049 9838 10072 10074
+ 10034 1
+ 5 10068
= 10076 10077
spec 22 10029 6361
spec 10078 10038 10079
subst 10048 10050 9839 10075 10080
refl 10044
law 10082
subst 10047 10043 9839 10081 10083
+ 10035 1
+ 51 10076
= 10085 10086
spec 8459 10030 8460
spec 10087 10038 10088
subst 10042 10044 9840 10084 10089
* 51 10031
* 1 10031
+ 10091 10092
* 51 10035
* 5 10035
+ 10094 10095
= 10096 1
+ 10031 10092
+ 10035 10095
= 10099 10085
= 10095 1
* 1 10030
+ 52 10102
* 5 10034
+ 6412 10104
= 10105 1
+ 1 10102
+ 5 10104
= 10108 8
= 10104 1
* 1 10029
+ 9825 10111
* 5 10033
+ 397 10113
= 10114 9896
* 5 8
+ 397 59
= 10116 10117
spec 73 1 6466
spec 10118 9825 10119
refl 10112
law 10121
subst 10115 10111 9834 10120 10122
spec 10118 10029 10119
subst 10110 10112 9835 10123 10124
refl 10107
law 10126
subst 10109 10102 9835 10125 10127
+ 1 10104
= 10105 10129
refl 10103
law 10131
subst 10130 52 1 6474 10132
subst 10106 10107 10038 10128 10133
spec 6481 10030 6482
subst 10101 10103 10038 10134 10135
refl 10098
law 10137
subst 10100 10092 10038 10136 10138
+ 1 10095
= 10096 10140
= 10094 1
* 51 10030
+ 8584 10143
* 51 10034
+ 8584 10145
= 10146 1
+ 51 10143
+ 51 10145
= 10149 289
= 10145 1
* 51 10029
+ 55 10152
* 51 10033
+ 218 10154
= 10155 1
+ 1 10152
+ 5 10154
= 10158 8
= 10154 1
* 51 9825
+ 55 10161
* 51 397
+ 218 10163
= 10164 1
+ 1 10161
+ 5 10163
= 10167 8
spec 56 9825 1104
refl 10166
law 10170
subst 10168 10161 9825 10169 10171
+ 1 10163
= 10164 10173
refl 10162
law 10175
subst 10174 55 1 6981 10176
subst 10165 10166 10029 10172 10177
spec 7877 1 7878
spec 7876 9825 10179
subst 10160 10162 10029 10178 10180
refl 10157
law 10182
subst 10159 10152 10029 10181 10183
+ 1 10154
= 10155 10185
refl 10153
law 10187
subst 10186 55 1 6981 10188
subst 10156 10157 10030 10184 10189
spec 7876 10029 10179
subst 10151 10153 10030 10190 10191
refl 10148
law 10193
subst 10150 10143 10030 10192 10194
+ 1 10145
= 10146 10196
refl 10144
law 10198
subst 10197 8584 51 8599 10199
subst 10147 10148 10031 10195 10200
spec 8606 10030 8607
subst 10142 10144 10031 10201 10202
refl 10093
law 10204
subst 10141 10091 10031 10203 10205
subst 10097 10098 10039 10139 10206
spec 6584 1 6585
spec 6583 10031 10208
subst 10037 10093 10039 10207 10209
subst 10037 10039 9840 10090 10210
* 289 9842
* 6580 9845
= 10213 6581
= 9845 1
* 289 289
* 6580 6580
= 10217 1
+ 289 10029
spec 8458 10029 9052
* 1 289
+ 8604 10221
* 51 6580
* 5 6580
+ 10223 10224
= 10225 1
+ 289 10221
+ 6580 10224
= 10228 8457
= 10224 1
+ 52 9825
+ 6412 397
+ 1 397
= 10232 10233
refl 10231
law 10235
subst 10234 52 1 6474 10236
spec 6481 1 6482
subst 10230 10231 10029 10237 10238
refl 10227
law 10240
subst 10229 10221 10029 10239 10241
+ 1 10224
= 10225 10243
= 10223 1
+ 8584 218
= 10246 1
+ 51 55
+ 51 218
= 10249 289
refl 10248
law 10251
subst 10250 55 1 6981 10252
+ 1 218
= 10246 10254
refl 8605
law 10256
subst 10255 8584 51 8599 10257
subst 10247 10248 289 10253 10258
spec 8606 1 8607
subst 10245 8605 289 10259 10260
refl 10222
law 10262
subst 10244 8604 289 10261 10263
subst 10226 10227 10219 10242 10264
spec 6583 289 10208
subst 10218 10222 10219 10265 10266
subst 10218 10219 10031 10220 10267
* 289 193
* 6580 6
= 10270 6581
refl 10269
law 10272
subst 10271 193 289 9075 10273
* 1 6
= 9845 10275
refl 9842
law 10277
subst 10276 193 289 9075 10278
subst 10215 10269 10216 10274 10279
subst 10215 10216 10031 10268 10280
refl 10212
law 10282
subst 10214 9842 10031 10281 10283
* 1 9845
= 9846 10285
refl 9843
law 10287
subst 10286 193 289 9075 10288
subst 10028 10212 10032 10284 10289
subst 10028 10032 9840 10211 10290
refl 9844
law 10292
subst 10027 9843 9840 10291 10293
subst 9849 10009 9850 10026 10294
subst 9849 9850 9841 10008 10295
subst 9848 9844 9841 10296 10293
+ 51 289
+ 51 10029
* 10298 10299
+ 51 6580
+ 51 10033
* 10301 10302
= 10303 1
+ 1 10038
+ 51 10305
+ 10299 10306
+ 5 10040
+ 51 10308
+ 10302 10309
= 10310 1
+ 10029 10306
+ 51 10312
+ 10033 10309
+ 51 10314
= 10315 289
= 10314 1
+ 9825 10306
+ 1 10318
+ 397 10309
+ 5 10320
= 10321 8
= 10320 1
+ 9825 10305
+ 51 10324
+ 397 10308
+ 51 10326
= 10327 289
= 10326 1
spec 10062 10038 10063
subst 10329 10056 9838 10067 10330
refl 10325
law 10332
subst 10328 10324 9838 10331 10333
spec 9898 10305 9905
subst 10323 10325 9866 10334 10335
refl 10319
law 10337
subst 10322 10318 9866 10336 10338
spec 10069 10306 10070
subst 10317 10319 9867 10339 10340
subst 10317 9867 9840 9868 10341
refl 10313
law 10343
subst 10316 10312 9840 10342 10344
+ 10302 1
+ 51 10068
= 10346 10347
spec 8459 10029 8460
spec 10348 10306 10349
subst 10311 10313 9841 10345 10350
* 51 10299
* 289 10299
+ 10352 10353
* 51 10302
* 6580 10302
+ 10355 10356
= 10357 1
+ 10299 10353
+ 10302 10356
= 10360 10346
= 10356 1
+ 1 9834
+ 10299 10363
+ 5 9851
+ 10302 10365
= 10366 1
+ 10029 10363
+ 51 10368
+ 10033 10365
+ 51 10370
= 10371 289
= 10370 1
+ 9825 10363
+ 1 10374
+ 397 10365
+ 5 10376
= 10377 8
spec 10062 9834 10063
refl 10375
law 10380
subst 10378 10374 10038 10379 10381
spec 10069 10363 10070
subst 10373 10375 10305 10382 10383
refl 10369
law 10385
subst 10372 10368 10305 10384 10386
spec 10348 10363 10349
subst 10367 10369 10306 10387 10388
* 1 10299
+ 10352 10390
* 5 10302
+ 10355 10392
= 10393 1
+ 10299 10390
+ 10302 10392
= 10396 10346
= 10392 1
+ 52 10111
+ 6412 10113
= 10400 1
+ 1 10111
+ 5 10113
= 10403 8
refl 10402
law 10405
subst 10404 10111 9834 10120 10406
+ 1 10113
= 10400 10408
refl 10399
law 10410
subst 10409 52 1 6474 10411
subst 10401 10402 10363 10407 10412
spec 6481 10029 6482
subst 10398 10399 10363 10413 10414
refl 10395
law 10416
subst 10397 10390 10363 10415 10417
+ 1 10392
= 10393 10419
= 10355 1
+ 8584 10152
+ 8584 10154
= 10423 1
+ 51 10152
+ 51 10154
= 10426 289
refl 10425
law 10428
subst 10427 10152 10029 10181 10429
= 10423 10185
refl 10422
law 10432
subst 10431 8584 51 8599 10433
subst 10424 10425 10299 10430 10434
spec 8606 10029 8607
subst 10421 10422 10299 10435 10436
refl 10391
law 10438
subst 10420 10352 10299 10437 10439
subst 10394 10395 10364 10418 10440
spec 6583 10299 10208
subst 10362 10391 10364 10441 10442
subst 10362 10364 10306 10389 10443
refl 10359
law 10445
subst 10361 10353 10306 10444 10446
+ 1 10356
= 10357 10448
refl 10354
law 10450
subst 10449 10352 10299 10437 10451
subst 10358 10359 10307 10447 10452
* 10301 1
+ 55 6581
= 10454 10455
spec 6584 289 6585
spec 10456 10299 10457
subst 10304 10354 10307 10453 10458
subst 10304 10307 9841 10351 10459
* 193 1
s 10461
* 10298 10462
* 10301 9831
= 10464 10454
= 9831 1
+ 10029 51
+ 10033 51
= 10468 1
+ 51 9825
+ 1 10470
spec 7909 9825 7911
+ 9825 51
+ 1 10473
+ 397 51
+ 5 10475
= 10476 8
= 9896 10233
spec 15 9825 1104
spec 10478 51 10479
refl 10474
law 10481
subst 10477 10473 10470 10480 10482
spec 10069 51 10070
subst 10469 10474 10471 10483 10484
subst 10469 10471 10299 10472 10485
s 10029
= 1 10468
+ 10029 0
s 10489
+ 10033 0
s 10491
= 10492 193
add0 10029
law 10494
refl 10490
law 10496
subst 10493 10489 10029 10495 10497
addS 10029 0
law 10499
subst 10469 10490 10487 10498 10500
refl 10467
law 10502
subst 10488 10467 10487 10501 10503
= 9831 193
= 9830 1
* 289 1
* 6580 5
= 10508 1
+ 55 9825
+ 218 397
= 10511 10233
refl 10510
law 10513
subst 10512 55 1 6981 10514
spec 6583 1 10208
subst 10509 10510 10029 10515 10516
= 9830 64
refl 10461
law 10519
subst 10518 193 289 9075 10520
subst 10506 10507 10029 10517 10521
refl 10462
law 10523
subst 10505 10461 10029 10522 10524
subst 10466 10487 10467 10504 10525
subst 10466 10467 10299 10486 10526
refl 10463
law 10528
subst 10465 10462 10299 10527 10529
* 1 9831
= 9832 10531
s 193
= 3215 1
+ 289 51
+ 6580 51
= 10536 1
+ 51 9056
+ 51 9024
= 10539 289
refl 10538
law 10541
subst 10540 9056 289 9058 10542
spec 8458 51 9052
subst 10537 10538 10298 10543 10544
s 289
= 1 10536
+ 289 0
s 10548
+ 6580 0
s 10550
= 10551 193
add0 289
law 10553
refl 10549
law 10555
subst 10552 10548 289 10554 10556
addS 289 0
law 10558
subst 10537 10549 10546 10557 10559
refl 10535
law 10561
subst 10547 10535 10546 10560 10562
= 3215 193
refl 10533
law 10565
subst 10564 193 289 9075 10566
subst 10534 10546 10535 10563 10567
subst 10534 10535 10298 10545 10568
* 10533 10462
refl 10570
law 10571
subst 10532 10533 10298 10569 10572
subst 9833 10463 10300 10530 10573
subst 9833 10300 9841 10460 10574
subst 9833 9841 9844 10297 10575
subst 9828 193 5 9829 10576
mp 9821 9822 10577
intro 10578
mp 9818 1104 10579
intro 10580
gen 10581
mp 196 9811 10582
intro 10583
dne 10584
intro 10585
gen 10586
mp 405 9809 10587
intro 10588
spec 198 1 1104
= 0 1
imp 10591 89
imp 302 10592
spec 189 0 1104
spec 10593 1 10594
mp 302 10595 1104
subst 1543 1 0 1104 1563
mp 10591 10596 10597
intro 10598
mp 192 10590 10599
intro 10600
gen 10601
mp 396 10589 10602
intro 10603
imp 383 89
all 10605
= 4974 17
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 673 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
* 193 5
spec 373 10617 1104
spec 10616 17 10618
imp 681 89
all 10620
imp 10621 89
spec 10620 1 1104
imp 4981 681
* 438 1
+ 10625 5
= 10626 569
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 2681 10631
imp 10632 89
imp 10633 2690
all 10634
= 376 576
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 242 10640
imp 10641 89
= 576 244
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 242 10647
imp 10648 89
imp 10642 10649
all 10650
all 10651
spec 387 112 1104
spec 10652 17 10653
spec 10635 5 10654
spec 10624 1 10655
mp 383 10656 1104
mp 251 10623 10657
intro 10658
mp 10622 1104 10659
intro 10660
gen 10661
mp 10606 10619 10662
intro 10663
dne 10664
gen 10665
gen 10666
gen 10667
mp 394 10604 10668
intro 10669
mp 382 1104 5120
intro 10671
dne 10672
mp 242 1104 10673
mp 380 1104 1104
intro 10675
intro 10676
mp 382 1104 10677
intro 10678
dne 10679
spec 521 1 1104
= 252 1
= 1 5133
subst 10683 376 127 1104 5144
subst 10682 376 244 5145 10684
mp 245 10681 10685
intro 10686
mp 523 1104 10687
intro 10688
gen 10689
mp 379 10680 10690
intro 10691
dne 10692
mp 248 10674 10693
intro 10694
intro 10695
gen 10696
gen 10697
gen 10698
gen 10699
mp 388 10670 10700
intro 10701
= 362 168
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 360 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 372 10712
all 10713
= 7 168
imp 10715 89
all 10716
imp 10717 89
+ 9812 5
= 10719 0
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10718 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
ind 372
+ 58 0
= 10731 0
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 293 10736
imp 10737 89
spec 10727 0 1104
mp 293 1104 8989
* 193 0
+ 10741 0
= 10742 0
spec 10733 0 1104
* 6 0
+ 10745 0
= 10746 1
mul0 193
law 10748
add0 10741
law 10750
subst 10747 10741 0 10749 10751
mp 10743 10744 10752
intro 10753
mp 10735 10740 10754
intro 10755
mp 10738 10739 10756
intro 10757
mp 10729 10730 10758
+ 628 5
= 10760 356
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 8078 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
mp 366 1104 1104
intro 10771
intro 10772
mp 368 1104 10773
intro 10774
dne 10775
+ 5183 5
= 10777 618
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 8169 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
= 6 356
imp 10788 89
= 2905 618
imp 10790 89
all 10791
imp 10792 89
+ 628 168
= 10794 356
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10793 10799
imp 10800 89
spec 10785 6 1104
imp 9023 89
= 2910 5
imp 10804 89
all 10805
imp 10806 89
imp 10803 10807
imp 2139 10808
spec 210 6 1104
spec 10809 356 10810
mp 4295 10811 1104
mp 10789 10812 1104
mp 10793 1104 10813
+ 361 6
= 10815 168
spec 10796 1 1104
+ 625 168
= 10818 1
s 362
s 5166
= 10821 193
refl 10820
law 10823
subst 10822 362 17 1104 10824
addS 361 5
law 10826
subst 10819 10820 168 10825 10827
mp 10816 10817 10828
intro 10829
mp 10798 10814 10830
intro 10831
mp 10801 10802 10832
intro 10833
mp 10787 1104 10834
intro 10835
+ 628 0
= 10837 356
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 5933 10842
imp 10843 89
spec 10785 0 1104
spec 293 112 1104
mp 5933 1104 10846
* 356 193
+ 10848 0
= 10849 168
spec 10839 193 1104
+ 5610 0
= 10852 1
+ 361 356
= 5451 1
+ 64 1
+ 64 168
= 10856 10857
= 1 618
= 1 168
refl 6
law 10861
subst 10860 6 356 1104 10862
refl 356
law 10864
subst 10859 356 6 10863 10865
+ 58 6
refl 10867
law 10868
subst 10858 6 356 10866 10869
subst 10855 10815 168 10828 10870
mulS 356 1
law 10872
add0 10848
law 10874
subst 10853 10848 10854 10873 10875
subst 10853 10854 168 10871 10876
mp 10850 10851 10877
intro 10878
mp 10841 10847 10879
intro 10880
mp 10844 10845 10881
intro 10882
mp 10787 1104 10883
intro 10884
mp 10789 10836 10885
intro 10886
dne 10887
mp 10787 1104 10888
intro 10889
gen 10890
mp 365 10776 10891
intro 10892
dne 10893
intro 10894
mp 368 1104 5341
intro 10896
dne 10897
mp 360 10895 10898
mp 10770 1104 10899
intro 10900
gen 10901
mp 371 1104 10902
intro 10903
dne 10904
intro 10905
gen 10906
mp 10714 10759 10907
gen 10908
mp 374 10702 10909
intro 10910
= 8 356
imp 10912 89
all 10913
imp 10914 89
imp 10915 341
imp 302 10916
all 10917
imp 10918 345
imp 10919 89
imp 10920 89
imp 302 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 353 10926
all 10927
= 8 0
imp 10929 89
all 10930
imp 10931 89
imp 10932 341
imp 302 10933
all 10934
imp 10935 200
imp 10936 89
imp 10937 89
imp 302 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
ind 353
= 59 168
imp 10945 89
all 10946
imp 10947 89
imp 10932 10948
imp 302 10949
all 10950
imp 102 89
imp 10951 10952
imp 10953 89
imp 10954 89
imp 293 10955
imp 10956 89
spec 10941 193 1104
= 289 0
imp 10959 89
all 10960
imp 10961 89
spec 181 0 1104
imp 108 302
imp 298 10964
all 10965
spec 125 51 1104
spec 10966 1 10967
spec 10965 0 10968
mp 302 10969 1104
mp 10932 10970 1104
mp 10962 10963 10971
intro 10972
dne 10973
intro 10974
intro 10975
gen 10976
mp 10951 1104 10977
mp 102 10978 4956
intro 10979
mp 10954 10740 10980
intro 10981
mp 10957 10958 10982
intro 10983
mp 10943 10944 10984
= 8 618
imp 10986 89
all 10987
imp 10988 89
imp 10989 341
imp 302 10990
all 10991
imp 692 89
imp 10992 10993
imp 10994 89
imp 10995 89
imp 302 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
* 5 168
= 289 11002
imp 11003 89
all 11004
imp 11005 89
* 17 356
= 59 11007
imp 11008 89
all 11009
imp 11010 89
imp 10915 11011
imp 302 11012
all 11013
= 113 11002
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
imp 11014 11019
imp 11020 89
imp 11021 89
imp 11006 11022
imp 11023 89
spec 10999 10275 1104
= 289 168
imp 11026 89
all 11027
imp 11028 89
spec 309 1 1104
spec 308 6 11030
mp 302 11031 1104
spec 293 5 1104
mp 11029 11032 11033
mp 11006 1104 11034
imp 10860 89
= 70 112
imp 11037 89
all 11038
imp 11039 89
= 70 148
imp 11041 89
all 11042
imp 11043 89
imp 11040 11044
spec 322 1 1104
spec 321 5 11046
spec 11045 168 11047
imp 421 473
imp 302 11049
spec 11050 1 1104
mp 302 11051 1104
spec 324 17 8292
spec 209 168 5707
mp 10915 11054 1104
mp 11036 11055 1104
mp 360 11053 11056
mp 337 11052 11057
mp 341 11048 11058
mp 11011 1104 11059
intro 11060
= 64 11002
spec 11009 5 1104
= 2560 11007
subst 1543 1 168 1104 1563
* 1 356
= 361 11066
spec 66 168 1104
spec 11067 5 11068
subst 11064 168 1 11065 11069
mp 11062 11063 11070
intro 11071
mp 11011 1104 11072
intro 11073
mp 11036 11061 11074
intro 11075
dne 11076
intro 11077
intro 11078
gen 11079
mp 11014 1104 11080
= 8 11002
imp 11082 89
all 11083
imp 11084 89
spec 4081 1 4082
spec 5874 10275 11086
mp 121 11087 1104
spec 332 1 1104
spec 331 6 11089
mp 11029 11090 11033
mp 11085 11088 11091
mp 11018 11081 11092
intro 11093
mp 11021 11035 11094
intro 11095
mp 11024 11025 11096
intro 11097
intro 11098
mp 121 1104 1104
intro 11100
intro 11101
mp 346 1104 11102
intro 11103
dne 11104
mp 121 11099 11105
intro 11106
mp 344 1104 1104
intro 11108
intro 11109
mp 346 1104 11110
intro 11111
dne 11112
mp 344 11107 11113
intro 11114
mp 347 1104 1104
intro 11116
intro 11117
mp 349 1104 11118
intro 11119
dne 11120
mp 347 11115 11121
intro 11122
mp 349 1104 4252
intro 11124
dne 11125
mp 302 11123 11126
intro 11127
mp 350 11128 1104
mp 11001 1104 11129
intro 11130
gen 11131
mp 352 1104 11132
intro 11133
dne 11134
intro 11135
gen 11136
mp 10928 10985 11137
gen 11138
mp 355 10911 11139
intro 11140
+ 6415 1
= 11142 69
imp 11143 89
all 11144
imp 11145 89
= 25 6415
imp 11147 89
all 11148
imp 11149 89
= 113 7262
imp 11151 89
all 11152
imp 11153 89
+ 7262 1
= 11155 5
imp 11156 89
all 11157
imp 11158 89
imp 11159 121
imp 11154 11160
spec 5875 6412 5876
spec 11161 59 11162
= 5 6412
spec 5714 6412 5715
= 1 6415
refl 6412
law 11167
subst 11166 6412 5 6438 11168
mp 11164 11165 11169
mp 11150 11163 11170
= 11155 148
imp 11172 89
all 11173
imp 11174 89
imp 302 11175
imp 8100 11176
= 147 7273
imp 11178 89
all 11179
imp 11180 89
imp 108 11181
imp 5925 11182
all 11183
= 3806 112
imp 11185 89
all 11186
imp 11187 89
* 252 17
+ 11189 1
= 11190 148
imp 11191 89
all 11192
imp 11193 89
imp 108 11194
imp 11188 11195
all 11196
all 11197
spec 157 5 1104
spec 11198 5 11199
spec 11184 51 11200
spec 11177 1 11201
mp 4287 11202 4289
mp 302 11203 1104
mp 11146 11171 11204
intro 11205
gen 11206
gen 11207
mp 333 11141 11208
intro 11209
+ 9026 1
= 11211 9024
imp 11212 89
all 11213
imp 11214 89
= 7141 18
imp 11216 89
all 11217
imp 11218 89
imp 11219 5872
all 11220
spec 166 5 1104
spec 11221 1 11222
spec 164 51 11223
= 169 9024
imp 11225 89
all 11226
imp 11227 89
= 11211 168
imp 11229 89
all 11230
imp 11231 89
+ 7425 1
= 11233 356
imp 11234 89
all 11235
imp 11236 89
= 11233 5
imp 11238 89
all 11239
imp 11240 89
imp 2139 11241
imp 11237 11242
+ 6592 1
= 11244 17
imp 11245 89
all 11246
imp 11247 89
= 11244 5
imp 11249 89
all 11250
imp 11251 89
imp 108 11252
imp 11248 11253
all 11254
spec 125 9024 1104
spec 11255 6 11256
spec 11243 9056 11257
= 9024 6
imp 9028 11241
spec 110 9024 1104
spec 11260 6 11261
subst 10860 6 6580 9045 10862
subst 9028 6580 6 11263 9025
mp 11259 11262 11264
mp 11232 11258 11265
= 7 9024
imp 11267 89
all 11268
imp 11269 89
= 722 168
imp 11271 89
all 11272
imp 11273 89
imp 186 2139
imp 11274 11275
spec 2152 193 2153
spec 11276 9056 11277
mp 173 11278 1104
= 193 9056
imp 9055 186
spec 110 193 1104
spec 11281 9056 11282
subst 9059 9056 289 9058 9073
subst 9055 289 9056 11284 9075
mp 11280 11283 11285
mp 11270 11279 11286
mp 11228 11266 11287
mp 11215 11224 11288
intro 11289
gen 11290
gen 11291
mp 326 11210 11292
intro 11293
= 6922 406
imp 11295 89
all 11296
imp 11297 89
* 112 64
= 11299 69
spec 11296 64 1104
* 127 7074
= 11302 1
* 311 5
* 7273 17
= 11305 2560
refl 11304
law 11307
subst 11306 311 17 1104 11308
= 1 11305
spec 7781 1 7782
spec 7308 5 11311
subst 11310 11304 11299 11312 11308
subst 11303 11304 69 11309 11313
mp 11300 11301 11314
intro 11315
mp 11298 1104 11316
intro 11317
gen 11318
mp 314 1104 11319
intro 11320
dne 11321
intro 11322
gen 11323
gen 11324
gen 11325
mp 323 11294 11326
intro 11327
+ 8584 1
= 11329 69
imp 11330 89
all 11331
imp 11332 89
= 289 8584
imp 11334 89
all 11335
imp 11336 89
= 11329 5
imp 11338 89
all 11339
imp 11340 89
imp 11341 302
imp 11337 11342
spec 10966 8584 10967
spec 11343 59 11344
= 51 8584
= 51 1
imp 11347 302
spec 110 51 1104
spec 11348 8584 11349
= 1 8584
refl 8584
law 11352
subst 11351 8584 51 8599 11353
mp 11346 11350 11354
mp 11337 11345 11355
= 11329 148
imp 11357 89
all 11358
imp 11359 89
imp 302 11360
imp 550 11361
= 5944 7273
imp 11363 89
all 11364
imp 11365 89
imp 108 11366
imp 417 11367
all 11368
spec 5959 5 5960
spec 11369 51 11370
spec 11362 1 11371
mp 298 11372 1104
mp 302 11373 1104
mp 11333 11356 11374
intro 11375
intro 11376
gen 11377
gen 11378
mp 310 11328 11379
intro 11380
imp 97 293
spec 175 0 1104
spec 11382 1 11383
mp 97 11384 8060
gen 11385
mp 294 11381 11386
intro 11387
= 51 225
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 223 11393
imp 11394 89
= 51 244
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 242 11400
imp 11401 89
s 7569
+ 11403 1
= 11404 258
imp 11405 89
all 11406
imp 11407 89
+ 263 7569
= 51 11409
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11408 11414
imp 11415 89
imp 11402 11416
imp 236 11417
all 11418
all 11419
imp 11395 89
imp 11420 11421
imp 11422 89
imp 11423 89
imp 11395 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
spec 285 51 1104
s 8584
= 217 11431
imp 11432 89
all 11433
imp 11434 89
* 1 11431
+ 11436 51
= 51 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 11435 11442
imp 11443 89
* 168 51
s 11445
= 7 11446
imp 11447 89
all 11448
imp 11449 89
* 1 11446
+ 11451 5
= 51 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11450 11457
imp 11458 89
s 1093
+ 11460 1
* 256 51
s 11462
= 11461 11463
imp 11464 89
all 11465
imp 11466 89
* 1 11463
+ 11468 1093
= 51 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11467 11474
imp 11475 89
imp 11459 11476
imp 236 11477
all 11478
all 11479
imp 11444 89
imp 11480 11481
imp 11482 89
imp 11483 89
imp 11444 11484
imp 11485 89
spec 11427 51 1104
+ 216 0
= 11488 11431
spec 11433 0 1104
= 11488 1
+ 51 51
= 1 11431
= 11431 1
= 1 11492
= 11492 1
+ 51 0
s 11497
= 11498 193
add0 51
law 11500
refl 11498
law 11502
subst 11499 11497 51 11501 11503
addS 51 0
law 11505
subst 11496 11498 216 11504 11506
refl 11492
law 11508
subst 11495 11492 216 11507 11509
= 11431 193
refl 11431
law 11512
subst 11511 8584 51 8599 11513
subst 11494 216 11492 11510 11514
subst 11493 11431 11492 11515 11513
+ 11492 0
add0 11492
law 11518
= 11488 9061
refl 11488
law 11521
subst 11520 216 11492 11510 11522
subst 11491 11517 11492 11519 11523
subst 11491 11492 11431 11516 11524
mp 11489 11490 11525
intro 11526
mp 11435 1104 11527
* 0 11431
+ 11529 51
= 51 11530
spec 11439 0 1104
= 1 11530
= 11530 1
+ 0 51
spec 3 51 1104
= 11530 9056
= 11529 1
* 0 11492
spec 49 11492 1104
= 11529 48
refl 11529
law 11542
subst 11541 11431 11492 11515 11543
subst 11538 11539 0 11540 11544
refl 11530
law 11546
subst 11537 11529 0 11545 11547
subst 11534 11535 51 11536 11548
subst 11533 11530 51 11549 11547
mp 11531 11532 11550
intro 11551
mp 11441 11528 11552
intro 11553
mp 11444 1104 11554
mp 11480 1104 4351
mp 11444 11556 11554
intro 11557
mp 11483 11555 11558
intro 11559
mp 11486 11487 11560
intro 11561
mp 11429 11430 11562
intro 11563
gen 11564
mp 288 11388 11565
intro 11566
spec 2152 1 2153
spec 8054 5 11568
spec 3196 1 3197
mp 108 11570 1104
mp 187 11571 1104
mp 186 11569 11572
mp 204 11573 1104
mp 4332 4333 11574
intro 11575
dne 11576
intro 11577
intro 11578
gen 11579
gen 11580
mp 215 11567 11581
intro 11582
mp 192 10590 1104
= 619 112
imp 11585 89
all 11586
imp 11587 89
spec 11586 1 1104
+ 618 5
= 11590 1
= 1 133
refl 135
law 11593
subst 11592 135 17 1104 11594
subst 1757 17 135 11595 1765
= 11590 128
+ 51 4088
+ 112 193
+ 127 6
= 1 11600
= 11600 1
+ 112 289
+ 127 6580
= 11604 1
+ 51 113
+ 51 3890
= 11607 289
spec 6816 1 6817
refl 11606
law 11610
subst 11608 113 4088 11609 11611
+ 127 289
+ 51 128
= 11613 11614
spec 6828 51 6829
spec 11615 1 11616
subst 11605 11606 11598 11612 11617
= 11600 128
refl 11599
law 11620
subst 11619 193 289 9075 11621
subst 11602 11603 11598 11618 11622
subst 11601 11599 11598 11623 11621
+ 7217 1
+ 6561 5
= 11626 1
+ 6561 1
= 11628 11614
spec 8459 112 8460
spec 11629 1 11630
subst 11627 11606 11598 11612 11631
= 11590 13
refl 722
law 11634
subst 11633 356 7217 7443 11635
subst 11591 11625 11598 11632 11636
subst 11591 11598 11599 11624 11637
subst 11597 193 5 9829 11638
subst 11591 135 17 11596 11639
mp 8049 11589 11640
intro 11641
mp 11588 1104 11642
intro 11643
gen 11644
mp 196 11584 11645
intro 11646
dne 11647
mp 8052 1104 11648
intro 11649
= 112 113
= 1 7429
refl 9031
law 11653
subst 11652 9031 17 9446 11654
subst 11651 0 1 10597 11655
subst 2436 25 5 1104 11656
mp 37 1104 11657
intro 11658
dne 11659
mp 8052 1104 11660
intro 11661
mp 192 11650 11662
intro 11663
dne 11664
mp 8052 1104 11665
intro 11666
gen 11667
mp 107 1104 11668
intro 11669
dne 11670
intro 11671
intro 11672
gen 11673
gen 11674
mp 211 11583 11675
intro 11676
imp 186 89
= 8 168
imp 11679 89
all 11680
imp 11681 89
imp 11678 11682
all 11683
imp 206 11684
all 11685
imp 97 89
imp 11687 10932
all 11688
ind 206
mp 97 1104 8060
intro 11691
dne 11692
intro 11693
gen 11694
mp 11689 11690 11695
= 25 356
imp 11697 89
all 11698
imp 11699 89
spec 175 1 1104
spec 174 17 11701
imp 10993 421
spec 11703 1 1104
= 619 6
imp 11705 89
all 11706
imp 11707 89
imp 692 11708
spec 175 17 1104
spec 11709 1 11710
mp 121 11711 1104
subst 2149 193 5 9829 11712
mp 8052 1104 11713
intro 11714
mp 345 11704 11715
mp 337 11702 11716
subst 10989 193 5 9829 11717
mp 11700 1104 11718
intro 11719
gen 11720
mp 196 11584 11721
intro 11722
dne 11723
mp 11682 1104 11724
intro 11725
spec 97 6 1104
subst 10915 0 1 10597 11727
mp 11682 1104 11728
intro 11729
mp 192 11726 11730
intro 11731
dne 11732
intro 11733
gen 11734
intro 11735
gen 11736
mp 11686 11696 11737
mp 207 11677 11738
intro 11739
= 193 0
imp 11741 89
= 6 193
imp 11743 89
all 11744
imp 11745 89
imp 11742 11746
imp 198 11747
all 11748
= 0 0
imp 11750 89
= 0 193
imp 11752 89
all 11753
imp 11754 89
imp 11751 11755
ind 198
refl 0
law 11758
mp 11750 1104 11759
intro 11760
dne 11761
intro 11762
mp 11756 11757 11763
= 193 193
spec 11744 1 1104
refl 193
law 11767
mp 11765 11766 11768
intro 11769
intro 11770
intro 11771
gen 11772
mp 11749 11764 11773
mp 199 11740 11774
intro 11775
mp 186 11569 1104
spec 110 1 1104
spec 109 5 11778
subst 3231 5 1 1104 3233
mp 1543 11779 11780
mp 204 11777 11781
mp 4332 4333 11782
intro 11783
intro 11784
gen 11785
gen 11786
mp 190 11776 11787
intro 11788
nz 1
law 11790
+ 5 193
= 11792 9029
+ 1 6
= 11794 9061
= 6 0
imp 11795 11796
+ 1 168
= 11798 13
= 168 5
imp 11799 11800
all 11801
spec 46 193 1104
spec 11802 0 11803
spec 11797 5 11804
+ 17 6
= 11806 1
= 1 9031
refl 9029
law 11809
subst 11808 9029 5 9035 11810
subst 9007 5 9029 11811 1104
+ 17 6580
= 11813 1
+ 17 289
= 11815 9017
spec 6670 51 6671
spec 11816 1 11817
subst 11814 7908 9004 9015 11818
= 11806 25
refl 11792
law 11821
subst 11820 193 289 9075 11822
subst 11807 7907 9004 11819 11823
subst 11807 9004 7 9050 11824
subst 11807 7 9029 11812 11825
mp 11793 11805 11826
mp 11741 11791 11827
mp 89 1104 11828
intro 11829
gen 11830
mp 179 1104 11831
intro 11832
dne 11833
intro 11834
gen 11835
mp 182 11789 11836
intro 11837
spec 11272 1 1104
+ 356 5
= 11840 193
= 1 135
refl 25
law 11843
subst 11842 25 5 1104 11844
subst 3231 5 25 11845 3233
= 11840 1
+ 51 42
s 25
s 135
= 1 11850
= 11850 1
+ 42 51
+ 5 112
+ 11854 51
= 11855 1
+ 1 9008
spec 7909 17 7911
+ 1 9026
+ 5 7425
= 11860 8
refl 11859
law 11862
subst 11861 9026 9008 9441 11863
+ 11854 1
= 11865 6668
spec 22 17 6361
spec 11866 51 11867
subst 11856 11859 11857 11864 11868
subst 11856 11857 11848 11858 11869
s 42
= 1 11855
+ 42 0
s 11873
+ 11854 0
s 11875
= 11876 193
add0 42
law 11878
refl 11874
law 11880
subst 11877 11873 42 11879 11881
addS 42 0
law 11883
subst 11856 11874 11871 11882 11884
refl 11853
law 11886
subst 11872 11853 11871 11885 11887
= 11850 193
spec 4089 1 4090
refl 11849
law 11891
subst 11889 25 42 11890 11892
subst 11852 11871 11853 11888 11893
subst 11852 11853 11848 11870 11894
subst 11851 11849 11848 11895 11892
+ 7217 5
= 11897 1
+ 51 135
= 11899 289
refl 9017
law 11901
subst 11900 25 42 11890 11902
= 11625 11606
spec 8459 17 8460
spec 11904 1 11905
subst 11898 9017 11848 11903 11906
= 11840 13
refl 169
law 11909
subst 11908 168 9008 9456 11910
subst 11847 9016 11848 11907 11911
subst 11847 11848 11849 11896 11912
subst 11841 25 5 11846 11913
mp 170 11839 11914
intro 11915
mp 11274 1104 11916
intro 11917
gen 11918
mp 107 1104 11919
intro 11920
dne 11921
intro 11922
gen 11923
gen 11924
mp 176 11838 11925
intro 11926
spec 130 1 1104
+ 113 5
= 11929 18
= 7141 113
= 3890 112
imp 11931 11932
= 3757 8
= 3756 5
imp 11934 11935
all 11936
spec 40 113 1104
spec 11937 17 11938
spec 11933 5 11939
+ 3890 17
= 11941 1
+ 1 11854
+ 133 5
= 1 11944
= 11944 1
+ 17 127
+ 11947 5
= 11948 1
+ 5 4088
spec 32 112 6686
+ 17 3890
= 11952 25
refl 6668
law 11954
subst 11953 113 4088 11609 11955
+ 11947 1
+ 17 128
= 11957 11958
spec 6318 112 6319
spec 11959 1 11960
subst 11949 6668 11950 11956 11961
subst 11949 11950 11943 11951 11962
= 11944 13
spec 6816 5 6817
refl 159
law 11966
subst 11964 135 11854 11965 11967
subst 11946 11865 11943 11963 11968
subst 11945 159 11943 11969 11967
+ 4088 5
+ 5 127
+ 11972 17
= 11973 1
+ 1 135
+ 5 133
= 11976 8
refl 11975
law 11978
subst 11977 135 11854 11965 11979
+ 11972 1
= 11981 6837
spec 22 112 6361
spec 11982 5 11983
subst 11974 11975 11943 11980 11984
= 11941 42
refl 11929
law 11987
subst 11986 113 4088 11609 11988
subst 11942 11971 11943 11985 11989
subst 11942 11943 159 11970 11990
subst 11942 159 18 1104 11991
mp 11930 11940 11992
mp 114 11928 11993
intro 11994
mp 132 1104 11995
intro 11996
gen 11997
mp 162 1104 11998
intro 11999
dne 12000
intro 12001
gen 12002
gen 12003
gen 12004
mp 167 11927 12005
intro 12006
* 252 112
+ 12008 1
= 12009 146
imp 12010 89
all 12011
imp 12012 89
* 569 127
+ 12014 1
= 12015 12008
imp 12016 89
all 12017
imp 12018 89
+ 1093 6922
+ 12008 12020
= 12021 146
spec 12017 12020 1104
+ 2716 64
+ 12014 12024
= 12025 1015
= 1 6205
refl 532
law 12028
subst 12027 532 127 1104 12029
subst 5135 127 532 12030 5137
* 6205 5
+ 2716 12032
+ 12014 12033
* 6205 1
= 12034 12035
= 1 3890
refl 113
law 12038
subst 12037 113 17 1104 12039
subst 1757 17 113 12040 1765
= 12034 1
+ 1093 854
+ 1614 12043
+ 64 12044
* 532 113
* 6205 3890
= 1 12047
= 12047 1
+ 5 252
* 12050 4088
+ 17 569
* 12052 11972
= 12053 1
+ 64 1093
+ 1614 854
+ 12055 12056
+ 7074 2716
+ 894 1112
+ 12058 12059
= 12060 1
+ 1093 12056
+ 64 12062
+ 2716 12059
+ 7074 12064
= 12065 7092
+ 2716 6288
+ 894 8444
= 12067 12068
spec 9500 1614 9501
spec 12069 854 12070
refl 12063
law 12072
subst 12066 12062 12044 12071 12073
+ 12058 1
+ 7074 8444
= 12075 12076
spec 7208 1093 7209
spec 12077 12056 12078
subst 12061 12063 12045 12074 12079
* 5 4088
* 252 4088
+ 12081 12082
* 17 11972
* 569 11972
+ 12084 12085
= 12086 1
+ 12055 12082
+ 12058 12085
= 12089 12075
= 12085 1
+ 6577 12008
+ 6896 12014
= 12093 1
+ 1614 12008
+ 894 12014
= 12096 6288
spec 6903 112 6904
refl 12095
law 12099
subst 12097 12008 854 12098 12100
+ 1 12014
= 12093 12102
refl 12092
law 12104
subst 12103 6577 1614 6905 12105
subst 12094 12095 12056 12101 12106
* 569 8
+ 6896 6902
= 12108 12109
* 576 8
* 576 5
+ 12112 9644
= 12111 12113
all 12114
spec 74 252 1104
spec 12115 1 12116
spec 12110 112 12117
subst 12091 12092 12056 12107 12118
refl 12088
law 12120
subst 12090 12082 12056 12119 12121
+ 1 12085
= 12086 12123
= 12084 1
+ 59 1093
+ 69 2716
= 12127 9320
refl 12126
law 12129
subst 12128 59 64 8504 12130
spec 6429 1 6430
spec 72 112 12132
subst 12125 12126 12055 12131 12133
refl 12083
law 12135
subst 12124 12081 12055 12134 12136
subst 12087 12088 12057 12122 12137
* 12052 1
+ 70 6902
= 12139 12140
* 135 1
+ 311 59
= 12142 12143
all 12144
spec 80 5 1104
spec 12145 252 12146
spec 12141 4088 12147
subst 12054 12083 12057 12138 12148
subst 12054 12057 12045 12080 12149
* 12050 113
* 12052 3890
= 12152 12139
refl 12151
law 12154
subst 12153 113 4088 11609 12155
* 1 3890
= 12047 12157
spec 6523 5 6524
refl 12046
law 12160
subst 12158 532 12050 12159 12161
subst 12049 12151 12051 12156 12162
subst 12049 12051 12045 12150 12163
subst 12048 12046 12045 12164 12161
+ 1614 1093
+ 64 12166
+ 854 12167
+ 894 2716
+ 7074 12169
+ 1112 12170
= 12171 1
+ 854 12166
+ 64 12173
+ 1112 12169
+ 7074 12175
= 12176 7092
= 12175 1
+ 854 1093
+ 1614 12179
+ 1112 2716
+ 894 12181
= 12182 6288
+ 1112 1
+ 1 1112
= 12184 12185
spec 15 854 1104
spec 12186 1093 12187
refl 12180
law 12189
subst 12183 12179 12043 12188 12190
+ 1112 6288
+ 894 12184
= 12192 12193
+ 2651 8
+ 2651 1
+ 5 12196
= 12195 12197
all 12198
spec 34 854 1104
spec 12199 1614 12200
spec 12194 1093 12201
subst 12178 12180 12044 12191 12202
refl 12174
law 12204
subst 12177 12173 12044 12203 12205
+ 1112 7092
+ 7074 12184
= 12207 12208
spec 12199 64 12200
spec 12209 12166 12210
subst 12172 12174 12045 12206 12211
* 532 1
+ 1093 12213
+ 854 12214
+ 1112 12033
= 12216 12184
= 12033 1
+ 64 1614
+ 1093 12219
+ 7074 894
+ 2716 12221
= 12222 1
+ 1093 1614
+ 64 12224
+ 2716 894
+ 7074 12226
= 12227 7092
spec 9321 1614 9322
refl 12225
law 12230
subst 12228 12224 12166 12229 12231
+ 2716 7092
= 12233 12076
spec 9500 64 9501
spec 12234 1614 12235
subst 12223 12225 12167 12232 12236
= 12033 8444
= 12032 1
* 12050 1
* 12052 5
= 12241 1
+ 59 6577
+ 69 6896
= 12244 1
+ 64 6577
+ 7074 6896
= 12247 7092
refl 12246
law 12249
subst 12248 6577 1614 6905 12250
= 12244 6909
refl 12243
law 12253
subst 12252 59 64 8504 12254
subst 12245 12246 12219 12251 12255
spec 12141 1 12147
subst 12242 12243 12219 12256 12257
= 12032 64
refl 12213
law 12260
subst 12259 532 12050 12159 12261
subst 12239 12240 12219 12258 12262
refl 12214
law 12264
subst 12238 12213 12219 12263 12265
subst 12218 12220 12167 12237 12266
refl 12215
law 12268
subst 12217 12214 12167 12267 12269
+ 1 12033
= 12034 12271
+ 12008 12214
refl 12273
law 12274
subst 12272 12008 854 12098 12275
subst 12042 12215 12168 12270 12276
subst 12042 12168 12045 12212 12277
subst 12042 12045 12046 12165 12278
subst 12036 113 17 12041 12279
subst 12026 532 127 12031 12280
mp 12022 12023 12281
intro 12282
mp 12019 1104 12283
intro 12284
gen 12285
mp 116 1104 12286
intro 12287
dne 12288
mp 12013 1104 12289
intro 12290
gen 12291
mp 131 1104 12292
intro 12293
dne 12294
intro 12295
intro 12296
gen 12297
gen 12298
gen 12299
gen 12300
mp 158 12007 12301
intro 12302
+ 252 112
+ 12304 1
= 12305 133
imp 12306 89
all 12307
imp 12308 89
+ 569 127
+ 12310 1
= 12311 12304
imp 12312 89
all 12313
imp 12314 89
+ 12304 8
= 12316 133
spec 12313 8 1104
+ 12310 18
= 12319 4088
+ 6205 1
= 12319 12321
= 12319 1
+ 112 252
+ 5 12324
+ 1 12325
+ 532 113
+ 6205 3890
= 1 12328
= 12328 1
+ 12050 4088
+ 12052 11972
= 12332 1
+ 1 12324
+ 5 12334
spec 32 12324 6686
+ 252 4088
+ 5 12337
+ 569 11972
+ 17 12339
= 12340 25
= 12339 1
+ 1 12304
+ 5 12310
= 12344 8
spec 6523 112 6524
refl 12343
law 12347
subst 12345 12304 12324 12346 12348
+ 569 8
+ 5 3818
= 12350 12351
+ 576 8
+ 5 2122
= 12353 12354
all 12355
spec 34 252 1104
spec 12356 1 12357
spec 12352 112 12358
subst 12342 12343 12334 12349 12359
refl 12338
law 12361
subst 12341 12337 12334 12360 12362
+ 12052 1
+ 17 3818
= 12364 12365
spec 6318 252 6319
spec 12366 4088 12367
subst 12333 12338 12335 12363 12368
subst 12333 12335 12326 12336 12369
+ 12050 113
+ 12052 3890
= 12372 12364
refl 12371
law 12374
subst 12373 113 4088 11609 12375
+ 1 3890
= 12328 12377
refl 12327
law 12379
subst 12378 532 12050 12159 12380
subst 12330 12371 12331 12376 12381
subst 12330 12331 12326 12370 12382
subst 12329 12327 12326 12383 12380
+ 12324 13
+ 127 569
+ 12386 6370
= 12387 1
+ 1 12050
+ 112 12389
+ 5 12052
+ 127 12391
= 12392 1
+ 112 12050
+ 1 12394
+ 127 12052
+ 5 12396
= 12397 8
+ 127 25
= 12399 11958
spec 6828 5 6829
spec 12400 252 12401
refl 12395
law 12403
subst 12398 12394 12325 12402 12404
spec 6838 12050 6839
subst 12393 12395 12326 12405 12406
+ 252 13
+ 112 12408
+ 569 6370
+ 127 12410
= 12411 128
= 12410 1
+ 1 532
+ 5 6205
= 12415 8
refl 12414
law 12417
subst 12416 532 12050 12159 12418
spec 12352 5 12358
subst 12413 12414 12389 12419 12420
refl 12409
law 12422
subst 12412 12408 12389 12421 12423
+ 12386 1
+ 127 3818
= 12425 12426
+ 532 1
= 12428 6825
all 12429
spec 23 112 1104
spec 12430 252 12431
spec 12427 13 12432
subst 12388 12409 12390 12424 12433
subst 12388 12390 12326 12407 12434
+ 12324 8
+ 12386 18
= 12437 12425
refl 12436
law 12439
subst 12438 8 13 6628 12440
+ 1 18
= 12319 12442
refl 12316
law 12444
subst 12443 12304 12324 12346 12445
subst 12323 12436 12385 12441 12446
subst 12323 12385 12326 12435 12447
subst 12323 12326 12327 12384 12448
subst 12322 113 17 12041 12449
subst 12320 532 127 12031 12450
mp 12317 12318 12451
intro 12452
mp 12315 1104 12453
intro 12454
gen 12455
mp 116 1104 12456
intro 12457
dne 12458
mp 12309 1104 12459
intro 12460
gen 12461
mp 131 1104 12462
intro 12463
dne 12464
intro 12465
intro 12466
gen 12467
gen 12468
gen 12469
gen 12470
mp 145 12303 12471
intro 12472
= 6836 17
spec 11186 8 1104
+ 252 18
= 12476 1
= 12476 13
= 1 3756
subst 12479 3890 112 1104 3897
refl 112
law 12481
subst 8247 112 3890 12480 12482
+ 1 11972
+ 3756 5
= 1 12485
= 12485 1
+ 4085 5
= 12488 1
+ 5 5168
spec 32 127 6686
+ 17 532
= 12492 25
spec 6593 1 6594
refl 6837
law 12495
subst 12493 128 5168 12494 12496
+ 4085 1
+ 17 3806
= 12498 12499
spec 6318 127 6319
spec 12500 1 12501
subst 12489 6837 12490 12497 12502
subst 12489 12490 12484 12491 12503
= 12485 13
spec 6593 5 6594
refl 7141
law 12507
subst 12505 3890 11972 12506 12508
subst 12487 11981 12484 12504 12509
subst 12486 7141 12484 12510 12508
+ 127 13
+ 252 6370
= 12513 1
+ 5 3756
= 12515 8
refl 12377
law 12517
subst 12516 3890 11972 12506 12518
all 12352
spec 34 127 1104
spec 12520 1 12521
spec 6827 5 12522
subst 12514 12377 12484 12519 12523
= 12476 3806
refl 6836
law 12526
subst 12525 8 13 6628 12527
subst 12477 12512 12484 12524 12528
subst 12477 12484 7141 12511 12529
subst 12478 3890 112 12483 12530
subst 12477 113 17 12041 12531
mp 12474 12475 12532
intro 12533
mp 11188 1104 12534
intro 12535
gen 12536
mp 116 1104 12537
intro 12538
dne 12539
mp 5872 1104 12540
intro 12541
gen 12542
mp 116 1104 12543
intro 12544
dne 12545
intro 12546
intro 12547
gen 12548
gen 12549
gen 12550
mp 126 12473 12551
intro 12552
= 9029 1
spec 106 0 1104
= 9031 1
subst 12556 5 1 1104 9035
mp 12554 12555 12557
intro 12558
intro 12559
gen 12560
gen 12561
mp 111 12553 12562
intro 12563
= 9056 193
spec 100 51 1104
= 1 6
subst 12567 193 289 9075 11768
subst 9060 289 193 12568 9058
mp 12565 12566 12569
intro 12570
gen 12571
mp 103 12564 12572
intro 12573
spec 95 1 1104
spec 3 1 1104
mp 3 12575 12576
intro 12577
gen 12578
mp 98 12574 12579
intro 12580
= 9061 1
spec 90 0 1104
mp 12582 12583 9065
intro 12584
gen 12585
mp 93 12581 12586
intro 12587
* 69 193
* 5 193
* 17 12590
= 12589 12591
imp 84 12592
all 12593
* 59 0
* 1 0
* 5 12596
= 12595 12597
ind 84
* 69 0
= 12600 1
* 5 0
* 17 0
= 12603 70
= 1 12602
mul0 1
law 12606
refl 12596
law 12608
subst 12605 12596 0 12607 12609
refl 12602
law 12611
subst 12604 0 12596 12610 12612
= 1 12603
mul0 5
law 12615
subst 12614 12602 0 12616 12612
subst 10591 12602 12597 12613 12617
mul0 59
law 12619
subst 12601 0 12597 12618 12620
mp 12598 12599 12621
* 406 6
= 12623 1
+ 82 69
* 406 5
+ 12626 406
= 12627 1
+ 83 69
+ 9751 406
= 12630 1
+ 59 5
* 17 12632
+ 69 17
* 112 12634
= 12635 311
* 17 6
= 1 12637
mulS 5 1
law 12639
refl 12590
law 12641
subst 12638 12590 12632 12640 12642
refl 12633
law 12644
subst 12636 12632 12590 12643 12645
= 1 12635
+ 69 1
* 112 12648
+ 9751 311
= 12649 12650
spec 7276 59 7277
spec 12651 5 12652
subst 12647 12633 12629 12653 12645
subst 12631 12633 12591 12646 12654
= 12627 8809
refl 12625
law 12657
subst 12656 82 83 1104 12658
subst 12628 12629 12591 12655 12659
mulS 69 1
law 12661
subst 12624 12625 12591 12660 12662
intro 12663
gen 12664
mp 12594 12622 12665
gen 12666
gen 12667
mp 87 12588 12668
intro 12669
+ 112 17
* 12671 5
= 12672 1
* 1 18
* 5 12671
= 12675 1
+ 2560 64
+ 1093 7074
= 12678 1
+ 70 64
+ 148 7074
+ 148 1
= 12681 12682
spec 66 1 1104
spec 65 5 12684
refl 12680
law 12686
subst 12683 64 59 12685 12687
+ 1 7074
= 12678 12689
spec 65 17 12684
refl 12677
law 12692
subst 12690 2560 70 12691 12693
subst 12679 12680 77 12688 12694
* 5 113
+ 1093 59
= 12696 12697
spec 73 17 6466
spec 12698 5 12699
subst 12676 12677 77 12695 12700
* 12671 1
* 1 12671
= 12702 12703
spec 66 18 1104
spec 12704 1 12705
subst 12673 12674 77 12701 12706
gen 12707
gen 12708
gen 12709
mp 81 12670 12710
intro 12711
* 17 11792
* 17 193
+ 69 12714
= 12713 12715
imp 72 12716
all 12717
* 5 9061
+ 59 12602
= 12719 12720
ind 72
* 17 9029
= 12723 1
= 69 1
+ 59 0
+ 69 0
= 12727 12648
refl 12726
law 12729
subst 12728 0 12602 12617 12730
= 1 12727
add0 59
law 12733
subst 12732 12726 59 12734 12730
subst 12725 12726 12720 12731 12735
= 12723 70
refl 12719
law 12738
subst 12737 9061 1 9065 12739
subst 12724 59 12720 12736 12740
mp 12721 12722 12741
* 112 11806
= 12743 1
* 17 9
s 18
* 112 12746
= 12747 1
+ 68 17
* 112 18
+ 12750 112
= 12751 1
+ 71 17
+ 406 148
+ 12754 112
= 12755 1
+ 70 17
+ 69 12757
+ 148 112
+ 406 12759
+ 406 1
= 12760 12761
* 112 6
= 1 12763
mulS 17 1
law 12765
refl 12714
law 12767
subst 12764 12714 12757 12766 12768
refl 12758
law 12770
subst 12762 12757 12714 12769 12771
+ 12754 1
+ 406 12682
= 12773 12774
+ 7046 5
+ 12776 1
+ 7046 8
= 12777 12778
all 12779
spec 23 69 1104
spec 12780 70 12781
spec 12775 17 12782
subst 12756 12758 12715 12772 12783
= 12751 4088
refl 12749
law 12786
subst 12785 68 71 1104 12787
subst 12752 12753 12715 12784 12788
mulS 17 8
law 12790
subst 12748 12749 12715 12789 12791
= 12743 311
addS 5 1
law 12794
refl 12713
law 12796
subst 12793 11792 9 12795 12797
subst 12744 12745 12715 12792 12798
intro 12799
gen 12800
mp 12718 12742 12801
gen 12802
gen 12803
mp 75 12712 12804
intro 12805
= 12590 10617
imp 65 12807
all 12808
= 12596 48
ind 65
= 12602 1
* 0 5
= 1 12813
spec 49 1 1104
refl 48
law 12816
subst 12814 48 0 12815 12817
subst 12812 0 48 12818 12607
mp 12810 12811 12819
= 12637 1
= 12634 1
+ 64 5
* 6 17
= 1 12824
spec 62 1 1104
spec 61 5 12826
refl 10617
law 12828
subst 12825 10617 12823 12827 12829
= 12634 42
refl 12632
law 12832
subst 12831 59 64 1104 12833
subst 12822 12823 10617 12830 12834
subst 12821 12632 10617 12835 12640
intro 12836
gen 12837
mp 12809 12820 12838
gen 12839
mp 67 12806 12840
intro 12841
* 6 193
+ 12590 193
= 12843 12844
imp 61 12845
all 12846
+ 12596 0
= 10741 12848
ind 61
= 10745 1
+ 12602 0
= 1 12852
add0 12596
law 12854
refl 12848
law 12856
subst 12853 12848 12596 12855 12857
subst 10591 12596 12848 12858 12610
subst 12851 0 12848 12859 10749
mp 12849 12850 12860
* 168 6
= 12862 1
+ 9285 168
= 12864 1
+ 60 6
+ 69 5
+ 12867 168
= 12868 1
+ 60 5
s 12870
+ 12867 17
s 12872
= 12873 1
+ 12632 1
s 12875
+ 12634 5
s 12877
= 12878 1
+ 12632 193
+ 12634 6
= 12881 11794
refl 12880
law 12883
subst 12882 12632 12590 12643 12884
= 1 12881
addS 12632 1
law 12887
subst 12886 12880 12876 12888 12884
subst 12879 12880 12844 12885 12889
= 12873 193
+ 12867 1
+ 12648 5
= 12892 12893
+ 502 1
+ 12761 5
= 12895 12896
all 12897
spec 29 59 1104
spec 12898 1 12899
spec 12894 5 12900
refl 12871
law 12902
subst 12891 12870 12875 12901 12903
subst 12874 12876 12844 12890 12904
addS 60 5
law 12906
subst 12869 12871 12844 12905 12907
= 12864 11798
subst 12909 58 60 1104 10869
subst 12865 12866 12844 12908 12910
mulS 6 1
law 12912
subst 12863 10867 12844 12911 12913
intro 12914
gen 12915
mp 12847 12861 12916
gen 12917
mp 63 12842 12918
intro 12919
* 51 193
= 12921 193
imp 56 12922
all 12923
* 51 0
= 12925 0
ind 56
mul0 51
law 12928
mp 12926 12927 12929
* 51 6
= 12931 1
+ 55 51
+ 218 51
= 12934 1
+ 55 0
s 12936
+ 218 0
s 12938
= 12939 1
s 55
= 219 193
refl 12941
law 12943
subst 12942 55 1 1104 12944
= 12939 193
add0 55
law 12947
refl 12937
law 12949
subst 12946 12936 55 12948 12950
subst 12940 12941 193 12945 12951
addS 55 0
law 12953
subst 12935 12937 193 12952 12954
mulS 51 1
law 12956
subst 12932 12933 193 12955 12957
intro 12958
gen 12959
mp 12924 12930 12960
mp 57 12920 12961
intro 12962
= 6412 1
+ 12596 1
+ 12602 5
= 12966 1
= 12966 13
refl 12965
law 12969
subst 12968 12596 0 12607 12970
subst 12967 2 1 12576 12971
mulS 1 0
law 12973
subst 12964 12965 1 12972 12974
gen 12975
mp 54 12963 12976
intro 12977
* 0 193
= 12979 0
imp 49 12980
all 12981
* 0 0
= 12983 0
ind 49
mul0 0
law 12986
mp 12984 12985 12987
* 0 6
= 12989 1
+ 48 0
+ 12813 0
= 12992 1
add0 48
law 12994
subst 12993 48 0 1104 12995
mulS 0 1
law 12997
subst 12990 12991 0 12996 12998
intro 12999
gen 13000
mp 12982 12988 13001
mp 50 12978 13002
intro 13003
= 113 25
imp 13005 1753
= 128 8
= 127 5
imp 13007 13008
all 13009
spec 40 17 1104
spec 13010 5 13011
spec 13006 1 13012
= 135 1
= 11854 1
spec 14 5 9057
subst 13015 13 8 13016 1104
subst 13014 42 8 13017 11890
mp 36 13013 13018
intro 13019
gen 13020
gen 13021
gen 13022
mp 47 13004 13023
intro 13024
+ 17 193
= 13026 11792
imp 13027 37
imp 38 13028
all 13029
= 9029 9061
imp 13031 104
ind 38
subst 12556 9061 1 9065 1104
subst 1542 9029 1 13034 11811
intro 13035
mp 13032 13033 13036
= 11849 9
inj 25 8
law 13039
+ 112 6
= 13041 1
subst 13042 11792 9 12795 1104
= 1 13041
addS 17 1
law 13045
refl 13026
law 13047
subst 13044 13026 11849 13046 13048
subst 11852 13026 9 13043 13049
mp 13038 13040 13050
mp 36 1104 13051
intro 13052
intro 13053
gen 13054
mp 13030 13037 13055
gen 13056
gen 13057
mp 41 13025 13058
intro 13059
+ 112 18
= 13061 1
+ 12671 5
= 13063 1
+ 6370 1
+ 17 112
+ 13066 1
= 13067 7119
spec 6318 17 6319
spec 13068 1 13069
= 13063 13
spec 4089 5 4090
refl 19
law 13073
subst 13071 18 6370 13072 13074
subst 13064 13065 31 13070 13075
= 1 13063
+ 12671 1
= 13078 7118
spec 7143 5 7144
spec 13079 1 13080
subst 13077 19 20 13081 13074
subst 13062 19 31 13076 13082
gen 13083
gen 13084
gen 13085
mp 35 13060 13086
intro 13087
+ 17 13
+ 135 17
= 1 13090
spec 7143 1 7144
spec 6317 5 13092
refl 26
law 13094
subst 13091 26 13089 13093 13095
= 13061 113
refl 20
law 13098
subst 13097 8 13 6628 13099
subst 13062 13089 26 13096 13100
subst 13064 20 26 13101 13081
gen 13102
gen 13103
gen 13104
mp 30 13088 13105
intro 13106
+ 18 193
+ 17 11792
= 13108 13109
imp 21 13110
all 13111
+ 8 0
+ 5 9061
= 13113 13114
ind 21
+ 18 0
= 13117 1
= 18 25
= 1 9029
refl 9061
law 13121
subst 13120 9061 1 9065 13122
refl 8
law 13124
subst 13119 1 9061 13123 13125
add0 8
law 13127
subst 13118 8 13114 13126 13128
mp 13115 13116 13129
+ 12671 6
= 13131 1
s 19
s 13063
= 13134 1
s 20
s 13061
= 13137 1
+ 17 9
+ 112 12746
= 13140 113
= 1 11806
subst 13142 11792 9 12795 11822
refl 13139
law 13144
subst 13141 9 11792 13143 13145
= 1 13140
addS 17 8
law 13148
subst 13147 13139 13136 13149 13145
subst 13138 13139 13109 13146 13150
= 13134 193
refl 13133
law 13153
subst 13152 19 20 1104 13154
subst 13135 13136 13109 13151 13155
addS 18 1
law 13157
subst 13132 13133 13109 13156 13158
intro 13159
gen 13160
mp 13112 13130 13161
gen 13162
gen 13163
mp 24 13107 13164
intro 13165
= 11792 8999
imp 14 13167
all 13168
= 9061 2
ind 14
+ 0 5
= 1 13172
refl 2
law 13174
subst 13173 2 1 12576 13175
subst 12554 1 2 13176 9065
mp 13170 13171 13177
= 12746 1
s 13
= 1 9002
spec 11 1 1104
spec 10 5 13182
subst 13181 8999 13180 13183 9077
= 12746 193
refl 9
law 13186
subst 13185 8 13 1104 13187
subst 13179 13180 8999 13184 13188
subst 11807 9 8999 13189 12795
intro 13190
gen 13191
mp 13169 13178 13192
gen 13193
mp 16 13166 13194
intro 13195
+ 6 193
s 11792
= 13197 13198
imp 10 13199
all 13200
+ 193 0
= 13202 9062
ind 10
+ 6 0
= 13205 1
subst 11743 1 9061 13123 11768
add0 193
law 13208
subst 13206 193 9062 13207 13209
mp 13203 13204 13210
+ 168 6
= 13212 1
s 7
s 9005
= 13215 1
s 9
s 12746
= 13218 193
refl 13217
law 13220
subst 13219 9 11792 13143 13221
= 13215 193
refl 13214
law 13224
subst 13223 7 9 1104 13225
subst 13216 13217 13198 13222 13226
addS 6 1
law 13228
subst 13213 13214 13198 13227 13229
intro 13230
gen 13231
mp 13201 13211 13232
gen 13233
mp 12 13196 13234
intro 13235
+ 0 193
= 13237 193
imp 3 13238
all 13239
+ 0 0
= 13241 0
ind 3
add0 0
law 13244
mp 13242 13243 13245
+ 0 6
= 13247 1
s 2
s 13172
= 13250 193
refl 13249
law 13252
subst 13251 2 1 1104 13253
addS 0 1
law 13255
subst 13248 13249 193 13254 13256
intro 13257
gen 13258
mp 13240 13246 13259
mp 4 13236 13260"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n2 * n0)))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (n3 = (n2 * n0)))))))))) :=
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
