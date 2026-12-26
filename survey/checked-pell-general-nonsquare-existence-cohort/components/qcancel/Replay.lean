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
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
= 0 3
bot
imp 5 6
= 1 3
imp 7 8
imp 4 9
all 10
all 11
v n3
v n2
* 13 14
= 15 3
s 3
+ 17 1
v n4
+ 19 13
= 18 20
imp 21 6
all 22
imp 23 6
* 13 0
* 14 3
+ 25 26
* 14 1
* 13 3
+ 28 29
+ 27 30
* 14 0
+ 32 29
* 13 1
+ 34 26
+ 33 35
= 31 36
= 0 1
imp 37 38
imp 24 39
imp 16 40
all 41
all 42
all 43
all 44
imp 12 45"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
s 17
+ 108 1
= 109 6
imp 110 80
all 111
imp 112 80
imp 89 113
all 114
all 115
= 7 5
imp 117 80
all 118
imp 119 80
imp 120 80
all 121
= 109 5
imp 123 80
all 124
imp 125 80
imp 85 80
imp 126 127
all 128
all 129
= 1 0
imp 131 80
s 1
= 5 133
imp 134 80
all 135
imp 136 80
imp 132 137
all 138
imp 89 80
= 8 17
imp 141 80
all 142
imp 143 80
imp 140 144
all 145
all 146
= 8 0
imp 148 131
all 149
all 150
* 17 133
* 5 133
= 152 153
imp 154 37
imp 98 155
all 156
all 157
all 158
all 155
all 160
all 161
= 56 0
= 5 0
imp 164 80
imp 165 131
imp 163 166
all 167
all 168
imp 169 169
* 93 5
+ 171 67
* 93 1
+ 66 173
= 172 174
= 93 0
imp 176 80
hyp
v n4
= 179 133
imp 180 80
all 181
spec 138 93 178
+ 93 17
= 184 0
= 0 184
+ 51 1
+ 179 93
= 187 188
imp 189 80
all 190
imp 191 80
= 187 5
imp 193 80
all 194
imp 195 80
= 0 1
imp 197 80
imp 196 198
spec 129 0 178
spec 199 184 200
mp 192 201 178
= 1 188
refl 184
law 204
subst 203 184 0 178 205
mp 186 202 206
intro 207
+ 179 1
= 209 0
= 1 93
* 93 17
= 212 0
* 179 1
= 214 0
= 179 0
imp 216 80
imp 217 131
imp 215 218
mp 169 178 178
spec 168 93 220
spec 219 17 221
mp 213 222 178
mp 177 223 178
refl 17
law 225
subst 211 17 0 224 226
+ 1 0
= 228 0
= 1 179
refl 93
law 231
subst 230 93 0 178 232
add0 0
law 234
subst 229 0 93 233 235
subst 210 0 17 227 236
mp 185 208 237
intro 238
mp 177 183 239
* 93 133
= 241 152
= 93 17
imp 242 243
* 179 133
= 245 153
= 179 5
imp 246 247
all 248
spec 161 17 178
spec 249 5 250
spec 244 1 251
= 173 67
v n5
* 93 254
= 255 1
* 179 17
+ 257 171
* 5 179
* 254 93
+ 260 257
= 261 1
* 179 5
+ 212 263
* 1 93
* 254 17
+ 265 266
* 17 254
= 267 268
* 179 93
= 270 0
* 254 1
= 272 0
= 254 0
imp 274 80
imp 275 131
imp 273 276
spec 168 179 220
spec 277 93 278
mp 271 279 178
mp 217 280 178
subst 230 93 0 281 232
* 0 93
+ 283 266
= 284 1
+ 0 259
spec 3 259 178
+ 0 263
+ 0 266
= 289 2
* 1 254
= 272 291
spec 63 179 178
spec 292 5 293
refl 288
law 295
subst 290 263 259 294 296
+ 1 266
= 284 298
* 0 17
spec 49 17 178
+ 300 263
refl 302
law 303
subst 299 300 0 301 304
subst 285 288 286 297 305
subst 285 286 259 287 306
subst 269 0 93 282 307
subst 262 264 259 308 178
* 1 17
+ 260 310
= 255 311
+ 260 300
= 1 313
* 0 5
+ 257 315
* 17 179
= 313 1
+ 317 0
add0 317
law 320
+ 317 315
+ 255 300
+ 255 1
= 323 324
spec 49 5 178
refl 322
law 327
subst 325 315 0 326 328
+ 1 300
= 313 330
spec 292 17 293
refl 316
law 333
subst 331 257 317 332 334
subst 318 322 319 329 335
subst 318 319 317 321 336
subst 314 316 317 337 334
subst 312 0 93 282 338
subst 256 258 259 309 339
subst 253 179 133 178 340
mp 154 252 341
mp 37 178 342
intro 343
gen 344
mp 182 240 345
intro 346
dne 347
mp 85 178 348
intro 349
= 93 133
imp 351 80
all 352
= 17 0
imp 354 80
spec 138 17 178
+ 1 93
= 357 0
= 2 0
subst 211 17 0 178 226
subst 359 0 17 360 235
subst 358 0 93 233 361
mp 185 208 362
intro 363
mp 355 356 364
* 93 179
= 366 1
* 5 93
+ 270 266
= 369 1
+ 265 257
= 371 317
= 1 254
refl 179
law 374
subst 373 179 0 178 375
+ 283 257
= 377 1
+ 0 368
spec 3 368 178
+ 0 171
+ 0 257
= 382 2
* 1 179
= 214 384
spec 63 93 178
spec 385 5 386
refl 381
law 388
subst 383 171 368 387 389
+ 1 257
= 377 391
+ 300 171
refl 393
law 394
subst 392 300 0 301 395
subst 378 381 379 390 396
subst 378 379 368 380 397
subst 372 0 179 376 398
= 1 261
refl 258
law 401
subst 400 258 264 178 402
subst 370 258 368 399 403
+ 270 310
= 366 405
+ 270 300
= 1 407
+ 212 315
* 17 93
= 407 1
+ 410 0
add0 410
law 413
+ 410 315
+ 366 300
+ 366 1
= 416 417
refl 415
law 419
subst 418 315 0 326 420
= 407 330
spec 385 17 386
refl 409
law 424
subst 422 212 410 423 425
subst 411 415 412 421 426
subst 411 412 410 414 427
subst 408 409 410 428 425
subst 406 0 179 376 429
subst 367 264 368 404 430
subst 253 93 133 178 431
mp 154 252 432
mp 37 178 433
intro 434
gen 435
mp 353 365 436
intro 437
dne 438
mp 85 178 439
intro 440
mp 177 350 441
intro 442
dne 443
intro 444
= 258 1
* 17 0
+ 171 447
* 93 0
+ 67 449
+ 448 450
+ 257 449
* 179 0
+ 171 453
+ 452 454
= 455 1
+ 66 449
+ 173 447
+ 457 458
+ 212 453
+ 263 449
+ 460 461
= 462 1
* 5 17
+ 265 464
= 1 264
= 264 1
+ 464 265
+ 410 1
+ 1 410
= 469 470
spec 15 464 178
spec 471 265 472
+ 464 173
+ 410 263
= 475 469
spec 385 1 386
refl 474
law 478
subst 476 173 265 477 479
+ 1 263
= 264 481
= 173 265
spec 63 17 178
spec 483 5 484
refl 174
law 486
subst 482 66 464 485 487
subst 467 474 468 480 488
subst 467 468 465 473 489
subst 466 174 465 490 487
+ 464 458
+ 410 461
= 493 469
= 461 1
+ 265 0
add0 265
law 497
+ 265 447
+ 259 449
+ 259 1
= 500 501
mul0 17
law 503
refl 499
law 505
subst 502 447 0 504 506
+ 1 449
= 461 508
refl 458
law 510
subst 509 173 265 477 511
subst 495 499 496 507 512
subst 495 496 265 498 513
refl 492
law 515
subst 494 458 265 514 516
+ 1 461
= 462 518
= 460 1
+ 464 0
add0 464
law 522
+ 464 449
+ 410 453
= 525 469
mul0 93
law 527
refl 524
law 529
subst 526 449 0 528 530
+ 1 453
= 460 532
refl 457
law 534
subst 533 66 464 485 535
subst 520 524 521 531 536
subst 520 521 464 523 537
refl 459
law 539
subst 519 457 464 538 540
subst 463 492 468 517 541
subst 463 468 465 473 542
subst 463 465 174 491 543
subst 456 459 174 544 178
+ 310 368
= 1 455
+ 368 310
+ 317 1
+ 1 317
= 549 550
spec 15 368 178
spec 551 310 552
+ 368 450
+ 317 454
= 555 549
= 454 1
+ 310 0
add0 310
law 559
+ 310 449
+ 368 453
+ 368 1
= 562 563
refl 561
law 565
subst 564 449 0 528 566
= 454 532
spec 483 1 484
refl 450
law 570
subst 568 67 310 569 571
subst 557 561 558 567 572
subst 557 558 310 560 573
refl 554
law 575
subst 556 450 310 574 576
+ 1 454
= 455 578
= 452 1
+ 368 0
add0 368
law 582
+ 368 447
+ 317 449
= 585 549
refl 584
law 587
subst 586 447 0 504 588
= 452 508
refl 448
law 591
subst 590 171 368 387 592
subst 580 584 581 589 593
subst 580 581 368 583 594
refl 451
law 596
subst 579 448 368 595 597
subst 456 554 548 577 598
subst 456 548 546 553 599
subst 547 451 546 600 597
+ 368 67
+ 317 171
= 603 549
refl 602
law 605
subst 604 67 310 569 606
+ 1 171
= 258 608
refl 172
law 610
subst 609 171 368 387 611
subst 446 602 548 607 612
subst 446 548 546 553 613
subst 446 546 451 601 614
subst 446 451 174 545 615
mp 175 445 616
intro 617
intro 618
intro 619
gen 620
gen 621
gen 622
gen 623
intro 624
intro 625
intro 178
mp 170 626 627
intro 628
imp 98 80
= 1 17
= 153 152
= 25 93
imp 633 80
all 634
imp 635 80
= 94 179
imp 637 80
all 638
imp 639 80
= 152 241
= 17 93
imp 641 642
imp 640 643
= 209 17
imp 645 80
all 646
imp 647 80
= 241 153
= 93 5
imp 649 650
imp 648 651
all 652
spec 158 5 178
spec 653 17 654
spec 644 1 655
= 209 5
imp 657 80
all 658
imp 659 80
imp 660 80
= 8 179
imp 662 80
all 663
imp 664 80
imp 661 665
spec 146 17 178
spec 666 5 667
mp 630 668 178
mp 636 656 669
* 93 6
= 1 671
refl 152
law 673
subst 672 152 153 178 674
mp 632 670 675
refl 5
law 677
subst 631 5 17 676 678
mp 37 178 679
intro 680
= 209 93
imp 682 80
all 683
imp 684 80
imp 685 244
+ 254 1
= 687 17
imp 688 80
all 689
imp 690 80
imp 691 248
all 692
spec 158 17 178
spec 693 5 694
spec 686 1 695
mp 98 696 178
mp 154 697 178
mp 37 178 698
intro 699
mp 630 681 700
intro 701
dne 702
intro 703
gen 704
gen 705
gen 706
mp 162 629 707
intro 708
* 1 6
= 710 0
= 179 1
= 179 209
= 1 5
refl 1
law 715
subst 714 1 0 178 716
+ 179 0
= 1 718
+ 93 0
add0 93
law 721
refl 720
law 723
subst 719 720 93 722 724
subst 713 0 1 717 725
subst 712 94 17 178 726
intro 727
+ 61 1
= 729 0
+ 464 1
= 731 0
imp 732 131
spec 150 61 178
spec 733 1 734
+ 464 5
= 736 1
* 5 108
= 1 738
mulS 1 5
law 740
refl 710
law 742
subst 739 710 729 741 743
subst 737 710 0 178 744
mp 730 735 745
mp 131 728 746
intro 747
+ 671 710
+ 671 0
= 749 750
+ 1 738
= 752 228
= 738 0
imp 753 754
s 93
* 17 756
+ 1 757
= 758 13
= 757 5
imp 759 760
all 761
spec 46 710 178
spec 762 0 763
spec 755 671 764
* 179 108
+ 766 738
= 767 1
* 94 6
+ 179 5
* 770 108
= 771 1
* 17 6
* 93 108
= 774 1
+ 766 0
= 1 776
add0 671
law 778
refl 750
law 780
subst 777 750 671 779 781
= 1 766
refl 671
law 784
subst 783 671 773 178 785
subst 775 671 750 782 786
* 1 108
= 771 788
refl 769
law 790
subst 789 94 17 178 791
subst 772 773 750 787 792
+ 368 93
+ 61 794
+ 1 795
= 1 771
+ 51 5
* 357 798
+ 5 179
+ 51 17
* 800 801
= 802 1
+ 1 61
+ 804 794
+ 5 464
+ 806 1
+ 5 731
= 807 808
spec 23 1 178
spec 22 61 810
spec 809 794 811
* 1 798
* 93 798
+ 813 814
* 5 801
* 179 801
+ 816 817
= 818 1
+ 804 814
+ 806 817
= 821 807
= 817 1
+ 93 368
+ 1 179
= 209 825
spec 15 93 178
spec 826 368 827
* 93 51
+ 829 171
* 179 51
+ 831 257
= 832 1
+ 93 171
+ 179 257
= 835 209
refl 834
law 837
subst 836 171 368 387 838
= 832 391
spec 53 93 178
refl 830
law 842
subst 840 829 93 841 843
subst 833 834 824 839 844
* 179 187
+ 831 214
= 846 847
* 254 8
* 254 5
+ 850 272
= 849 851
all 852
spec 71 93 178
spec 853 51 854
spec 848 5 855
subst 823 830 824 845 856
subst 823 824 794 828 857
refl 820
law 859
subst 822 814 794 858 860
+ 1 817
= 818 862
= 816 1
+ 52 61
* 5 51
+ 866 464
+ 1 464
= 867 868
spec 53 1 178
refl 865
law 871
subst 869 52 1 870 872
* 5 187
+ 866 56
= 874 875
spec 71 1 178
spec 70 51 877
spec 876 5 878
subst 864 865 804 873 879
refl 815
law 881
subst 863 813 804 880 882
subst 819 820 805 861 883
* 800 1
+ 56 214
= 885 886
spec 77 1 178
spec 76 93 888
spec 887 798 889
subst 803 815 805 884 890
subst 803 805 796 812 891
* 357 6
* 800 108
= 894 885
= 108 1
+ 5 51
= 25 42
spec 15 5 178
spec 898 51 899
+ 17 51
= 1 901
= 901 1
+ 5 0
s 904
+ 17 0
s 906
= 907 133
add0 5
law 909
refl 905
law 911
subst 908 904 5 910 912
addS 5 0
law 914
subst 903 905 6 913 915
refl 897
law 917
subst 902 897 6 916 918
subst 896 897 798 900 919
refl 893
law 921
subst 895 6 798 920 922
spec 826 1 827
subst 789 94 357 924 791
subst 772 893 799 923 925
subst 772 799 796 892 926
subst 797 769 796 927 791
+ 794 804
+ 317 179
+ 930 806
= 931 1
+ 61 93
+ 1 933
+ 368 934
+ 464 179
+ 5 936
+ 317 937
= 938 1
+ 368 933
+ 1 940
+ 317 936
+ 5 942
= 943 8
+ 317 731
+ 464 549
= 945 946
+ 255 8
+ 5 324
= 948 949
all 950
spec 34 368 178
spec 951 61 952
spec 947 93 953
refl 941
law 955
subst 944 940 795 954 956
+ 317 8
+ 5 549
= 958 959
spec 951 1 952
spec 960 933 961
subst 939 941 796 957 962
+ 93 804
+ 368 964
+ 179 806
+ 317 966
= 967 549
= 966 1
+ 93 61
+ 1 970
+ 179 464
+ 5 972
= 973 8
spec 826 61 827
refl 971
law 976
subst 974 970 933 975 977
+ 179 8
+ 5 209
= 979 980
+ 254 8
+ 5 687
= 982 983
all 984
spec 34 93 178
spec 985 1 986
spec 981 61 987
subst 969 971 934 978 988
refl 965
law 990
subst 968 964 934 989 991
+ 930 1
+ 317 209
= 993 994
+ 255 5
+ 996 1
= 997 948
all 998
spec 23 368 178
spec 999 93 1000
spec 995 804 1001
subst 932 965 935 992 1002
subst 932 935 796 963 1003
+ 794 710
+ 930 738
= 1006 993
= 738 1
= 738 56
subst 1009 6 798 920 743
subst 1008 813 804 880 1010
refl 1005
law 1012
subst 1007 710 804 1011 1013
= 767 752
= 766 1
= 766 214
subst 1017 6 798 920 785
subst 1016 814 794 858 1018
refl 749
law 1020
subst 1015 671 794 1019 1021
subst 768 1005 929 1014 1022
subst 768 929 796 1004 1023
subst 768 796 769 928 1024
subst 768 769 750 793 1025
mp 751 765 1026
mp 711 748 1027
mp 243 178 1028
intro 1029
gen 1030
mp 97 178 1031
intro 1032
dne 1033
intro 1034
intro 1035
gen 1036
gen 1037
gen 1038
mp 159 709 1039
intro 1040
+ 5 133
= 1042 0
= 133 0
imp 1043 1044
imp 149 1045
all 1046
= 0 0
imp 229 1048
ind 149
refl 0
law 1051
intro 1052
mp 1049 1050 1053
= 9 0
nz 8
law 1056
s 18
= 1058 1
+ 17 6
= 1 1060
addS 5 1
law 1062
refl 1042
law 1064
subst 1061 1042 9 1063 1065
subst 1059 1042 0 178 1066
mp 1055 1057 1067
intro 1068
dne 1069
intro 1070
intro 1071
gen 1072
mp 1047 1054 1073
gen 1074
mp 151 1041 1075
intro 1076
imp 126 80
= 8 108
imp 1079 80
all 1080
imp 1081 80
imp 1078 1082
all 1083
imp 146 1084
all 1085
imp 83 80
imp 148 80
all 1088
imp 1089 80
imp 1087 1090
all 1091
ind 146
spec 83 1 178
mp 83 178 1094
intro 1095
dne 1096
intro 1097
gen 1098
mp 1092 1093 1099
spec 138 1 178
mp 132 1101 178
= 25 756
imp 1103 80
all 1104
imp 1105 80
s 179
= 8 1107
imp 1108 80
all 1109
imp 1110 80
subst 631 5 133 178 678
= 8 93
imp 1113 80
all 1114
imp 1115 80
spec 115 1 178
spec 114 17 1117
imp 102 80
spec 666 1 178
+ 756 1
= 1121 17
imp 1122 80
all 1123
imp 1124 80
+ 1107 1
= 1126 5
imp 1127 80
all 1128
imp 1129 80
= 1126 6
imp 1131 80
all 1132
imp 1133 80
imp 660 1134
spec 115 17 178
spec 1135 1 1136
mp 102 1137 178
subst 1130 133 5 1112 1138
mp 1125 178 1139
intro 1140
mp 1119 1120 1141
mp 1116 1118 1142
subst 1111 133 5 1112 1143
mp 1106 178 1144
intro 1145
gen 1146
mp 136 1102 1147
intro 1148
dne 1149
mp 1082 178 1150
intro 1151
= 8 756
imp 1153 80
all 1154
imp 1155 80
spec 83 6 178
subst 1156 0 1 717 1157
mp 1082 178 1158
intro 1159
mp 132 1152 1160
intro 1161
dne 1162
intro 1163
gen 1164
intro 1165
gen 1166
mp 1086 1100 1167
mp 147 1077 1168
intro 1169
imp 1044 80
= 6 133
imp 1172 80
all 1173
imp 1174 80
imp 1171 1175
imp 138 1176
all 1177
imp 1048 80
= 0 133
imp 1180 80
all 1181
imp 1182 80
imp 1179 1183
ind 138
mp 1048 178 1052
intro 1186
dne 1187
intro 1188
mp 1184 1185 1189
= 133 133
spec 1173 1 178
refl 133
law 1193
mp 1191 1192 1194
intro 1195
intro 1196
intro 1197
gen 1198
mp 1178 1190 1199
mp 139 1170 1200
intro 1201
= 109 17
imp 1203 80
all 1204
imp 1205 80
spec 121 5 178
= 1121 5
imp 1208 80
all 1209
imp 1210 80
imp 89 1211
imp 1125 1212
= 1126 17
imp 1214 80
all 1215
imp 1216 80
imp 89 1130
imp 1217 1218
all 1219
spec 106 6 178
spec 1220 1 1221
spec 1213 5 1222
mp 126 1223 178
spec 91 1 178
spec 90 5 1225
subst 631 5 1 178 678
mp 714 1226 1227
mp 144 1224 1228
mp 1206 1207 1229
intro 1230
intro 1231
gen 1232
gen 1233
mp 130 1202 1234
intro 1235
nz 1
law 1237
= 1042 904
+ 1 6
= 1240 228
= 6 0
imp 1241 1242
+ 1 108
= 1244 13
= 108 5
imp 1245 1246
all 1247
spec 46 133 178
spec 1248 0 1249
spec 1243 5 1250
= 1060 1
+ 108 5
= 1253 1
= 1 906
refl 904
law 1256
subst 1255 904 5 910 1257
subst 1254 5 904 1258 178
+ 51 13
= 1 1253
+ 798 1
+ 801 5
= 1263 1
+ 51 8
+ 51 18
= 1266 187
spec 898 1 899
refl 1265
law 1269
subst 1267 8 13 1268 1270
+ 801 1
+ 51 25
= 1272 1273
= 1262 1265
all 1275
spec 23 51 178
spec 1276 5 1277
spec 1274 1 1278
subst 1264 1265 1260 1271 1279
= 1253 13
refl 7
law 1282
subst 1281 6 798 920 1283
subst 1254 1262 1260 1280 1284
subst 1261 7 1260 1285 1283
+ 5 187
+ 17 798
= 1288 1
+ 17 187
= 1290 1273
+ 93 8
+ 5 94
= 1292 1293
all 1294
spec 34 5 178
spec 1295 51 1296
spec 1291 1 1297
subst 1289 1265 1260 1271 1298
= 1060 25
= 6 1
+ 1 51
spec 15 1 178
spec 14 51 1303
= 1 897
= 897 1
s 228
= 905 133
add0 1
law 1309
refl 1307
law 1311
subst 1308 228 1 1310 1312
addS 1 0
law 1314
subst 1306 1307 133 1313 1315
refl 1302
law 1317
subst 1305 1302 133 1316 1318
subst 1301 1302 187 1304 1319
subst 1300 133 187 1320 1065
subst 1252 1287 1260 1299 1321
subst 1252 1260 7 1286 1322
subst 1252 7 904 1259 1323
mp 1239 1251 1324
mp 1044 1238 1325
mp 80 178 1326
intro 1327
gen 1328
mp 119 178 1329
intro 1330
dne 1331
intro 1332
gen 1333
mp 122 1236 1334
intro 1335
= 1121 108
imp 1337 80
all 1338
imp 1339 80
spec 1338 1 178
+ 756 5
= 1342 133
+ 93 5
= 1 1344
refl 25
law 1346
subst 1345 25 5 178 1347
subst 631 5 25 1348 678
= 1342 1
+ 51 42
s 25
s 1344
= 1 1353
= 1353 1
+ 42 51
+ 5 93
+ 1357 51
= 1358 1
+ 1 801
= 1287 1265
spec 34 1 178
spec 33 51 1362
spec 1361 17 1363
+ 1 901
+ 93 51
+ 5 1366
= 1367 8
= 94 357
spec 15 17 178
spec 1369 51 1370
refl 1365
law 1372
subst 1368 901 801 1371 1373
+ 1357 1
= 1375 1293
spec 22 17 810
spec 1376 51 1377
subst 1359 1365 1360 1374 1378
subst 1359 1360 1351 1364 1379
s 42
= 1 1358
+ 42 0
s 1383
+ 1357 0
s 1385
= 1386 133
add0 42
law 1388
refl 1384
law 1390
subst 1387 1383 42 1389 1391
addS 42 0
law 1393
subst 1359 1384 1381 1392 1394
refl 1356
law 1396
subst 1382 1356 1381 1395 1397
= 1353 133
spec 1369 1 1370
refl 1352
law 1401
subst 1399 25 42 1400 1402
subst 1355 1381 1356 1398 1403
subst 1355 1356 1351 1380 1404
subst 1354 1352 1351 1405 1402
+ 51 93
+ 1407 5
= 1408 1
+ 51 1344
= 1410 187
refl 1273
law 1412
subst 1411 25 42 1400 1413
+ 1407 1
+ 51 94
= 1415 1416
spec 1276 17 1277
spec 1417 1 1418
subst 1409 1273 1351 1414 1419
= 1342 13
= 756 1
= 1 1366
= 1366 1
s 720
= 1425 133
add0 17
law 1427
refl 907
law 1429
subst 1426 906 17 1428 1430
addS 17 0
law 1432
subst 1424 907 108 1431 1433
refl 901
law 1435
subst 1423 901 108 1434 1436
subst 1422 901 801 1371 1437
refl 109
law 1439
subst 1421 108 801 1438 1440
subst 1350 1272 1351 1420 1441
subst 1350 1351 1352 1406 1442
subst 1343 25 5 1349 1443
mp 110 1341 1444
intro 1445
mp 1340 178 1446
intro 1447
gen 1448
mp 88 178 1449
intro 1450
dne 1451
intro 1452
gen 1453
gen 1454
mp 116 1336 1455
intro 1456
= 687 93
imp 1458 80
all 1459
imp 1460 80
= 979 17
spec 1459 8 178
+ 254 18
= 1464 1
= 1 770
refl 94
law 1467
subst 1466 94 17 178 1468
subst 211 17 94 1469 226
= 1464 13
+ 254 17
= 1 1472
refl 770
law 1474
subst 1473 770 93 178 1475
subst 230 93 770 1476 232
+ 1 800
+ 770 1
+ 1472 5
= 1 1480
= 1480 1
+ 800 1
+ 17 254
+ 1484 5
= 1485 1
+ 5 825
spec 1295 1 1296
spec 32 179 1488
+ 254 5
+ 17 1490
= 1491 25
+ 1 254
= 687 1493
spec 15 179 178
spec 1494 1 1495
refl 980
law 1497
subst 1492 209 825 1496 1498
+ 1484 1
+ 17 687
= 1500 1501
+ 1344 1
= 1503 1292
all 1504
spec 23 5 178
spec 1505 179 1506
spec 1502 1 1507
subst 1486 980 1487 1499 1508
subst 1486 1487 1478 1489 1509
= 1480 13
spec 1494 5 1495
refl 1479
law 1513
subst 1511 770 800 1512 1514
subst 1482 1483 1478 1510 1515
subst 1481 1479 1478 1516 1514
+ 179 13
+ 5 17
+ 254 1519
= 1520 1
+ 1 770
+ 5 1472
= 1523 8
refl 1522
law 1525
subst 1524 770 800 1512 1526
v n6
+ 1528 8
+ 1528 1
+ 5 1530
= 1529 1531
all 1532
spec 34 179 178
spec 1533 1 1534
spec 984 5 1535
subst 1521 1522 1478 1527 1536
= 1464 687
refl 979
law 1539
subst 1538 8 13 1268 1540
subst 1465 1518 1478 1537 1541
subst 1465 1478 1479 1517 1542
subst 1471 770 93 1477 1543
subst 1465 94 17 1470 1544
mp 1462 1463 1545
intro 1546
mp 1461 178 1547
intro 1548
gen 1549
mp 97 178 1550
intro 1551
dne 1552
mp 648 178 1553
intro 1554
gen 1555
mp 97 178 1556
intro 1557
dne 1558
intro 1559
intro 1560
gen 1561
gen 1562
gen 1563
mp 107 1457 1564
intro 1565
= 904 1
spec 87 0 178
= 906 1
subst 1569 5 1 178 910
mp 1567 1568 1570
intro 1571
intro 1572
gen 1573
gen 1574
mp 92 1566 1575
intro 1576
spec 81 1 178
spec 3 1 178
mp 3 1578 1579
intro 1580
gen 1581
mp 84 1577 1582
intro 1583
* 184 5
= 1585 1
* 1 18
* 5 184
= 1588 1
+ 310 61
+ 368 464
= 1591 1
+ 67 61
+ 171 464
+ 171 1
= 1594 1595
spec 63 1 178
spec 62 5 1597
refl 1593
law 1599
subst 1596 61 56 1598 1600
= 1591 868
spec 62 17 1597
refl 1590
law 1604
subst 1602 310 67 1603 1605
subst 1592 1593 74 1601 1606
* 5 94
+ 368 56
= 1608 1609
spec 70 17 877
spec 1610 5 1611
subst 1589 1590 74 1607 1612
* 184 1
* 1 184
= 1614 1615
spec 63 18 178
spec 1616 1 1617
subst 1586 1587 74 1613 1618
gen 1619
gen 1620
gen 1621
mp 78 1584 1622
intro 1623
* 17 1042
+ 66 152
= 1625 1626
imp 69 1627
all 1628
* 5 228
* 5 0
+ 56 1631
= 1630 1632
ind 69
* 17 904
= 1635 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1639 1640
= 1 447
mul0 5
law 1643
refl 1631
law 1645
subst 1642 1631 0 1644 1646
refl 1638
law 1648
subst 1641 0 1631 1647 1649
= 1 1639
add0 56
law 1652
subst 1651 1638 56 1653 1649
subst 1637 1638 1632 1650 1654
= 1635 67
refl 1630
law 1657
subst 1656 228 1 1310 1658
subst 1636 56 1632 1655 1659
mp 1633 1634 1660
* 93 1060
= 1662 1
* 17 9
* 93 1058
= 1665 1
+ 65 17
* 93 18
+ 1668 93
= 1669 1
+ 68 17
+ 212 171
+ 1672 93
= 1673 1
+ 67 17
+ 66 1675
+ 171 93
+ 212 1677
+ 212 1
= 1678 1679
mulS 17 1
law 1681
subst 672 152 1675 1682 674
refl 1676
law 1684
subst 1680 1675 152 1683 1685
+ 1672 1
+ 212 1595
= 1687 1688
+ 270 5
+ 1690 1
+ 270 8
= 1691 1692
all 1693
spec 23 66 178
spec 1694 67 1695
spec 1689 17 1696
subst 1674 1676 1626 1686 1697
= 1669 357
refl 1667
law 1700
subst 1699 65 68 178 1701
subst 1670 1671 1626 1698 1702
mulS 17 8
law 1704
subst 1666 1667 1626 1703 1705
= 1662 173
refl 1625
law 1708
subst 1707 1042 9 1063 1709
subst 1663 1664 1626 1706 1710
intro 1711
gen 1712
mp 1629 1661 1713
gen 1714
gen 1715
mp 72 1624 1716
intro 1717
* 133 5
= 153 1719
imp 62 1720
all 1721
* 1 0
= 1723 48
ind 62
= 1631 1
= 1 315
spec 49 1 178
refl 48
law 1729
subst 1727 48 0 1728 1730
mul0 1
law 1732
subst 1726 0 48 1731 1733
mp 1724 1725 1734
= 773 1
+ 56 5
+ 66 17
= 1738 1
+ 61 5
* 6 17
= 1 1741
spec 59 1 178
spec 58 5 1743
refl 1719
law 1745
subst 1742 1719 1740 1744 1746
= 1738 42
refl 1737
law 1749
subst 1748 56 61 178 1750
subst 1739 1740 1719 1747 1751
mulS 5 1
law 1753
subst 1736 1737 1719 1752 1754
intro 1755
gen 1756
mp 1722 1735 1757
gen 1758
mp 64 1718 1759
intro 1760
* 6 133
+ 153 133
= 1762 1763
imp 58 1764
all 1765
* 133 0
+ 1723 0
= 1767 1768
ind 58
* 6 0
= 1771 1
+ 1631 0
= 1 1773
add0 1723
law 1775
refl 1768
law 1777
subst 1774 1768 1723 1776 1778
= 1 1631
refl 1723
law 1781
subst 1780 1723 0 1733 1782
subst 197 1723 1768 1779 1783
mul0 133
law 1785
subst 1772 0 1768 1784 1786
mp 1769 1770 1787
* 108 6
= 1789 1
+ 55 6
* 108 5
+ 1792 108
= 1793 1
+ 57 6
+ 66 5
+ 1796 108
= 1797 1
+ 57 5
s 1799
+ 1796 17
s 1801
= 1802 1
+ 1737 1
s 1804
+ 1738 5
s 1806
= 1807 1
+ 1737 133
+ 1738 6
= 1810 1240
= 1 773
refl 153
law 1813
subst 1812 153 1737 1754 1814
refl 1809
law 1816
subst 1811 1737 153 1815 1817
= 1 1810
addS 1737 1
law 1820
subst 1819 1809 1805 1821 1817
subst 1808 1809 1763 1818 1822
= 1802 133
+ 1796 1
+ 1640 5
= 1825 1826
+ 212 5
+ 1828 1
+ 1679 5
= 1829 1830
all 1831
spec 29 56 178
spec 1832 1 1833
spec 1827 5 1834
refl 1800
law 1836
subst 1824 1799 1804 1835 1837
subst 1803 1805 1763 1823 1838
addS 57 5
law 1840
subst 1798 1800 1763 1839 1841
= 1793 1244
refl 1791
law 1844
subst 1843 55 57 178 1845
subst 1794 1795 1763 1842 1846
mulS 6 1
law 1848
subst 1790 1791 1763 1847 1849
intro 1850
gen 1851
mp 1766 1788 1852
gen 1853
mp 60 1761 1854
intro 1855
= 866 1
+ 1723 1
+ 1631 5
= 1859 1
= 1859 13
refl 1858
law 1862
subst 1861 1723 0 1733 1863
subst 1860 2 1 1579 1864
mulS 1 0
law 1866
subst 1857 1858 1 1865 1867
gen 1868
mp 54 1856 1869
intro 1870
* 0 133
= 1872 0
imp 49 1873
all 1874
* 0 0
= 1876 0
ind 49
mul0 0
law 1879
mp 1877 1878 1880
* 0 6
= 1882 1
+ 48 0
+ 315 0
= 1885 1
add0 48
law 1887
subst 1886 48 0 178 1888
mulS 0 1
law 1890
subst 1883 1884 0 1889 1891
intro 1892
gen 1893
mp 1875 1881 1894
mp 50 1871 1895
intro 1896
= 94 25
imp 1898 243
= 209 8
imp 1900 247
all 1901
spec 40 17 178
spec 1902 5 1903
spec 1899 1 1904
= 1344 1
= 1357 1
spec 14 5 1303
subst 1907 13 8 1908 178
subst 1906 42 8 1909 1400
mp 36 1905 1910
intro 1911
gen 1912
gen 1913
gen 1914
mp 47 1897 1915
intro 1916
+ 17 133
= 1918 1042
imp 1919 37
imp 38 1920
all 1921
= 904 228
imp 1923 85
ind 38
= 17 1
subst 1569 228 1 1310 178
subst 1926 904 1 1927 1258
intro 1928
mp 1924 1925 1929
= 1352 9
inj 25 8
law 1932
+ 93 6
= 1934 1
subst 1935 1042 9 1063 178
= 1 1934
addS 17 1
law 1938
refl 1918
law 1940
subst 1937 1918 1352 1939 1941
subst 1355 1918 9 1936 1942
mp 1931 1933 1943
mp 36 178 1944
intro 1945
intro 1946
gen 1947
mp 1922 1930 1948
gen 1949
gen 1950
mp 41 1917 1951
intro 1952
+ 93 18
= 1954 1
+ 184 5
= 1956 1
+ 1519 1
+ 17 93
+ 1959 1
+ 17 94
= 1960 1961
spec 1505 17 1506
spec 1962 1 1963
= 1956 13
spec 1369 5 1370
refl 19
law 1967
subst 1965 18 1519 1966 1968
subst 1957 1958 31 1964 1969
= 1 1956
+ 184 1
+ 93 25
= 1972 1973
= 1479 979
all 1975
spec 23 17 178
spec 1976 5 1977
spec 1974 1 1978
subst 1971 19 20 1979 1968
subst 1955 19 31 1970 1980
gen 1981
gen 1982
gen 1983
mp 35 1953 1984
intro 1985
+ 17 13
+ 1344 17
= 1 1988
spec 1976 1 1977
spec 1504 5 1990
refl 26
law 1992
subst 1989 26 1987 1991 1993
= 1954 94
refl 20
law 1996
subst 1995 8 13 1268 1997
subst 1955 1987 26 1994 1998
subst 1957 20 26 1999 1979
gen 2000
gen 2001
gen 2002
mp 30 1986 2003
intro 2004
+ 18 133
+ 17 1042
= 2006 2007
imp 21 2008
all 2009
+ 8 0
+ 5 228
= 2011 2012
ind 21
+ 18 0
= 2015 1
= 18 25
= 1 904
refl 228
law 2019
subst 2018 228 1 1310 2020
refl 8
law 2022
subst 2017 1 228 2021 2023
add0 8
law 2025
subst 2016 8 2012 2024 2026
mp 2013 2014 2027
+ 184 6
= 2029 1
s 19
s 1956
= 2032 1
s 20
s 1954
= 2035 1
+ 17 9
+ 93 1058
= 2038 94
refl 2037
law 2040
subst 2039 9 1042 1066 2041
= 1 2038
addS 17 8
law 2044
subst 2043 2037 2034 2045 2041
subst 2036 2037 2007 2042 2046
= 2032 133
refl 2031
law 2049
subst 2048 19 20 178 2050
subst 2033 2034 2007 2047 2051
addS 18 1
law 2053
subst 2030 2031 2007 2052 2054
intro 2055
gen 2056
mp 2010 2028 2057
gen 2058
gen 2059
mp 24 2005 2060
intro 2061
+ 133 5
= 1042 2063
imp 14 2064
all 2065
= 228 2
ind 14
+ 0 5
= 1 2069
refl 2
law 2071
subst 2070 2 1 1579 2072
subst 1567 1 2 2073 1310
mp 2067 2068 2074
s 13
+ 6 17
= 1 2077
spec 11 1 178
spec 10 5 2079
refl 2063
law 2081
subst 2078 2063 2076 2080 2082
= 1058 133
refl 9
law 2085
subst 2084 8 13 178 2086
subst 1059 2076 2063 2083 2087
subst 1252 9 2063 2088 1063
intro 2089
gen 2090
mp 2066 2075 2091
gen 2092
mp 16 2062 2093
intro 2094
+ 6 133
s 1042
= 2096 2097
imp 10 2098
all 2099
+ 133 0
= 2101 1307
ind 10
+ 6 0
= 2104 1
subst 1172 1 228 2021 1194
add0 133
law 2107
subst 2105 133 1307 2106 2108
mp 2102 2103 2109
+ 108 6
= 2111 1
s 7
s 1253
= 2114 1
s 9
s 1058
= 2117 133
refl 2116
law 2119
subst 2118 9 1042 1066 2120
= 2114 133
refl 2113
law 2123
subst 2122 7 9 178 2124
subst 2115 2116 2097 2121 2125
addS 6 1
law 2127
subst 2112 2113 2097 2126 2128
intro 2129
gen 2130
mp 2100 2110 2131
gen 2132
mp 12 2095 2133
intro 2134
+ 0 133
= 2136 133
imp 3 2137
all 2138
+ 0 0
= 2140 0
ind 3
mp 2141 2142 235
+ 0 6
= 2144 1
s 2
s 2069
= 2147 133
refl 2146
law 2149
subst 2148 2 1 178 2150
addS 0 1
law 2152
subst 2145 2146 133 2151 2153
intro 2154
gen 2155
mp 2139 2143 2156
mp 4 2135 2157"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + n1)) → False)) → False) → (((((n0 * n2) + (n1 * 0)) + ((n1 * n3) + (n0 * 0))) = (((n1 * n2) + (n0 * 0)) + ((n0 * n3) + (n1 * 0)))) → (n2 = n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + n1))) → (((((n0 * n2) + (n1 * 0)) + ((n1 * n3) + (n0 * 0))) = (((n1 * n2) + (n0 * 0)) + ((n0 * n3) + (n1 * 0)))) → (n2 = n3))))))))) :=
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
