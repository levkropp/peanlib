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
  peanis_table% "v n5
* 0 0
v n0
+ 1 2
v n6
v n4
* 5 5
* 4 6
v n1
+ 7 8
= 3 9
v n3
* 11 11
+ 12 2
v n2
* 14 14
* 4 15
+ 16 8
= 13 17
* 0 14
* 11 5
= 19 20
* 8 15
z
* 2 23
+ 22 24
* 2 6
* 8 23
+ 26 27
+ 25 28
* 2 15
+ 30 27
* 8 6
+ 32 24
+ 31 33
= 29 34
imp 21 35
imp 18 36
imp 10 37
all 38
all 39
all 40
all 41
all 42
all 43
all 44"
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
* 0 1
= 42 0
all 43
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n5
+ 75 17
v n4
v n3
+ 77 78
= 76 79
+ 78 1
= 81 18
+ 75 1
+ 77 5
= 83 84
imp 82 85
imp 80 86
all 87
all 88
all 89
all 90
all 91
all 92
+ 5 17
+ 1 78
= 94 95
imp 82 96
all 97
all 98
all 99
all 100
* 75 5
* 77 1
+ 102 103
* 78 1
+ 56 105
+ 104 106
* 77 5
* 75 1
+ 108 109
* 78 5
+ 111 57
+ 110 112
= 107 113
imp 80 114
all 115
all 116
all 117
all 118
all 119
all 120
v n7
+ 122 77
v n6
+ 124 75
= 123 125
* 122 78
* 124 17
+ 127 128
+ 129 110
* 124 78
* 122 17
+ 131 132
+ 133 104
= 130 134
imp 82 135
imp 126 136
all 137
all 138
all 139
all 140
all 141
all 142
all 143
all 144
* 75 75
* 17 17
* 146 147
* 77 77
* 124 149
* 150 0
+ 148 151
* 1 149
* 5 0
+ 153 154
+ 152 155
* 150 147
* 146 0
+ 157 158
* 5 149
* 1 0
+ 160 161
+ 159 162
= 156 163
* 5 147
+ 165 161
+ 166 159
* 1 147
+ 168 154
+ 169 152
= 167 170
* 78 78
* 17 172
+ 173 154
* 122 146
* 175 172
* 124 124
* 177 0
+ 176 178
+ 174 179
* 5 172
* 17 0
+ 181 182
* 177 172
* 175 0
+ 184 185
+ 183 186
= 180 187
+ 186 1
* 17 146
+ 190 154
+ 179 191
= 189 192
+ 174 1
+ 183 191
= 194 195
imp 193 196
imp 188 197
* 78 149
+ 199 182
v n8
* 201 177
* 202 149
* 122 122
* 204 0
+ 203 205
+ 200 206
* 17 149
* 78 0
+ 208 209
* 204 149
* 202 0
+ 211 212
+ 210 213
= 207 214
+ 213 1
+ 206 5
= 216 217
+ 200 1
+ 210 5
= 219 220
imp 218 221
imp 215 222
all 223
* 77 146
+ 225 209
+ 226 17
* 78 146
* 77 0
+ 228 229
* 201 201
* 231 146
v n9
* 233 204
* 234 0
+ 232 235
+ 230 236
= 227 237
+ 236 1
= 239 18
+ 226 1
+ 230 5
= 241 242
imp 240 243
imp 238 244
all 245
all 246
* 75 177
+ 248 229
+ 249 17
* 77 177
* 75 0
+ 251 252
+ 253 78
= 250 254
+ 249 1
+ 253 5
= 256 257
imp 82 258
imp 255 259
all 260
all 261
all 262
* 124 204
+ 264 252
+ 265 17
= 266 79
+ 265 1
= 268 84
imp 82 269
imp 267 270
all 271
all 272
all 273
all 274
hyp
spec 92 166 276
spec 275 169 277
spec 263 152 278
spec 247 159 279
spec 224 162 280
spec 198 155 281
+ 152 169
+ 159 166
= 283 284
+ 179 174
= 189 286
+ 1 186
= 180 288
imp 287 289
+ 5 206
+ 1 213
= 291 292
imp 218 293
all 294
+ 1 236
= 94 296
imp 240 297
all 298
all 299
spec 100 152 276
spec 300 159 301
spec 295 166 302
spec 290 169 303
+ 147 0
+ 0 147
= 305 306
+ 146 1
+ 150 5
= 308 309
+ 177 5
+ 175 17
= 311 312
+ 172 1
+ 0 172
= 314 315
+ 181 57
+ 186 317
+ 173 46
+ 179 319
= 318 320
imp 316 321
imp 313 322
+ 204 17
+ 202 78
= 324 325
+ 149 1
+ 0 5
= 327 328
+ 213 106
+ 206 112
= 330 331
imp 329 332
imp 326 333
all 334
+ 231 78
+ 234 77
= 336 337
= 308 18
* 234 17
+ 232 340
+ 111 103
+ 341 342
* 234 146
* 231 17
+ 344 345
+ 108 105
+ 346 347
= 343 348
imp 339 349
imp 338 350
all 351
all 352
* 233 233
+ 354 77
v n10
* 356 231
+ 357 75
= 355 358
* 354 78
* 357 17
+ 360 361
+ 362 110
* 357 78
* 354 17
+ 364 365
+ 366 104
= 363 367
imp 82 368
imp 359 369
all 370
all 371
all 372
* 356 356
+ 374 77
v n11
* 376 354
+ 377 124
= 375 378
* 374 78
* 377 17
+ 380 381
* 124 1
+ 108 383
+ 382 384
* 377 78
* 374 17
+ 386 387
* 124 5
+ 389 103
+ 388 390
= 385 391
imp 82 392
imp 379 393
all 394
all 395
all 396
all 397
* 376 376
+ 399 77
v n12
* 401 374
+ 402 75
= 400 403
* 399 78
* 402 17
+ 405 406
+ 407 110
* 402 78
* 399 17
+ 409 410
+ 411 104
= 408 412
imp 82 413
imp 404 414
all 415
all 416
all 417
all 418
all 419
* 401 401
+ 421 77
= 422 125
* 421 78
+ 424 128
+ 425 110
* 421 17
+ 131 427
+ 428 104
= 426 429
imp 82 430
imp 423 431
all 432
all 433
all 434
all 435
all 436
all 437
spec 144 146 276
spec 438 150 439
spec 420 5 440
spec 398 1 441
spec 373 147 442
spec 353 0 443
spec 335 147 444
spec 323 0 445
mp 310 446 276
+ 172 0
= 448 1
= 1 315
spec 3 147 276
refl 306
law 452
subst 450 306 147 451 453
add0 147
law 455
subst 449 147 306 454 456
mp 307 447 457
mp 285 304 458
mp 171 282 459
* 172 149
* 124 147
* 462 0
+ 461 463
+ 464 155
* 462 149
* 172 0
+ 466 467
+ 468 162
= 465 469
+ 152 468
+ 159 464
= 471 472
* 122 172
* 474 146
* 149 0
+ 475 476
+ 186 477
* 149 146
* 474 0
+ 479 480
+ 179 481
= 478 482
+ 481 1
+ 477 191
= 484 485
imp 486 193
imp 483 487
* 201 149
* 489 177
+ 490 158
+ 213 491
* 146 177
* 489 0
+ 493 494
+ 206 495
= 492 496
+ 495 1
+ 491 5
= 498 499
imp 500 218
imp 497 501
all 502
+ 236 17
* 231 0
+ 344 505
* 177 204
* 233 146
* 508 0
+ 507 509
+ 506 510
= 504 511
+ 510 1
= 513 18
+ 506 5
= 239 515
imp 514 516
imp 512 517
all 518
all 519
* 354 177
* 357 0
+ 521 522
+ 523 17
* 357 177
* 354 0
+ 525 526
+ 527 78
= 524 528
+ 523 1
+ 527 5
= 530 531
imp 82 532
imp 529 533
all 534
all 535
all 536
* 374 204
* 377 0
+ 538 539
+ 540 17
= 541 79
+ 540 1
= 543 84
imp 82 544
imp 542 545
all 546
all 547
all 548
all 549
spec 92 152 276
spec 550 159 551
spec 537 464 552
spec 520 468 553
spec 503 162 554
spec 488 155 555
= 478 1
* 75 17
* 558 558
+ 559 157
* 131 131
+ 561 176
= 562 1
* 78 77
* 564 564
+ 565 157
* 77 75
* 567 567
+ 568 176
= 569 1
* 77 124
* 77 571
* 17 572
* 17 573
* 78 199
+ 574 575
= 1 482
= 482 1
+ 574 464
* 75 122
* 75 580
* 78 581
* 78 582
+ 583 481
+ 583 1
= 584 585
= 481 1
+ 575 0
add0 575
law 589
+ 575 463
* 77 225
+ 592 480
+ 592 1
= 593 594
= 480 1
* 17 124
* 17 597
* 598 0
mul0 598
law 600
= 480 161
= 474 1
* 17 128
* 78 127
= 605 105
* 122 1
* 1 122
= 607 608
spec 53 124 276
spec 609 17 610
refl 604
law 612
subst 606 128 597 611 613
* 597 17
* 78 122
* 616 1
* 78 607
= 617 618
* 108 1
* 77 46
= 620 621
all 622
spec 73 17 276
spec 623 124 624
spec 619 17 625
* 128 17
* 127 78
* 1 78
= 628 629
refl 627
law 631
subst 630 128 597 611 632
= 1 628
* 127 1
* 122 105
= 635 636
* 201 5
* 638 1
* 201 46
= 639 640
all 641
spec 73 124 276
spec 642 17 643
spec 637 17 644
subst 634 627 462 645 632
subst 603 627 615 633 646
subst 603 615 604 626 647
subst 603 604 598 614 648
refl 463
law 650
subst 602 462 598 649 651
subst 596 599 0 601 652
refl 591
law 654
subst 595 463 0 653 655
+ 1 480
= 481 657
* 149 1
* 77 103
= 659 660
* 102 1
* 75 46
= 662 663
all 664
spec 73 78 276
spec 665 78 666
spec 661 149 667
refl 464
law 669
subst 658 461 575 668 670
subst 587 591 588 656 671
subst 587 588 575 590 672
refl 579
law 674
subst 586 464 575 673 675
+ 1 481
= 482 677
= 179 1
+ 574 0
add0 574
law 681
+ 574 158
+ 583 178
= 684 585
mul0 146
law 686
refl 683
law 688
subst 685 158 0 687 689
+ 1 178
= 179 691
= 176 1
* 572 147
* 581 172
= 695 1
* 17 571
* 17 697
* 77 698
* 78 580
* 78 700
* 75 701
= 702 1
* 77 697
* 17 704
* 75 700
* 78 706
= 707 105
= 706 1
* 17 77
* 710 571
* 78 75
* 712 1
* 78 109
= 713 714
spec 623 77 624
spec 715 571 716
* 77 17
* 718 571
* 75 78
* 720 580
* 1 580
= 721 722
* 1 75
= 109 724
spec 53 77 276
spec 725 17 726
refl 719
law 728
subst 723 718 710 727 729
= 1 721
* 720 1
* 75 105
= 732 733
* 389 1
* 124 46
= 735 736
all 737
spec 73 77 276
spec 738 17 739
spec 734 571 740
subst 731 719 704 741 729
subst 709 719 711 730 742
subst 709 711 573 717 743
refl 705
law 745
subst 708 704 573 744 746
* 710 697
spec 715 697 716
* 718 697
* 720 700
* 1 700
= 751 752
refl 750
law 754
subst 753 718 710 727 755
= 1 751
spec 734 697 740
subst 757 750 699 758 755
subst 703 750 748 756 759
subst 703 748 705 749 760
subst 703 705 574 747 761
* 571 147
* 77 763
* 580 172
* 75 765
= 766 109
= 765 1
* 77 598
* 78 616
* 75 770
= 771 1
* 77 597
* 17 773
* 75 616
* 78 775
= 776 105
= 775 1
* 710 124
spec 715 124 716
* 718 124
* 720 122
= 782 608
refl 781
law 784
subst 783 718 710 727 785
= 1 782
spec 734 124 740
subst 787 781 773 788 785
subst 778 781 779 786 789
subst 778 779 697 780 790
refl 774
law 792
subst 777 773 697 791 793
* 710 597
spec 715 597 716
* 718 597
* 720 616
* 1 616
= 798 799
refl 797
law 801
subst 800 718 710 727 802
= 1 798
spec 734 597 740
subst 804 797 769 805 802
subst 772 797 795 803 806
subst 772 795 774 796 807
subst 772 774 698 794 808
* 77 462
* 75 474
= 811 109
refl 810
law 813
subst 812 462 598 649 814
* 580 1
* 75 607
= 816 817
spec 738 124 739
spec 818 147 819
subst 768 810 769 815 820
subst 768 769 698 809 821
refl 764
law 823
subst 767 763 698 822 824
* 581 1
* 75 816
= 826 827
spec 738 571 739
spec 828 147 829
subst 696 764 699 825 830
subst 696 699 574 762 831
* 1 172
= 176 833
= 175 1
* 124 77
* 77 836
* 122 75
* 75 838
= 839 109
spec 609 77 610
refl 837
law 842
subst 840 836 571 841 843
* 571 77
spec 818 77 819
* 836 77
* 838 75
= 848 724
refl 847
law 850
subst 849 836 571 841 851
= 1 848
* 838 1
* 122 109
= 854 855
spec 642 77 643
spec 856 77 857
subst 853 847 150 858 851
subst 835 847 845 852 859
subst 835 845 837 846 860
subst 835 837 572 844 861
refl 157
law 863
subst 834 150 572 862 864
subst 693 694 574 832 865
refl 159
law 867
subst 692 157 574 866 868
subst 679 683 680 690 869
subst 679 680 574 682 870
refl 472
law 872
subst 678 159 574 871 873
subst 578 579 576 676 874
subst 577 472 576 875 873
+ 575 574
+ 1 592
= 594 878
spec 15 575 276
spec 879 574 880
+ 575 157
+ 592 176
= 883 594
refl 882
law 885
subst 884 157 574 866 886
+ 1 176
= 569 888
= 568 1
* 77 564
* 78 891
* 75 567
* 77 893
= 894 103
= 893 1
* 564 77
* 567 1
* 77 109
= 898 899
spec 665 77 666
spec 900 77 901
* 77 78
* 903 77
* 75 77
* 905 75
= 906 724
spec 725 78 726
refl 904
law 909
subst 907 903 564 908 910
= 1 906
* 905 1
* 75 103
= 913 914
spec 738 78 739
spec 915 77 916
subst 912 904 891 917 910
subst 896 904 897 911 918
subst 896 897 199 902 919
refl 892
law 921
subst 895 891 199 920 922
spec 900 564 901
subst 890 892 575 923 924
refl 566
law 926
subst 889 565 575 925 927
subst 570 882 877 887 928
subst 570 877 576 881 929
subst 570 576 472 876 930
= 562 888
* 1 1
= 561 933
refl 559
law 935
subst 934 558 564 276 936
refl 560
law 938
subst 932 559 565 937 939
subst 563 566 472 931 940
* 17 190
+ 574 942
= 1 562
+ 942 574
* 78 177
* 78 946
+ 947 1
+ 1 947
= 948 949
spec 15 942 276
spec 950 574 951
+ 942 157
+ 947 176
= 954 948
refl 953
law 956
subst 955 157 574 866 957
= 561 1
* 17 75
* 960 960
* 78 124
* 962 962
= 963 1
* 75 960
* 17 965
* 124 962
* 78 967
= 968 105
= 967 1
* 960 75
* 962 1
* 78 383
= 972 973
spec 623 75 624
spec 974 75 975
* 558 75
* 131 124
* 1 124
= 978 979
= 383 979
spec 53 75 276
spec 981 17 982
refl 977
law 984
subst 980 558 960 983 985
= 1 978
* 131 1
* 124 105
= 988 989
* 122 5
* 991 1
* 122 46
= 992 993
all 994
spec 73 75 276
spec 995 17 996
spec 990 75 997
subst 987 977 965 998 985
subst 970 977 971 986 999
subst 970 971 190 976 1000
refl 966
law 1002
subst 969 965 190 1001 1003
spec 974 960 975
subst 964 966 942 1004 1005
* 960 558
* 962 131
= 1008 972
refl 1007
law 1010
subst 1009 558 960 983 1011
* 1 131
= 561 1013
subst 1014 558 960 983 936
subst 959 1007 961 1012 1015
subst 959 961 942 1006 1016
subst 932 559 942 1017 939
subst 563 953 945 958 1018
subst 563 945 943 952 1019
subst 944 560 943 1020 939
+ 942 468
+ 947 477
= 1023 948
= 477 1
+ 574 467
+ 583 476
= 1027 585
mul0 172
law 1029
refl 1026
law 1031
subst 1028 467 0 1030 1032
+ 1 476
= 477 1034
= 475 1
* 598 149
* 770 146
= 1038 1
* 597 149
* 17 1040
* 616 146
* 78 1042
= 1043 105
= 1042 1
* 17 150
* 78 175
= 1047 105
refl 1046
law 1049
subst 1048 150 572 862 1050
spec 619 149 625
subst 1045 1046 573 1051 1052
refl 1041
law 1054
subst 1044 1040 573 1053 1055
* 770 1
* 78 617
= 1057 1058
spec 623 597 624
spec 1059 149 1060
subst 1039 1041 574 1056 1061
* 1 146
= 475 1063
refl 466
law 1065
subst 1064 462 598 649 1066
subst 1036 1037 574 1062 1067
refl 468
law 1069
subst 1035 466 574 1068 1070
subst 1025 1026 680 1033 1071
subst 1025 680 574 682 1072
refl 1022
law 1074
subst 1024 468 574 1073 1075
+ 1 477
= 478 1077
= 186 1
+ 942 0
add0 942
law 1081
+ 942 151
+ 947 185
= 1084 948
= 185 1
* 572 0
mul0 572
law 1088
= 185 161
refl 151
law 1091
subst 1090 150 572 862 1092
subst 1086 1087 0 1089 1093
refl 1083
law 1095
subst 1085 151 0 1094 1096
+ 1 185
= 186 1098
= 184 1
* 17 960
* 75 1101
* 78 962
* 124 1103
= 1104 1
* 558 960
* 131 962
* 1 962
= 1107 1108
refl 1106
law 1110
subst 1109 558 960 983 1111
= 1 1107
spec 990 960 997
subst 1113 1106 1102 1114 1111
subst 1105 1106 961 1112 1115
subst 1105 961 966 1005 1116
subst 1105 966 942 1004 1117
* 75 147
* 75 1119
* 124 172
* 124 1121
= 1122 383
= 1121 1
* 17 558
* 78 131
= 1126 105
refl 1125
law 1128
subst 1127 558 960 983 1129
* 960 17
spec 974 17 975
* 558 17
* 131 78
= 1134 629
refl 1133
law 1136
subst 1135 558 960 983 1137
= 1 1134
spec 990 17 997
subst 1139 1133 1119 1140 1137
subst 1124 1133 1131 1138 1141
subst 1124 1131 1125 1132 1142
subst 1124 1125 1101 1130 1143
refl 1120
law 1145
subst 1123 1119 1101 1144 1146
* 177 1
* 124 383
= 1148 1149
spec 995 75 996
spec 1150 147 1151
subst 1100 1120 1102 1147 1152
subst 1100 1102 942 1118 1153
refl 152
law 1155
subst 1099 148 942 1154 1156
subst 1079 1083 1080 1097 1157
subst 1079 1080 942 1082 1158
refl 471
law 1160
subst 1078 152 942 1159 1161
subst 557 1022 945 1076 1162
subst 557 945 943 952 1163
subst 557 943 560 1021 1164
subst 557 560 472 941 1165
mp 473 556 1166
+ 149 0
+ 0 149
= 1168 1169
+ 462 5
= 314 1171
+ 149 5
+ 474 17
= 1173 1174
+ 0 146
= 308 1176
* 5 146
+ 1178 57
+ 481 1179
+ 190 46
+ 477 1181
= 1180 1182
imp 1177 1183
imp 1175 1184
+ 146 17
+ 489 78
= 1186 1187
+ 177 1
= 1189 328
+ 495 106
+ 491 112
= 1191 1192
imp 1190 1193
imp 1188 1194
all 1195
+ 177 78
+ 508 77
= 1197 1198
+ 204 1
= 1200 18
* 508 17
+ 507 1202
+ 1203 342
* 508 204
* 177 17
+ 1205 1206
+ 1207 347
= 1204 1208
imp 1201 1209
imp 1199 1210
all 1211
all 1212
+ 204 77
* 356 177
+ 1215 75
= 1214 1216
* 204 78
* 1215 17
+ 1218 1219
+ 1220 110
* 1215 78
* 204 17
+ 1222 1223
+ 1224 104
= 1221 1225
imp 82 1226
imp 1217 1227
all 1228
all 1229
all 1230
+ 231 77
* 376 204
+ 1233 124
= 1232 1234
* 231 78
* 1233 17
+ 1236 1237
+ 1238 384
* 1233 78
+ 1240 345
+ 1241 390
= 1239 1242
imp 82 1243
imp 1235 1244
all 1245
all 1246
all 1247
all 1248
* 401 231
+ 1250 75
= 355 1251
* 1250 17
+ 360 1253
+ 1254 110
* 1250 78
+ 1256 365
+ 1257 104
= 1255 1258
imp 82 1259
imp 1252 1260
all 1261
all 1262
all 1263
all 1264
all 1265
= 375 125
+ 380 128
+ 1268 110
+ 131 387
+ 1270 104
= 1269 1271
imp 82 1272
imp 1267 1273
all 1274
all 1275
all 1276
all 1277
all 1278
all 1279
spec 144 172 276
spec 1280 462 1281
spec 1266 5 1282
spec 1249 1 1283
spec 1231 149 1284
spec 1213 0 1285
spec 1196 149 1286
spec 1185 0 1287
mp 1172 1288 276
+ 146 0
= 1290 1
= 1 1176
spec 3 149 276
refl 1169
law 1294
subst 1292 1169 149 1293 1295
add0 149
law 1297
subst 1291 149 1169 1296 1298
mp 1170 1289 1299
mp 470 1167 1300
mp 164 460 1301
intro 1302
intro 1303
intro 1304
gen 1305
gen 1306
gen 1307
gen 1308
gen 1309
gen 1310
gen 1311
intro 1312
+ 720 718
+ 1314 110
+ 903 558
+ 1316 104
= 1315 1317
+ 129 1316
+ 133 1314
= 1319 1320
* 201 77
+ 1322 127
+ 905 131
+ 1323 1324
* 122 77
* 201 78
+ 1326 1327
+ 836 720
+ 1328 1329
= 1325 1330
+ 1329 1
+ 128 102
+ 1324 1333
= 1332 1334
+ 1323 1
+ 1328 1333
= 1336 1337
imp 1335 1338
imp 1331 1339
* 233 75
+ 1341 1322
* 124 75
+ 1343 1326
+ 1342 1344
* 201 75
* 233 77
+ 1346 1347
+ 838 836
+ 1348 1349
= 1345 1350
+ 1349 1
+ 1344 5
= 1352 1353
+ 1342 1
+ 1348 5
= 1355 1356
imp 1354 1357
imp 1351 1358
all 1359
* 356 124
+ 1361 1341
+ 1362 17
* 233 124
* 356 75
+ 1364 1365
* 201 124
+ 1367 838
+ 1366 1368
= 1363 1369
+ 1368 1
= 1371 18
+ 1362 1
+ 1366 5
= 1373 1374
imp 1372 1375
imp 1370 1376
all 1377
all 1378
* 376 122
+ 1380 1361
+ 1381 17
* 356 122
* 376 124
+ 1383 1384
+ 1385 78
= 1382 1386
+ 1381 1
+ 1385 5
= 1388 1389
imp 82 1390
imp 1387 1391
all 1392
all 1393
all 1394
* 401 201
+ 1396 1380
+ 1397 17
= 1398 79
+ 1397 1
= 1400 84
imp 82 1401
imp 1399 1402
all 1403
all 1404
all 1405
all 1406
spec 92 129 276
spec 1407 133 1408
spec 1395 1314 1409
spec 1379 1316 1410
spec 1360 104 1411
spec 1340 110 1412
+ 201 75
+ 122 124
= 1414 1415
+ 1322 607
+ 905 383
+ 1417 1418
* 201 1
+ 1326 1420
+ 836 109
+ 1421 1422
= 1419 1423
imp 1416 1424
+ 233 124
+ 201 122
= 1426 1427
* 233 5
+ 1429 1420
+ 389 607
+ 1430 1431
* 233 1
+ 638 1433
+ 991 383
+ 1434 1435
= 1432 1436
imp 1428 1437
all 1438
+ 356 17
+ 233 201
= 1440 1441
* 356 5
+ 1443 1433
+ 56 1420
+ 1444 1445
* 356 1
+ 1429 1447
+ 638 57
+ 1448 1449
= 1446 1450
imp 1442 1451
all 1452
all 1453
+ 376 17
+ 356 78
= 1455 1456
* 376 5
+ 1458 1447
+ 1459 106
* 376 1
+ 1443 1461
+ 1462 112
= 1460 1463
imp 1457 1464
all 1465
all 1466
all 1467
+ 401 17
= 1469 79
* 401 5
+ 1471 103
+ 1472 106
* 401 1
+ 108 1474
+ 1475 112
= 1473 1476
imp 1470 1477
all 1478
all 1479
all 1480
all 1481
spec 120 122 276
spec 1482 124 1483
spec 1468 75 1484
spec 1454 77 1485
spec 1439 78 1486
spec 1425 17 1487
mp 126 1488 276
mp 1321 1413 1489
+ 712 710
+ 1491 110
+ 960 564
+ 1493 104
= 1492 1494
+ 1314 1493
+ 1316 1491
= 1496 1497
+ 962 567
+ 1329 1499
+ 571 712
+ 1324 1501
= 1500 1502
+ 1501 1
+ 1499 1333
= 1504 1505
imp 1506 1335
imp 1503 1507
* 77 122
* 75 124
+ 1509 1510
+ 1349 1511
+ 580 571
+ 1344 1513
= 1512 1514
+ 1513 1
+ 1511 5
= 1516 1517
imp 1518 1354
imp 1515 1519
all 1520
+ 1368 17
* 122 124
+ 1523 1346
* 124 201
+ 1525 580
+ 1524 1526
= 1522 1527
+ 1526 1
= 1529 18
+ 1524 5
= 1371 1531
imp 1530 1532
imp 1528 1533
all 1534
all 1535
* 233 122
+ 1537 1367
+ 1538 17
* 201 122
+ 1540 1364
+ 1541 78
= 1539 1542
+ 1538 1
+ 1541 5
= 1544 1545
imp 82 1546
imp 1543 1547
all 1548
all 1549
all 1550
* 356 201
+ 1552 1537
+ 1553 17
= 1554 79
+ 1553 1
= 1556 84
imp 82 1557
imp 1555 1558
all 1559
all 1560
all 1561
all 1562
spec 92 1314 276
spec 1563 1316 1564
spec 1551 1491 1565
spec 1536 1493 1566
spec 1521 104 1567
spec 1508 110 1568
= 1500 1
+ 564 712
+ 960 1571
+ 710 1572
= 1 1502
= 1502 1
+ 710 712
+ 1493 1576
+ 712 571
+ 1499 1578
= 1579 1
+ 710 1571
+ 960 1581
+ 712 1
+ 962 1583
+ 962 1
+ 712 1585
= 1584 1586
+ 1509 8
+ 1509 1
+ 5 1589
= 1588 1590
all 1591
spec 34 960 276
spec 1592 710 1593
spec 1587 1571 1594
+ 564 1576
+ 960 1596
+ 567 1578
+ 962 1598
= 1599 1585
+ 567 1583
+ 567 1
+ 712 1602
= 1601 1603
+ 1510 8
+ 1510 1
+ 5 1606
= 1605 1607
all 1608
spec 34 564 276
spec 1609 710 1610
spec 1604 712 1611
refl 1597
law 1613
subst 1600 1596 1581 1612 1614
+ 1499 1
+ 962 1602
= 1616 1617
+ 1509 5
+ 1619 1
= 1620 1588
all 1621
spec 23 960 276
spec 1622 564 1623
spec 1618 1576 1624
subst 1580 1597 1582 1615 1625
subst 1580 1582 1573 1595 1626
+ 1493 1491
+ 1499 1501
= 1629 1616
+ 571 1
+ 1 571
= 1631 1632
spec 15 712 276
spec 1633 710 1634
refl 1628
law 1636
subst 1630 1491 1576 1635 1637
+ 1 1501
= 1502 1639
= 1324 1
+ 564 960
+ 1 567
= 1602 1643
spec 15 564 276
spec 1644 960 1645
+ 564 558
+ 567 131
= 1648 1602
refl 1647
law 1650
subst 1649 558 960 983 1651
+ 1 131
= 1324 1653
refl 1316
law 1655
subst 1654 903 564 908 1656
subst 1641 1647 1642 1652 1657
subst 1641 1642 1493 1646 1658
refl 1497
law 1660
subst 1640 1316 1493 1659 1661
subst 1575 1628 1577 1638 1662
subst 1575 1577 1573 1627 1663
subst 1574 1497 1573 1664 1661
+ 1576 1493
+ 1578 1499
= 1667 1
+ 712 1493
+ 710 1669
+ 571 1499
+ 712 1671
= 1672 1583
= 1671 1
+ 712 564
+ 960 1675
+ 571 567
+ 962 1677
= 1678 1585
spec 1633 564 1634
refl 1676
law 1681
subst 1679 1675 1571 1680 1682
+ 571 1585
+ 962 1631
= 1684 1685
+ 580 8
+ 580 1
+ 5 1688
= 1687 1689
all 1690
spec 34 712 276
spec 1691 960 1692
spec 1686 564 1693
subst 1674 1676 1572 1683 1694
refl 1670
law 1696
subst 1673 1669 1572 1695 1697
+ 1578 1
+ 712 1631
= 1699 1700
+ 571 5
+ 1702 1
+ 571 8
= 1703 1704
all 1705
spec 23 710 276
spec 1706 712 1707
spec 1701 1493 1708
subst 1668 1670 1573 1698 1709
+ 1 1499
= 1500 1711
= 1329 1
+ 712 718
+ 571 720
= 1715 1631
refl 1714
law 1717
subst 1716 718 710 727 1718
+ 1 720
= 1329 1720
spec 981 78 982
refl 1314
law 1723
subst 1721 720 712 1722 1724
subst 1713 1714 1491 1719 1725
subst 1713 1491 1576 1635 1726
refl 1496
law 1728
subst 1712 1314 1576 1727 1729
subst 1570 1666 1573 1710 1730
subst 1570 1573 1497 1665 1731
mp 1498 1569 1732
* 5 75
* 1 77
+ 1734 1735
+ 1736 110
* 5 77
+ 724 1738
+ 1739 104
= 1737 1740
+ 1491 1739
+ 1493 1736
= 1742 1743
* 5 124
+ 1745 960
+ 1501 1746
+ 597 1734
+ 1499 1748
= 1747 1749
+ 1748 1
+ 1746 1333
= 1751 1752
imp 1753 1506
imp 1750 1754
* 17 122
+ 1756 962
+ 1513 1757
+ 616 597
+ 1511 1759
= 1758 1760
+ 1759 1
+ 1757 5
= 1762 1763
imp 1764 1518
imp 1761 1765
all 1766
+ 1526 17
* 75 201
* 124 122
+ 1769 1770
* 77 201
+ 1772 616
+ 1771 1773
= 1768 1774
+ 1773 1
= 1776 18
+ 1771 5
= 1529 1778
imp 1777 1779
imp 1775 1780
all 1781
all 1782
* 122 233
+ 1784 1525
+ 1785 17
* 124 233
* 122 201
+ 1787 1788
+ 1789 78
= 1786 1790
+ 1785 1
+ 1789 5
= 1792 1793
imp 82 1794
imp 1791 1795
all 1796
all 1797
all 1798
* 201 356
+ 1800 1784
+ 1801 17
= 1802 79
+ 1801 1
= 1804 84
imp 82 1805
imp 1803 1806
all 1807
all 1808
all 1809
all 1810
spec 92 1491 276
spec 1811 1493 1812
spec 1799 1736 1813
spec 1783 1739 1814
spec 1767 104 1815
spec 1755 110 1816
+ 78 17
= 84 1818
+ 571 105
+ 1745 57
+ 1820 1821
+ 962 103
+ 597 46
+ 1823 1824
= 1822 1825
imp 1819 1826
+ 124 17
+ 75 77
= 1828 1829
+ 389 109
+ 56 103
+ 1831 1832
+ 102 383
+ 108 57
+ 1834 1835
= 1833 1836
imp 1830 1837
all 1838
all 1839
+ 122 17
+ 124 78
= 1841 1842
+ 1435 106
+ 1431 112
= 1844 1845
imp 1843 1846
all 1847
all 1848
all 1849
+ 201 17
= 1851 79
+ 638 103
+ 1853 106
+ 108 1420
+ 1855 112
= 1854 1856
imp 1852 1857
all 1858
all 1859
all 1860
all 1861
spec 120 78 276
spec 1862 17 1863
spec 1850 5 1864
spec 1840 1 1865
spec 116 75 1866
spec 1827 77 1867
mp 82 1868 276
mp 1744 1817 1869
+ 558 389
+ 1748 1871
= 1872 1
+ 1738 1734
+ 724 1874
+ 1735 1875
= 1 1752
= 1752 1
+ 1735 1734
+ 1739 1879
+ 1734 597
+ 1746 1881
= 1882 1
+ 1735 1874
+ 724 1884
+ 1734 1
+ 1745 1886
+ 1745 1
+ 1734 1888
= 1887 1889
+ 1756 8
+ 1756 1
+ 5 1892
= 1891 1893
all 1894
spec 34 724 276
spec 1895 1735 1896
spec 1890 1874 1897
+ 1738 1879
+ 724 1899
+ 960 1881
+ 1745 1901
= 1902 1888
+ 960 1886
+ 960 1
+ 1734 1905
= 1904 1906
+ 962 8
+ 5 1585
= 1908 1909
all 1910
spec 34 1738 276
spec 1911 1735 1912
spec 1907 1734 1913
refl 1900
law 1915
subst 1903 1899 1884 1914 1916
+ 1746 1
+ 1745 1905
= 1918 1919
+ 1756 5
+ 1921 1
= 1922 1891
all 1923
spec 23 724 276
spec 1924 1738 1925
spec 1920 1879 1926
subst 1883 1900 1885 1917 1927
subst 1883 1885 1876 1898 1928
= 1752 1918
= 1333 1
+ 597 1
+ 1 597
= 1932 1933
spec 15 1734 276
spec 1934 1735 1935
+ 1734 103
+ 597 102
= 1938 1932
spec 725 1 726
refl 1937
law 1941
subst 1939 103 1735 1940 1942
+ 1 102
= 1333 1944
spec 981 5 982
refl 104
law 1947
subst 1945 102 1734 1946 1948
subst 1931 1937 1736 1943 1949
subst 1931 1736 1879 1936 1950
refl 1740
law 1952
subst 1930 104 1879 1951 1953
subst 1878 1880 1876 1929 1954
subst 1877 1740 1876 1955 1953
+ 1879 1739
+ 1881 1746
= 1958 1
+ 1734 1739
+ 1735 1960
+ 597 1746
+ 1734 1962
= 1963 1886
= 1962 1
+ 1734 1738
+ 724 1966
+ 597 960
+ 1745 1968
= 1969 1888
spec 1934 1738 1935
refl 1967
law 1972
subst 1970 1966 1874 1971 1973
+ 597 1888
+ 1745 1932
= 1975 1976
+ 616 8
+ 616 1
+ 5 1979
= 1978 1980
all 1981
spec 34 1734 276
spec 1982 724 1983
spec 1977 1738 1984
subst 1965 1967 1875 1974 1985
refl 1961
law 1987
subst 1964 1960 1875 1986 1988
+ 1881 1
+ 1734 1932
= 1990 1991
+ 597 5
+ 1993 1
+ 597 8
= 1994 1995
all 1996
spec 23 1735 276
spec 1997 1734 1998
spec 1992 1739 1999
subst 1959 1961 1876 1989 2000
+ 1879 110
+ 1881 1871
= 2003 1990
= 1871 1
+ 1738 724
+ 1 960
= 1905 2007
spec 15 1738 276
spec 2008 724 2009
+ 1738 109
+ 960 389
= 2012 1905
spec 981 1 982
refl 2011
law 2015
subst 2013 109 724 2014 2016
+ 1 389
= 1871 2018
spec 725 5 726
refl 110
law 2021
subst 2019 108 1738 2020 2022
subst 2005 2011 2006 2017 2023
subst 2005 2006 1739 2010 2024
refl 2002
law 2026
subst 2004 110 1739 2025 2027
+ 1 1871
= 1872 2029
refl 1737
law 2031
subst 2030 1736 1879 1936 2032
subst 1873 2002 1957 2028 2033
subst 1873 1957 1876 2001 2034
subst 1873 1876 1740 1956 2035
mp 1741 1870 2036
mp 1495 1733 2037
mp 1318 1490 2038
intro 2039
intro 2040
gen 2041
gen 2042
gen 2043
gen 2044
gen 2045
gen 2046
gen 2047
gen 2048
mp 145 1313 2049
intro 2050
* 78 17
+ 2052 108
+ 1333 2053
= 2054 1
* 76 5
* 79 1
+ 2056 2057
* 1842 17
* 1829 5
+ 2059 2060
= 2061 1
* 79 5
+ 2063 2057
* 1829 17
+ 2065 2060
= 2066 1
* 76 1
+ 2063 2068
* 1842 5
+ 2065 2070
= 2071 1
* 1 17
* 5 78
+ 2074 1738
+ 724 2075
+ 2073 2076
+ 718 111
+ 1871 2078
= 1 2079
= 2079 1
+ 2073 2074
+ 1739 2082
+ 2074 710
+ 1746 2084
= 2085 1
+ 2073 2075
+ 724 2087
+ 2074 1
+ 1745 2089
+ 2074 1888
= 2090 2091
spec 1895 2073 1896
spec 2092 2075 2093
+ 1738 2082
+ 724 2095
+ 960 2084
+ 1745 2097
= 2098 1888
= 2097 1
+ 1738 2074
+ 2073 2101
+ 960 710
+ 2074 2103
= 2104 2089
spec 2008 2074 2009
refl 2102
law 2107
subst 2105 2101 2075 2106 2108
+ 960 2089
+ 2074 1905
= 2110 2111
spec 1911 2073 1912
spec 2112 2074 2113
subst 2100 2102 2087 2109 2114
refl 2096
law 2116
subst 2099 2095 2087 2115 2117
spec 1920 2082 1926
subst 2086 2096 2088 2118 2119
subst 2086 2088 2077 2094 2120
+ 1739 112
+ 1746 2078
= 2123 1918
= 2078 1
+ 2074 2073
+ 710 1
+ 1 710
= 2127 2128
spec 15 2074 276
spec 2129 2073 2130
+ 2074 57
+ 710 111
= 2133 2127
= 105 629
spec 53 17 276
spec 2135 1 2136
refl 2132
law 2138
subst 2134 57 2073 2137 2139
+ 1 111
= 2078 2141
= 103 1735
spec 53 78 276
spec 2143 5 2144
refl 112
law 2146
subst 2142 111 2074 2145 2147
subst 2125 2132 2126 2140 2148
subst 2125 2126 2082 2131 2149
refl 2122
law 2151
subst 2124 112 2082 2150 2152
+ 1 2078
= 2079 2154
refl 113
law 2156
subst 2155 110 1739 2025 2157
subst 2081 2122 2083 2153 2158
subst 2081 2083 2077 2121 2159
subst 2080 113 2077 2160 2157
+ 2073 724
+ 2075 2162
+ 710 960
+ 2074 1745
+ 2164 2165
= 2166 1
+ 2073 1739
+ 2074 2168
+ 2074 1746
+ 710 2170
= 2171 1
+ 2074 1739
+ 2073 2173
+ 710 1746
+ 2074 2175
= 2176 2089
+ 710 1888
+ 1745 2127
= 2178 2179
+ 712 8
+ 5 1583
= 2181 2182
all 2183
spec 34 2074 276
spec 2184 724 2185
spec 2180 1738 2186
refl 2174
law 2188
subst 2177 2173 2076 2187 2189
+ 710 2089
+ 2074 2127
= 2191 2192
spec 2184 2073 2185
spec 2193 1739 2194
subst 2172 2174 2077 2190 2195
+ 1738 2162
+ 2074 2197
+ 960 2165
+ 710 2199
= 2200 2127
= 2199 1
+ 2073 2006
+ 960 1745
+ 2074 2204
= 2205 2089
refl 2203
law 2207
subst 2206 2006 1739 2010 2208
spec 2112 724 2113
subst 2202 2203 2168 2209 2210
refl 2198
law 2212
subst 2201 2197 2168 2211 2213
+ 2164 1
+ 710 1905
= 2215 2216
+ 712 5
+ 2218 1
= 2219 2181
all 2220
spec 23 2074 276
spec 2221 1738 2222
spec 2217 2162 2223
subst 2167 2198 2169 2214 2224
subst 2167 2169 2077 2196 2225
+ 2075 2068
+ 2164 2070
= 2228 2215
= 2070 1
+ 17 75
* 2231 1
+ 78 124
* 2233 5
= 2234 1
+ 57 109
+ 111 389
= 2237 1
+ 2073 109
+ 2074 389
= 2240 2089
refl 2239
law 2242
subst 2241 109 724 2014 2243
= 2237 2018
refl 2236
law 2246
subst 2245 57 2073 2137 2247
subst 2238 2239 2162 2244 2248
* 2233 1
+ 105 383
= 2250 2251
* 84 1
+ 103 46
= 2253 2254
all 2255
spec 67 17 276
spec 2256 75 2257
spec 2252 1 2258
subst 2235 2236 2162 2249 2259
= 2070 51
+ 124 1
+ 1 124
= 2262 2263
spec 15 75 276
spec 2264 17 2265
refl 2068
law 2267
subst 2261 76 2231 2266 2268
subst 2230 2232 2162 2260 2269
refl 2227
law 2271
subst 2229 2068 2162 2270 2272
+ 1 2070
= 2071 2274
= 2065 1
+ 78 77
* 2277 5
+ 77 75
* 2279 17
= 2280 1
+ 111 108
+ 718 558
= 2283 1
+ 2074 108
+ 710 558
= 2286 2127
refl 2285
law 2288
subst 2287 108 1738 2020 2289
+ 1 558
= 2283 2291
refl 2282
law 2293
subst 2292 111 2074 2145 2294
subst 2284 2285 2075 2290 2295
* 2279 1
+ 103 109
= 2297 2298
+ 75 5
* 2300 1
+ 109 46
= 2301 2302
all 2303
spec 67 78 276
spec 2304 77 2305
spec 2299 5 2306
subst 2281 2282 2075 2296 2307
= 2065 2073
+ 1 75
= 83 2310
spec 15 77 276
spec 2311 78 2312
refl 2063
law 2314
subst 2309 79 2277 2313 2315
subst 2276 2278 2075 2308 2316
refl 2069
law 2318
subst 2275 2063 2075 2317 2319
subst 2072 2227 2163 2273 2320
subst 2072 2163 2077 2226 2321
subst 2072 2077 113 2161 2322
+ 2065 51
= 2066 2324
= 1 1842
refl 76
law 2327
subst 2326 76 79 276 2328
refl 2064
law 2330
subst 2325 79 76 2329 2331
subst 2067 2069 113 2323 2332
+ 2073 2060
= 2061 2334
refl 2058
law 2336
subst 2335 76 79 276 2337
subst 2062 2064 113 2333 2338
* 5 17
+ 2340 1734
+ 1735 2341
+ 629 2342
= 1 2061
+ 629 1735
+ 2341 2345
* 17 78
+ 2347 597
+ 2348 1874
= 2349 1
+ 629 1879
+ 2340 2351
+ 1738 1881
+ 2347 2353
= 2354 1
+ 2340 1879
+ 629 2356
+ 2347 1881
+ 1738 2358
+ 1738 1
= 2359 2360
+ 2347 1886
+ 2347 1
+ 1734 2363
= 2362 2364
+ 564 8
+ 564 1
+ 5 2367
= 2366 2368
all 2369
spec 34 2340 276
spec 2370 1735 2371
spec 2365 1734 2372
refl 2357
law 2374
subst 2361 2356 2342 2373 2375
+ 2347 2360
+ 1738 2363
= 2377 2378
spec 2370 629 2371
spec 2379 1879 2380
subst 2355 2357 2343 2376 2381
+ 1734 2345
+ 2340 2383
+ 597 1874
+ 2347 2385
= 2386 2363
= 2385 1
+ 629 1736
+ 1738 1748
= 2390 2360
refl 2389
law 2392
subst 2391 1736 1879 1936 2393
+ 597 2360
+ 1738 1932
= 2395 2396
spec 1982 629 1983
spec 2397 1735 2398
subst 2388 2389 2351 2394 2399
refl 2384
law 2401
subst 2387 2383 2351 2400 2402
+ 2348 1
+ 2347 1932
= 2404 2405
+ 564 5
+ 2407 1
= 2408 2366
all 2409
spec 23 2340 276
spec 2410 1734 2411
spec 2406 2345 2412
subst 2350 2384 2352 2403 2413
subst 2350 2352 2343 2382 2414
+ 2341 2057
+ 2348 2060
= 2417 2404
= 2060 1
* 2277 1
* 2279 5
= 2421 1
+ 105 103
+ 108 102
= 2424 1
+ 629 103
+ 1738 102
= 2427 2360
refl 2426
law 2429
subst 2428 103 1735 1940 2430
= 2424 1944
spec 2143 1 2144
refl 2423
law 2434
subst 2432 105 629 2433 2435
subst 2425 2426 2345 2431 2436
spec 2299 1 2306
subst 2422 2423 2345 2437 2438
= 2060 51
refl 2057
law 2441
subst 2440 79 2277 2313 2442
subst 2419 2420 2345 2439 2443
refl 2416
law 2445
subst 2418 2057 2345 2444 2446
+ 1 2060
= 2061 2448
= 2059 1
* 2231 5
* 2233 17
= 2452 1
+ 56 102
+ 2052 128
= 2455 1
+ 2340 102
+ 2347 128
= 2458 2363
refl 2457
law 2460
subst 2459 102 1734 1946 2461
+ 1 128
= 2455 2463
spec 2135 5 2136
refl 2454
law 2466
subst 2464 56 2340 2465 2467
subst 2456 2457 2341 2462 2468
spec 2252 5 2258
subst 2453 2454 2341 2469 2470
= 2059 2073
refl 2056
law 2473
subst 2472 76 2231 2266 2474
subst 2450 2451 2341 2471 2475
subst 2449 2056 2341 2476 2337
subst 2062 2416 2346 2447 2477
subst 2062 2346 2343 2415 2478
subst 2344 2058 2343 2479 2337
+ 629 2340
+ 1879 2481
+ 1738 2347
+ 1881 2483
= 2484 1
+ 629 2341
+ 1735 2486
+ 1734 2360
+ 1738 1886
= 2488 2489
+ 5 1932
= 1995 2491
all 2492
spec 34 1735 276
spec 2493 629 2494
spec 2490 2341 2495
+ 1734 2481
+ 1735 2497
+ 597 2483
+ 1734 2499
= 2500 1886
= 2499 1
+ 1734 2340
+ 629 2503
+ 597 2347
+ 1738 2505
= 2506 2360
spec 1934 2340 1935
refl 2504
law 2509
subst 2507 2503 2341 2508 2510
spec 2397 2340 2398
subst 2502 2504 2486 2511 2512
refl 2498
law 2514
subst 2501 2497 2486 2513 2515
spec 1992 2481 1999
subst 2485 2498 2487 2516 2517
subst 2485 2487 2343 2496 2518
+ 1879 106
+ 1881 2053
= 2521 1990
= 2053 1
+ 2340 629
+ 1 2347
= 2363 2525
spec 15 2340 276
spec 2526 629 2527
+ 2340 105
+ 2347 108
= 2530 2363
refl 2529
law 2532
subst 2531 105 629 2433 2533
+ 1 108
= 2053 2535
refl 106
law 2537
subst 2536 56 2340 2465 2538
subst 2523 2529 2524 2534 2539
subst 2523 2524 2481 2528 2540
refl 2520
law 2542
subst 2522 106 2481 2541 2543
+ 1 2053
= 2054 2545
refl 107
law 2547
subst 2546 104 1879 1951 2548
subst 2055 2520 2482 2544 2549
subst 2055 2482 2343 2519 2550
subst 2055 2343 2058 2480 2551
subst 2055 2058 113 2339 2552
intro 2553
gen 2554
gen 2555
gen 2556
gen 2557
gen 2558
gen 2559
mp 121 2051 2560
intro 2561
+ 17 78
= 2563 1
= 1818 1
+ 77 1
+ 1 77
= 2566 2567
spec 15 78 276
spec 2568 1 2569
= 1 84
refl 81
law 2572
subst 2571 81 18 276 2573
subst 2565 81 95 2570 2574
= 1 1818
= 81 95
spec 15 17 276
spec 2577 5 2578
refl 18
law 2580
subst 2576 18 94 2579 2581
subst 2564 18 95 2575 2582
intro 2583
gen 2584
gen 2585
gen 2586
gen 2587
mp 101 2562 2588
intro 2589
+ 83 1818
+ 84 1818
= 2591 2592
+ 124 5
+ 2594 1
+ 76 1
= 2595 2596
= 2594 76
imp 2597 2598
+ 1841 1
= 2600 8
= 1841 5
imp 2601 2602
all 2603
spec 40 83 276
spec 2604 84 2605
spec 2599 1818 2606
mp 2593 2607 276
intro 2608
+ 2594 79
= 2610 1
+ 76 81
+ 1842 84
= 2613 1
+ 79 18
+ 1829 1818
= 2616 1
+ 17 2277
+ 5 2618
+ 76 79
= 1 2620
= 2620 1
+ 5 77
+ 2623 2563
+ 2231 2277
= 2625 1
+ 77 2563
+ 5 2627
+ 75 2277
+ 17 2629
= 2630 25
= 2629 1
+ 17 79
+ 78 1829
= 2634 81
refl 2633
law 2636
subst 2635 79 2277 2313 2637
+ 75 81
+ 78 83
= 2639 2640
+ 124 8
+ 5 2262
= 2642 2643
all 2644
spec 34 77 276
spec 2645 17 2646
spec 2641 78 2647
subst 2632 2633 2618 2638 2648
refl 2628
law 2650
subst 2631 2627 2618 2649 2651
+ 2231 1
+ 17 83
= 2653 2654
+ 78 5
+ 2656 1
+ 78 8
= 2657 2658
all 2659
spec 23 5 276
spec 2660 77 2661
spec 2655 2563 2662
subst 2626 2628 2619 2652 2663
+ 2623 1818
+ 2231 79
= 2666 2653
spec 2568 17 2569
refl 2665
law 2669
subst 2667 1818 2563 2668 2670
+ 1 79
= 2620 2672
spec 2311 5 2312
refl 2592
law 2675
subst 2673 84 2623 2674 2676
subst 2622 2665 2624 2671 2677
subst 2622 2624 2619 2664 2678
subst 2621 2592 2619 2679 2676
+ 2277 94
+ 2279 2563
= 2682 1
+ 17 77
+ 5 2684
+ 78 2685
+ 78 75
+ 17 2687
+ 77 2688
= 2689 1
+ 78 2684
+ 5 2691
+ 77 2687
+ 17 2693
= 2694 25
+ 77 81
+ 78 2566
= 2696 2697
+ 75 8
+ 5 83
= 2699 2700
all 2701
spec 34 78 276
spec 2702 17 2703
spec 2698 77 2704
refl 2692
law 2706
subst 2695 2691 2618 2705 2707
+ 77 25
+ 17 2566
= 2709 2710
spec 2702 5 2703
spec 2711 2684 2712
subst 2690 2692 2619 2708 2713
+ 77 94
+ 78 2715
+ 75 2563
+ 77 2717
= 2718 2566
= 2717 1
+ 77 17
+ 5 2721
+ 75 78
+ 17 2723
= 2724 25
spec 2311 17 2312
refl 2722
law 2727
subst 2725 2721 2684 2726 2728
+ 75 25
= 2730 2654
spec 2645 5 2646
spec 2731 17 2732
subst 2720 2722 2685 2729 2733
refl 2716
law 2735
subst 2719 2715 2685 2734 2736
+ 2279 1
+ 77 83
= 2738 2739
+ 2300 1
= 2741 2699
all 2742
spec 23 78 276
spec 2743 77 2744
spec 2740 94 2745
subst 2683 2716 2686 2737 2746
subst 2683 2686 2619 2714 2747
+ 2277 18
+ 2279 1818
= 2750 2738
refl 2749
law 2752
subst 2751 18 94 2579 2753
+ 1 1818
= 2616 2755
refl 2615
law 2757
subst 2756 79 2277 2313 2758
subst 2617 2749 2681 2754 2759
subst 2617 2681 2619 2748 2760
subst 2617 2619 2592 2680 2761
+ 1 84
= 2763 2616
+ 1829 1
= 2765 2616
subst 2766 18 81 2574 2758
subst 2764 79 76 2329 2767
subst 2614 2615 2592 2762 2768
+ 1 2688
= 1 2613
+ 2231 95
+ 2233 2623
= 2773 1
+ 1 2687
+ 17 2775
+ 5 81
= 2658 2777
+ 77 8
+ 5 2566
= 2779 2780
all 2781
spec 34 17 276
spec 2782 1 2783
spec 2778 2687 2784
+ 75 95
+ 17 2786
+ 124 2623
+ 78 2788
= 2789 81
= 2788 1
+ 1 2723
+ 124 77
+ 5 2793
= 2794 8
spec 2264 78 2265
refl 2792
law 2797
subst 2795 2723 2687 2796 2798
+ 122 8
+ 122 1
+ 5 2801
= 2800 2802
all 2803
spec 34 75 276
spec 2804 1 2805
spec 2644 78 2806
subst 2791 2792 2775 2799 2807
refl 2787
law 2809
subst 2790 2786 2775 2808 2810
+ 2233 1
+ 78 2262
= 2812 2813
+ 84 1
= 2815 2779
all 2816
spec 23 17 276
spec 2817 75 2818
spec 2814 95 2819
subst 2774 2787 2776 2811 2820
subst 2774 2776 2770 2785 2821
+ 2231 81
+ 2233 84
= 2824 2812
refl 2823
law 2826
subst 2825 81 95 2570 2827
= 2613 2763
refl 2612
law 2830
subst 2829 76 2231 2266 2831
subst 2614 2823 2772 2828 2832
subst 2614 2772 2770 2822 2833
subst 2771 2612 2770 2834 2831
+ 2310 2563
+ 5 124
+ 2837 2277
= 2838 1
+ 1 2717
+ 124 2277
+ 5 2841
= 2842 8
= 2841 1
+ 78 2793
= 2845 81
refl 2724
law 2847
subst 2846 2723 2687 2796 2848
+ 124 81
= 2850 2813
spec 2804 17 2805
spec 2851 78 2852
subst 2844 2724 2688 2849 2853
refl 2840
law 2855
subst 2843 2717 2688 2854 2856
+ 2837 1
= 2858 2643
spec 23 1 276
spec 22 75 2860
spec 2859 2563 2861
subst 2839 2840 2770 2857 2862
+ 2310 1818
+ 2837 79
= 2865 2858
refl 2864
law 2867
subst 2866 1818 2563 2668 2868
= 2610 2672
spec 2264 1 2265
refl 2591
law 2872
subst 2870 83 2310 2871 2873
subst 2611 2864 2836 2869 2874
subst 2611 2836 2770 2863 2875
subst 2611 2770 2612 2835 2876
subst 2611 2612 2592 2769 2877
mp 2593 2609 2878
intro 2879
intro 2880
gen 2881
gen 2882
gen 2883
gen 2884
gen 2885
gen 2886
mp 93 2590 2887
intro 2888
s 1
* 56 2890
* 5 2890
* 17 2892
= 2891 2893
imp 71 2894
all 2895
* 46 0
* 5 161
= 2897 2898
ind 71
* 56 0
= 2901 1
= 0 1
= 182 57
= 1 154
mul0 1
law 2906
refl 161
law 2908
subst 2905 161 0 2907 2909
refl 154
law 2911
subst 2904 0 161 2910 2912
= 1 182
mul0 5
law 2915
subst 2914 154 0 2916 2912
subst 2903 154 2898 2913 2917
mul0 46
law 2919
subst 2902 0 2898 2918 2920
mp 2899 2900 2921
* 2052 6
= 2923 1
+ 69 56
* 2052 5
+ 2926 2052
= 2927 1
+ 70 56
* 78 56
+ 2930 2052
= 2931 1
+ 46 5
* 17 2933
+ 56 17
* 78 2935
= 2936 105
* 17 6
= 1 2938
mulS 5 1
law 2940
refl 2892
law 2942
subst 2939 2892 2933 2941 2943
refl 2934
law 2945
subst 2937 2933 2892 2944 2946
= 1 2936
+ 56 1
* 78 2949
+ 2930 105
= 2950 2951
* 77 8
+ 108 103
= 2953 2954
all 2955
spec 61 17 276
spec 2956 46 2957
spec 2952 5 2958
subst 2948 2934 2929 2959 2946
subst 2932 2934 2893 2947 2960
+ 1 2052
= 2927 2962
refl 2925
law 2964
subst 2963 69 70 276 2965
subst 2928 2929 2893 2961 2966
mulS 56 1
law 2968
subst 2924 2925 2893 2967 2969
intro 2970
gen 2971
mp 2896 2922 2972
gen 2973
gen 2974
mp 74 2889 2975
intro 2976
* 1818 5
= 2978 1
* 1 18
* 5 1818
= 2981 1
+ 2073 51
+ 2074 2340
= 2984 1
+ 57 51
+ 111 2340
+ 111 1
= 2987 2988
spec 53 1 276
spec 52 5 2990
refl 2986
law 2992
subst 2989 51 46 2991 2993
+ 1 2340
= 2984 2995
spec 52 17 2990
refl 2983
law 2998
subst 2996 2073 57 2997 2999
subst 2985 2986 64 2994 3000
* 5 81
+ 2074 46
= 3002 3003
spec 61 1 276
spec 60 17 3005
spec 3004 5 3006
subst 2982 2983 64 3001 3007
* 1818 1
* 1 1818
= 3009 3010
spec 53 18 276
spec 3011 1 3012
subst 2979 2980 64 3008 3013
gen 3014
gen 3015
gen 3016
mp 68 2977 3017
intro 3018
+ 5 2890
* 17 3020
* 17 2890
+ 56 3022
= 3021 3023
imp 59 3024
all 3025
+ 1 0
* 5 3027
+ 46 154
= 3028 3029
ind 59
+ 5 0
* 17 3032
= 3033 1
= 56 1
+ 46 0
+ 56 0
= 3037 2949
refl 3036
law 3039
subst 3038 0 154 2917 3040
= 1 3037
add0 46
law 3043
subst 3042 3036 46 3044 3040
subst 3035 3036 3029 3041 3045
= 3033 57
add0 1
law 3048
refl 3028
law 3050
subst 3047 3027 1 3049 3051
subst 3034 46 3029 3046 3052
mp 3030 3031 3053
+ 17 6
* 78 3055
= 3056 1
* 17 9
s 18
* 78 3059
= 3060 1
+ 55 17
* 78 18
+ 3063 78
= 3064 1
+ 58 17
+ 2052 111
+ 3067 78
= 3068 1
+ 57 17
+ 56 3070
+ 111 78
+ 2052 3072
+ 2052 1
= 3073 3074
* 78 6
= 1 3076
mulS 17 1
law 3078
refl 3022
law 3080
subst 3077 3022 3070 3079 3081
refl 3071
law 3083
subst 3075 3070 3022 3082 3084
+ 3067 1
+ 2052 2988
= 3086 3087
+ 903 5
+ 3089 1
+ 903 8
= 3090 3091
all 3092
spec 23 56 276
spec 3093 57 3094
spec 3088 17 3095
subst 3069 3071 3023 3085 3096
= 3064 95
refl 3062
law 3099
subst 3098 55 58 276 3100
subst 3065 3066 3023 3097 3101
mulS 17 8
law 3103
subst 3061 3062 3023 3102 3104
= 3056 105
addS 5 1
law 3107
refl 3021
law 3109
subst 3106 3020 9 3108 3110
subst 3057 3058 3023 3105 3111
intro 3112
gen 3113
mp 3026 3054 3114
gen 3115
gen 3116
mp 62 3019 3117
intro 3118
* 2890 5
= 2892 3120
imp 52 3121
all 3122
= 161 42
ind 52
= 154 1
* 0 5
= 1 3127
spec 43 1 276
refl 42
law 3130
subst 3128 42 0 3129 3131
subst 3126 0 42 3132 2907
mp 3124 3125 3133
= 2938 1
= 2935 1
+ 51 5
* 6 17
= 1 3138
spec 49 1 276
spec 48 5 3140
refl 3120
law 3142
subst 3139 3120 3137 3141 3143
+ 1 17
= 2935 3145
refl 2933
law 3147
subst 3146 46 51 276 3148
subst 3136 3137 3120 3144 3149
subst 3135 2933 3120 3150 2941
intro 3151
gen 3152
mp 3123 3134 3153
gen 3154
mp 54 3119 3155
intro 3156
* 6 2890
+ 2892 2890
= 3158 3159
imp 48 3160
all 3161
* 2890 0
+ 161 0
= 3163 3164
ind 48
* 6 0
= 3167 1
+ 154 0
= 1 3169
add0 161
law 3171
refl 3164
law 3173
subst 3170 3164 161 3172 3174
subst 2903 161 3164 3175 2910
mul0 2890
law 3177
subst 3168 0 3164 3176 3178
mp 3165 3166 3179
s 17
* 3181 6
= 3182 1
+ 45 6
* 3181 5
+ 3185 3181
= 3186 1
+ 47 6
+ 56 5
+ 3189 3181
= 3190 1
+ 47 5
s 3192
+ 3189 17
s 3194
= 3195 1
+ 2933 1
s 3197
+ 2935 5
s 3199
= 3200 1
+ 2933 2890
+ 2935 6
+ 1 6
= 3203 3204
refl 3202
law 3206
subst 3205 2933 2892 2944 3207
= 1 3203
addS 2933 1
law 3210
subst 3209 3202 3198 3211 3207
subst 3201 3202 3159 3208 3212
= 3195 2890
+ 3189 1
+ 2949 5
= 3215 3216
+ 2052 5
+ 3218 1
+ 3074 5
= 3219 3220
all 3221
spec 29 46 276
spec 3222 1 3223
spec 3217 5 3224
refl 3193
law 3226
subst 3214 3192 3197 3225 3227
subst 3196 3198 3159 3213 3228
addS 47 5
law 3230
subst 3191 3193 3159 3229 3231
+ 1 3181
= 3186 3233
refl 3184
law 3235
subst 3234 45 47 276 3236
subst 3187 3188 3159 3232 3237
mulS 6 1
law 3239
subst 3183 3184 3159 3238 3240
intro 3241
gen 3242
mp 3162 3180 3243
gen 3244
mp 50 3157 3245
intro 3246
* 0 2890
= 3248 0
imp 43 3249
all 3250
* 0 0
= 3252 0
ind 43
mul0 0
law 3255
mp 3253 3254 3256
* 0 6
= 3258 1
+ 42 0
+ 3127 0
= 3261 1
add0 42
law 3263
subst 3262 42 0 276 3264
mulS 0 1
law 3266
subst 3259 3260 0 3265 3267
intro 3268
gen 3269
mp 3251 3257 3270
mp 44 3247 3271
intro 3272
+ 17 2890
= 3274 3020
imp 3275 37
imp 38 3276
all 3277
= 3032 3027
= 5 1
imp 3279 3280
ind 38
= 17 1
+ 17 0
= 3284 1
subst 3285 3027 1 3049 276
= 1 3284
add0 5
law 3288
refl 3032
law 3290
subst 3287 3032 5 3289 3291
subst 3283 3032 1 3286 3292
intro 3293
mp 3281 3282 3294
s 25
= 3296 9
inj 25 8
law 3298
s 2656
= 3300 1
+ 78 6
= 3302 1
subst 3303 3020 9 3108 276
= 1 3302
addS 17 1
law 3306
refl 3274
law 3308
subst 3305 3274 3296 3307 3309
subst 3301 3274 9 3304 3310
mp 3297 3299 3311
mp 36 276 3312
intro 3313
intro 3314
gen 3315
mp 3278 3295 3316
gen 3317
gen 3318
mp 41 3273 3319
intro 3320
+ 78 18
= 3322 1
+ 1818 5
= 3324 1
+ 94 1
+ 2563 1
+ 17 81
= 3327 3328
spec 2660 17 2661
spec 3329 1 3330
= 3324 13
refl 19
law 3333
subst 3332 18 94 2579 3334
subst 3325 3326 31 3331 3335
= 1 3324
+ 1818 1
+ 78 25
= 3338 3339
spec 2817 5 2818
spec 3340 1 3341
subst 3337 19 20 3342 3334
subst 3323 19 31 3336 3343
gen 3344
gen 3345
gen 3346
mp 35 3321 3347
intro 3348
+ 17 13
+ 2656 17
= 1 3351
spec 2817 1 2818
spec 2659 5 3353
refl 26
law 3355
subst 3352 26 3350 3354 3356
= 3322 81
= 25 3145
spec 15 5 276
spec 3359 1 3360
refl 20
law 3362
subst 3358 8 13 3361 3363
subst 3323 3350 26 3357 3364
subst 3325 20 26 3365 3342
gen 3366
gen 3367
gen 3368
mp 30 3349 3369
intro 3370
+ 18 2890
+ 17 3020
= 3372 3373
imp 21 3374
all 3375
+ 8 0
+ 5 3027
= 3377 3378
ind 21
+ 18 0
= 3381 1
= 18 25
= 1 3032
refl 3027
law 3385
subst 3384 3027 1 3049 3386
refl 8
law 3388
subst 3383 1 3027 3387 3389
add0 8
law 3391
subst 3382 8 3378 3390 3392
mp 3379 3380 3393
+ 1818 6
= 3395 1
s 19
s 3324
= 3398 1
s 20
s 3322
= 3401 1
+ 17 9
+ 78 3059
= 3404 81
= 1 3055
refl 3020
law 3407
subst 3406 3020 9 3108 3408
refl 3403
law 3410
subst 3405 9 3020 3409 3411
= 1 3404
addS 17 8
law 3414
subst 3413 3403 3400 3415 3411
subst 3402 3403 3373 3412 3416
= 3398 2890
refl 3397
law 3419
subst 3418 19 20 276 3420
subst 3399 3400 3373 3417 3421
addS 18 1
law 3423
subst 3396 3397 3373 3422 3424
intro 3425
gen 3426
mp 3376 3394 3427
gen 3428
gen 3429
mp 24 3371 3430
intro 3431
+ 2890 5
= 3020 3433
imp 14 3434
all 3435
= 3027 2
ind 14
= 3032 1
= 1 328
spec 3 1 276
refl 2
law 3442
subst 3440 2 1 3441 3443
subst 3439 1 2 3444 3049
mp 3437 3438 3445
= 3055 1
= 3059 1
s 13
+ 6 17
= 1 3450
spec 11 1 276
spec 10 5 3452
refl 3433
law 3454
subst 3451 3433 3449 3453 3455
= 3059 2890
refl 9
law 3458
subst 3457 8 13 276 3459
subst 3448 3449 3433 3456 3460
subst 3447 9 3433 3461 3108
intro 3462
gen 3463
mp 3436 3446 3464
gen 3465
mp 16 3432 3466
intro 3467
+ 6 2890
s 3020
= 3469 3470
imp 10 3471
all 3472
+ 2890 0
s 3027
= 3474 3475
ind 10
+ 6 0
= 3478 1
= 6 2890
refl 2890
law 3481
subst 3480 1 3027 3387 3482
add0 2890
law 3484
subst 3479 2890 3475 3483 3485
mp 3476 3477 3486
+ 3181 6
= 3488 1
s 7
+ 3181 5
s 3491
= 3492 1
s 9
s 3059
= 3495 2890
refl 3494
law 3497
subst 3496 9 3020 3409 3498
= 3492 2890
refl 3490
law 3501
subst 3500 7 9 276 3502
subst 3493 3494 3470 3499 3503
addS 6 1
law 3505
subst 3489 3490 3470 3504 3506
intro 3507
gen 3508
mp 3473 3487 3509
gen 3510
mp 12 3468 3511
intro 3512
+ 0 2890
= 3514 2890
imp 3 3515
all 3516
+ 0 0
= 3518 0
ind 3
add0 0
law 3521
mp 3519 3520 3522
+ 0 6
= 3524 1
s 2
s 328
= 3527 2890
refl 3526
law 3529
subst 3528 2 1 276 3530
addS 0 1
law 3532
subst 3525 3526 2890 3531 3533
intro 3534
gen 3535
mp 3517 3523 3536
mp 4 3513 3537"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → (((n1 * n4) = (n3 * n2)) → ((((n5 * (n4 * n4)) + (n6 * 0)) + ((n6 * (n2 * n2)) + (n5 * 0))) = (((n6 * (n4 * n4)) + (n5 * 0)) + ((n5 * (n2 * n2)) + (n6 * 0)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → (((n1 * n4) = (n3 * n2)) → ((((n5 * (n4 * n4)) + (n6 * 0)) + ((n6 * (n2 * n2)) + (n5 * 0))) = (((n6 * (n4 * n4)) + (n5 * 0)) + ((n5 * (n2 * n2)) + (n6 * 0)))))))))))))) :=
  exportedNegative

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
