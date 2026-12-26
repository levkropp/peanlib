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
* 0 0
* 1 1
+ 5 6
+ 7 3
* 1 0
+ 9 2
+ 0 1
* 11 11
+ 10 12
= 8 13
imp 4 14
all 15
all 16
v n3
v n2
* 18 19
= 20 3
* 18 18
* 19 19
+ 22 23
* 3 7
v n4
* 26 10
+ 25 27
+ 24 28
+ 29 3
* 19 18
+ 31 20
* 26 7
* 3 10
+ 33 34
+ 32 35
s 3
+ 36 37
= 30 38
+ 18 19
* 40 40
* 26 12
+ 42 37
= 41 43
imp 39 44
imp 4 45
imp 21 46
all 47
all 48
all 49
all 50
all 51
imp 17 52"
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
v n7
+ 102 77
v n6
+ 104 75
= 103 105
+ 102 78
+ 77 1
+ 107 108
+ 104 17
+ 75 5
+ 110 111
= 109 112
imp 82 113
imp 106 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
= 46 0
* 5 5
* 1 1
+ 125 126
+ 127 0
+ 51 46
* 8 8
+ 129 130
= 128 131
imp 124 132
all 133
all 134
imp 135 135
= 18 81
imp 82 137
all 138
all 139
all 140
all 141
* 75 5
* 77 1
+ 143 144
* 78 1
+ 56 146
+ 145 147
* 77 5
* 75 1
+ 149 150
* 78 5
+ 152 57
+ 151 153
= 148 154
imp 80 155
all 156
all 157
all 158
all 159
all 160
all 161
* 102 78
* 104 17
+ 163 164
+ 165 151
* 104 78
* 102 17
+ 167 168
+ 169 145
= 166 170
imp 82 171
imp 106 172
all 173
all 174
all 175
all 176
all 177
all 178
all 179
all 180
* 79 79
= 182 1
+ 78 17
* 184 184
+ 185 0
* 77 130
s 0
+ 187 188
+ 182 0
= 190 1
refl 189
law 192
* 78 78
* 17 17
+ 194 195
* 0 127
* 77 129
+ 197 198
+ 196 199
+ 200 0
* 17 78
* 78 17
+ 202 203
* 77 127
* 0 129
+ 205 206
+ 204 207
+ 208 188
= 201 209
+ 185 208
+ 187 200
= 211 212
* 78 77
* 77 78
+ 214 215
+ 195 125
* 75 217
* 5 17
+ 219 56
* 0 220
+ 218 221
+ 216 222
+ 182 223
* 18 18
* 75 225
* 77 77
+ 227 194
* 0 217
* 75 220
+ 229 230
+ 228 231
+ 226 232
= 224 233
+ 232 1
+ 223 188
= 235 236
+ 182 1
+ 226 188
= 238 239
imp 237 240
imp 234 241
+ 75 77
* 243 243
* 77 75
* 75 77
+ 245 246
* 104 196
* 0 204
+ 248 249
+ 247 250
+ 244 251
* 104 185
* 75 75
+ 254 227
* 0 196
* 104 204
+ 256 257
+ 255 258
+ 253 259
= 252 260
+ 259 1
+ 251 5
= 262 263
+ 244 1
+ 253 5
= 265 266
imp 264 267
imp 261 268
all 269
* 105 105
+ 271 17
* 102 182
* 104 104
+ 274 254
* 0 228
* 102 216
+ 276 277
+ 275 278
+ 273 279
= 272 280
+ 279 1
= 282 18
+ 271 1
+ 273 5
= 284 285
imp 283 286
imp 281 287
all 288
all 289
+ 102 104
* 291 291
+ 292 17
v n8
* 294 244
+ 295 78
= 293 296
+ 292 1
+ 295 5
= 298 299
imp 82 300
imp 297 301
all 302
all 303
all 304
+ 294 102
* 306 306
+ 307 17
= 308 79
+ 307 1
= 310 84
imp 82 311
imp 309 312
all 313
all 314
all 315
all 316
hyp
spec 92 185 318
spec 317 187 319
spec 305 200 320
spec 290 208 321
spec 270 188 322
spec 242 0 323
* 0 130
* 77 0
+ 325 326
+ 185 327
+ 328 208
* 0 0
+ 187 330
+ 0 331
+ 332 200
= 329 333
+ 185 332
+ 187 328
= 335 336
+ 226 330
+ 0 338
+ 182 339
* 0 225
* 75 0
+ 341 342
+ 182 343
+ 226 344
= 340 345
+ 344 1
+ 339 232
= 347 348
= 238 233
imp 349 350
imp 346 351
+ 253 330
+ 0 353
+ 244 354
* 0 185
* 104 0
+ 356 357
+ 244 358
+ 253 359
= 355 360
+ 359 1
+ 354 5
= 362 363
imp 364 267
imp 361 365
all 366
* 0 182
* 102 0
+ 368 369
+ 271 370
+ 273 371
= 272 372
+ 371 1
= 374 18
imp 375 286
imp 373 376
all 377
all 378
spec 305 328 320
spec 379 332 380
spec 367 200 381
spec 352 208 382
= 340 1
* 1 77
* 1 385
* 5 77
* 1 387
* 5 387
+ 202 194
+ 202 390
+ 195 391
+ 389 392
+ 388 393
+ 388 394
+ 386 395
= 1 345
= 345 1
+ 388 389
+ 388 399
+ 386 400
+ 401 392
* 5 75
* 5 403
* 17 75
* 5 405
* 17 405
+ 406 407
+ 406 408
+ 404 409
+ 214 227
+ 214 411
+ 194 412
+ 410 413
= 414 1
+ 400 392
+ 386 416
+ 409 413
+ 404 418
+ 404 1
= 419 420
= 418 1
+ 399 392
+ 388 423
+ 408 413
+ 406 425
+ 406 1
= 426 427
+ 408 1
+ 407 1
+ 406 430
= 429 431
* 78 104
* 17 433
+ 434 5
+ 435 1
+ 434 8
= 436 437
all 438
spec 23 388 318
spec 439 389 440
spec 432 392 441
refl 424
law 443
subst 428 423 394 442 444
+ 409 1
+ 406 429
= 446 447
spec 439 399 440
spec 448 392 449
subst 422 424 395 445 450
refl 417
law 452
subst 421 416 395 451 453
+ 410 1
+ 404 446
= 455 456
* 17 104
* 17 458
+ 459 5
+ 460 1
+ 459 8
= 461 462
all 463
spec 23 386 318
spec 464 400 465
spec 457 392 466
subst 415 417 396 454 467
+ 401 328
+ 410 344
= 470 455
= 344 1
+ 392 0
add0 392
law 474
+ 392 327
+ 413 343
+ 413 1
= 477 478
= 343 1
+ 0 0
add0 0
law 482
+ 0 326
+ 0 342
= 485 2
mul0 77
law 487
refl 484
law 489
subst 486 326 0 488 490
+ 1 342
= 343 492
= 341 1
+ 51 125
+ 51 495
+ 126 496
* 0 497
spec 43 497 318
= 341 42
= 225 1
* 13 13
* 94 94
= 503 1
+ 126 51
+ 505 495
+ 125 219
+ 507 1
+ 219 1
+ 125 509
= 508 510
+ 195 5
+ 512 1
+ 195 8
= 513 514
all 515
spec 23 126 318
spec 516 51 517
spec 511 495 518
* 1 13
* 5 13
+ 520 521
* 5 94
* 17 94
+ 523 524
= 525 1
+ 505 521
+ 507 524
= 528 508
= 524 1
+ 46 125
+ 56 195
+ 1 195
= 532 533
* 1 17
= 57 535
spec 53 5 318
spec 536 1 537
refl 531
law 539
subst 534 46 51 538 540
* 78 8
+ 152 146
= 542 543
all 544
spec 61 5 318
spec 545 1 546
spec 59 5 547
subst 530 531 495 541 548
refl 527
law 550
subst 529 521 495 549 551
+ 1 524
= 525 553
* 5 8
+ 125 46
= 555 556
spec 61 1 318
spec 60 1 558
spec 557 5 559
refl 522
law 561
subst 554 520 505 560 562
subst 526 527 506 552 563
* 94 1
+ 46 57
= 565 566
spec 67 1 318
spec 66 5 568
spec 567 13 569
subst 504 522 506 564 570
subst 504 506 497 519 571
* 13 8
* 94 18
= 574 565
+ 1 17
= 25 576
spec 15 5 318
spec 577 1 578
refl 573
law 580
subst 575 8 13 579 581
* 1 18
= 225 583
refl 130
law 585
subst 584 8 13 579 586
subst 501 573 502 582 587
subst 501 502 497 572 588
refl 325
law 590
subst 500 130 497 589 591
subst 494 498 0 499 592
refl 327
law 594
subst 493 325 0 593 595
subst 480 484 481 491 596
subst 480 481 0 483 597
refl 476
law 599
subst 479 327 0 598 600
+ 1 343
= 344 602
+ 17 78
* 604 604
+ 78 77
* 606 606
= 607 1
+ 195 202
+ 609 390
+ 194 214
+ 611 1
+ 214 1
+ 194 613
= 612 614
+ 227 5
+ 616 1
+ 227 8
= 617 618
all 619
spec 23 195 318
spec 620 202 621
spec 615 390 622
* 17 604
* 78 604
+ 624 625
* 78 606
* 77 606
+ 627 628
= 629 1
+ 609 625
+ 611 628
= 632 612
= 628 1
+ 203 194
+ 215 227
+ 1 227
= 636 637
= 144 385
spec 53 78 318
spec 639 17 640
refl 635
law 642
subst 638 203 202 641 643
* 77 81
+ 215 144
= 645 646
* 75 8
+ 143 150
= 648 649
all 650
spec 61 78 318
spec 651 17 652
spec 647 78 653
subst 634 635 390 644 654
refl 631
law 656
subst 633 625 390 655 657
+ 1 628
= 629 659
* 78 81
+ 194 146
= 661 662
* 77 8
+ 149 144
= 664 665
all 666
spec 61 17 318
spec 667 17 668
spec 663 78 669
refl 626
law 671
subst 660 624 609 670 672
subst 630 631 610 658 673
* 606 1
+ 146 144
= 675 676
* 84 1
+ 144 46
= 678 679
all 680
spec 67 17 318
spec 681 78 682
spec 677 604 683
subst 608 626 610 674 684
subst 608 610 392 623 685
* 604 184
* 606 79
= 688 675
+ 1 77
= 108 690
spec 15 78 318
spec 691 17 692
refl 687
law 694
subst 689 184 604 693 695
* 1 79
= 182 697
refl 185
law 699
subst 698 184 604 693 700
subst 183 687 605 696 701
subst 183 605 392 686 702
refl 328
law 704
subst 603 185 392 703 705
subst 472 476 473 601 706
subst 472 473 392 475 707
refl 469
law 709
subst 471 328 392 708 710
+ 1 344
= 345 712
= 226 1
* 77 497
+ 219 195
+ 219 716
+ 125 717
* 75 718
= 719 1
* 77 126
* 77 496
+ 721 722
* 75 125
* 75 717
+ 724 725
= 726 1
+ 386 722
+ 404 725
= 729 420
= 725 1
* 77 51
* 77 495
+ 732 733
* 75 219
* 75 716
+ 735 736
= 737 1
+ 388 733
+ 406 736
= 740 427
= 736 1
* 77 125
+ 732 743
* 75 195
+ 735 745
= 746 1
+ 388 743
+ 406 745
= 749 427
= 745 1
* 5 149
* 75 17
* 17 753
= 754 57
* 1 75
= 150 756
spec 53 77 318
spec 757 5 758
refl 752
law 760
subst 755 149 387 759 761
* 387 5
* 405 1
* 17 150
= 764 765
* 152 1
* 78 46
= 767 768
all 769
spec 73 5 318
spec 770 77 771
spec 766 5 772
* 149 5
* 753 17
= 775 535
refl 774
law 777
subst 776 149 387 759 778
= 1 775
* 753 1
* 75 57
= 781 782
* 104 5
* 784 1
* 104 46
= 785 786
all 787
spec 73 77 318
spec 788 5 789
spec 783 5 790
subst 780 774 743 791 778
subst 751 774 763 779 792
subst 751 763 752 773 793
subst 751 752 389 762 794
refl 748
law 796
subst 750 743 389 795 797
+ 1 745
= 746 799
= 735 1
* 1 149
* 5 753
= 803 46
refl 802
law 805
subst 804 149 387 759 806
* 385 5
* 403 1
* 5 150
= 809 810
spec 73 1 318
spec 72 77 812
spec 811 5 813
* 144 5
* 143 17
= 816 535
spec 757 1 758
refl 815
law 819
subst 817 144 385 818 820
= 1 816
* 143 1
* 75 46
= 823 824
spec 788 1 789
spec 825 5 826
subst 822 815 732 827 820
subst 801 815 808 821 828
subst 801 808 802 814 829
subst 801 802 388 807 830
refl 744
law 832
subst 800 732 388 831 833
subst 747 748 399 798 834
* 75 509
+ 735 150
= 836 837
* 104 8
* 104 1
+ 784 840
= 839 841
all 842
spec 61 77 318
spec 843 51 844
spec 838 125 845
subst 742 744 399 835 846
refl 739
law 848
subst 741 733 399 847 849
+ 1 736
= 737 851
refl 734
law 853
subst 852 732 388 831 854
subst 738 739 400 850 855
spec 838 495 845
subst 731 734 400 856 857
refl 728
law 859
subst 730 722 400 858 860
+ 1 725
= 726 862
= 724 1
* 1 144
* 5 143
= 866 46
refl 865
law 868
subst 867 144 385 818 869
* 385 1
spec 811 1 813
* 144 1
* 143 5
= 874 51
refl 873
law 876
subst 875 144 385 818 877
= 1 874
spec 825 1 826
subst 879 873 721 880 877
subst 864 873 871 878 881
subst 864 871 865 872 882
subst 864 865 386 870 883
refl 723
law 885
subst 863 721 386 884 886
subst 727 728 401 861 887
+ 125 1
* 75 889
+ 724 150
= 890 891
spec 843 126 844
spec 892 496 893
subst 720 723 401 888 894
= 226 150
refl 187
law 897
subst 896 130 497 589 898
subst 714 715 401 895 899
refl 336
law 901
subst 713 187 401 900 902
subst 398 469 402 711 903
subst 398 402 396 468 904
subst 397 336 396 905 902
+ 392 401
+ 413 410
= 908 1
+ 389 391
+ 388 910
+ 388 911
+ 386 912
+ 195 913
+ 407 412
+ 406 915
+ 406 916
+ 404 917
+ 194 918
= 919 1
+ 195 912
+ 386 921
+ 194 917
+ 404 923
= 924 420
= 923 1
+ 195 911
+ 388 927
+ 194 916
+ 406 929
= 930 427
= 929 1
+ 195 910
+ 388 933
+ 194 915
+ 406 935
= 936 427
+ 194 430
+ 194 1
+ 407 939
= 938 940
+ 227 1
+ 5 942
= 618 943
all 944
spec 34 195 318
spec 945 389 946
spec 941 391 947
refl 934
law 949
subst 937 933 393 948 950
+ 194 427
+ 406 939
= 952 953
spec 945 388 946
spec 954 910 955
subst 932 934 394 951 956
refl 928
law 958
subst 931 927 394 957 959
spec 954 911 955
subst 926 928 395 960 961
refl 922
law 963
subst 925 921 395 962 964
+ 194 420
+ 404 939
= 966 967
spec 945 386 946
spec 968 912 969
subst 920 922 396 965 970
+ 391 401
+ 195 972
+ 412 410
+ 194 974
= 975 939
= 974 1
+ 389 390
+ 388 978
+ 388 979
+ 386 980
+ 202 981
+ 407 411
+ 406 983
+ 406 984
+ 404 985
+ 214 986
= 987 1
+ 202 980
+ 386 989
+ 214 985
+ 404 991
= 992 420
= 991 1
+ 202 979
+ 388 995
+ 214 984
+ 406 997
= 998 427
= 997 1
+ 202 978
+ 388 1001
+ 214 983
+ 406 1003
= 1004 427
+ 214 430
+ 407 613
= 1006 1007
+ 245 8
+ 245 1
+ 5 1010
= 1009 1011
all 1012
spec 34 202 318
spec 1013 389 1014
spec 1008 390 1015
refl 1002
law 1017
subst 1005 1001 910 1016 1018
+ 214 427
+ 406 613
= 1020 1021
spec 1013 388 1014
spec 1022 978 1023
subst 1000 1002 911 1019 1024
refl 996
law 1026
subst 999 995 911 1025 1027
spec 1022 979 1023
subst 994 996 912 1028 1029
refl 990
law 1031
subst 993 989 912 1030 1032
+ 214 420
+ 404 613
= 1034 1035
spec 1013 386 1014
spec 1036 980 1037
subst 988 990 913 1033 1038
+ 390 401
+ 202 1040
+ 411 410
+ 214 1042
= 1043 613
= 1042 1
+ 389 194
+ 388 1046
+ 388 1047
+ 386 1048
+ 202 1049
+ 407 227
+ 406 1051
+ 406 1052
+ 404 1053
+ 214 1054
= 1055 1
+ 202 1048
+ 386 1057
+ 214 1053
+ 404 1059
= 1060 420
= 1059 1
+ 202 1047
+ 388 1063
+ 214 1052
+ 406 1065
= 1066 427
= 1065 1
+ 202 1046
+ 388 1069
+ 214 1051
+ 406 1071
= 1072 427
spec 1008 194 1015
refl 1070
law 1075
subst 1073 1069 978 1074 1076
spec 1022 1046 1023
subst 1068 1070 979 1077 1078
refl 1064
law 1080
subst 1067 1063 979 1079 1081
spec 1022 1047 1023
subst 1062 1064 980 1082 1083
refl 1058
law 1085
subst 1061 1057 980 1084 1086
spec 1036 1048 1037
subst 1056 1058 981 1087 1088
+ 194 401
+ 202 1090
+ 227 410
+ 214 1092
= 1093 613
= 1092 1
+ 194 400
+ 386 1096
+ 227 409
+ 404 1098
= 1099 420
= 1098 1
+ 194 399
+ 388 1102
+ 227 408
+ 406 1104
= 1105 427
= 1104 1
+ 194 389
+ 388 1108
+ 227 407
+ 406 1110
= 1111 427
= 942 637
spec 15 194 318
spec 1113 389 1114
refl 1109
law 1116
subst 1112 1108 1046 1115 1117
+ 227 427
+ 406 942
= 1119 1120
+ 254 8
+ 254 1
+ 5 1123
= 1122 1124
all 1125
spec 34 194 318
spec 1126 388 1127
spec 1121 389 1128
subst 1107 1109 1047 1118 1129
refl 1103
law 1131
subst 1106 1102 1047 1130 1132
spec 1121 399 1128
subst 1101 1103 1048 1133 1134
refl 1097
law 1136
subst 1100 1096 1048 1135 1137
+ 227 420
+ 404 942
= 1139 1140
spec 1126 386 1127
spec 1141 400 1142
subst 1095 1097 1049 1138 1143
refl 1091
law 1145
subst 1094 1090 1049 1144 1146
+ 411 1
+ 214 942
= 1148 1149
+ 245 5
+ 1151 1
= 1152 1009
all 1153
spec 23 202 318
spec 1154 194 1155
spec 1150 401 1156
subst 1045 1091 1050 1147 1157
subst 1045 1050 981 1089 1158
refl 1041
law 1160
subst 1044 1040 981 1159 1161
+ 412 1
+ 214 1148
= 1163 1164
spec 1154 390 1155
spec 1165 401 1166
subst 977 1041 982 1162 1167
subst 977 982 913 1039 1168
refl 973
law 1170
subst 976 972 913 1169 1171
+ 194 1163
= 478 1173
spec 620 391 621
spec 1174 401 1175
subst 909 973 914 1172 1176
subst 909 914 396 971 1177
+ 392 332
+ 413 339
= 1180 478
= 339 1
+ 0 401
spec 3 401 318
= 339 2
= 338 1
+ 401 0
add0 401
law 1188
+ 401 330
+ 410 330
= 1191 455
mul0 0
law 1193
refl 1190
law 1195
subst 1192 330 0 1194 1196
+ 1 330
= 338 1198
refl 331
law 1200
subst 1199 187 401 900 1201
subst 1186 1190 1187 1197 1202
subst 1186 1187 401 1189 1203
refl 332
law 1205
subst 1185 331 401 1204 1206
subst 1182 1183 401 1184 1207
refl 1179
law 1209
subst 1181 332 401 1208 1210
+ 1 339
= 340 1212
refl 335
law 1214
subst 1213 185 392 703 1215
subst 384 1179 907 1211 1216
subst 384 907 396 1178 1217
subst 384 396 336 906 1218
mp 337 383 1219
+ 200 332
+ 208 328
= 1221 1222
+ 223 344
= 235 1224
+ 344 223
+ 1 232
= 1226 1227
imp 1225 1228
+ 5 251
+ 1 259
= 1230 1231
imp 264 1232
all 1233
+ 1 279
= 94 1235
imp 283 1236
all 1237
all 1238
spec 100 200 318
spec 1239 208 1240
spec 1234 328 1241
spec 1229 332 1242
+ 199 331
+ 207 327
= 1244 1245
+ 196 0
+ 204 185
= 1247 1248
+ 228 0
+ 216 182
= 1250 1251
+ 231 1
+ 222 343
= 1253 1254
+ 232 2
= 1256 1224
imp 1255 1257
imp 1252 1258
+ 255 0
+ 247 244
= 1260 1261
+ 258 1
+ 250 5
= 1263 1264
+ 259 2
+ 244 5
+ 251 1267
= 1266 1268
imp 1265 1269
imp 1262 1270
all 1271
+ 275 0
* 75 104
* 104 75
+ 1274 1275
+ 1276 271
= 1273 1277
+ 278 1
= 1279 18
+ 279 2
+ 1276 17
+ 271 5
+ 1282 1283
= 1281 1284
imp 1280 1285
imp 1278 1286
all 1287
all 1288
* 102 102
+ 1290 274
+ 1291 0
* 104 102
* 102 104
+ 1293 1294
+ 1295 292
= 1292 1296
+ 1291 78
+ 1298 2
+ 1295 17
+ 292 5
+ 1300 1301
= 1299 1302
imp 82 1303
imp 1297 1304
all 1305
all 1306
all 1307
* 294 294
+ 1309 1290
+ 1310 77
* 102 294
* 294 102
+ 1312 1313
+ 1314 307
= 1311 1315
+ 1310 78
+ 1317 108
+ 1314 17
+ 307 5
+ 1319 1320
= 1318 1321
imp 82 1322
imp 1316 1323
all 1324
all 1325
all 1326
all 1327
v n9
* 1329 1329
+ 1330 1309
+ 1331 77
* 294 1329
* 1329 294
+ 1333 1334
+ 1335 75
= 1332 1336
+ 1331 78
+ 1338 108
+ 1335 17
+ 1340 111
= 1339 1341
imp 82 1342
imp 1337 1343
all 1344
all 1345
all 1346
all 1347
all 1348
v n10
* 1350 1350
+ 1351 1330
+ 1352 77
= 1353 105
+ 1352 78
+ 1355 108
= 1356 112
imp 82 1357
imp 1354 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
spec 122 196 318
spec 1365 204 1366
spec 1349 185 1367
spec 1328 0 1368
spec 1308 199 1369
spec 1289 207 1370
spec 1272 327 1371
spec 1259 331 1372
= 203 0
= 144 0
+ 227 126
+ 1376 0
+ 385 144
* 108 108
+ 1378 1379
= 1377 1380
imp 1375 1381
mp 135 318 318
spec 134 78 1383
spec 1382 17 1384
mp 1374 1385 318
mp 1249 1373 1386
= 1245 1244
+ 222 1
+ 231 338
= 1389 1390
= 1390 1389
imp 1391 1392
+ 250 1
+ 258 5
= 1394 1395
= 1395 1394
imp 1396 1397
all 1398
* 102 228
* 0 216
+ 1400 1401
+ 1402 1
= 1403 18
= 18 1403
imp 1404 1405
all 1406
all 1407
spec 141 207 318
spec 1408 199 1409
spec 1399 331 1410
spec 1393 327 1411
+ 77 0
+ 0 77
= 1413 1414
+ 75 0
+ 0 75
= 1416 1417
+ 217 1
+ 220 225
= 1419 1420
+ 341 150
+ 222 1422
+ 226 42
+ 231 1424
= 1423 1425
imp 1421 1426
imp 1418 1427
+ 104 0
+ 0 104
= 1429 1430
+ 196 1
+ 204 5
= 1432 1433
* 0 5
+ 1435 840
+ 250 1436
+ 784 42
+ 258 1438
= 1437 1439
imp 1434 1440
imp 1431 1441
all 1442
+ 102 0
+ 0 102
= 1444 1445
+ 228 1
= 1447 18
* 0 17
+ 1400 1449
* 102 1
+ 1435 1451
+ 1450 1452
+ 276 168
* 102 5
+ 1455 42
+ 1454 1456
= 1453 1457
imp 1448 1458
imp 1446 1459
all 1460
all 1461
+ 294 0
+ 0 294
= 1463 1464
* 294 78
+ 1466 1449
* 294 1
+ 1435 1468
+ 1467 1469
* 0 78
* 294 17
+ 1471 1472
* 294 5
+ 1474 42
+ 1473 1475
= 1470 1476
imp 82 1477
imp 1465 1478
all 1479
all 1480
all 1481
+ 1329 77
+ 0 1329
= 1483 1484
* 1329 78
+ 1486 1449
* 1329 1
+ 149 1488
+ 1487 1489
* 1329 17
+ 1471 1491
* 1329 5
+ 1493 144
+ 1492 1494
= 1490 1495
imp 82 1496
imp 1485 1497
all 1498
all 1499
all 1500
all 1501
+ 1350 77
= 1503 1417
* 1350 78
+ 1505 1449
+ 1506 151
* 1350 17
+ 1471 1508
+ 1509 145
= 1507 1510
imp 82 1511
imp 1504 1512
all 1513
all 1514
all 1515
all 1516
all 1517
v n11
+ 1519 77
= 1520 105
* 1519 78
+ 1522 164
+ 1523 151
* 1519 17
+ 167 1525
+ 1526 145
= 1524 1527
imp 82 1528
imp 1521 1529
all 1530
all 1531
all 1532
all 1533
all 1534
all 1535
spec 180 77 318
spec 1536 0 1537
spec 1518 77 1538
spec 1502 0 1539
spec 1482 127 1540
spec 1462 129 1541
spec 1443 130 1542
spec 1428 0 1543
= 1416 1
= 1 1417
spec 3 77 318
refl 1414
law 1548
subst 1546 1414 77 1547 1549
add0 77
law 1551
subst 1545 77 1414 1550 1552
mp 1415 1544 1553
= 57 0
+ 195 126
+ 1556 0
+ 535 57
* 25 25
+ 1558 1559
= 1557 1560
imp 1555 1561
spec 134 5 1383
spec 1562 1 1563
mp 124 1564 318
mp 132 1554 1565
mp 1388 1412 1566
mp 1246 1387 1567
mp 1223 1243 1568
mp 334 1220 1569
mp 213 324 1570
mp 210 1571 318
subst 191 189 189 193 1572
= 1 190
+ 1 0
= 190 1575
refl 186
law 1577
subst 1576 185 392 703 1578
subst 191 473 392 475 1579
subst 1574 186 392 1580 1578
subst 183 392 186 1581 703
subst 183 186 189 1573 1582
intro 1583
intro 1584
intro 1585
gen 1586
gen 1587
gen 1588
gen 1589
gen 1590
intro 1591
intro 1592
* 75 78
* 77 17
+ 1594 1595
+ 1596 151
+ 215 753
+ 1598 145
= 1597 1599
+ 165 1598
+ 169 1596
= 1601 1602
* 294 77
+ 1604 163
+ 246 167
+ 1605 1606
* 102 77
+ 1608 1466
* 104 77
+ 1610 1594
+ 1609 1611
= 1607 1612
+ 1611 1
+ 164 143
+ 1606 1615
= 1614 1616
+ 1605 1
+ 1609 1615
= 1618 1619
imp 1617 1620
imp 1613 1621
* 1329 75
+ 1623 1604
+ 1275 1608
+ 1624 1625
* 294 75
* 1329 77
+ 1627 1628
* 102 75
+ 1630 1610
+ 1629 1631
= 1626 1632
+ 1631 1
+ 1625 5
= 1634 1635
+ 1624 1
+ 1629 5
= 1637 1638
imp 1636 1639
imp 1633 1640
all 1641
* 1350 104
+ 1643 1623
+ 1644 17
* 1329 104
* 1350 75
+ 1646 1647
* 294 104
+ 1649 1630
+ 1648 1650
= 1645 1651
+ 1650 1
= 1653 18
+ 1644 1
+ 1648 5
= 1655 1656
imp 1654 1657
imp 1652 1658
all 1659
all 1660
* 1519 102
+ 1662 1643
+ 1663 17
* 1350 102
* 1519 104
+ 1665 1666
+ 1667 78
= 1664 1668
+ 1663 1
+ 1667 5
= 1670 1671
imp 82 1672
imp 1669 1673
all 1674
all 1675
all 1676
v n12
* 1678 294
+ 1679 1662
+ 1680 17
= 1681 79
+ 1680 1
= 1683 84
imp 82 1684
imp 1682 1685
all 1686
all 1687
all 1688
all 1689
spec 92 165 318
spec 1690 169 1691
spec 1677 1596 1692
spec 1661 1598 1693
spec 1642 145 1694
spec 1622 151 1695
+ 294 75
= 1697 291
+ 1604 1451
+ 246 840
+ 1699 1700
+ 1608 1468
+ 1610 150
+ 1702 1703
= 1701 1704
imp 1698 1705
+ 1329 104
= 1707 306
+ 1493 1468
+ 784 1451
+ 1709 1710
+ 1474 1488
+ 1455 840
+ 1712 1713
= 1711 1714
imp 1708 1715
all 1716
+ 1350 17
+ 1329 294
= 1718 1719
* 1350 5
+ 1721 1488
+ 56 1468
+ 1722 1723
* 1350 1
+ 1493 1725
+ 1474 57
+ 1726 1727
= 1724 1728
imp 1720 1729
all 1730
all 1731
+ 1519 17
+ 1350 78
= 1733 1734
* 1519 5
+ 1736 1725
+ 1737 147
* 1519 1
+ 1721 1739
+ 1740 153
= 1738 1741
imp 1735 1742
all 1743
all 1744
all 1745
+ 1678 17
= 1747 79
* 1678 5
+ 1749 144
+ 1750 147
* 1678 1
+ 149 1752
+ 1753 153
= 1751 1754
imp 1748 1755
all 1756
all 1757
all 1758
all 1759
spec 161 102 318
spec 1760 104 1761
spec 1746 75 1762
spec 1732 77 1763
spec 1717 78 1764
spec 1706 17 1765
mp 106 1766 318
mp 1603 1696 1767
* 78 75
* 17 77
+ 1769 1770
+ 1771 151
+ 405 214
+ 1773 145
= 1772 1774
+ 1596 1773
+ 1598 1771
= 1776 1777
+ 433 245
+ 1611 1779
* 77 104
+ 1781 1769
+ 1606 1782
= 1780 1783
+ 1782 1
+ 1779 1615
= 1785 1786
imp 1787 1617
imp 1784 1788
* 77 102
+ 1790 1274
+ 1631 1791
* 75 102
+ 1793 1781
+ 1625 1794
= 1792 1795
+ 1794 1
+ 1791 5
= 1797 1798
imp 1799 1636
imp 1796 1800
all 1801
+ 1650 17
+ 1294 1627
* 104 294
+ 1805 1793
+ 1804 1806
= 1803 1807
+ 1806 1
= 1809 18
+ 1804 5
= 1653 1811
imp 1810 1812
imp 1808 1813
all 1814
all 1815
* 1329 102
+ 1817 1649
+ 1818 17
+ 1313 1646
+ 1820 78
= 1819 1821
+ 1818 1
+ 1820 5
= 1823 1824
imp 82 1825
imp 1822 1826
all 1827
all 1828
all 1829
* 1350 294
+ 1831 1817
+ 1832 17
= 1833 79
+ 1832 1
= 1835 84
imp 82 1836
imp 1834 1837
all 1838
all 1839
all 1840
all 1841
spec 92 1596 318
spec 1842 1598 1843
spec 1830 1771 1844
spec 1816 1773 1845
spec 1802 145 1846
spec 1789 151 1847
= 1780 1
+ 214 1769
+ 405 1850
+ 1770 1851
= 1 1783
= 1783 1
+ 1770 1769
+ 1773 1855
+ 1769 1781
+ 1779 1857
= 1858 1
+ 1770 1850
+ 405 1860
+ 1769 1
+ 433 1862
+ 433 1
+ 1769 1864
= 1863 1865
+ 1790 8
+ 1790 1
+ 5 1868
= 1867 1869
all 1870
spec 34 405 318
spec 1871 1770 1872
spec 1866 1850 1873
+ 214 1855
+ 405 1875
+ 245 1857
+ 433 1877
= 1878 1864
+ 245 1862
+ 1769 1010
= 1880 1881
+ 1274 8
+ 1274 1
+ 5 1884
= 1883 1885
all 1886
spec 34 214 318
spec 1887 1770 1888
spec 1882 1769 1889
refl 1876
law 1891
subst 1879 1875 1860 1890 1892
+ 1779 1
+ 433 1010
= 1894 1895
+ 1790 5
+ 1897 1
= 1898 1867
all 1899
spec 23 405 318
spec 1900 214 1901
spec 1896 1855 1902
subst 1859 1876 1861 1893 1903
subst 1859 1861 1852 1874 1904
+ 1773 1771
+ 1779 1782
= 1907 1894
+ 1781 1
+ 1 1781
= 1909 1910
spec 15 1769 318
spec 1911 1770 1912
refl 1906
law 1914
subst 1908 1771 1855 1913 1915
+ 1 1782
= 1783 1917
= 1606 1
+ 214 405
+ 1 245
= 1010 1921
spec 15 214 318
spec 1922 405 1923
+ 214 753
+ 245 167
= 1926 1010
* 1 104
= 840 1928
spec 53 75 318
spec 1929 17 1930
refl 1925
law 1932
subst 1927 753 405 1931 1933
+ 1 167
= 1606 1935
spec 757 78 758
refl 1598
law 1938
subst 1936 215 214 1937 1939
subst 1919 1925 1920 1934 1940
subst 1919 1920 1773 1924 1941
refl 1777
law 1943
subst 1918 1598 1773 1942 1944
subst 1854 1906 1856 1916 1945
subst 1854 1856 1852 1905 1946
subst 1853 1777 1852 1947 1944
+ 1855 1773
+ 1857 1779
= 1950 1
+ 1769 1773
+ 1770 1952
+ 1781 1779
+ 1769 1954
= 1955 1862
= 1954 1
+ 1769 214
+ 405 1958
+ 1781 245
+ 433 1960
= 1961 1864
spec 1911 214 1912
refl 1959
law 1964
subst 1962 1958 1850 1963 1965
+ 1781 1864
+ 433 1909
= 1967 1968
+ 1793 8
+ 1793 1
+ 5 1971
= 1970 1972
all 1973
spec 34 1769 318
spec 1974 405 1975
spec 1969 214 1976
subst 1957 1959 1851 1966 1977
refl 1953
law 1979
subst 1956 1952 1851 1978 1980
+ 1857 1
+ 1769 1909
= 1982 1983
+ 1781 5
+ 1985 1
+ 1781 8
= 1986 1987
all 1988
spec 23 1770 318
spec 1989 1769 1990
spec 1984 1773 1991
subst 1951 1953 1852 1981 1992
+ 1 1779
= 1780 1994
= 1611 1
+ 1769 1595
+ 1781 1594
= 1998 1909
spec 757 17 758
refl 1997
law 2001
subst 1999 1595 1770 2000 2002
+ 1 1594
= 1611 2004
spec 1929 78 1930
refl 1596
law 2007
subst 2005 1594 1769 2006 2008
subst 1996 1997 1771 2003 2009
subst 1996 1771 1855 1913 2010
refl 1776
law 2012
subst 1995 1596 1855 2011 2013
subst 1849 1949 1852 1993 2014
subst 1849 1852 1777 1948 2015
mp 1778 1848 2016
+ 403 385
+ 2018 151
+ 756 387
+ 2020 145
= 2019 2021
+ 1771 2020
+ 1773 2018
= 2023 2024
* 5 104
+ 2026 405
+ 1782 2027
+ 458 403
+ 1779 2029
= 2028 2030
+ 2029 1
+ 2027 1615
= 2032 2033
imp 2034 1787
imp 2031 2035
* 17 102
+ 2037 433
+ 1794 2038
* 78 102
+ 2040 458
+ 1791 2041
= 2039 2042
+ 2041 1
+ 2038 5
= 2044 2045
imp 2046 1799
imp 2043 2047
all 2048
+ 1806 17
* 75 294
+ 2051 1293
* 77 294
+ 2053 2040
+ 2052 2054
= 2050 2055
+ 2054 1
= 2057 18
+ 2052 5
= 1809 2059
imp 2058 2060
imp 2056 2061
all 2062
all 2063
* 102 1329
+ 2065 1805
+ 2066 17
* 104 1329
+ 2068 1312
+ 2069 78
= 2067 2070
+ 2066 1
+ 2069 5
= 2072 2073
imp 82 2074
imp 2071 2075
all 2076
all 2077
all 2078
* 294 1350
+ 2080 2065
+ 2081 17
= 2082 79
+ 2081 1
= 2084 84
imp 82 2085
imp 2083 2086
all 2087
all 2088
all 2089
all 2090
spec 92 1771 318
spec 2091 1773 2092
spec 2079 2018 2093
spec 2064 2020 2094
spec 2049 145 2095
spec 2036 151 2096
= 84 184
+ 1781 146
+ 2026 57
+ 2099 2100
+ 433 144
+ 458 46
+ 2102 2103
= 2101 2104
imp 2098 2105
= 110 243
+ 784 150
+ 56 144
+ 2108 2109
+ 143 840
+ 149 57
+ 2111 2112
= 2110 2113
imp 2107 2114
all 2115
all 2116
+ 102 17
+ 104 78
= 2118 2119
+ 1713 147
+ 1710 153
= 2121 2122
imp 2120 2123
all 2124
all 2125
all 2126
+ 294 17
= 2128 79
+ 1474 144
+ 2130 147
+ 149 1468
+ 2132 153
= 2131 2133
imp 2129 2134
all 2135
all 2136
all 2137
all 2138
spec 161 78 318
spec 2139 17 2140
spec 2127 5 2141
spec 2117 1 2142
spec 157 75 2143
spec 2106 77 2144
mp 82 2145 318
mp 2025 2097 2146
+ 753 784
+ 2029 2148
= 2149 1
+ 387 403
+ 756 2151
+ 385 2152
= 1 2033
= 2033 1
+ 385 403
+ 2020 2156
+ 403 458
+ 2027 2158
= 2159 1
+ 385 2151
+ 756 2161
+ 403 1
+ 2026 2163
+ 2026 1
+ 403 2165
= 2164 2166
+ 2037 8
+ 2037 1
+ 5 2169
= 2168 2170
all 2171
spec 34 756 318
spec 2172 385 2173
spec 2167 2151 2174
+ 387 2156
+ 756 2176
+ 405 2158
+ 2026 2178
= 2179 2165
+ 405 2163
+ 405 1
+ 403 2182
= 2181 2183
+ 433 8
+ 5 1864
= 2185 2186
all 2187
spec 34 387 318
spec 2188 385 2189
spec 2184 403 2190
refl 2177
law 2192
subst 2180 2176 2161 2191 2193
+ 2027 1
+ 2026 2182
= 2195 2196
+ 2037 5
+ 2198 1
= 2199 2168
all 2200
spec 23 756 318
spec 2201 387 2202
spec 2197 2156 2203
subst 2160 2177 2162 2194 2204
subst 2160 2162 2153 2175 2205
= 2033 2195
= 1615 1
+ 458 1
+ 1 458
= 2209 2210
spec 15 403 318
spec 2211 385 2212
+ 403 144
+ 458 143
= 2215 2209
refl 2214
law 2217
subst 2216 144 385 818 2218
+ 1 143
= 1615 2220
spec 1929 5 1930
refl 145
law 2223
subst 2221 143 403 2222 2224
subst 2208 2214 2018 2219 2225
subst 2208 2018 2156 2213 2226
refl 2021
law 2228
subst 2207 145 2156 2227 2229
subst 2155 2157 2153 2206 2230
subst 2154 2021 2153 2231 2229
+ 2156 2020
+ 2158 2027
= 2234 1
+ 403 2020
+ 385 2236
+ 458 2027
+ 403 2238
= 2239 2163
= 2238 1
+ 403 387
+ 756 2242
+ 458 405
+ 2026 2244
= 2245 2165
spec 2211 387 2212
refl 2243
law 2248
subst 2246 2242 2151 2247 2249
+ 458 2165
+ 2026 2209
= 2251 2252
+ 2040 8
+ 2040 1
+ 5 2255
= 2254 2256
all 2257
spec 34 403 318
spec 2258 756 2259
spec 2253 387 2260
subst 2241 2243 2152 2250 2261
refl 2237
law 2263
subst 2240 2236 2152 2262 2264
+ 2158 1
+ 403 2209
= 2266 2267
+ 458 5
+ 2269 1
+ 458 8
= 2270 2271
all 2272
spec 23 385 318
spec 2273 403 2274
spec 2268 2020 2275
subst 2235 2237 2153 2265 2276
+ 2156 151
+ 2158 2148
= 2279 2266
= 2148 1
+ 387 756
+ 1 405
= 2182 2283
spec 15 387 318
spec 2284 756 2285
+ 387 150
+ 405 784
= 2288 2182
spec 1929 1 1930
refl 2287
law 2291
subst 2289 150 756 2290 2292
+ 1 784
= 2148 2294
refl 151
law 2296
subst 2295 149 387 759 2297
subst 2281 2287 2282 2293 2298
subst 2281 2282 2020 2286 2299
refl 2278
law 2301
subst 2280 151 2020 2300 2302
+ 1 2148
= 2149 2304
refl 2019
law 2306
subst 2305 2018 2156 2213 2307
subst 2150 2278 2233 2303 2308
subst 2150 2233 2153 2277 2309
subst 2150 2153 2021 2232 2310
mp 2022 2147 2311
mp 1775 2017 2312
mp 1600 1768 2313
intro 2314
intro 2315
gen 2316
gen 2317
gen 2318
gen 2319
gen 2320
gen 2321
gen 2322
gen 2323
mp 181 1593 2324
intro 2325
+ 203 149
+ 1615 2327
= 2328 1
* 76 5
* 79 1
+ 2330 2331
* 2119 17
* 243 5
+ 2333 2334
= 2335 1
* 79 5
+ 2337 2331
* 243 17
+ 2339 2334
= 2340 1
* 76 1
+ 2337 2342
* 2119 5
+ 2339 2344
= 2345 1
* 5 78
+ 2347 387
+ 756 2348
+ 535 2349
+ 1595 152
+ 2148 2351
= 1 2352
= 2352 1
+ 535 2347
+ 2020 2355
+ 2347 1770
+ 2027 2357
= 2358 1
+ 535 2348
+ 756 2360
+ 2347 1
+ 2026 2362
+ 2347 2165
= 2363 2364
spec 2172 535 2173
spec 2365 2348 2366
+ 387 2355
+ 756 2368
+ 405 2357
+ 2026 2370
= 2371 2165
= 2370 1
+ 387 2347
+ 535 2374
+ 405 1770
+ 2347 2376
= 2377 2362
spec 2284 2347 2285
refl 2375
law 2380
subst 2378 2374 2348 2379 2381
+ 405 2362
+ 2347 2182
= 2383 2384
spec 2188 535 2189
spec 2385 2347 2386
subst 2373 2375 2360 2382 2387
refl 2369
law 2389
subst 2372 2368 2360 2388 2390
spec 2197 2355 2203
subst 2359 2369 2361 2391 2392
subst 2359 2361 2350 2367 2393
+ 2020 153
+ 2027 2351
= 2396 2195
= 2351 1
+ 2347 535
+ 1770 1
+ 1 1770
= 2400 2401
spec 15 2347 318
spec 2402 535 2403
+ 2347 57
+ 1770 152
= 2406 2400
* 1 78
= 146 2408
spec 53 17 318
spec 2409 1 2410
refl 2405
law 2412
subst 2407 57 535 2411 2413
+ 1 152
= 2351 2415
spec 639 5 640
refl 153
law 2418
subst 2416 152 2347 2417 2419
subst 2398 2405 2399 2414 2420
subst 2398 2399 2355 2404 2421
refl 2395
law 2423
subst 2397 153 2355 2422 2424
+ 1 2351
= 2352 2426
refl 154
law 2428
subst 2427 151 2020 2300 2429
subst 2354 2395 2356 2425 2430
subst 2354 2356 2350 2394 2431
subst 2353 154 2350 2432 2429
+ 535 756
+ 2348 2434
+ 1770 405
+ 2347 2026
+ 2436 2437
= 2438 1
+ 535 2020
+ 2347 2440
+ 2347 2027
+ 1770 2442
= 2443 1
+ 2347 2020
+ 535 2445
+ 1770 2027
+ 2347 2447
= 2448 2362
+ 1770 2165
+ 2026 2400
= 2450 2451
+ 1769 8
+ 5 1862
= 2453 2454
all 2455
spec 34 2347 318
spec 2456 756 2457
spec 2452 387 2458
refl 2446
law 2460
subst 2449 2445 2349 2459 2461
+ 1770 2362
+ 2347 2400
= 2463 2464
spec 2456 535 2457
spec 2465 2020 2466
subst 2444 2446 2350 2462 2467
+ 387 2434
+ 2347 2469
+ 405 2437
+ 1770 2471
= 2472 2400
= 2471 1
+ 535 2282
+ 405 2026
+ 2347 2476
= 2477 2362
refl 2475
law 2479
subst 2478 2282 2020 2286 2480
spec 2385 756 2386
subst 2474 2475 2440 2481 2482
refl 2470
law 2484
subst 2473 2469 2440 2483 2485
+ 2436 1
+ 1770 2182
= 2487 2488
+ 1769 5
+ 2490 1
= 2491 2453
all 2492
spec 23 2347 318
spec 2493 387 2494
spec 2489 2434 2495
subst 2439 2470 2441 2486 2496
subst 2439 2441 2350 2468 2497
+ 2348 2342
+ 2436 2344
= 2500 2487
= 2344 1
+ 17 75
* 2503 1
+ 78 104
* 2505 5
= 2506 1
+ 57 150
+ 152 784
= 2509 1
+ 535 150
+ 2347 784
= 2512 2362
refl 2511
law 2514
subst 2513 150 756 2290 2515
= 2509 2294
refl 2508
law 2518
subst 2517 57 535 2411 2519
subst 2510 2511 2434 2516 2520
* 2505 1
+ 146 840
= 2522 2523
spec 681 75 682
spec 2524 1 2525
subst 2507 2508 2434 2521 2526
= 2344 51
+ 104 1
+ 1 104
= 2529 2530
spec 15 75 318
spec 2531 17 2532
refl 2342
law 2534
subst 2528 76 2503 2533 2535
subst 2502 2504 2434 2527 2536
refl 2499
law 2538
subst 2501 2342 2434 2537 2539
+ 1 2344
= 2345 2541
= 2339 1
* 606 5
+ 77 75
* 2545 17
= 2546 1
+ 152 149
+ 1595 753
= 2549 1
+ 2347 149
+ 1770 753
= 2552 2400
refl 2551
law 2554
subst 2553 149 387 759 2555
+ 1 753
= 2549 2557
refl 2548
law 2559
subst 2558 152 2347 2417 2560
subst 2550 2551 2348 2556 2561
* 2545 1
+ 144 150
= 2563 2564
* 111 1
+ 150 46
= 2566 2567
all 2568
spec 67 78 318
spec 2569 77 2570
spec 2565 5 2571
subst 2547 2548 2348 2562 2572
= 2339 535
+ 1 75
= 83 2575
spec 15 77 318
spec 2576 78 2577
refl 2337
law 2579
subst 2574 79 606 2578 2580
subst 2543 2544 2348 2573 2581
refl 2343
law 2583
subst 2542 2337 2348 2582 2584
subst 2346 2499 2435 2540 2585
subst 2346 2435 2350 2498 2586
subst 2346 2350 154 2433 2587
+ 2339 51
= 2340 2589
= 1 2119
refl 76
law 2592
subst 2591 76 79 318 2593
refl 2338
law 2595
subst 2590 79 76 2594 2596
subst 2341 2343 154 2588 2597
+ 535 2334
= 2335 2599
refl 2332
law 2601
subst 2600 76 79 318 2602
subst 2336 2338 154 2598 2603
+ 219 403
+ 385 2605
+ 2408 2606
= 1 2335
+ 2408 385
+ 2605 2609
+ 202 458
+ 2611 2151
= 2612 1
+ 2408 2156
+ 219 2614
+ 387 2158
+ 202 2616
= 2617 1
+ 219 2156
+ 2408 2619
+ 202 2158
+ 387 2621
+ 387 1
= 2622 2623
+ 202 2163
+ 202 1
+ 403 2626
= 2625 2627
+ 214 8
+ 5 613
= 2629 2630
all 2631
spec 34 219 318
spec 2632 385 2633
spec 2628 403 2634
refl 2620
law 2636
subst 2624 2619 2606 2635 2637
+ 202 2623
+ 387 2626
= 2639 2640
spec 2632 2408 2633
spec 2641 2156 2642
subst 2618 2620 2607 2638 2643
+ 403 2609
+ 219 2645
+ 458 2151
+ 202 2647
= 2648 2626
= 2647 1
+ 2408 2018
+ 387 2029
= 2652 2623
refl 2651
law 2654
subst 2653 2018 2156 2213 2655
+ 458 2623
+ 387 2209
= 2657 2658
spec 2258 2408 2259
spec 2659 385 2660
subst 2650 2651 2614 2656 2661
refl 2646
law 2663
subst 2649 2645 2614 2662 2664
+ 2611 1
+ 202 2209
= 2666 2667
+ 214 5
+ 2669 1
= 2670 2629
all 2671
spec 23 219 318
spec 2672 403 2673
spec 2668 2609 2674
subst 2613 2646 2615 2665 2675
subst 2613 2615 2607 2644 2676
+ 2605 2331
+ 2611 2334
= 2679 2666
= 2334 1
* 2545 5
= 2682 1
+ 149 143
= 2684 1
+ 2408 144
+ 387 143
= 2687 2623
refl 2686
law 2689
subst 2688 144 385 818 2690
= 2684 2220
spec 639 1 640
refl 676
law 2694
subst 2692 146 2408 2693 2695
subst 2685 2686 2609 2691 2696
spec 2565 1 2571
subst 2683 676 2609 2697 2698
= 2334 51
refl 2331
law 2701
subst 2700 79 606 2578 2702
subst 2681 675 2609 2699 2703
refl 2678
law 2705
subst 2680 2331 2609 2704 2706
+ 1 2334
= 2335 2708
= 2333 1
* 2503 5
* 2505 17
= 2712 1
+ 56 143
+ 203 164
= 2715 1
+ 219 143
+ 202 164
= 2718 2626
refl 2717
law 2720
subst 2719 143 403 2222 2721
+ 1 164
= 2715 2723
spec 2409 5 2410
refl 2714
law 2726
subst 2724 56 219 2725 2727
subst 2716 2717 2605 2722 2728
spec 2524 5 2525
subst 2713 2714 2605 2729 2730
= 2333 535
refl 2330
law 2733
subst 2732 76 2503 2533 2734
subst 2710 2711 2605 2731 2735
subst 2709 2330 2605 2736 2602
subst 2336 2678 2610 2707 2737
subst 2336 2610 2607 2677 2738
subst 2608 2332 2607 2739 2602
+ 2408 219
+ 2156 2741
+ 387 202
+ 2158 2743
= 2744 1
+ 2408 2605
+ 385 2746
+ 403 2623
+ 387 2163
= 2748 2749
+ 5 2209
= 2271 2751
all 2752
spec 34 385 318
spec 2753 2408 2754
spec 2750 2605 2755
+ 403 2741
+ 385 2757
+ 458 2743
+ 403 2759
= 2760 2163
= 2759 1
+ 403 219
+ 2408 2763
+ 458 202
+ 387 2765
= 2766 2623
spec 2211 219 2212
refl 2764
law 2769
subst 2767 2763 2605 2768 2770
spec 2659 219 2660
subst 2762 2764 2746 2771 2772
refl 2758
law 2774
subst 2761 2757 2746 2773 2775
spec 2268 2741 2275
subst 2745 2758 2747 2776 2777
subst 2745 2747 2607 2756 2778
+ 2156 147
+ 2158 2327
= 2781 2266
= 2327 1
+ 219 2408
+ 1 202
= 2626 2785
spec 15 219 318
spec 2786 2408 2787
+ 219 146
+ 202 149
= 2790 2626
refl 2789
law 2792
subst 2791 146 2408 2693 2793
+ 1 149
= 2327 2795
refl 147
law 2797
subst 2796 56 219 2725 2798
subst 2783 2789 2784 2794 2799
subst 2783 2784 2741 2788 2800
refl 2780
law 2802
subst 2782 147 2741 2801 2803
+ 1 2327
= 2328 2805
refl 148
law 2807
subst 2806 145 2156 2227 2808
subst 2329 2780 2742 2804 2809
subst 2329 2742 2607 2779 2810
subst 2329 2607 2332 2740 2811
subst 2329 2332 154 2604 2812
intro 2813
gen 2814
gen 2815
gen 2816
gen 2817
gen 2818
gen 2819
mp 162 2326 2820
intro 2821
= 184 1
refl 81
law 2824
= 1 84
subst 2826 81 18 318 2825
subst 2823 81 81 2825 2827
refl 18
law 2829
subst 2823 18 81 2828 2830
intro 2831
gen 2832
gen 2833
gen 2834
gen 2835
mp 142 2822 2836
intro 2837
intro 318
mp 136 2838 2839
intro 2840
+ 294 77
+ 2842 111
= 2843 1
+ 103 81
+ 1697 84
= 2846 1
+ 105 81
+ 291 84
= 2849 1
+ 105 18
+ 291 184
= 2852 1
+ 75 104
+ 17 2854
+ 5 2855
+ 107 110
= 1 2857
= 2857 1
+ 17 104
+ 5 75
+ 2860 2861
+ 78 102
+ 2863 2860
= 2864 1
+ 5 2854
+ 17 2866
+ 78 25
+ 17 81
= 2868 2869
+ 77 8
+ 5 108
= 2871 2872
all 2873
spec 34 17 318
spec 2874 5 2875
spec 2870 2854 2876
+ 104 2861
+ 17 2878
+ 102 2860
+ 78 2880
= 2881 81
= 2880 1
+ 5 105
+ 17 291
= 2885 25
+ 102 1
+ 1 102
= 2887 2888
spec 15 104 318
spec 2889 75 2890
refl 2884
law 2892
subst 2886 105 2854 2891 2893
+ 102 25
+ 17 2887
= 2895 2896
+ 294 8
+ 294 1
+ 5 2899
= 2898 2900
all 2901
spec 34 104 318
spec 2902 5 2903
spec 2897 75 2904
subst 2883 2884 2866 2894 2905
refl 2879
law 2907
subst 2882 2878 2866 2906 2908
+ 2863 1
+ 78 2887
= 2910 2911
+ 84 1
= 2913 2871
all 2914
spec 23 17 318
spec 2915 104 2916
spec 2912 2861 2917
subst 2865 2879 2867 2909 2918
subst 2865 2867 2856 2877 2919
+ 2860 111
+ 2863 110
= 2922 2910
spec 2531 5 2532
refl 2921
law 2925
subst 2923 111 2861 2924 2926
+ 1 110
= 2857 2928
spec 2889 17 2890
refl 112
law 2931
subst 2929 110 2860 2930 2932
subst 2859 2921 2862 2927 2933
subst 2859 2862 2856 2920 2934
subst 2858 112 2856 2935 2932
+ 2854 94
+ 104 102
+ 2938 604
= 2939 1
+ 5 2860
+ 75 2941
+ 17 2863
+ 104 2943
= 2944 1
+ 75 2860
+ 5 2946
+ 104 2863
+ 17 2948
= 2949 25
+ 104 81
+ 78 2529
= 2951 2952
+ 102 8
+ 5 2887
= 2954 2955
all 2956
spec 34 75 318
spec 2957 17 2958
spec 2953 104 2959
refl 2947
law 2961
subst 2950 2946 2855 2960 2962
+ 104 25
+ 17 2529
= 2964 2965
spec 2957 5 2958
spec 2966 2860 2967
subst 2945 2947 2856 2963 2968
+ 104 94
+ 75 2970
+ 102 604
+ 104 2972
= 2973 2529
= 2972 1
+ 5 110
+ 17 107
= 2977 25
refl 2976
law 2979
subst 2978 110 2860 2930 2980
spec 2897 17 2904
subst 2975 2976 2941 2981 2982
refl 2971
law 2984
subst 2974 2970 2941 2983 2985
+ 2938 1
+ 104 2887
= 2987 2988
+ 102 5
+ 2990 1
= 2991 2954
all 2992
spec 23 75 318
spec 2993 104 2994
spec 2989 94 2995
subst 2940 2971 2942 2986 2996
subst 2940 2942 2856 2969 2997
+ 2854 18
+ 2938 184
= 3000 2987
= 81 95
spec 15 17 318
spec 3002 5 3003
refl 2999
law 3005
subst 3001 18 94 3004 3006
+ 1 184
= 2852 3008
refl 2851
law 3010
subst 3009 105 2854 2891 3011
subst 2853 2999 2937 3007 3012
subst 2853 2937 2856 2998 3013
subst 2853 2856 112 2936 3014
+ 291 1
= 3016 2852
subst 3017 18 81 2827 3011
subst 2850 2851 112 3015 3018
+ 1 84
= 3020 2849
= 1 1697
refl 103
law 3023
subst 3022 103 105 318 3024
refl 2848
law 3026
subst 3021 105 103 3025 3027
subst 2847 2848 112 3019 3028
+ 77 102
+ 78 3030
+ 1 3031
= 1 2846
+ 3030 95
+ 75 294
+ 5 77
+ 3035 3036
= 3037 1
+ 1 2863
+ 77 3039
+ 77 294
+ 5 3041
+ 75 3042
= 3043 1
+ 77 2863
+ 1 3045
+ 75 3041
+ 5 3047
= 3048 8
+ 75 108
+ 77 83
= 3050 3051
+ 104 8
+ 5 2529
= 3053 3054
all 3055
spec 34 77 318
spec 3056 78 3057
spec 3052 102 3058
refl 3046
law 3060
subst 3049 3045 3031 3059 3061
+ 75 8
+ 5 83
= 3063 3064
spec 3056 1 3057
spec 3065 2863 3066
subst 3044 3046 3032 3062 3067
+ 102 95
+ 77 3069
+ 294 3036
+ 75 3071
= 3072 83
= 3071 1
+ 1 107
+ 5 2842
= 3076 8
+ 1 294
= 2899 3078
spec 15 102 318
spec 3079 78 3080
refl 3075
law 3082
subst 3077 107 2863 3081 3083
+ 1329 8
+ 1329 1
+ 5 3086
= 3085 3087
all 3088
spec 34 102 318
spec 3089 1 3090
spec 2901 78 3091
subst 3074 3075 3039 3084 3092
refl 3070
law 3094
subst 3073 3069 3039 3093 3095
+ 3035 1
+ 75 2899
= 3097 3098
+ 104 5
+ 3100 1
= 3101 3053
all 3102
spec 23 77 318
spec 3103 102 3104
spec 3099 95 3105
subst 3038 3070 3040 3096 3106
subst 3038 3040 3032 3068 3107
+ 3030 81
+ 3035 84
= 3110 3097
spec 691 1 692
refl 3109
law 3113
subst 3111 81 95 3112 3114
= 2846 3020
spec 3079 77 3080
refl 2845
law 3118
subst 3116 103 3030 3117 3119
subst 2847 3109 3034 3115 3120
subst 2847 3034 3032 3108 3121
subst 3033 2845 3032 3122 3119
+ 2863 690
+ 3041 2861
= 3125 1
+ 1 3030
+ 78 3127
all 3065
spec 34 78 318
spec 3129 1 3130
spec 2873 3030 3131
+ 102 690
+ 78 3133
+ 294 2861
+ 77 3135
= 3136 108
= 3135 1
+ 1 103
+ 5 1697
= 3140 8
refl 3139
law 3142
subst 3141 103 3030 3117 3143
spec 2901 77 3091
subst 3138 3139 3127 3144 3145
refl 3134
law 3147
subst 3137 3133 3127 3146 3148
+ 3041 1
+ 77 2899
= 3150 3151
+ 111 1
= 3153 3063
all 3154
spec 23 78 318
spec 3155 102 3156
spec 3152 690 3157
subst 3126 3134 3128 3149 3158
subst 3126 3128 3032 3132 3159
+ 2863 108
+ 3041 111
= 3162 3150
spec 2576 1 2577
refl 3161
law 3165
subst 3163 108 690 3164 3166
+ 1 111
= 2843 3168
refl 109
law 3170
subst 3169 107 2863 3081 3171
subst 2844 3161 3124 3167 3172
subst 2844 3124 3032 3160 3173
subst 2844 3032 2845 3123 3174
subst 2844 2845 112 3029 3175
intro 3176
intro 3177
gen 3178
gen 3179
gen 3180
gen 3181
gen 3182
gen 3183
gen 3184
gen 3185
mp 123 2841 3186
intro 3187
= 604 1
subst 2823 81 95 3112 2827
= 1 184
subst 3191 18 94 3004 2830
subst 3189 18 95 3190 3192
intro 3193
gen 3194
gen 3195
gen 3196
gen 3197
mp 101 3188 3198
intro 3199
+ 83 184
+ 84 184
= 3201 3202
+ 76 1
= 3101 3204
= 3100 76
imp 3205 3206
+ 2118 1
= 3208 8
= 2118 5
imp 3209 3210
all 3211
spec 40 83 318
spec 3212 84 3213
spec 3207 184 3214
mp 3203 3215 318
intro 3216
+ 3100 79
= 3218 1
+ 76 81
+ 2119 84
= 3221 1
+ 79 18
+ 243 184
= 3224 1
+ 17 606
+ 5 3226
+ 76 79
= 1 3228
= 3228 1
+ 3036 604
+ 2503 606
= 3232 1
+ 77 604
+ 5 3234
+ 75 606
+ 17 3236
= 3237 25
= 3236 1
+ 17 79
+ 78 243
= 3241 81
refl 3240
law 3243
subst 3242 79 606 2578 3244
+ 75 81
+ 78 83
= 3246 3247
spec 3056 17 3057
spec 3248 78 3249
subst 3239 3240 3226 3245 3250
refl 3235
law 3252
subst 3238 3234 3226 3251 3253
+ 2503 1
+ 17 83
= 3255 3256
+ 78 5
+ 3258 1
+ 78 8
= 3259 3260
all 3261
spec 23 5 318
spec 3262 77 3263
spec 3257 604 3264
subst 3233 3235 3227 3254 3265
+ 3036 184
+ 2503 79
= 3268 3255
refl 3267
law 3270
subst 3269 184 604 693 3271
+ 1 79
= 3228 3273
spec 2576 5 2577
refl 3202
law 3276
subst 3274 84 3036 3275 3277
subst 3230 3267 3231 3272 3278
subst 3230 3231 3227 3266 3279
subst 3229 3202 3227 3280 3277
+ 606 94
+ 2545 604
= 3283 1
+ 17 77
+ 5 3285
+ 78 3286
+ 78 75
+ 17 3288
+ 77 3289
= 3290 1
+ 78 3285
+ 5 3292
+ 77 3288
+ 17 3294
= 3295 25
+ 77 81
+ 78 108
= 3297 3298
spec 3129 17 3130
spec 3299 77 3300
refl 3293
law 3302
subst 3296 3292 3226 3301 3303
+ 77 25
+ 17 108
= 3305 3306
spec 3129 5 3130
spec 3307 3285 3308
subst 3291 3293 3227 3304 3309
+ 77 94
+ 78 3311
+ 75 604
+ 77 3313
= 3314 108
= 3313 1
+ 77 17
+ 5 3317
+ 75 78
+ 17 3319
= 3320 25
spec 2576 17 2577
refl 3318
law 3323
subst 3321 3317 3285 3322 3324
+ 75 25
= 3326 3256
spec 3056 5 3057
spec 3327 17 3328
subst 3316 3318 3286 3325 3329
refl 3312
law 3331
subst 3315 3311 3286 3330 3332
+ 2545 1
= 3334 3051
spec 3155 77 3156
spec 3335 94 3336
subst 3284 3312 3287 3333 3337
subst 3284 3287 3227 3310 3338
+ 606 18
+ 2545 184
= 3341 3334
refl 3340
law 3343
subst 3342 18 94 3004 3344
= 3224 3008
refl 3223
law 3347
subst 3346 79 606 2578 3348
subst 3225 3340 3282 3345 3349
subst 3225 3282 3227 3339 3350
subst 3225 3227 3202 3281 3351
= 3020 3224
+ 243 1
= 3354 3224
subst 3355 18 81 2827 3348
subst 3353 79 76 2594 3356
subst 3222 3223 3202 3352 3357
+ 1 3289
= 1 3221
+ 2503 95
+ 2505 3036
= 3362 1
+ 1 3288
+ 17 3364
+ 5 81
= 3260 3366
spec 2874 1 2875
spec 3367 3288 3368
+ 75 95
+ 17 3370
+ 104 3036
+ 78 3372
= 3373 81
= 3372 1
+ 1 3319
+ 104 77
+ 5 3377
= 3378 8
spec 2531 78 2532
refl 3376
law 3381
subst 3379 3319 3288 3380 3382
spec 2957 1 2958
spec 3055 78 3384
subst 3375 3376 3364 3383 3385
refl 3371
law 3387
subst 3374 3370 3364 3386 3388
+ 2505 1
= 3390 2952
spec 2915 75 2916
spec 3391 95 3392
subst 3363 3371 3365 3389 3393
subst 3363 3365 3359 3369 3394
+ 2503 81
+ 2505 84
= 3397 3390
refl 3396
law 3399
subst 3398 81 95 3112 3400
= 3221 3020
refl 3220
law 3403
subst 3402 76 2503 2533 3404
subst 3222 3396 3361 3401 3405
subst 3222 3361 3359 3395 3406
subst 3360 3220 3359 3407 3404
+ 2575 604
+ 5 104
+ 3410 606
= 3411 1
+ 1 3313
+ 104 606
+ 5 3414
= 3415 8
= 3414 1
+ 78 3377
= 3418 81
refl 3320
law 3420
subst 3419 3319 3288 3380 3421
spec 2953 78 2959
subst 3417 3320 3289 3422 3423
refl 3413
law 3425
subst 3416 3313 3289 3424 3426
+ 3410 1
= 3428 3054
spec 23 1 318
spec 22 75 3430
spec 3429 604 3431
subst 3412 3413 3359 3427 3432
+ 2575 184
+ 3410 79
= 3435 3428
refl 3434
law 3437
subst 3436 184 604 693 3438
= 3218 3273
spec 2531 1 2532
refl 3201
law 3442
subst 3440 83 2575 3441 3443
subst 3219 3434 3409 3439 3444
subst 3219 3409 3359 3433 3445
subst 3219 3359 3220 3408 3446
subst 3219 3220 3202 3358 3447
mp 3203 3217 3448
intro 3449
intro 3450
gen 3451
gen 3452
gen 3453
gen 3454
gen 3455
gen 3456
mp 93 3200 3457
intro 3458
s 1
* 56 3460
* 5 3460
* 17 3462
= 3461 3463
imp 71 3464
all 3465
* 46 0
* 1 0
* 5 3468
= 3467 3469
ind 71
* 56 0
= 3472 1
= 0 1
* 5 0
* 17 0
= 3476 57
= 1 3475
mul0 1
law 3479
refl 3468
law 3481
subst 3478 3468 0 3480 3482
refl 3475
law 3484
subst 3477 0 3468 3483 3485
= 1 3476
mul0 5
law 3488
subst 3487 3475 0 3489 3485
subst 3474 3475 3469 3486 3490
mul0 46
law 3492
subst 3473 0 3469 3491 3493
mp 3470 3471 3494
* 203 6
= 3496 1
+ 69 56
* 203 5
+ 3499 203
= 3500 1
+ 70 56
* 78 56
+ 3503 203
= 3504 1
+ 46 5
* 17 3506
+ 56 17
* 78 3508
= 3509 146
* 17 6
= 1 3511
mulS 5 1
law 3513
refl 3462
law 3515
subst 3512 3462 3506 3514 3516
refl 3507
law 3518
subst 3510 3506 3462 3517 3519
= 1 3509
+ 56 1
* 78 3522
+ 3503 146
= 3523 3524
spec 667 46 668
spec 3525 5 3526
subst 3521 3507 3502 3527 3519
subst 3505 3507 3463 3520 3528
+ 1 203
= 3500 3530
refl 3498
law 3532
subst 3531 69 70 318 3533
subst 3501 3502 3463 3529 3534
mulS 56 1
law 3536
subst 3497 3498 3463 3535 3537
intro 3538
gen 3539
mp 3466 3495 3540
gen 3541
gen 3542
mp 74 3459 3543
intro 3544
* 184 5
= 3546 1
* 5 184
= 3548 1
+ 535 51
+ 2347 219
= 3551 1
+ 57 51
+ 152 219
+ 152 1
= 3554 3555
spec 53 1 318
spec 52 5 3557
refl 3553
law 3559
subst 3556 51 46 3558 3560
+ 1 219
= 3551 3562
spec 52 17 3557
refl 3550
law 3565
subst 3563 535 57 3564 3566
subst 3552 3553 64 3561 3567
* 5 81
+ 2347 46
= 3569 3570
spec 60 17 558
spec 3571 5 3572
subst 3549 3550 64 3568 3573
* 184 1
* 1 184
= 3575 3576
spec 53 18 318
spec 3577 1 3578
subst 3547 583 64 3574 3579
gen 3580
gen 3581
gen 3582
mp 68 3545 3583
intro 3584
+ 5 3460
* 17 3586
* 17 3460
+ 56 3588
= 3587 3589
imp 59 3590
all 3591
* 5 1575
+ 46 3475
= 3593 3594
ind 59
+ 5 0
* 17 3597
= 3598 1
= 56 1
+ 46 0
+ 56 0
= 3602 3522
refl 3601
law 3604
subst 3603 0 3475 3490 3605
= 1 3602
add0 46
law 3608
subst 3607 3601 46 3609 3605
subst 3600 3601 3594 3606 3610
= 3598 57
add0 1
law 3613
refl 3593
law 3615
subst 3612 1575 1 3614 3616
subst 3599 46 3594 3611 3617
mp 3595 3596 3618
+ 17 6
* 78 3620
= 3621 1
* 17 9
s 18
* 78 3624
= 3625 1
+ 55 17
* 78 18
+ 3628 78
= 3629 1
+ 58 17
+ 203 152
+ 3632 78
= 3633 1
+ 57 17
+ 56 3635
+ 152 78
+ 203 3637
+ 203 1
= 3638 3639
* 78 6
= 1 3641
mulS 17 1
law 3643
refl 3588
law 3645
subst 3642 3588 3635 3644 3646
refl 3636
law 3648
subst 3640 3635 3588 3647 3649
+ 3632 1
+ 203 3555
= 3651 3652
+ 215 5
+ 3654 1
+ 215 8
= 3655 3656
all 3657
spec 23 56 318
spec 3658 57 3659
spec 3653 17 3660
subst 3634 3636 3589 3650 3661
= 3629 95
refl 3627
law 3664
subst 3663 55 58 318 3665
subst 3630 3631 3589 3662 3666
mulS 17 8
law 3668
subst 3626 3627 3589 3667 3669
= 3621 146
addS 5 1
law 3672
refl 3587
law 3674
subst 3671 3586 9 3673 3675
subst 3622 3623 3589 3670 3676
intro 3677
gen 3678
mp 3592 3619 3679
gen 3680
gen 3681
mp 62 3585 3682
intro 3683
* 3460 5
= 3462 3685
imp 52 3686
all 3687
= 3468 42
ind 52
= 3475 1
= 1 1435
spec 43 1 318
refl 42
law 3694
subst 3692 42 0 3693 3695
subst 3691 0 42 3696 3480
mp 3689 3690 3697
= 3511 1
= 3508 1
+ 51 5
* 6 17
= 1 3702
spec 49 1 318
spec 48 5 3704
refl 3685
law 3706
subst 3703 3685 3701 3705 3707
= 3508 576
refl 3506
law 3710
subst 3709 46 51 318 3711
subst 3700 3701 3685 3708 3712
subst 3699 3506 3685 3713 3514
intro 3714
gen 3715
mp 3688 3698 3716
gen 3717
mp 54 3684 3718
intro 3719
* 6 3460
+ 3462 3460
= 3721 3722
imp 48 3723
all 3724
* 3460 0
+ 3468 0
= 3726 3727
ind 48
* 6 0
= 3730 1
+ 3475 0
= 1 3732
add0 3468
law 3734
refl 3727
law 3736
subst 3733 3727 3468 3735 3737
subst 3474 3468 3727 3738 3483
mul0 3460
law 3740
subst 3731 0 3727 3739 3741
mp 3728 3729 3742
s 17
* 3744 6
= 3745 1
+ 45 6
* 3744 5
+ 3748 3744
= 3749 1
+ 47 6
+ 56 5
+ 3752 3744
= 3753 1
+ 47 5
s 3755
+ 3752 17
s 3757
= 3758 1
+ 3506 1
s 3760
+ 3508 5
s 3762
= 3763 1
+ 3506 3460
+ 3508 6
+ 1 6
= 3766 3767
refl 3765
law 3769
subst 3768 3506 3462 3517 3770
= 1 3766
addS 3506 1
law 3773
subst 3772 3765 3761 3774 3770
subst 3764 3765 3722 3771 3775
= 3758 3460
+ 3752 1
+ 3522 5
= 3778 3779
+ 203 5
+ 3781 1
+ 3639 5
= 3782 3783
all 3784
spec 29 46 318
spec 3785 1 3786
spec 3780 5 3787
refl 3756
law 3789
subst 3777 3755 3760 3788 3790
subst 3759 3761 3722 3776 3791
addS 47 5
law 3793
subst 3754 3756 3722 3792 3794
+ 1 3744
= 3749 3796
refl 3747
law 3798
subst 3797 45 47 318 3799
subst 3750 3751 3722 3795 3800
mulS 6 1
law 3802
subst 3746 3747 3722 3801 3803
intro 3804
gen 3805
mp 3725 3743 3806
gen 3807
mp 50 3720 3808
intro 3809
* 0 3460
= 3811 0
imp 43 3812
all 3813
= 330 0
ind 43
mp 3815 3816 1194
* 0 6
= 3818 1
+ 42 0
+ 1435 0
= 3821 1
add0 42
law 3823
subst 3822 42 0 318 3824
mulS 0 1
law 3826
subst 3819 3820 0 3825 3827
intro 3828
gen 3829
mp 3814 3817 3830
mp 44 3810 3831
intro 3832
+ 17 3460
= 3834 3586
imp 3835 37
imp 38 3836
all 3837
= 3597 1575
= 5 1
imp 3839 3840
ind 38
= 17 1
+ 17 0
= 3844 1
subst 3845 1575 1 3614 318
= 1 3844
add0 5
law 3848
refl 3597
law 3850
subst 3847 3597 5 3849 3851
subst 3843 3597 1 3846 3852
intro 3853
mp 3841 3842 3854
s 25
= 3856 9
inj 25 8
law 3858
s 3258
= 3860 1
+ 78 6
= 3862 1
subst 3863 3586 9 3673 318
= 1 3862
addS 17 1
law 3866
refl 3834
law 3868
subst 3865 3834 3856 3867 3869
subst 3861 3834 9 3864 3870
mp 3857 3859 3871
mp 36 318 3872
intro 3873
intro 3874
gen 3875
mp 3838 3855 3876
gen 3877
gen 3878
mp 41 3833 3879
intro 3880
+ 78 18
= 3882 1
+ 184 5
= 3884 1
+ 94 1
+ 604 1
= 3887 2869
spec 3262 17 3263
spec 3888 1 3889
= 3884 13
refl 19
law 3892
subst 3891 18 94 3004 3893
subst 3885 3886 31 3890 3894
= 1 3884
+ 184 1
= 3897 2868
spec 2915 5 2916
spec 3898 1 3899
subst 3896 19 20 3900 3893
subst 3883 19 31 3895 3901
gen 3902
gen 3903
gen 3904
mp 35 3881 3905
intro 3906
+ 17 13
+ 3258 17
= 1 3909
spec 2915 1 2916
spec 3261 5 3911
refl 26
law 3913
subst 3910 26 3908 3912 3914
= 3882 81
refl 20
law 3917
subst 3916 8 13 579 3918
subst 3883 3908 26 3915 3919
subst 3885 20 26 3920 3900
gen 3921
gen 3922
gen 3923
mp 30 3907 3924
intro 3925
+ 18 3460
+ 17 3586
= 3927 3928
imp 21 3929
all 3930
+ 8 0
+ 5 1575
= 3932 3933
ind 21
+ 18 0
= 3936 1
= 18 25
= 1 3597
refl 1575
law 3940
subst 3939 1575 1 3614 3941
refl 8
law 3943
subst 3938 1 1575 3942 3944
add0 8
law 3946
subst 3937 8 3933 3945 3947
mp 3934 3935 3948
+ 184 6
= 3950 1
s 19
s 3884
= 3953 1
s 20
s 3882
= 3956 1
+ 17 9
+ 78 3624
= 3959 81
= 1 3620
refl 3586
law 3962
subst 3961 3586 9 3673 3963
refl 3958
law 3965
subst 3960 9 3586 3964 3966
= 1 3959
addS 17 8
law 3969
subst 3968 3958 3955 3970 3966
subst 3957 3958 3928 3967 3971
= 3953 3460
refl 3952
law 3974
subst 3973 19 20 318 3975
subst 3954 3955 3928 3972 3976
addS 18 1
law 3978
subst 3951 3952 3928 3977 3979
intro 3980
gen 3981
mp 3931 3949 3982
gen 3983
gen 3984
mp 24 3926 3985
intro 3986
+ 3460 5
= 3586 3988
imp 14 3989
all 3990
= 1575 2
ind 14
= 3597 1
+ 0 5
= 1 3995
spec 3 1 318
refl 2
law 3998
subst 3996 2 1 3997 3999
subst 3994 1 2 4000 3614
mp 3992 3993 4001
= 3620 1
= 3624 1
s 13
+ 6 17
= 1 4006
spec 11 1 318
spec 10 5 4008
refl 3988
law 4010
subst 4007 3988 4005 4009 4011
= 3624 3460
refl 9
law 4014
subst 4013 8 13 318 4015
subst 4004 4005 3988 4012 4016
subst 4003 9 3988 4017 3673
intro 4018
gen 4019
mp 3991 4002 4020
gen 4021
mp 16 3987 4022
intro 4023
+ 6 3460
s 3586
= 4025 4026
imp 10 4027
all 4028
+ 3460 0
s 1575
= 4030 4031
ind 10
+ 6 0
= 4034 1
= 6 3460
refl 3460
law 4037
subst 4036 1 1575 3942 4038
add0 3460
law 4040
subst 4035 3460 4031 4039 4041
mp 4032 4033 4042
+ 3744 6
= 4044 1
s 7
+ 3744 5
s 4047
= 4048 1
s 9
s 3624
= 4051 3460
refl 4050
law 4053
subst 4052 9 3586 3964 4054
= 4048 3460
refl 4046
law 4057
subst 4056 7 9 318 4058
subst 4049 4050 4026 4055 4059
addS 6 1
law 4061
subst 4045 4046 4026 4060 4062
intro 4063
gen 4064
mp 4029 4043 4065
gen 4066
mp 12 4024 4067
intro 4068
+ 0 3460
= 4070 3460
imp 3 4071
all 4072
= 481 0
ind 3
mp 4074 4075 483
+ 0 6
= 4077 1
s 2
s 3995
= 4080 3460
refl 4079
law 4082
subst 4081 2 1 318 4083
addS 0 1
law 4085
subst 4078 4079 3460 4084 4086
intro 4087
gen 4088
mp 4073 4076 4089
mp 4 4069 4090"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → ((((n0 * n0) + (n1 * n1)) + 0) = (((n1 * n0) + (n0 * n1)) + ((n0 + n1) * (n0 + n1))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((0 * ((n3 * n3) + (n4 * n4))) + (n0 * ((n4 * n3) + (n3 * n4))))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((n0 * ((n3 * n3) + (n4 * n4))) + (0 * ((n4 * n3) + (n3 * n4))))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → ((((n0 * n0) + (n1 * n1)) + 0) = (((n1 * n0) + (n0 * n1)) + ((n0 + n1) * (n0 + n1))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((0 * ((n3 * n3) + (n4 * n4))) + (n0 * ((n4 * n3) + (n3 * n4))))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((n0 * ((n3 * n3) + (n4 * n4))) + (0 * ((n4 * n3) + (n3 * n4))))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0)))))))))))) :=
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
