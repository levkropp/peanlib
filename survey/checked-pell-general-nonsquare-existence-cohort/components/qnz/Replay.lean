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
v n2
= 0 1
bot
imp 2 3
z
v n1
* 5 6
v n5
v n4
+ 8 9
v n0
* 10 11
+ 7 12
+ 0 13
* 10 6
* 5 11
+ 15 16
+ 1 17
= 14 18
s 5
+ 20 11
+ 1 6
= 21 22
imp 23 3
all 24
imp 25 3
imp 19 26
imp 4 27
all 28
all 29
all 30
all 31
all 32
all 33"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 2 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 5 1
= 25 5
imp 82 76
all 83
imp 84 76
imp 81 85
all 86
all 87
v n3
+ 89 1
= 90 17
imp 91 76
all 92
imp 93 76
= 90 5
imp 95 76
all 96
imp 97 76
imp 85 98
imp 94 99
all 100
all 101
all 102
= 7 5
imp 104 76
all 105
imp 106 76
imp 107 76
all 108
= 1 0
imp 110 76
s 1
= 5 112
imp 113 76
all 114
imp 115 76
imp 111 116
all 117
imp 81 76
s 17
+ 120 1
= 121 5
imp 122 76
all 123
imp 124 76
imp 119 125
imp 85 126
all 127
all 128
= 8 17
imp 130 76
all 131
imp 132 76
imp 133 81
imp 85 134
all 135
all 136
v n5
v n4
+ 138 139
* 140 1
+ 89 141
* 140 5
+ 17 143
= 142 144
= 0 8
imp 146 76
= 2 18
imp 148 76
all 149
imp 150 76
= 0 1
imp 152 76
s 0
+ 154 1
= 155 5
imp 156 76
all 157
imp 158 76
imp 153 159
imp 79 160
hyp
spec 128 0 162
spec 161 8 163
spec 79 8 162
mp 151 164 165
= 8 0
= 5 0
= 89 17
= 139 1
v n6
+ 171 138
* 172 5
+ 139 173
= 174 1
* 172 1
+ 89 176
= 177 89
= 1 17
refl 5
law 180
subst 179 5 0 162 181
* 172 0
+ 89 183
= 184 1
+ 17 0
add0 17
law 187
= 184 90
* 140 0
= 183 1
+ 139 138
* 192 0
mul0 192
law 194
* 1 0
= 183 196
+ 171 1
+ 1 171
= 198 199
spec 15 138 162
spec 200 139 201
refl 190
law 203
subst 197 140 192 202 204
subst 191 193 0 195 205
+ 17 190
refl 207
law 208
subst 189 190 0 206 209
subst 185 186 17 188 210
subst 178 0 5 182 211
subst 175 144 17 212 162
+ 139 176
= 139 214
= 1 5
refl 1
law 217
subst 216 1 0 162 218
+ 139 183
= 1 220
+ 89 190
= 220 1
+ 89 0
add0 89
law 225
+ 139 1
= 220 227
refl 222
law 229
subst 228 190 0 206 230
subst 223 224 89 226 231
subst 221 222 89 232 230
subst 215 0 1 219 233
subst 170 142 17 213 234
mp 169 162 235
intro 236
imp 167 76
all 238
imp 239 76
spec 136 1 162
spec 135 0 241
= 19 0
imp 243 76
all 244
imp 245 76
= 8 18
imp 247 76
all 248
imp 249 76
+ 89 17
= 25 251
imp 252 76
all 253
imp 254 76
+ 251 1
= 256 5
imp 257 76
all 258
imp 259 76
imp 260 85
imp 255 261
spec 102 1 162
spec 101 8 263
spec 262 0 264
= 13 8
spec 248 5 162
= 1 18
= 25 42
spec 15 5 162
spec 269 1 270
refl 8
law 272
subst 268 8 13 271 273
mp 266 267 274
intro 275
mp 250 265 276
= 18 1
imp 278 260
spec 87 8 162
spec 279 0 280
mp 167 281 162
mp 246 277 282
mp 240 242 283
spec 79 1 162
mp 79 284 285
mp 110 237 286
intro 287
= 2 17
imp 289 76
all 290
imp 291 76
= 25 0
imp 293 76
all 294
imp 295 76
= 8 89
imp 297 76
all 298
imp 299 76
= 17 1
imp 300 301
imp 98 302
spec 136 5 162
spec 303 0 304
= 25 18
imp 306 76
all 307
imp 308 76
= 90 251
imp 310 76
all 311
imp 312 76
imp 260 98
imp 313 314
= 227 17
imp 316 76
all 317
imp 318 76
= 227 5
imp 320 76
all 321
imp 322 76
imp 85 323
imp 319 324
all 325
spec 102 5 162
spec 326 8 327
spec 315 0 328
= 8 8
spec 307 1 162
mp 330 331 273
intro 332
mp 309 329 333
mp 246 334 282
mp 296 305 335
spec 79 5 162
mp 292 336 337
mp 168 288 338
intro 339
refl 0
law 341
subst 110 0 8 162 342
mp 167 340 343
intro 344
mp 147 166 345
intro 346
* 0 5
+ 348 141
+ 89 349
* 0 17
+ 351 173
+ 139 352
= 353 1
+ 143 48
+ 17 355
* 172 17
+ 357 348
+ 89 358
= 359 1
* 5 139
* 5 138
+ 362 17
+ 361 363
+ 89 357
= 1 365
= 365 1
+ 361 362
+ 17 368
* 17 138
* 17 171
+ 370 371
+ 89 372
= 373 1
+ 17 362
+ 361 375
+ 89 371
+ 370 377
+ 370 1
= 378 379
+ 1 89
= 90 381
spec 15 17 162
spec 382 362 383
refl 376
law 385
subst 380 375 363 384 386
+ 89 379
+ 370 90
= 388 389
+ 139 8
+ 5 227
= 391 392
all 393
spec 34 17 162
spec 394 361 395
spec 390 362 396
subst 374 376 364 387 397
= 365 90
= 357 1
* 192 5
+ 138 171
* 402 17
= 403 1
* 139 5
* 138 5
+ 405 406
* 138 17
* 171 17
+ 408 409
= 410 1
+ 361 406
+ 370 409
= 413 379
* 171 1
* 1 171
= 415 416
spec 59 138 162
spec 417 5 418
refl 412
law 420
subst 414 406 362 419 421
+ 1 409
= 410 423
* 138 1
* 1 138
= 425 426
spec 59 139 162
spec 427 5 428
refl 407
law 430
subst 424 405 361 429 431
subst 411 412 368 422 432
* 402 1
+ 425 415
= 434 435
+ 171 5
* 437 1
+ 415 52
= 438 439
all 440
spec 73 139 162
spec 441 138 442
spec 436 5 443
subst 404 407 368 433 444
* 1 17
= 357 446
refl 143
law 448
subst 447 140 192 202 449
subst 400 401 368 445 450
refl 144
law 452
subst 399 143 368 451 453
subst 367 369 364 398 454
subst 366 144 364 455 453
= 359 90
= 358 1
+ 368 0
add0 368
law 460
+ 368 48
+ 372 348
+ 372 1
= 463 464
spec 49 1 162
refl 462
law 467
subst 465 48 0 466 468
+ 1 348
= 358 470
refl 355
law 472
subst 471 143 368 451 473
subst 458 462 459 469 474
subst 458 459 368 461 475
refl 356
law 477
subst 457 355 368 476 478
subst 360 369 364 398 479
subst 360 364 144 456 480
subst 354 356 144 481 162
* 1 139
+ 426 89
+ 483 484
= 1 353
+ 483 426
+ 89 487
* 5 171
+ 362 489
+ 139 490
= 491 1
+ 89 426
+ 483 493
+ 139 489
+ 362 495
+ 362 1
= 496 497
+ 1 139
= 227 499
spec 15 89 162
spec 500 426 501
refl 494
law 503
subst 498 493 484 502 504
+ 139 497
+ 362 227
= 506 507
+ 138 8
+ 138 1
+ 5 510
= 509 511
all 512
spec 34 89 162
spec 513 483 514
spec 508 426 515
subst 492 494 485 505 516
= 353 227
= 352 1
+ 0 487
spec 3 487 162
+ 0 141
+ 0 173
= 523 2
= 173 1
* 192 1
* 402 5
= 527 1
* 139 1
+ 529 425
* 171 5
+ 406 531
= 532 1
+ 483 425
+ 362 531
= 535 497
spec 417 1 418
refl 534
law 538
subst 536 425 426 537 539
+ 1 531
= 532 541
spec 427 1 428
refl 530
law 544
subst 542 529 483 543 545
subst 533 534 487 540 546
spec 436 1 443
subst 528 530 487 547 548
= 173 57
refl 141
law 551
subst 550 140 192 202 552
subst 525 526 487 549 553
refl 522
law 555
subst 524 141 487 554 556
+ 1 173
= 352 558
spec 49 5 162
refl 349
law 561
subst 559 348 0 560 562
subst 519 522 520 557 563
subst 519 520 487 521 564
refl 350
law 566
subst 518 349 487 565 567
subst 354 488 485 517 568
subst 486 350 485 569 567
= 174 227
refl 142
law 572
subst 571 141 487 554 573
subst 175 488 485 517 574
subst 175 485 350 570 575
subst 175 350 144 482 576
mp 145 347 577
intro 578
intro 579
gen 580
gen 581
gen 582
gen 583
gen 584
gen 585
intro 586
= 121 17
imp 588 76
all 589
imp 590 76
spec 108 5 162
s 89
+ 593 1
= 594 17
imp 595 76
all 596
imp 597 76
= 594 5
imp 599 76
all 600
imp 601 76
imp 85 602
imp 598 603
s 139
+ 605 1
= 606 17
imp 607 76
all 608
imp 609 76
= 606 5
imp 611 76
all 612
imp 613 76
imp 85 614
imp 610 615
all 616
spec 102 6 162
spec 617 1 618
spec 604 5 619
imp 301 76
imp 621 602
imp 98 622
spec 128 5 162
spec 623 1 624
mp 85 625 162
mp 119 626 162
mp 125 620 627
mp 133 628 162
mp 591 592 629
intro 630
dne 631
intro 632
intro 633
gen 634
gen 635
mp 137 587 636
intro 637
spec 117 1 162
mp 111 639 162
= 606 89
imp 641 76
all 642
imp 643 76
spec 642 1 162
+ 605 5
= 646 1
+ 89 5
= 1 89
+ 139 17
= 1 650
refl 648
law 652
subst 651 648 17 162 653
refl 17
law 655
subst 649 17 648 654 656
= 646 227
subst 179 5 112 162 181
+ 154 381
+ 89 112
+ 139 6
= 1 662
= 662 1
+ 89 155
+ 154 5
+ 139 666
= 667 1
+ 154 90
+ 139 5
+ 154 670
= 671 155
spec 500 1 501
refl 669
law 674
subst 672 90 381 673 675
+ 139 155
+ 154 227
= 677 678
spec 513 154 514
spec 679 1 680
subst 668 669 660 676 681
= 662 227
= 6 1
+ 1 154
spec 15 1 162
spec 14 154 686
+ 5 154
= 1 688
= 688 1
+ 1 0
s 691
+ 5 0
s 693
= 694 112
add0 1
law 696
refl 692
law 698
subst 695 691 1 697 699
addS 1 0
law 701
subst 690 692 112 700 702
refl 685
law 704
subst 689 685 112 703 705
subst 684 685 155 687 706
refl 661
law 708
subst 683 112 155 707 709
subst 664 665 660 682 710
subst 663 661 660 711 709
+ 154 89
+ 713 1
+ 154 139
+ 715 5
= 716 1
+ 715 1
= 718 678
+ 666 1
+ 154 8
= 720 721
all 722
spec 23 154 162
spec 723 89 724
spec 719 1 725
subst 717 669 660 676 726
= 646 13
= 605 1
+ 89 154
spec 500 154 501
+ 139 154
= 1 732
= 732 1
s 224
+ 139 0
s 736
= 737 112
refl 735
law 739
subst 738 224 89 226 740
addS 89 0
law 742
subst 734 735 593 741 743
refl 730
law 745
subst 733 730 593 744 746
subst 729 730 713 731 747
refl 594
law 749
subst 728 593 713 748 750
subst 647 714 660 727 751
subst 647 660 661 712 752
subst 658 112 5 659 753
subst 647 648 17 657 754
mp 595 645 755
intro 756
mp 644 162 757
intro 758
gen 759
mp 115 640 760
intro 761
dne 762
mp 598 162 763
intro 764
= 89 1
= 89 90
= 1 224
refl 186
law 769
subst 768 186 17 188 770
subst 767 0 1 219 771
subst 766 25 5 162 772
mp 37 162 773
intro 774
dne 775
mp 598 162 776
intro 777
mp 111 765 778
intro 779
dne 780
mp 598 162 781
intro 782
gen 783
mp 84 162 784
intro 785
dne 786
intro 787
intro 788
gen 789
gen 790
mp 129 638 791
intro 792
= 112 0
imp 794 76
= 6 112
imp 796 76
all 797
imp 798 76
imp 795 799
imp 117 800
all 801
= 0 0
imp 803 76
= 0 112
imp 805 76
all 806
imp 807 76
imp 804 808
ind 117
mp 803 162 342
intro 811
dne 812
intro 813
mp 809 810 814
= 112 112
spec 797 1 162
refl 112
law 818
mp 816 817 819
intro 820
intro 821
intro 822
gen 823
mp 802 815 824
mp 118 793 825
intro 826
nz 1
law 828
+ 5 112
= 830 693
+ 1 6
= 832 691
= 6 0
imp 833 834
+ 1 120
= 836 13
= 120 5
imp 837 838
all 839
spec 46 112 162
spec 840 0 841
spec 835 5 842
+ 17 6
= 844 1
+ 120 5
= 846 1
= 1 186
add0 5
law 849
refl 693
law 851
subst 848 693 5 850 852
subst 847 5 693 853 162
+ 154 13
= 1 846
+ 154 17
+ 857 5
= 858 1
+ 154 18
= 860 155
refl 721
law 862
subst 861 8 13 271 863
+ 857 1
+ 154 25
= 865 866
spec 723 5 724
spec 867 1 868
subst 859 721 855 864 869
= 846 13
= 120 1
spec 269 154 270
+ 17 154
= 1 874
= 874 1
s 186
= 877 112
refl 694
law 879
subst 878 693 5 850 880
addS 5 0
law 882
subst 876 694 6 881 883
refl 688
law 885
subst 875 688 6 884 886
subst 872 688 666 873 887
refl 7
law 889
subst 871 6 666 888 890
subst 847 720 855 870 891
subst 856 7 855 892 890
+ 5 155
+ 17 666
= 895 1
+ 17 155
= 897 866
+ 89 8
+ 5 90
= 899 900
all 901
spec 34 5 162
spec 902 154 903
spec 898 1 904
subst 896 721 855 864 905
= 844 25
refl 830
law 908
subst 907 112 155 707 909
subst 845 894 855 906 910
subst 845 855 7 893 911
subst 845 7 693 854 912
mp 831 843 913
mp 794 829 914
mp 76 162 915
intro 916
gen 917
mp 106 162 918
intro 919
dne 920
intro 921
gen 922
mp 109 827 923
intro 924
= 510 89
imp 926 76
all 927
imp 928 76
= 391 17
spec 927 8 162
+ 138 18
= 932 1
= 1 670
refl 90
law 935
subst 934 90 17 162 936
subst 649 17 90 937 656
= 932 13
= 1 139
+ 138 17
= 1 941
refl 670
law 943
subst 942 670 89 162 944
refl 89
law 946
subst 940 89 670 945 947
+ 5 139
+ 1 949
+ 670 1
+ 941 5
= 1 952
= 952 1
+ 949 1
+ 17 138
+ 956 5
= 957 1
+ 5 499
spec 902 1 903
spec 32 139 960
+ 138 5
+ 17 962
= 963 25
+ 1 138
= 510 965
spec 15 139 162
spec 966 1 967
refl 392
law 969
subst 964 227 499 968 970
+ 956 1
+ 17 510
= 972 973
+ 648 1
= 975 899
all 976
spec 23 5 162
spec 977 139 978
spec 974 1 979
subst 958 392 959 971 980
subst 958 959 950 961 981
= 952 13
spec 966 5 967
refl 951
law 985
subst 983 670 949 984 986
subst 954 955 950 982 987
subst 953 951 950 988 986
+ 139 13
+ 5 17
+ 138 991
= 992 1
+ 1 670
+ 5 941
= 995 8
refl 994
law 997
subst 996 670 949 984 998
+ 171 8
+ 5 198
= 1000 1001
all 1002
spec 34 139 162
spec 1003 1 1004
spec 512 5 1005
subst 993 994 950 999 1006
= 932 510
refl 391
law 1009
subst 1008 8 13 271 1010
subst 933 990 950 1007 1011
subst 933 950 951 989 1012
subst 939 670 89 948 1013
subst 933 90 17 938 1014
mp 930 931 1015
intro 1016
mp 929 162 1017
intro 1018
gen 1019
mp 93 162 1020
intro 1021
dne 1022
mp 319 162 1023
intro 1024
gen 1025
mp 93 162 1026
intro 1027
dne 1028
intro 1029
intro 1030
gen 1031
gen 1032
gen 1033
mp 103 925 1034
intro 1035
= 693 1
spec 83 0 162
= 186 1
subst 1039 5 1 162 850
mp 1037 1038 1040
intro 1041
intro 1042
gen 1043
gen 1044
mp 88 1036 1045
intro 1046
spec 77 1 162
spec 3 1 162
mp 3 1048 1049
intro 1050
gen 1051
mp 80 1047 1052
intro 1053
* 251 5
= 1055 1
* 1 18
* 5 251
= 1058 1
+ 446 57
* 5 89
* 5 17
+ 1061 1062
= 1063 1
+ 63 57
* 89 5
+ 1066 1062
+ 1066 1
= 1067 1068
spec 59 1 162
spec 58 5 1070
refl 1065
law 1072
subst 1069 57 52 1071 1073
+ 1 1062
= 1063 1075
spec 58 17 1070
refl 1060
law 1078
subst 1076 446 63 1077 1079
subst 1064 1065 70 1074 1080
* 5 90
+ 1061 52
= 1082 1083
spec 67 1 162
spec 66 17 1085
spec 1084 5 1086
subst 1059 1060 70 1081 1087
* 251 1
* 1 251
= 1089 1090
spec 59 18 162
spec 1091 1 1092
subst 1056 1057 70 1088 1093
gen 1094
gen 1095
gen 1096
mp 74 1054 1097
intro 1098
* 17 830
* 17 112
+ 62 1101
= 1100 1102
imp 65 1103
all 1104
* 5 691
* 5 0
+ 52 1107
= 1106 1108
ind 65
* 17 693
= 1111 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1115 1116
* 17 0
= 1 1118
mul0 5
law 1120
refl 1107
law 1122
subst 1119 1107 0 1121 1123
refl 1114
law 1125
subst 1117 0 1107 1124 1126
= 1 1115
add0 52
law 1129
subst 1128 1114 52 1130 1126
subst 1113 1114 1108 1127 1131
= 1111 63
refl 1106
law 1134
subst 1133 691 1 697 1135
subst 1112 52 1108 1132 1136
mp 1109 1110 1137
* 89 844
= 1139 1
* 17 9
s 18
* 89 1142
= 1143 1
+ 61 17
* 89 18
+ 1146 89
= 1147 1
+ 64 17
* 89 17
+ 1150 1066
+ 1151 89
= 1152 1
+ 63 17
+ 62 1154
+ 1066 89
+ 1150 1156
+ 1150 1
= 1157 1158
* 89 6
= 1 1160
mulS 17 1
law 1162
refl 1101
law 1164
subst 1161 1101 1154 1163 1165
refl 1155
law 1167
subst 1159 1154 1101 1166 1168
+ 1151 1
+ 1150 1068
= 1170 1171
* 139 89
+ 1173 5
+ 1174 1
+ 1173 8
= 1175 1176
all 1177
spec 23 62 162
spec 1178 63 1179
spec 1172 17 1180
subst 1153 1155 1102 1169 1181
= 1147 381
refl 1145
law 1184
subst 1183 61 64 162 1185
subst 1148 1149 1102 1182 1186
mulS 17 8
law 1188
subst 1144 1145 1102 1187 1189
* 89 1
= 1139 1191
addS 5 1
law 1193
refl 1100
law 1195
subst 1192 830 9 1194 1196
subst 1140 1141 1102 1190 1197
intro 1198
gen 1199
mp 1105 1138 1200
gen 1201
gen 1202
mp 68 1099 1203
intro 1204
* 5 112
* 112 5
= 1206 1207
imp 58 1208
all 1209
= 196 48
ind 58
= 1107 1
= 1 348
refl 48
law 1215
subst 1214 48 0 466 1216
mul0 1
law 1218
subst 1213 0 48 1217 1219
mp 1211 1212 1220
* 17 6
= 1222 1
+ 52 5
+ 62 17
= 1225 1
+ 57 5
* 6 17
= 1 1228
spec 55 1 162
spec 54 5 1230
refl 1207
law 1232
subst 1229 1207 1227 1231 1233
= 1225 42
refl 1224
law 1236
subst 1235 52 57 162 1237
subst 1226 1227 1207 1234 1238
mulS 5 1
law 1240
subst 1223 1224 1207 1239 1241
intro 1242
gen 1243
mp 1210 1221 1244
gen 1245
mp 60 1205 1246
intro 1247
* 6 112
+ 1206 112
= 1249 1250
imp 54 1251
all 1252
* 112 0
+ 196 0
= 1254 1255
ind 54
* 6 0
= 1258 1
+ 1107 0
= 1 1260
add0 196
law 1262
refl 1255
law 1264
subst 1261 1255 196 1263 1265
= 1 1107
refl 196
law 1268
subst 1267 196 0 1219 1269
subst 152 196 1255 1266 1270
mul0 112
law 1272
subst 1259 0 1255 1271 1273
mp 1256 1257 1274
* 120 6
= 1276 1
+ 51 6
* 120 5
+ 1279 120
= 1280 1
+ 53 6
+ 62 5
+ 1283 120
= 1284 1
+ 53 5
s 1286
+ 1283 17
s 1288
= 1289 1
+ 1224 1
s 1291
+ 1225 5
s 1293
= 1294 1
+ 1224 112
+ 1225 6
= 1297 832
= 1 1222
refl 1206
law 1300
subst 1299 1206 1224 1241 1301
refl 1296
law 1303
subst 1298 1224 1206 1302 1304
= 1 1297
addS 1224 1
law 1307
subst 1306 1296 1292 1308 1304
subst 1295 1296 1250 1305 1309
= 1289 112
+ 1283 1
+ 1116 5
= 1312 1313
+ 1150 5
+ 1315 1
+ 1158 5
= 1316 1317
all 1318
spec 29 52 162
spec 1319 1 1320
spec 1314 5 1321
refl 1287
law 1323
subst 1311 1286 1291 1322 1324
subst 1290 1292 1250 1310 1325
addS 53 5
law 1327
subst 1285 1287 1250 1326 1328
= 1280 836
refl 1278
law 1331
subst 1330 51 53 162 1332
subst 1281 1282 1250 1329 1333
mulS 6 1
law 1335
subst 1277 1278 1250 1334 1336
intro 1337
gen 1338
mp 1253 1275 1339
gen 1340
mp 56 1248 1341
intro 1342
* 0 112
= 1344 0
imp 49 1345
all 1346
* 0 0
= 1348 0
ind 49
mul0 0
law 1351
mp 1349 1350 1352
* 0 6
= 1354 1
+ 48 0
+ 348 0
= 1357 1
add0 48
law 1359
subst 1358 48 0 162 1360
mulS 0 1
law 1362
subst 1355 1356 0 1361 1363
intro 1364
gen 1365
mp 1347 1353 1366
mp 50 1343 1367
intro 1368
= 90 25
imp 1370 169
= 227 8
= 139 5
imp 1372 1373
all 1374
spec 40 17 162
spec 1375 5 1376
spec 1371 1 1377
= 648 1
+ 5 89
= 1380 1
spec 14 5 686
subst 1381 13 8 1382 162
spec 382 1 383
subst 1379 42 8 1383 1384
mp 36 1378 1385
intro 1386
gen 1387
gen 1388
gen 1389
mp 47 1369 1390
intro 1391
+ 17 112
= 1393 830
imp 1394 37
imp 38 1395
all 1396
= 693 691
imp 1398 81
ind 38
subst 1039 691 1 697 162
subst 301 693 1 1401 853
intro 1402
mp 1399 1400 1403
s 25
= 1405 9
inj 25 8
law 1407
s 648
= 1409 1
+ 89 6
= 1411 1
subst 1412 830 9 1194 162
= 1 1411
addS 17 1
law 1415
refl 1393
law 1417
subst 1414 1393 1405 1416 1418
subst 1410 1393 9 1413 1419
mp 1406 1408 1420
mp 36 162 1421
intro 1422
intro 1423
gen 1424
mp 1397 1404 1425
gen 1426
gen 1427
mp 41 1392 1428
intro 1429
+ 89 18
= 1431 1
+ 251 5
= 1433 1
+ 991 1
+ 17 89
+ 1436 1
+ 17 90
= 1437 1438
spec 977 17 978
spec 1439 1 1440
= 1433 13
spec 382 5 383
refl 19
law 1444
subst 1442 18 991 1443 1445
subst 1434 1435 31 1441 1446
= 1 1433
+ 89 25
= 256 1449
= 951 391
all 1451
spec 23 17 162
spec 1452 5 1453
spec 1450 1 1454
subst 1448 19 20 1455 1445
subst 1432 19 31 1447 1456
gen 1457
gen 1458
gen 1459
mp 35 1430 1460
intro 1461
+ 17 13
+ 648 17
= 1 1464
spec 1452 1 1453
spec 976 5 1466
refl 26
law 1468
subst 1465 26 1463 1467 1469
= 1431 90
refl 20
law 1472
subst 1471 8 13 271 1473
subst 1432 1463 26 1470 1474
subst 1434 20 26 1475 1455
gen 1476
gen 1477
gen 1478
mp 30 1462 1479
intro 1480
+ 18 112
+ 17 830
= 1482 1483
imp 21 1484
all 1485
+ 8 0
+ 5 691
= 1487 1488
ind 21
+ 18 0
= 1491 1
= 18 25
= 1 693
refl 691
law 1495
subst 1494 691 1 697 1496
subst 1493 1 691 1497 273
add0 8
law 1499
subst 1492 8 1488 1498 1500
mp 1489 1490 1501
+ 251 6
= 1503 1
s 19
s 1433
= 1506 1
s 20
s 1431
= 1509 1
+ 17 9
+ 89 1142
= 1512 90
= 1 844
subst 1514 830 9 1194 909
refl 1511
law 1516
subst 1513 9 830 1515 1517
= 1 1512
addS 17 8
law 1520
subst 1519 1511 1508 1521 1517
subst 1510 1511 1483 1518 1522
= 1506 112
refl 1505
law 1525
subst 1524 19 20 162 1526
subst 1507 1508 1483 1523 1527
addS 18 1
law 1529
subst 1504 1505 1483 1528 1530
intro 1531
gen 1532
mp 1486 1502 1533
gen 1534
gen 1535
mp 24 1481 1536
intro 1537
+ 112 5
= 830 1539
imp 14 1540
all 1541
= 691 2
ind 14
+ 0 5
= 1 1545
refl 2
law 1547
subst 1546 2 1 1049 1548
subst 1037 1 2 1549 697
mp 1543 1544 1550
= 1142 1
s 13
+ 6 17
= 1 1554
spec 11 1 162
spec 10 5 1556
refl 1539
law 1558
subst 1555 1539 1553 1557 1559
= 1142 112
refl 9
law 1562
subst 1561 8 13 162 1563
subst 1552 1553 1539 1560 1564
subst 845 9 1539 1565 1194
intro 1566
gen 1567
mp 1542 1551 1568
gen 1569
mp 16 1538 1570
intro 1571
+ 6 112
s 830
= 1573 1574
imp 10 1575
all 1576
+ 112 0
= 1578 692
ind 10
+ 6 0
= 1581 1
subst 796 1 691 1497 819
add0 112
law 1584
subst 1582 112 692 1583 1585
mp 1579 1580 1586
+ 120 6
= 1588 1
s 7
s 846
= 1591 1
s 9
s 1142
= 1594 112
refl 1593
law 1596
subst 1595 9 830 1515 1597
= 1591 112
refl 1590
law 1600
subst 1599 7 9 162 1601
subst 1592 1593 1574 1598 1602
addS 6 1
law 1604
subst 1589 1590 1574 1603 1605
intro 1606
gen 1607
mp 1577 1587 1608
gen 1609
mp 12 1572 1610
intro 1611
+ 0 112
= 1613 112
imp 3 1614
all 1615
+ 0 0
= 1617 0
ind 3
add0 0
law 1620
mp 1618 1619 1621
+ 0 6
= 1623 1
s 2
s 1545
= 1626 112
refl 1625
law 1628
subst 1627 2 1 162 1629
addS 0 1
law 1631
subst 1624 1625 112 1630 1632
intro 1633
gen 1634
mp 1616 1622 1635
mp 4 1612 1636"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 = n3) → False) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → ((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n4 + n5)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 = n3) → False) → (((n2 + ((0 * n4) + ((n0 + n1) * n5))) = (n3 + (((n0 + n1) * n4) + (0 * n5)))) → (∃ n6 : Nat, (((Nat.succ 0) + n6) = (n4 + n5))))))))))) :=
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
