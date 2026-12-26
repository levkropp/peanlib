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
v n5
* 5 5
+ 6 1
v n6
v n4
* 9 9
* 8 10
+ 11 0
= 7 12
v n3
* 14 14
+ 15 1
v n2
* 17 17
* 8 18
+ 19 0
= 16 20
* 5 14
* 22 22
* 9 17
* 8 24
* 25 25
+ 23 26
* 5 17
* 28 28
* 14 9
* 30 30
+ 29 31
* 3 32
* 30 28
* 28 30
+ 34 35
* 8 36
+ 33 37
+ 27 38
+ 39 3
* 25 22
* 22 25
+ 41 42
* 8 32
* 3 36
+ 44 45
+ 43 46
+ 0 1
* 48 48
+ 47 49
= 40 50
imp 21 51
imp 13 52
imp 4 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60"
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
s 0
* 45 1
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
v n5
+ 79 17
v n4
v n3
+ 81 82
= 80 83
+ 82 1
= 85 18
+ 79 1
+ 81 5
= 87 88
imp 86 89
imp 84 90
all 91
all 92
all 93
all 94
all 95
all 96
* 79 5
* 81 1
+ 98 99
* 82 1
+ 60 101
+ 100 102
* 81 5
* 79 1
+ 104 105
* 82 5
+ 107 61
+ 106 108
= 103 109
imp 84 110
all 111
all 112
all 113
all 114
all 115
all 116
v n7
+ 118 81
v n6
+ 120 79
= 119 121
* 118 82
* 120 17
+ 123 124
+ 125 106
* 120 82
* 118 17
+ 127 128
+ 129 100
= 126 130
imp 86 131
imp 122 132
all 133
all 134
all 135
all 136
all 137
all 138
all 139
all 140
* 5 5
* 1 1
+ 142 143
+ 144 0
+ 55 50
* 8 8
+ 146 147
= 145 148
* 79 82
* 150 150
* 81 17
* 120 152
* 153 153
+ 151 154
* 79 17
* 156 156
* 82 81
* 158 158
+ 157 159
* 0 160
* 158 156
* 156 158
+ 162 163
* 120 164
+ 161 165
+ 155 166
+ 167 146
* 153 150
* 150 153
+ 169 170
* 120 160
* 0 164
+ 172 173
+ 171 174
+ 175 144
= 168 176
* 120 81
* 178 178
* 118 150
* 180 180
+ 179 181
* 127 127
* 81 79
* 184 184
+ 183 185
* 0 186
* 184 127
* 127 184
+ 188 189
* 118 190
+ 187 191
+ 182 192
* 5 17
+ 194 60
+ 193 195
* 180 178
* 178 180
+ 197 198
* 118 186
* 0 190
+ 200 201
+ 199 202
* 17 17
+ 204 142
+ 203 205
= 196 206
+ 205 1
* 18 18
+ 195 209
= 208 210
+ 193 1
+ 203 209
= 212 213
imp 211 214
imp 207 215
* 118 79
* 217 217
v n8
* 219 178
* 220 220
+ 218 221
* 118 81
* 223 223
* 79 120
* 225 225
+ 224 226
* 0 227
* 225 223
* 223 225
+ 229 230
* 219 231
+ 228 232
+ 222 233
* 17 82
* 82 17
+ 235 236
+ 234 237
* 220 217
* 217 220
+ 239 240
* 219 227
* 0 231
+ 242 243
+ 241 244
* 82 82
+ 246 204
+ 245 247
= 238 248
+ 247 1
+ 237 5
= 250 251
+ 234 1
+ 245 5
= 253 254
imp 252 255
imp 249 256
all 257
* 219 120
* 259 259
v n9
* 261 217
* 262 262
+ 260 263
* 219 79
* 265 265
* 120 118
* 267 267
+ 266 268
* 0 269
* 267 265
* 265 267
+ 271 272
* 261 273
+ 270 274
+ 264 275
+ 276 17
* 262 259
* 259 262
+ 278 279
* 261 269
* 0 273
+ 281 282
+ 280 283
* 81 81
+ 285 246
+ 284 286
= 277 287
+ 286 1
= 289 18
+ 276 1
+ 284 5
= 291 292
imp 290 293
imp 288 294
all 295
all 296
* 261 118
* 298 298
v n10
* 300 259
* 301 301
+ 299 302
* 261 120
* 304 304
* 118 219
* 306 306
+ 305 307
* 0 308
* 306 304
* 304 306
+ 310 311
* 300 312
+ 309 313
+ 303 314
+ 315 17
* 301 298
* 298 301
+ 317 318
* 300 308
* 0 312
+ 320 321
+ 319 322
+ 323 82
= 316 324
+ 315 1
+ 323 5
= 326 327
imp 86 328
imp 325 329
all 330
all 331
all 332
* 300 219
* 334 334
v n11
* 336 298
* 337 337
+ 335 338
* 300 118
* 340 340
* 219 261
* 342 342
+ 341 343
* 0 344
* 342 340
* 340 342
+ 346 347
* 336 348
+ 345 349
+ 339 350
+ 351 17
= 352 83
+ 351 1
= 354 88
imp 86 355
imp 353 356
all 357
all 358
all 359
all 360
hyp
spec 96 167 362
spec 361 175 363
spec 333 144 364
spec 297 146 365
spec 258 147 366
spec 216 0 367
* 79 79
* 369 246
* 120 285
* 120 204
* 371 372
+ 370 373
+ 374 146
* 371 246
* 369 372
+ 376 377
+ 378 144
= 375 379
+ 167 378
+ 175 374
= 381 382
* 118 369
* 384 285
* 120 120
* 118 246
* 386 387
+ 385 388
+ 193 389
* 386 285
* 384 387
+ 391 392
+ 203 393
= 390 394
+ 393 1
+ 389 205
= 396 397
= 212 206
imp 398 399
imp 395 400
* 219 386
* 402 369
* 118 118
* 219 285
* 404 405
+ 403 406
+ 234 407
* 404 369
* 402 405
+ 409 410
+ 245 411
= 408 412
+ 411 1
+ 407 5
= 414 415
imp 416 255
imp 413 417
all 418
* 219 219
* 420 386
* 261 404
* 261 369
* 422 423
+ 421 424
+ 284 425
= 277 426
+ 425 1
= 428 18
imp 429 293
imp 427 430
all 431
all 432
spec 333 374 364
spec 433 378 434
spec 419 144 435
spec 401 146 436
= 390 1
* 81 386
* 81 439
* 17 440
* 17 441
* 79 225
* 17 443
* 17 444
* 81 225
* 82 446
* 17 447
* 81 120
* 81 449
* 82 450
* 82 451
* 82 369
* 82 453
+ 452 454
+ 448 455
+ 448 456
+ 445 457
+ 442 458
= 1 394
= 394 1
+ 448 452
+ 448 462
+ 445 463
+ 442 454
+ 464 465
* 120 267
* 82 467
* 82 468
* 79 267
* 81 470
* 82 471
* 79 118
* 79 473
* 81 474
* 81 475
+ 472 476
+ 472 477
+ 469 478
* 79 404
* 79 480
* 82 481
* 82 482
+ 483 440
+ 479 484
= 485 1
+ 442 457
+ 445 487
+ 483 1
+ 469 489
+ 469 1
+ 483 491
= 490 492
* 118 306
* 81 494
* 81 495
+ 496 8
+ 496 1
+ 5 498
= 497 499
all 500
spec 34 445 362
spec 501 442 502
spec 493 457 503
+ 463 465
+ 445 505
+ 478 484
+ 469 507
= 508 491
= 507 1
+ 442 456
+ 448 511
+ 472 489
+ 472 1
+ 483 514
= 513 515
* 120 306
* 79 517
* 81 518
+ 519 8
+ 519 1
+ 5 521
= 520 522
all 523
spec 34 448 362
spec 524 442 525
spec 516 456 526
+ 462 465
+ 448 528
+ 477 484
+ 472 530
= 531 514
= 530 1
+ 442 455
+ 448 534
spec 516 455 526
+ 452 465
+ 448 537
+ 476 484
+ 472 539
= 540 514
+ 476 489
+ 476 1
+ 483 543
= 542 544
* 120 219
* 120 546
* 79 547
* 79 548
+ 549 8
+ 549 1
+ 5 551
= 550 552
all 553
spec 34 452 362
spec 554 442 555
spec 545 454 556
refl 538
law 558
subst 541 537 534 557 559
+ 477 1
+ 472 543
= 561 562
+ 519 5
+ 564 1
= 565 520
all 566
spec 23 448 362
spec 567 452 568
spec 563 465 569
subst 533 538 535 560 570
subst 533 535 511 536 571
refl 529
law 573
subst 532 528 511 572 574
+ 478 1
+ 472 561
= 576 577
spec 567 462 568
spec 578 465 579
subst 510 529 512 575 580
subst 510 512 487 527 581
refl 506
law 583
subst 509 505 487 582 584
+ 479 1
+ 469 576
= 586 587
+ 496 5
+ 589 1
= 590 497
all 591
spec 23 445 362
spec 592 463 593
spec 588 465 594
subst 486 506 488 585 595
subst 486 488 459 504 596
+ 464 374
+ 479 393
= 599 586
= 393 1
+ 454 442
+ 440 1
+ 1 440
= 603 604
spec 15 454 362
spec 605 442 606
+ 454 373
+ 440 392
= 609 603
= 392 1
* 17 120
* 17 612
* 450 613
* 82 118
* 82 615
* 474 616
= 617 1
* 17 439
* 17 619
* 81 620
* 82 480
* 82 622
* 79 623
= 624 1
* 81 619
* 17 626
* 79 622
* 82 628
= 629 101
= 628 1
* 17 81
* 632 439
* 82 79
* 634 1
* 82 105
= 635 636
* 104 1
* 81 50
= 638 639
all 640
spec 77 17 362
spec 641 81 642
spec 637 439 643
* 152 439
* 150 480
* 1 480
= 646 647
* 1 79
= 105 649
spec 57 81 362
spec 650 17 651
refl 645
law 653
subst 648 152 632 652 654
= 1 646
* 150 1
* 79 101
= 657 658
* 120 5
* 660 1
* 120 50
= 661 662
all 663
spec 77 81 362
spec 664 17 665
spec 659 439 666
subst 656 645 626 667 654
subst 631 645 633 655 668
subst 631 633 441 644 669
refl 627
law 671
subst 630 626 441 670 672
* 632 619
spec 637 619 643
* 152 619
* 150 622
* 1 622
= 677 678
refl 676
law 680
subst 679 152 632 652 681
= 1 677
spec 659 619 666
subst 683 676 621 684 681
subst 625 676 674 682 685
subst 625 674 627 675 686
subst 625 627 442 673 687
* 449 613
* 81 689
* 473 616
* 79 691
= 692 105
= 691 1
* 17 386
* 17 695
* 81 696
* 82 404
* 82 698
* 79 699
= 700 1
* 81 695
* 17 702
* 79 698
* 82 704
= 705 101
= 704 1
* 632 386
spec 637 386 643
* 152 386
* 150 404
* 1 404
= 711 712
refl 710
law 714
subst 713 152 632 652 715
= 1 711
spec 659 386 666
subst 717 710 702 718 715
subst 707 710 708 716 719
subst 707 708 619 709 720
refl 703
law 722
subst 706 702 619 721 723
* 632 695
spec 637 695 643
* 152 695
* 150 698
* 1 698
= 728 729
refl 727
law 731
subst 730 152 632 652 732
= 1 728
spec 659 695 666
subst 734 727 697 735 732
subst 701 727 725 733 736
subst 701 725 703 726 737
subst 701 703 620 724 738
* 120 613
* 81 740
* 118 616
* 79 742
= 743 105
= 742 1
* 120 612
* 17 746
* 118 615
* 82 748
= 749 101
= 748 1
* 612 120
* 615 1
* 118 1
* 82 754
= 753 755
spec 641 120 642
spec 756 120 757
* 124 120
* 123 118
* 1 118
= 760 761
= 754 761
spec 57 120 362
spec 763 17 764
refl 759
law 766
subst 762 124 612 765 767
= 1 760
* 123 1
* 118 101
= 770 771
* 219 5
* 773 1
* 219 50
= 774 775
all 776
spec 77 120 362
spec 777 17 778
spec 772 120 779
subst 769 759 746 780 767
subst 751 759 752 768 781
subst 751 752 695 758 782
refl 747
law 784
subst 750 746 695 783 785
* 612 612
spec 756 612 757
* 124 612
* 123 615
* 1 615
= 790 791
refl 789
law 793
subst 792 124 612 765 794
= 1 790
spec 772 612 779
subst 796 789 740 797 794
subst 745 789 787 795 798
subst 745 787 747 788 799
subst 745 747 696 786 800
refl 741
law 802
subst 744 740 696 801 803
* 473 1
* 79 754
= 805 806
spec 664 120 665
spec 807 613 808
subst 694 741 697 804 809
subst 694 697 620 739 810
refl 690
law 812
subst 693 689 620 811 813
* 474 1
* 79 805
= 815 816
spec 664 449 665
spec 817 613 818
subst 618 690 621 814 819
subst 618 621 442 688 820
* 450 372
* 474 387
= 823 815
= 387 1
* 17 124
* 82 123
= 827 101
refl 826
law 829
subst 828 124 612 765 830
* 612 17
spec 756 17 757
* 124 17
* 123 82
* 1 82
= 835 836
refl 834
law 838
subst 837 124 612 765 839
= 1 835
spec 772 17 779
subst 841 834 372 842 839
subst 825 834 832 840 843
subst 825 832 826 833 844
subst 825 826 613 831 845
refl 822
law 847
subst 824 372 613 846 848
* 1 387
= 392 850
= 384 1
* 81 178
* 79 217
= 854 105
spec 763 81 764
refl 853
law 857
subst 855 178 449 856 858
* 449 81
spec 807 81 808
* 178 81
* 217 79
= 863 649
refl 862
law 865
subst 864 178 449 856 866
= 1 863
* 217 1
* 118 105
= 869 870
spec 777 81 778
spec 871 81 872
subst 868 862 371 873 866
subst 852 862 860 867 874
subst 852 860 853 861 875
subst 852 853 450 859 876
refl 373
law 878
subst 851 371 450 877 879
subst 611 822 614 849 880
subst 611 614 442 821 881
refl 608
law 883
subst 610 373 442 882 884
+ 1 392
= 393 886
= 391 1
* 82 634
* 79 889
* 120 450
= 891 1
* 79 634
* 82 893
* 120 449
* 81 895
= 896 99
= 895 1
* 634 79
* 449 1
* 120 1
* 81 901
= 900 902
* 98 1
* 79 50
= 904 905
all 906
spec 77 82 362
spec 907 79 908
spec 903 79 909
* 150 79
* 178 120
* 1 120
= 912 913
= 901 913
spec 57 79 362
spec 915 82 916
refl 911
law 918
subst 914 150 634 917 919
= 1 912
* 178 1
* 120 99
= 922 923
* 118 5
* 925 1
* 118 50
= 926 927
all 928
spec 77 79 362
spec 929 82 930
spec 924 79 931
subst 921 911 893 932 919
subst 898 911 899 920 933
subst 898 899 453 910 934
refl 894
law 936
subst 897 893 453 935 937
* 634 634
spec 903 634 909
* 150 634
* 178 449
* 1 449
= 942 943
refl 941
law 945
subst 944 150 634 917 946
= 1 942
spec 924 634 931
subst 948 941 890 949 946
subst 892 941 939 947 950
subst 892 939 894 940 951
subst 892 894 454 938 952
* 79 246
* 79 954
* 120 371
= 956 901
= 371 1
* 82 150
= 853 99
refl 959
law 961
subst 960 150 634 917 962
* 634 82
spec 903 82 909
* 150 82
* 1 81
= 862 967
refl 966
law 969
subst 968 150 634 917 970
= 1 862
spec 924 82 931
subst 972 966 954 973 970
subst 958 966 964 971 974
subst 958 964 959 965 975
subst 958 959 889 963 976
refl 955
law 978
subst 957 954 889 977 979
* 386 1
* 120 901
= 981 982
spec 929 79 930
spec 983 246 984
subst 888 955 890 980 985
subst 888 890 454 953 986
refl 374
law 988
subst 887 370 454 987 989
subst 601 608 602 885 990
subst 601 602 465 607 991
refl 598
law 993
subst 600 374 465 992 994
+ 1 393
= 394 996
= 203 1
+ 448 448
+ 445 452
+ 999 1000
+ 472 472
+ 469 476
+ 1002 1003
= 1004 1
+ 445 462
+ 448 1006
+ 472 491
+ 469 514
= 1008 1009
spec 524 445 525
spec 1010 462 1011
+ 448 1000
+ 448 1013
+ 472 1003
+ 472 1015
= 1016 514
spec 1010 452 1011
refl 1014
law 1019
subst 1017 1013 1006 1018 1020
+ 1002 1
+ 472 514
= 1022 1023
spec 567 448 568
spec 1024 1000 1025
subst 1005 1014 1007 1021 1026
subst 1005 1007 464 1012 1027
+ 999 174
+ 1002 202
= 1030 1022
= 202 1
+ 1000 0
add0 1000
law 1034
+ 1000 173
+ 1003 201
+ 1003 1
= 1037 1038
= 201 1
* 82 184
* 17 1041
+ 1042 1042
* 0 1043
spec 43 1043 362
= 201 42
= 190 1
+ 1042 163
+ 447 189
+ 447 1
= 1049 1050
= 189 1
* 17 79
* 1053 158
* 82 120
* 1055 184
= 1056 1
* 79 158
* 17 1058
* 120 184
* 82 1060
= 1061 101
= 1060 1
* 79 81
* 82 1064
* 120 79
* 81 1066
= 1067 99
spec 915 81 916
refl 1065
law 1070
subst 1068 1064 184 1069 1071
* 634 81
spec 903 81 909
* 150 81
* 178 79
= 1076 649
refl 1075
law 1078
subst 1077 150 634 917 1079
= 1 1076
spec 924 81 931
subst 1081 1075 1058 1082 1079
subst 1063 1075 1073 1080 1083
subst 1063 1073 1065 1074 1084
subst 1063 1065 1041 1072 1085
refl 1059
law 1087
subst 1062 1058 1041 1086 1088
* 1055 1
* 82 901
= 1090 1091
spec 641 79 642
spec 1092 158 1093
subst 1057 1059 1042 1089 1094
* 1 184
= 189 1096
spec 915 17 916
refl 163
law 1099
subst 1097 156 1053 1098 1100
subst 1052 1054 1042 1095 1101
refl 1048
law 1103
subst 1051 163 1042 1102 1104
+ 1 189
= 190 1106
= 188 1
* 158 1053
* 184 1055
= 1110 1
* 17 184
* 82 1112
* 82 225
* 81 1114
= 1115 1
* 235 184
* 158 1
* 82 99
= 1118 1119
spec 641 82 642
spec 1120 184 1121
* 236 184
* 81 82
* 1124 225
* 1 225
= 1125 1126
= 99 967
spec 57 82 362
spec 1128 17 1129
refl 1123
law 1131
subst 1127 236 235 1130 1132
= 1 1125
* 1124 1
* 81 101
= 1135 1136
spec 907 17 908
spec 1137 184 1138
subst 1134 1123 1113 1139 1132
subst 1116 1123 1117 1133 1140
subst 1116 1117 1042 1122 1141
* 81 1053
* 82 1143
* 79 1055
* 81 1145
= 1146 99
= 1145 1
* 632 79
spec 637 79 643
* 152 79
* 150 120
= 1152 913
refl 1151
law 1154
subst 1153 152 632 652 1155
= 1 1152
spec 659 79 666
subst 1157 1151 1143 1158 1155
subst 1148 1151 1149 1156 1159
subst 1148 1149 1112 1150 1160
refl 1144
law 1162
subst 1147 1143 1112 1161 1163
* 184 1
* 81 105
= 1165 1166
spec 907 81 908
spec 1167 1053 1168
subst 1111 1144 1113 1164 1169
subst 1111 1113 1042 1142 1170
= 188 1165
refl 162
law 1173
subst 1172 156 1053 1098 1174
subst 1108 1109 1042 1171 1175
refl 164
law 1177
subst 1107 162 1042 1176 1178
subst 1047 1048 1043 1105 1179
refl 173
law 1181
subst 1046 164 1043 1180 1182
subst 1040 1044 0 1045 1183
refl 1036
law 1185
subst 1039 173 0 1184 1186
+ 1 201
= 202 1188
= 200 1
* 17 369
* 17 1191
* 82 285
* 82 1193
+ 1192 1194
* 120 1195
* 82 386
* 82 1197
* 81 369
* 81 1199
+ 1198 1200
* 118 1201
= 1202 1
* 120 1192
* 120 1194
+ 1204 1205
* 118 1198
* 118 1200
+ 1207 1208
= 1209 1
+ 445 1205
+ 469 1208
= 1212 491
= 1208 1
* 120 1193
* 82 1215
* 118 1199
* 81 1217
= 1218 99
= 1217 1
* 82 371
* 81 384
= 1222 99
refl 1221
law 1224
subst 1223 371 450 877 1225
* 1055 285
* 81 118
* 1228 1
* 81 754
= 1229 1230
spec 907 120 908
spec 1231 285 1232
* 127 285
* 223 369
* 1 369
= 1235 1236
spec 763 82 764
refl 1234
law 1239
subst 1237 127 1055 1238 1240
= 1 1235
* 223 1
* 118 99
= 1243 1244
spec 777 82 778
spec 1245 285 1246
subst 1242 1234 1215 1247 1240
subst 1220 1234 1227 1241 1248
subst 1220 1227 1221 1233 1249
subst 1220 1221 451 1226 1250
refl 1216
law 1252
subst 1219 1215 451 1251 1253
* 1055 1193
spec 1231 1193 1232
* 127 1193
* 223 1199
* 1 1199
= 1258 1259
refl 1257
law 1261
subst 1260 127 1055 1238 1262
= 1 1258
spec 1245 1193 1246
subst 1264 1257 1205 1265 1262
subst 1214 1257 1255 1263 1266
subst 1214 1255 1216 1256 1267
subst 1214 1216 452 1254 1268
refl 1211
law 1270
subst 1213 1205 452 1269 1271
+ 1 1208
= 1209 1273
= 1207 1
* 120 1191
* 17 1276
* 118 1197
* 82 1278
= 1279 101
= 1278 1
* 120 369
* 17 1282
* 118 386
* 82 1284
= 1285 101
= 1284 1
* 79 1066
* 118 120
* 120 1289
= 1290 901
spec 763 79 764
refl 1288
law 1293
subst 1291 1066 225 1292 1294
* 225 79
* 267 1
* 120 754
= 1297 1298
spec 929 120 930
spec 1299 79 1300
* 1066 79
* 1289 120
= 1303 913
refl 1302
law 1305
subst 1304 1066 225 1292 1306
= 1 1303
* 1289 1
* 118 901
= 1309 1310
spec 777 79 778
spec 1311 79 1312
subst 1308 1302 1282 1313 1306
subst 1287 1302 1296 1307 1314
subst 1287 1296 1288 1301 1315
subst 1287 1288 443 1295 1316
refl 1283
law 1318
subst 1286 1282 443 1317 1319
* 612 369
spec 756 369 757
* 124 369
* 123 386
* 1 386
= 1324 1325
refl 1323
law 1327
subst 1326 124 612 765 1328
= 1 1324
spec 772 369 779
subst 1330 1323 1276 1331 1328
subst 1281 1323 1321 1329 1332
subst 1281 1321 1283 1322 1333
subst 1281 1283 444 1320 1334
refl 1277
law 1336
subst 1280 1276 444 1335 1337
* 612 1191
spec 756 1191 757
* 124 1191
* 123 1197
* 1 1197
= 1342 1343
refl 1341
law 1345
subst 1344 124 612 765 1346
= 1 1342
spec 772 1191 779
subst 1348 1341 1204 1349 1346
subst 1275 1341 1339 1347 1350
subst 1275 1339 1277 1340 1351
subst 1275 1277 445 1338 1352
refl 1206
law 1354
subst 1274 1204 445 1353 1355
subst 1210 1211 1000 1272 1356
+ 1198 1
* 118 1358
+ 1207 754
= 1359 1360
* 219 8
* 219 1
+ 773 1363
= 1362 1364
all 1365
spec 65 120 362
spec 1366 1192 1367
spec 1361 1194 1368
subst 1203 1206 1000 1357 1369
= 200 754
= 186 1
+ 1192 159
+ 1198 185
= 1374 1358
= 185 1
* 81 158
* 82 1377
* 79 184
* 81 1379
= 1380 99
= 1379 1
* 158 81
spec 1167 81 1168
* 1124 81
* 1064 79
= 1386 649
spec 650 82 651
refl 1385
law 1389
subst 1387 1124 158 1388 1390
= 1 1386
* 1064 1
* 79 99
= 1393 1394
spec 664 82 665
spec 1395 81 1396
subst 1392 1385 1377 1397 1390
subst 1382 1385 1383 1391 1398
subst 1382 1383 1193 1384 1399
refl 1378
law 1401
subst 1381 1377 1193 1400 1402
spec 1167 158 1168
subst 1376 1378 1194 1403 1404
refl 1373
law 1406
subst 1375 159 1194 1405 1407
+ 1 185
= 186 1409
= 183 1
* 1053 1053
* 1055 1055
= 1413 1
* 79 1053
* 17 1415
* 120 1055
* 82 1417
= 1418 101
= 1417 1
* 1053 79
spec 1092 79 1093
* 156 79
* 127 120
= 1424 913
refl 1423
law 1426
subst 1425 156 1053 1098 1427
= 1 1424
* 127 1
* 120 101
= 1430 1431
spec 929 17 930
spec 1432 79 1433
subst 1429 1423 1415 1434 1427
subst 1420 1423 1421 1428 1435
subst 1420 1421 1191 1422 1436
refl 1416
law 1438
subst 1419 1415 1191 1437 1439
spec 1092 1053 1093
subst 1414 1416 1192 1440 1441
* 1053 156
* 1055 127
= 1444 1090
refl 1443
law 1446
subst 1445 156 1053 1098 1447
* 1 127
= 183 1449
refl 157
law 1451
subst 1450 156 1053 1098 1452
subst 1411 1443 1412 1448 1453
subst 1411 1412 1192 1442 1454
refl 160
law 1456
subst 1410 157 1192 1455 1457
subst 1372 1373 1195 1408 1458
refl 172
law 1460
subst 1371 160 1195 1459 1461
subst 1190 1196 1000 1370 1462
refl 174
law 1464
subst 1189 172 1000 1463 1465
subst 1032 1036 1033 1187 1466
subst 1032 1033 1000 1035 1467
refl 1029
law 1469
subst 1031 174 1000 1468 1470
+ 1 202
= 203 1472
= 199 1
+ 448 170
+ 472 198
= 1476 514
= 198 1
* 17 449
* 634 1479
* 82 473
* 449 1481
= 1482 1
* 17 446
* 82 1484
* 82 470
* 81 1486
= 1487 1
* 235 446
spec 1120 446 1121
* 236 446
* 1124 470
* 1 470
= 1492 1493
refl 1491
law 1495
subst 1494 236 235 1130 1496
= 1 1492
spec 1137 446 1138
subst 1498 1491 1485 1499 1496
subst 1488 1491 1489 1497 1500
subst 1488 1489 448 1490 1501
* 79 1479
* 82 1503
* 120 1481
* 81 1505
= 1506 99
= 1505 1
* 79 449
* 17 1509
* 120 473
* 82 1511
= 1512 101
= 1511 1
* 184 120
* 225 1
* 79 901
= 1516 1517
spec 664 79 665
spec 1518 120 1519
* 1064 120
* 1066 118
= 1522 761
refl 1521
law 1524
subst 1523 1064 184 1069 1525
= 1 1522
* 1066 1
* 120 105
= 1528 1529
spec 929 81 930
spec 1530 120 1531
subst 1527 1521 1509 1532 1525
subst 1514 1521 1515 1526 1533
subst 1514 1515 446 1520 1534
refl 1510
law 1536
subst 1513 1509 446 1535 1537
* 1053 449
spec 1092 449 1093
* 156 449
* 127 473
* 1 473
= 1542 1543
refl 1541
law 1545
subst 1544 156 1053 1098 1546
= 1 1542
spec 1432 449 1433
subst 1548 1541 1503 1549 1546
subst 1508 1541 1539 1547 1550
subst 1508 1539 1510 1540 1551
subst 1508 1510 1484 1538 1552
refl 1504
law 1554
subst 1507 1503 1484 1553 1555
spec 903 1479 909
subst 1483 1504 1485 1556 1557
subst 1483 1485 448 1502 1558
* 634 153
* 449 180
= 1561 900
= 180 1
* 120 632
* 118 634
= 1565 1
* 17 178
* 82 217
= 1568 101
refl 1567
law 1570
subst 1569 178 449 856 1571
* 612 81
spec 756 81 757
* 124 81
* 123 79
= 1576 649
refl 1575
law 1578
subst 1577 124 612 765 1579
= 1 1576
spec 772 81 779
subst 1581 1575 1564 1582 1579
subst 1566 1575 1573 1580 1583
subst 1566 1573 1567 1574 1584
subst 1566 1567 1479 1572 1585
= 180 754
refl 153
law 1588
subst 1587 152 632 652 1589
subst 1563 1564 1479 1586 1590
refl 1560
law 1592
subst 1562 153 1479 1591 1593
* 1 180
= 198 1595
refl 170
law 1597
subst 1596 150 634 917 1598
subst 1478 1560 1480 1594 1599
subst 1478 1480 448 1559 1600
refl 1475
law 1602
subst 1477 170 448 1601 1603
+ 1 198
= 199 1605
= 197 1
* 1479 634
* 1481 449
= 1609 1
* 449 634
* 17 1611
* 473 449
* 82 1613
= 1614 101
= 1613 1
* 81 267
* 79 1617
= 1618 1
* 158 225
spec 1167 225 1168
* 1064 267
* 1 267
= 1622 1623
refl 1125
law 1625
subst 1624 1124 158 1388 1626
= 1 1622
spec 1395 225 1396
subst 1628 1125 1115 1629 1626
subst 1619 1125 1620 1627 1630
subst 1619 1620 447 1621 1631
* 120 634
* 81 1633
* 118 449
* 79 1635
= 1636 105
= 1635 1
* 82 1066
* 81 1289
= 1640 99
refl 1639
law 1642
subst 1641 1066 225 1292 1643
* 1055 79
spec 1231 79 1232
* 127 79
* 223 120
= 1648 913
refl 1647
law 1650
subst 1649 127 1055 1238 1651
= 1 1648
spec 1245 79 1246
subst 1653 1647 1633 1654 1651
subst 1638 1647 1645 1652 1655
subst 1638 1645 1639 1646 1656
subst 1638 1639 1114 1644 1657
refl 1634
law 1659
subst 1637 1633 1114 1658 1660
spec 807 634 808
subst 1616 1634 1115 1661 1662
subst 1616 1115 447 1632 1663
refl 1612
law 1665
subst 1615 1611 447 1664 1666
* 1481 1
* 82 805
= 1668 1669
spec 641 449 642
spec 1670 634 1671
subst 1610 1612 448 1667 1672
* 1479 150
* 1481 178
= 1675 1668
refl 1674
law 1677
subst 1676 150 634 917 1678
* 1 178
= 197 1680
refl 169
law 1682
subst 1681 153 1479 1591 1683
subst 1607 1674 1608 1679 1684
subst 1607 1608 448 1673 1685
refl 171
law 1687
subst 1606 169 448 1686 1688
subst 1474 1475 999 1604 1689
refl 175
law 1691
subst 1473 171 999 1690 1692
subst 998 1029 1001 1471 1693
subst 998 1001 464 1028 1694
refl 382
law 1696
subst 997 175 464 1695 1697
subst 461 598 466 995 1698
subst 461 466 459 597 1699
subst 460 382 459 1700 1697
+ 448 454
+ 448 1702
+ 442 1703
+ 1704 1000
+ 472 440
+ 472 1706
+ 483 1707
+ 1708 1003
= 1709 1
+ 1703 1000
+ 442 1711
+ 1707 1003
+ 483 1713
= 1714 489
= 1713 1
+ 445 456
+ 448 1717
spec 1010 456 1011
+ 1702 1000
+ 448 1720
+ 1706 1003
+ 472 1722
= 1723 514
= 1722 1
+ 445 455
+ 448 1726
spec 1010 455 1011
+ 454 1000
+ 448 1729
+ 440 1003
+ 472 1731
= 1732 514
= 1731 1
+ 454 452
+ 445 1735
+ 440 476
+ 469 1737
= 1738 491
spec 605 452 606
refl 1736
law 1741
subst 1739 1735 455 1740 1742
+ 440 491
+ 469 603
= 1744 1745
+ 481 8
+ 481 1
+ 5 1748
= 1747 1749
all 1750
spec 34 454 362
spec 1751 445 1752
spec 1746 452 1753
subst 1734 1736 1726 1743 1754
refl 1730
law 1756
subst 1733 1729 1726 1755 1757
+ 1706 1
+ 472 603
= 1759 1760
spec 567 454 568
spec 1761 1000 1762
subst 1725 1730 1727 1758 1763
subst 1725 1727 1717 1728 1764
refl 1721
law 1766
subst 1724 1720 1717 1765 1767
+ 1707 1
+ 472 1759
= 1769 1770
spec 567 1702 568
spec 1771 1000 1772
subst 1716 1721 1718 1768 1773
subst 1716 1718 458 1719 1774
refl 1712
law 1776
subst 1715 1711 458 1775 1777
+ 1708 1
+ 483 1769
= 1779 1780
* 120 420
* 120 1782
* 81 1783
* 81 1784
+ 1785 5
+ 1786 1
+ 1785 8
= 1787 1788
all 1789
spec 23 442 362
spec 1790 1703 1791
spec 1781 1000 1792
subst 1710 1712 459 1778 1793
+ 1704 378
+ 1708 389
= 1796 1779
= 389 1
+ 452 445
+ 1 476
= 543 1800
spec 15 452 362
spec 1801 445 1802
+ 452 377
+ 476 388
= 1805 543
= 388 1
* 369 613
* 386 616
= 1809 1
* 17 225
* 17 1811
* 79 1812
* 82 267
* 82 1814
* 120 1815
= 1816 1
* 79 1811
* 17 1818
* 120 1814
* 82 1820
= 1821 101
= 1820 1
* 1053 225
spec 1092 225 1093
* 156 225
* 127 267
= 1827 1623
refl 1826
law 1829
subst 1828 156 1053 1098 1830
= 1 1827
spec 1432 225 1433
subst 1832 1826 1818 1833 1830
subst 1823 1826 1824 1831 1834
subst 1823 1824 444 1825 1835
refl 1819
law 1837
subst 1822 1818 444 1836 1838
* 1053 1811
spec 1092 1811 1093
* 156 1811
* 127 1814
* 1 1814
= 1843 1844
refl 1842
law 1846
subst 1845 156 1053 1098 1847
= 1 1843
spec 1432 1811 1433
subst 1849 1842 1813 1850 1847
subst 1817 1842 1840 1848 1851
subst 1817 1840 1819 1841 1852
subst 1817 1819 445 1839 1853
* 79 613
* 79 1855
* 120 616
* 120 1857
= 1858 901
= 1857 1
* 79 612
* 17 1861
* 120 615
* 82 1863
= 1864 101
= 1863 1
* 1053 120
spec 1092 120 1093
* 156 120
* 127 118
= 1870 761
refl 1869
law 1872
subst 1871 156 1053 1098 1873
= 1 1870
spec 1432 120 1433
subst 1875 1869 1861 1876 1873
subst 1866 1869 1867 1874 1877
subst 1866 1867 1811 1868 1878
refl 1862
law 1880
subst 1865 1861 1811 1879 1881
* 1053 612
spec 1092 612 1093
* 156 612
* 127 615
= 1886 791
refl 1885
law 1888
subst 1887 156 1053 1098 1889
= 1 1886
spec 1432 612 1433
subst 1891 1885 1855 1892 1889
subst 1860 1885 1883 1890 1893
subst 1860 1883 1862 1884 1894
subst 1860 1862 1812 1882 1895
refl 1856
law 1897
subst 1859 1855 1812 1896 1898
spec 983 613 984
subst 1810 1856 1813 1899 1900
subst 1810 1813 445 1854 1901
= 388 981
refl 377
law 1904
subst 1903 372 613 846 1905
subst 1807 1808 445 1902 1906
refl 1804
law 1908
subst 1806 377 445 1907 1909
+ 1 388
= 389 1911
= 385 1
* 450 246
* 474 285
= 1915 1
* 82 449
* 82 1917
* 81 1918
* 81 473
* 81 1920
* 79 1921
= 1922 1
* 81 1917
* 82 1924
* 79 1920
* 81 1926
= 1927 99
= 1926 1
* 158 449
spec 1167 449 1168
* 1124 449
* 1064 473
= 1933 1543
refl 1932
law 1935
subst 1934 1124 158 1388 1936
= 1 1933
spec 1395 449 1396
subst 1938 1932 1924 1939 1936
subst 1929 1932 1930 1937 1940
subst 1929 1930 451 1931 1941
refl 1925
law 1943
subst 1928 1924 451 1942 1944
* 158 1917
spec 1167 1917 1168
* 1124 1917
* 1064 1920
* 1 1920
= 1949 1950
refl 1948
law 1952
subst 1951 1124 158 1388 1953
= 1 1949
spec 1395 1917 1396
subst 1955 1948 1919 1956 1953
subst 1923 1948 1946 1954 1957
subst 1923 1946 1925 1947 1958
subst 1923 1925 452 1945 1959
* 449 246
* 81 1961
* 473 285
* 79 1963
= 1964 105
= 1963 1
* 82 1055
* 81 1967
* 81 1228
* 79 1969
= 1970 1
* 81 1055
* 82 1972
* 79 1228
* 81 1974
= 1975 99
= 1974 1
* 158 120
spec 1167 120 1168
* 1124 120
* 1064 118
= 1981 761
refl 1980
law 1983
subst 1982 1124 158 1388 1984
= 1 1981
spec 1395 120 1396
subst 1986 1980 1972 1987 1984
subst 1977 1980 1978 1985 1988
subst 1977 1978 1917 1979 1989
refl 1973
law 1991
subst 1976 1972 1917 1990 1992
* 158 1055
spec 1167 1055 1168
* 1124 1055
* 1064 1228
* 1 1228
= 1997 1998
refl 1996
law 2000
subst 1999 1124 158 1388 2001
= 1 1997
spec 1395 1055 1396
subst 2003 1996 1968 2004 2001
subst 1971 1996 1994 2002 2005
subst 1971 1994 1973 1995 2006
subst 1971 1973 1918 1993 2007
* 120 246
* 81 2009
* 118 285
* 79 2011
= 2012 105
= 2011 1
* 82 127
* 81 223
= 2016 99
refl 2015
law 2018
subst 2017 127 1055 1238 2019
* 1055 82
spec 1231 82 1232
* 127 82
* 223 81
= 2024 967
refl 2023
law 2026
subst 2025 127 1055 1238 2027
= 1 2024
spec 1245 82 1246
subst 2029 2023 2009 2030 2027
subst 2014 2023 2021 2028 2031
subst 2014 2021 2015 2022 2032
subst 2014 2015 1967 2020 2033
refl 2010
law 2035
subst 2013 2009 1967 2034 2036
spec 807 246 808
subst 1966 2010 1968 2037 2038
subst 1966 1968 1918 2008 2039
refl 1962
law 2041
subst 1965 1961 1918 2040 2042
spec 817 246 818
subst 1916 1962 1919 2043 2044
subst 1916 1919 452 1960 2045
* 1 285
= 385 2047
refl 376
law 2049
subst 2048 371 450 877 2050
subst 1913 1914 452 2046 2051
refl 378
law 2053
subst 1912 376 452 2052 2054
subst 1798 1804 1799 1910 2055
subst 1798 1799 1000 1803 2056
refl 1795
law 2058
subst 1797 378 1000 2057 2059
+ 1 389
= 390 2061
= 193 1
+ 465 999
+ 484 1002
= 2065 1
+ 454 999
+ 442 2067
+ 440 1002
+ 483 2069
= 2070 489
= 2069 1
+ 454 448
+ 448 2073
+ 440 472
+ 472 2075
= 2076 514
spec 605 448 606
refl 2074
law 2079
subst 2077 2073 1702 2078 2080
+ 440 514
= 2082 1760
spec 1751 448 1752
spec 2083 448 2084
subst 2072 2074 1703 2081 2085
refl 2068
law 2087
subst 2071 2067 1703 2086 2088
+ 484 1
+ 483 603
= 2090 2091
spec 1790 454 1791
spec 2092 999 2093
subst 2066 2068 1704 2089 2094
+ 465 166
+ 484 192
= 2097 2090
= 192 1
+ 0 999
spec 3 999 362
+ 0 165
+ 0 191
= 2103 2
= 191 1
* 120 1043
+ 447 447
* 118 2107
= 2108 1
* 120 1042
+ 2110 2110
* 118 447
+ 2112 2112
= 2113 1
+ 448 2110
+ 472 2112
= 2116 514
= 2112 1
* 120 1041
* 17 2119
* 118 446
* 82 2121
= 2122 101
= 2121 1
* 118 225
* 81 2125
= 2126 99
= 2125 1
* 79 1289
= 2129 105
refl 1067
law 2131
subst 2130 1066 225 1292 2132
* 449 79
spec 807 79 808
* 217 120
= 2136 913
refl 1076
law 2138
subst 2137 178 449 856 2139
= 1 2136
spec 871 79 872
subst 2141 1076 1060 2142 2139
subst 2128 1076 2134 2140 2143
subst 2128 2134 1067 2135 2144
subst 2128 1067 446 2133 2145
refl 1061
law 2147
subst 2127 1060 446 2146 2148
spec 1231 184 1232
= 230 1126
refl 189
law 2152
subst 2151 127 1055 1238 2153
= 1 230
spec 1245 184 1246
subst 2155 189 2119 2156 2153
subst 2124 189 1056 2154 2157
subst 2124 1056 1061 2150 2158
subst 2124 1061 447 2149 2159
refl 2120
law 2161
subst 2123 2119 447 2160 2162
* 612 1041
spec 756 1041 757
* 124 1041
* 123 446
* 1 446
= 2167 2168
refl 2166
law 2170
subst 2169 124 612 765 2171
= 1 2167
spec 772 1041 779
subst 2173 2166 2110 2174 2171
subst 2118 2166 2164 2172 2175
subst 2118 2164 2120 2165 2176
subst 2118 2120 448 2163 2177
refl 2115
law 2179
subst 2117 2110 448 2178 2180
+ 1 2112
= 2113 2182
refl 2111
law 2184
subst 2183 2110 448 2178 2185
subst 2114 2115 999 2181 2186
* 118 1050
+ 2112 754
= 2188 2189
spec 1366 1042 1367
spec 2190 1042 2191
subst 2109 2111 999 2187 2192
= 191 754
refl 165
law 2195
subst 2194 164 1043 1180 2196
subst 2105 2106 999 2193 2197
refl 2102
law 2199
subst 2104 165 999 2198 2200
+ 1 191
= 192 2202
= 187 1
* 0 1195
spec 43 1195 362
= 187 42
refl 161
law 2208
subst 2207 160 1195 1459 2209
subst 2204 2205 0 2206 2210
refl 166
law 2212
subst 2203 161 0 2211 2213
subst 2099 2102 2100 2201 2214
subst 2099 2100 999 2101 2215
refl 2096
law 2217
subst 2098 166 999 2216 2218
+ 1 192
= 193 2220
= 182 1
+ 454 154
+ 440 181
= 2224 603
= 181 1
* 1479 1479
* 1481 1481
= 2228 1
* 449 1479
* 17 2230
* 473 1481
* 82 2232
= 2233 101
= 2232 1
* 120 1479
* 81 2236
* 118 1481
* 79 2238
= 2239 105
= 2238 1
* 17 895
* 118 473
* 82 2243
= 2244 101
= 2243 1
* 449 120
spec 807 120 808
* 217 118
= 2249 761
refl 912
law 2251
subst 2250 178 449 856 2252
= 1 2249
spec 871 120 872
subst 2254 912 895 2255 2252
subst 2246 912 2247 2253 2256
subst 2246 2247 439 2248 2257
refl 2242
law 2259
subst 2245 895 439 2258 2260
* 612 449
spec 756 449 757
* 124 449
* 123 473
= 2265 1543
refl 2264
law 2267
subst 2266 124 612 765 2268
= 1 2265
spec 772 449 779
subst 2270 2264 2236 2271 2268
subst 2241 2264 2262 2269 2272
subst 2241 2262 2242 2263 2273
subst 2241 2242 619 2261 2274
refl 2237
law 2276
subst 2240 2236 619 2275 2277
spec 807 1479 808
subst 2235 2237 626 2278 2279
subst 2235 626 441 670 2280
refl 2231
law 2282
subst 2234 2230 441 2281 2283
spec 1670 1479 1671
subst 2229 2231 442 2284 2285
* 1479 153
* 1481 180
= 2288 1668
refl 2287
law 2290
subst 2289 153 1479 1591 2291
= 181 1595
refl 154
law 2294
subst 2293 153 1479 1591 2295
subst 2226 2287 2227 2292 2296
subst 2226 2227 442 2286 2297
refl 2223
law 2299
subst 2225 154 442 2298 2300
+ 1 181
= 182 2302
= 179 1
* 449 449
= 2305 1
subst 2306 894 454 938 940
* 634 150
* 449 178
= 2309 900
refl 2308
law 2311
subst 2310 150 634 917 2312
= 179 1680
refl 151
law 2315
subst 2314 150 634 917 2316
subst 2304 2308 939 2313 2317
subst 2304 939 454 2307 2318
refl 155
law 2320
subst 2303 151 454 2319 2321
subst 2222 2223 602 2301 2322
subst 2222 602 465 607 2323
refl 167
law 2325
subst 2221 155 465 2324 2326
subst 2063 2096 2064 2219 2327
subst 2063 2064 1704 2095 2328
refl 381
law 2330
subst 2062 167 1704 2329 2331
subst 438 1795 1705 2060 2332
subst 438 1705 459 1794 2333
subst 438 459 382 1701 2334
mp 383 437 2335
+ 246 1
+ 372 5
= 2337 2338
+ 369 1
+ 371 5
= 2340 2341
+ 386 5
+ 384 17
= 2343 2344
+ 285 1
+ 387 17
= 2346 2347
+ 194 61
+ 393 2349
+ 204 50
+ 389 2351
= 2350 2352
imp 2348 2353
imp 2345 2354
+ 404 17
+ 402 82
= 2356 2357
+ 405 5
= 2340 2359
+ 411 102
+ 407 108
= 2361 2362
imp 2360 2363
imp 2358 2364
all 2365
+ 420 82
+ 422 81
= 2367 2368
+ 386 1
= 2370 18
* 422 17
+ 421 2372
+ 107 99
+ 2373 2374
* 422 386
* 420 17
+ 2376 2377
+ 104 101
+ 2378 2379
= 2375 2380
imp 2371 2381
imp 2369 2382
all 2383
all 2384
* 261 261
+ 2386 81
* 300 420
+ 2388 79
= 2387 2389
* 2386 82
* 2388 17
+ 2391 2392
+ 2393 106
* 2388 82
* 2386 17
+ 2395 2396
+ 2397 100
= 2394 2398
imp 86 2399
imp 2390 2400
all 2401
all 2402
all 2403
* 300 300
+ 2405 81
* 336 2386
+ 2407 120
= 2406 2408
* 2405 82
* 2407 17
+ 2410 2411
+ 104 901
+ 2412 2413
* 2407 82
* 2405 17
+ 2415 2416
+ 660 99
+ 2417 2418
= 2414 2419
imp 86 2420
imp 2409 2421
all 2422
all 2423
all 2424
all 2425
* 336 336
+ 2427 81
v n12
* 2429 2405
+ 2430 79
= 2428 2431
* 2427 82
* 2430 17
+ 2433 2434
+ 2435 106
* 2430 82
* 2427 17
+ 2437 2438
+ 2439 100
= 2436 2440
imp 86 2441
imp 2432 2442
all 2443
all 2444
all 2445
all 2446
all 2447
* 2429 2429
+ 2449 81
= 2450 121
* 2449 82
+ 2452 124
+ 2453 106
* 2449 17
+ 127 2455
+ 2456 100
= 2454 2457
imp 86 2458
imp 2451 2459
all 2460
all 2461
all 2462
all 2463
all 2464
all 2465
spec 140 369 362
spec 2466 371 2467
spec 2448 5 2468
spec 2426 1 2469
spec 2404 246 2470
spec 2385 372 2471
spec 2366 5 2472
spec 2355 1 2473
mp 2342 2474 362
mp 2339 2475 362
mp 380 2336 2476
mp 177 368 2477
+ 205 0
= 2479 1
= 205 1
s 45
s 2482
s 2483
* 2484 50
+ 144 2485
* 2484 60
+ 205 2487
= 2488 1
+ 55 142
+ 55 2490
+ 55 2491
+ 55 2492
+ 143 2493
= 1 210
= 210 1
+ 55 55
+ 143 2491
+ 2497 2498
+ 194 194
+ 194 204
+ 194 2501
+ 142 2502
+ 2500 2503
= 2504 1
+ 143 2492
+ 55 2506
+ 142 1
+ 194 2508
+ 194 1
+ 142 2510
= 2509 2511
+ 235 8
+ 235 1
+ 5 2514
= 2513 2515
all 2516
spec 34 55 362
spec 2517 143 2518
spec 2512 2492 2519
+ 55 2498
+ 55 2521
+ 194 2503
+ 194 2523
= 2524 2510
spec 2512 2491 2519
refl 2522
law 2527
subst 2525 2521 2506 2526 2528
+ 2500 1
+ 194 2510
= 2530 2531
+ 235 5
+ 2533 1
= 2534 2513
all 2535
spec 23 55 362
spec 2536 55 2537
spec 2532 2498 2538
subst 2505 2522 2507 2529 2539
subst 2505 2507 2494 2520 2540
+ 2497 147
+ 2500 209
= 2543 2530
= 209 1
* 13 13
+ 5 17
* 2547 2547
= 2548 1
+ 143 55
+ 2550 2490
+ 142 194
+ 2552 1
= 2553 2511
+ 204 5
+ 2555 1
+ 204 8
= 2556 2557
all 2558
spec 23 143 362
spec 2559 55 2560
spec 2554 2490 2561
* 1 13
* 5 13
+ 2563 2564
* 5 2547
* 17 2547
+ 2566 2567
= 2568 1
+ 2550 2564
+ 2552 2567
= 2571 2553
= 2567 1
+ 50 142
+ 60 204
+ 1 204
= 2575 2576
* 1 17
= 61 2578
spec 57 5 362
spec 2579 1 2580
refl 2574
law 2582
subst 2577 50 55 2581 2583
* 82 8
+ 107 101
= 2585 2586
all 2587
spec 65 5 362
spec 2588 1 2589
spec 63 5 2590
subst 2573 2574 2490 2584 2591
refl 2570
law 2593
subst 2572 2564 2490 2592 2594
+ 1 2567
= 2568 2596
* 5 8
+ 142 50
= 2598 2599
spec 65 1 362
spec 64 1 2601
spec 2600 5 2602
refl 2565
law 2604
subst 2597 2563 2550 2603 2605
subst 2569 2570 2551 2595 2606
* 2547 1
+ 50 61
= 2608 2609
spec 71 1 362
spec 70 5 2611
spec 2610 13 2612
subst 2549 2565 2551 2607 2613
subst 2549 2551 2498 2562 2614
* 13 8
* 2547 18
= 2617 2608
+ 1 17
= 25 2619
spec 15 5 362
spec 2620 1 2621
refl 2616
law 2623
subst 2618 8 13 2622 2624
* 1 18
= 209 2626
refl 147
law 2628
subst 2627 8 13 2622 2629
subst 2545 2616 2546 2625 2630
subst 2545 2546 2498 2615 2631
refl 2542
law 2633
subst 2544 147 2498 2632 2634
+ 1 209
= 210 2636
= 195 2510
refl 146
law 2639
subst 2638 50 55 2581 2640
refl 148
law 2642
subst 2637 146 2497 2641 2643
subst 2496 2542 2499 2635 2644
subst 2496 2499 2494 2541 2645
subst 2495 148 2494 2646 2643
+ 143 142
+ 55 2497
+ 55 2649
+ 2648 2650
+ 142 204
+ 194 2500
+ 194 2653
+ 2652 2654
= 2655 1
+ 142 2650
+ 143 2657
+ 204 2654
+ 142 2659
= 2660 2508
= 2659 1
+ 142 2649
+ 55 2663
+ 204 2653
+ 194 2665
= 2666 2510
= 2665 1
+ 142 2497
+ 55 2669
+ 204 2500
+ 194 2671
= 2672 2510
= 2671 1
+ 142 55
+ 55 2675
+ 204 194
+ 194 2677
= 2678 2510
+ 204 1
= 2680 2576
spec 15 142 362
spec 2681 55 2682
refl 2676
law 2684
subst 2679 2675 2490 2683 2685
+ 204 2510
+ 194 2680
= 2687 2688
+ 246 8
+ 5 2337
= 2690 2691
all 2692
spec 34 142 362
spec 2693 55 2694
spec 2689 55 2695
subst 2674 2676 2491 2686 2696
refl 2670
law 2698
subst 2673 2669 2491 2697 2699
spec 2689 2497 2695
subst 2668 2670 2492 2700 2701
refl 2664
law 2703
subst 2667 2663 2492 2702 2704
spec 2689 2649 2695
subst 2662 2664 2493 2705 2706
refl 2658
law 2708
subst 2661 2657 2493 2707 2709
+ 2652 1
+ 142 2680
= 2711 2712
spec 2559 142 2560
spec 2713 2650 2714
subst 2656 2658 2494 2710 2715
+ 2648 2485
+ 2652 2487
= 2718 2711
= 2487 1
+ 45 45
+ 45 2721
+ 45 2722
* 2723 55
* 2723 194
= 2725 1
* 45 55
* 2722 55
+ 2727 2728
* 45 194
* 2722 194
+ 2730 2731
= 2732 1
+ 55 2728
+ 194 2731
= 2735 2510
= 2731 1
* 2721 55
+ 2727 2738
* 2721 194
+ 2730 2740
= 2741 1
+ 55 2738
+ 194 2740
= 2744 2510
= 2740 1
+ 2727 2727
+ 2730 2730
= 2748 1
+ 55 2727
+ 194 2730
= 2751 2510
spec 47 55 362
refl 2750
law 2754
subst 2752 2727 55 2753 2755
+ 1 2730
= 2748 2757
refl 2747
law 2759
subst 2758 2727 55 2753 2760
subst 2749 2750 2497 2756 2761
* 2721 1
+ 46 46
= 2763 2764
+ 45 5
* 2766 1
+ 46 50
= 2767 2768
all 2769
spec 71 45 362
spec 2770 45 2771
spec 2765 55 2772
subst 2746 2747 2497 2762 2773
refl 2743
law 2775
subst 2745 2738 2497 2774 2776
+ 1 2740
= 2741 2778
refl 2739
law 2780
subst 2779 2727 55 2753 2781
subst 2742 2743 2649 2777 2782
* 2722 1
+ 46 2763
= 2784 2785
spec 2770 2721 2771
spec 2786 55 2787
subst 2737 2739 2649 2783 2788
refl 2734
law 2790
subst 2736 2728 2649 2789 2791
+ 1 2731
= 2732 2793
refl 2729
law 2795
subst 2794 2727 55 2753 2796
subst 2733 2734 2650 2792 2797
* 2723 1
+ 46 2784
= 2799 2800
spec 2770 2722 2771
spec 2801 55 2802
subst 2726 2729 2650 2798 2803
* 2723 50
* 2723 60
= 2806 2799
refl 2805
law 2808
subst 2807 50 55 2581 2809
* 1 60
= 2487 2811
= 2484 1
+ 2722 45
= 2814 1
+ 2721 45
+ 45 2816
+ 45 1
= 2817 2818
+ 2721 1
+ 45 2818
= 2820 2821
+ 2766 1
+ 45 8
= 2823 2824
all 2825
spec 23 45 362
spec 2826 45 2827
spec 2822 45 2828
refl 2817
law 2830
subst 2819 2816 2722 2829 2831
+ 2722 1
+ 45 2820
= 2833 2834
spec 2826 2721 2827
spec 2835 45 2836
subst 2815 2817 2723 2832 2837
s 2722
= 1 2814
+ 2722 0
s 2841
s 1
= 2842 2843
add0 2722
law 2845
refl 2842
law 2847
subst 2844 2841 2722 2846 2848
addS 2722 0
law 2850
subst 2815 2842 2839 2849 2851
refl 2814
law 2853
subst 2840 2814 2839 2852 2854
= 2484 2843
= 2483 1
s 2721
= 1 2816
= 2816 1
+ 2721 0
s 2861
= 2862 2843
add0 2721
law 2864
refl 2862
law 2866
subst 2863 2861 2721 2865 2867
addS 2721 0
law 2869
subst 2860 2862 2858 2868 2870
refl 2816
law 2872
subst 2859 2816 2858 2871 2873
= 2483 2843
= 1 2721
= 2721 1
+ 45 0
s 2878
= 2879 2843
add0 45
law 2881
refl 2879
law 2883
subst 2880 2878 45 2882 2884
addS 45 0
law 2886
subst 2877 2879 2482 2885 2887
refl 2721
law 2889
subst 2876 2721 2482 2888 2890
refl 2483
law 2892
subst 2875 2482 2721 2891 2893
subst 2857 2858 2816 2874 2894
subst 2857 2816 2722 2829 2895
refl 2484
law 2897
subst 2856 2483 2722 2896 2898
subst 2813 2839 2814 2855 2899
subst 2813 2814 2723 2838 2900
refl 2485
law 2902
subst 2812 2484 2723 2901 2903
subst 2720 2805 2724 2810 2904
subst 2720 2724 2650 2804 2905
refl 2717
law 2907
subst 2719 2485 2650 2906 2908
+ 1 2487
= 2488 2910
spec 2681 143 2682
refl 2486
law 2913
subst 2911 144 2648 2912 2914
subst 2489 2717 2651 2909 2915
subst 2489 2651 2494 2716 2916
subst 2489 2494 148 2647 2917
* 2484 1
+ 205 2919
= 205 2920
= 1 60
refl 50
law 2923
subst 2922 50 0 362 2924
* 2484 0
+ 144 2926
+ 205 2926
= 1 2928
= 2928 1
+ 2648 0
add0 2648
law 2932
+ 2648 2926
+ 2652 2926
= 2935 2711
= 2926 1
* 2723 0
mul0 2723
law 2939
* 1 0
= 2926 2941
refl 2926
law 2943
subst 2942 2484 2723 2901 2944
subst 2937 2938 0 2940 2945
refl 2934
law 2947
subst 2936 2926 0 2946 2948
+ 1 2926
= 2928 2950
refl 2927
law 2952
subst 2951 144 2648 2912 2953
subst 2930 2934 2931 2949 2954
subst 2930 2931 2648 2933 2955
subst 2929 2927 2648 2956 2953
subst 2481 2648 2927 2957 2912
subst 2921 0 50 2925 2958
subst 2481 2486 148 2918 2959
= 1 205
refl 144
law 2962
subst 2961 144 2648 2912 2963
+ 1 0
= 2479 2965
refl 145
law 2967
subst 2966 144 2648 2912 2968
subst 2480 2931 2648 2933 2969
subst 2480 2648 144 2964 2970
subst 2480 144 148 2960 2971
mp 149 2478 2972
intro 2973
intro 2974
intro 2975
gen 2976
gen 2977
gen 2978
gen 2979
gen 2980
gen 2981
gen 2982
intro 2983
+ 150 152
+ 2985 106
+ 1124 156
+ 2987 100
= 2986 2988
+ 125 2987
+ 129 2985
= 2990 2991
* 219 81
+ 2993 123
+ 1064 127
+ 2994 2995
* 219 82
+ 223 2997
+ 178 150
+ 2998 2999
= 2996 3000
+ 2999 1
+ 124 98
+ 2995 3003
= 3002 3004
+ 2994 1
+ 2998 3003
= 3006 3007
imp 3005 3008
imp 3001 3009
* 261 79
+ 3011 2993
+ 1066 223
+ 3012 3013
* 261 81
+ 265 3015
+ 217 178
+ 3016 3017
= 3014 3018
+ 3017 1
+ 3013 5
= 3020 3021
+ 3012 1
+ 3016 5
= 3023 3024
imp 3022 3025
imp 3019 3026
all 3027
* 300 120
+ 3029 3011
+ 3030 17
* 300 79
+ 304 3032
+ 259 217
+ 3033 3034
= 3031 3035
+ 3034 1
= 3037 18
+ 3030 1
+ 3033 5
= 3039 3040
imp 3038 3041
imp 3036 3042
all 3043
all 3044
* 336 118
+ 3046 3029
+ 3047 17
* 336 120
+ 340 3049
+ 3050 82
= 3048 3051
+ 3047 1
+ 3050 5
= 3053 3054
imp 86 3055
imp 3052 3056
all 3057
all 3058
all 3059
* 2429 219
+ 3061 3046
+ 3062 17
= 3063 83
+ 3062 1
= 3065 88
imp 86 3066
imp 3064 3067
all 3068
all 3069
all 3070
all 3071
spec 96 125 362
spec 3072 129 3073
spec 3060 2985 3074
spec 3045 2987 3075
spec 3028 100 3076
spec 3010 106 3077
+ 219 79
+ 118 120
= 3079 3080
+ 2993 754
+ 1064 901
+ 3082 3083
+ 223 1363
+ 178 105
+ 3085 3086
= 3084 3087
imp 3081 3088
+ 261 120
+ 219 118
= 3090 3091
* 261 5
+ 3093 1363
+ 660 754
+ 3094 3095
* 261 1
+ 773 3097
+ 925 901
+ 3098 3099
= 3096 3100
imp 3092 3101
all 3102
+ 300 17
+ 261 219
= 3104 3105
* 300 5
+ 3107 3097
+ 60 1363
+ 3108 3109
* 300 1
+ 3093 3111
+ 773 61
+ 3112 3113
= 3110 3114
imp 3106 3115
all 3116
all 3117
+ 336 17
+ 300 82
= 3119 3120
* 336 5
+ 3122 3111
+ 3123 102
* 336 1
+ 3107 3125
+ 3126 108
= 3124 3127
imp 3121 3128
all 3129
all 3130
all 3131
+ 2429 17
= 3133 83
* 2429 5
+ 3135 99
+ 3136 102
* 2429 1
+ 104 3138
+ 3139 108
= 3137 3140
imp 3134 3141
all 3142
all 3143
all 3144
all 3145
spec 116 118 362
spec 3146 120 3147
spec 3132 79 3148
spec 3118 81 3149
spec 3103 82 3150
spec 3089 17 3151
mp 122 3152 362
mp 2992 3078 3153
+ 634 632
+ 3155 106
+ 1053 158
+ 3157 100
= 3156 3158
+ 2985 3157
+ 2987 3155
= 3160 3161
+ 1055 184
+ 2999 3163
+ 449 634
+ 2995 3165
= 3164 3166
+ 3165 1
+ 3163 3003
= 3168 3169
imp 3170 3005
imp 3167 3171
+ 1228 225
+ 3017 3173
+ 473 449
+ 3013 3175
= 3174 3176
+ 3175 1
+ 3173 5
= 3178 3179
imp 3180 3022
imp 3177 3181
all 3182
+ 3034 17
+ 1289 265
+ 546 473
+ 3185 3186
= 3184 3187
+ 3186 1
= 3189 18
+ 3185 5
= 3037 3191
imp 3190 3192
imp 3188 3193
all 3194
all 3195
+ 298 259
+ 3197 17
* 219 118
+ 3199 304
+ 3200 82
= 3198 3201
+ 3197 1
+ 3200 5
= 3203 3204
imp 86 3205
imp 3202 3206
all 3207
all 3208
all 3209
+ 334 298
+ 3211 17
= 3212 83
+ 3211 1
= 3214 88
imp 86 3215
imp 3213 3216
all 3217
all 3218
all 3219
all 3220
spec 96 2985 362
spec 3221 2987 3222
spec 3210 3155 3223
spec 3196 3157 3224
spec 3183 100 3225
spec 3172 106 3226
= 3164 1
+ 158 634
+ 1053 3229
+ 632 3230
= 1 3166
= 3166 1
+ 632 634
+ 3157 3234
+ 634 449
+ 3163 3236
= 3237 1
+ 632 3229
+ 1053 3239
+ 634 1
+ 1055 3241
+ 1055 1
+ 634 3243
= 3242 3244
+ 1228 8
+ 1228 1
+ 5 3247
= 3246 3248
all 3249
spec 34 1053 362
spec 3250 632 3251
spec 3245 3229 3252
+ 158 3234
+ 1053 3254
+ 184 3236
+ 1055 3256
= 3257 3243
+ 184 3241
+ 184 1
+ 634 3260
= 3259 3261
+ 225 8
+ 225 1
+ 5 3264
= 3263 3265
all 3266
spec 34 158 362
spec 3267 632 3268
spec 3262 634 3269
refl 3255
law 3271
subst 3258 3254 3239 3270 3272
+ 3163 1
+ 1055 3260
= 3274 3275
+ 1228 5
+ 3277 1
= 3278 3246
all 3279
spec 23 1053 362
spec 3280 158 3281
spec 3276 3234 3282
subst 3238 3255 3240 3273 3283
subst 3238 3240 3231 3253 3284
+ 3157 3155
+ 3163 3165
= 3287 3274
+ 449 1
+ 1 449
= 3289 3290
spec 15 634 362
spec 3291 632 3292
refl 3286
law 3294
subst 3288 3155 3234 3293 3295
+ 1 3165
= 3166 3297
= 2995 1
+ 158 1053
+ 1 184
= 3260 3301
spec 15 158 362
spec 3302 1053 3303
+ 158 156
+ 184 127
= 3306 3260
refl 3305
law 3308
subst 3307 156 1053 1098 3309
+ 1 127
= 2995 3311
refl 2987
law 3313
subst 3312 1124 158 1388 3314
subst 3299 3305 3300 3310 3315
subst 3299 3300 3157 3304 3316
refl 3161
law 3318
subst 3298 2987 3157 3317 3319
subst 3233 3286 3235 3296 3320
subst 3233 3235 3231 3285 3321
subst 3232 3161 3231 3322 3319
+ 3234 3157
+ 3236 3163
= 3325 1
+ 634 3157
+ 632 3327
+ 449 3163
+ 634 3329
= 3330 3241
= 3329 1
+ 634 158
+ 1053 3333
+ 449 184
+ 1055 3335
= 3336 3243
spec 3291 158 3292
refl 3334
law 3339
subst 3337 3333 3229 3338 3340
+ 449 3243
+ 1055 3289
= 3342 3343
+ 473 8
+ 473 1
+ 5 3346
= 3345 3347
all 3348
spec 34 634 362
spec 3349 1053 3350
spec 3344 158 3351
subst 3332 3334 3230 3341 3352
refl 3328
law 3354
subst 3331 3327 3230 3353 3355
+ 3236 1
+ 634 3289
= 3357 3358
+ 449 5
+ 3360 1
+ 449 8
= 3361 3362
all 3363
spec 23 632 362
spec 3364 634 3365
spec 3359 3157 3366
subst 3326 3328 3231 3356 3367
+ 1 3163
= 3164 3369
= 2999 1
+ 634 152
+ 449 150
= 3373 3289
refl 3372
law 3375
subst 3374 152 632 652 3376
+ 1 150
= 2999 3378
refl 2985
law 3380
subst 3379 150 634 917 3381
subst 3371 3372 3155 3377 3382
subst 3371 3155 3234 3293 3383
refl 3160
law 3385
subst 3370 2985 3234 3384 3386
subst 3228 3324 3231 3368 3387
subst 3228 3231 3161 3323 3388
mp 3162 3227 3389
* 5 79
+ 3391 967
+ 3392 106
* 5 81
+ 649 3394
+ 3395 100
= 3393 3396
+ 3155 3395
+ 3157 3392
= 3398 3399
* 5 120
+ 3401 1053
+ 3165 3402
+ 612 3391
+ 3163 3404
= 3403 3405
+ 3404 1
+ 3402 3003
= 3407 3408
imp 3409 3170
imp 3406 3410
* 17 118
+ 3412 1055
+ 3175 3413
+ 615 612
+ 3173 3415
= 3414 3416
+ 3415 1
+ 3413 5
= 3418 3419
imp 3420 3180
imp 3417 3421
all 3422
+ 3186 17
* 79 219
+ 3425 267
* 81 219
+ 3427 615
+ 3426 3428
= 3424 3429
+ 3428 1
= 3431 18
+ 3426 5
= 3189 3433
imp 3432 3434
imp 3430 3435
all 3436
all 3437
* 118 261
+ 3439 546
+ 3440 17
* 120 261
+ 3442 306
+ 3443 82
= 3441 3444
+ 3440 1
+ 3443 5
= 3446 3447
imp 86 3448
imp 3445 3449
all 3450
all 3451
all 3452
* 219 300
+ 3454 3439
+ 3455 17
= 3456 83
+ 3455 1
= 3458 88
imp 86 3459
imp 3457 3460
all 3461
all 3462
all 3463
all 3464
spec 96 3155 362
spec 3465 3157 3466
spec 3453 3392 3467
spec 3438 3395 3468
spec 3423 100 3469
spec 3411 106 3470
+ 82 17
= 88 3472
+ 449 101
+ 3401 61
+ 3474 3475
+ 1055 99
+ 612 50
+ 3477 3478
= 3476 3479
imp 3473 3480
+ 120 17
+ 79 81
= 3482 3483
+ 660 105
+ 60 99
+ 3485 3486
+ 98 901
+ 104 61
+ 3488 3489
= 3487 3490
imp 3484 3491
all 3492
all 3493
+ 118 17
+ 120 82
= 3495 3496
+ 3099 102
+ 3095 108
= 3498 3499
imp 3497 3500
all 3501
all 3502
all 3503
+ 219 17
= 3505 83
+ 773 99
+ 3507 102
+ 104 1363
+ 3509 108
= 3508 3510
imp 3506 3511
all 3512
all 3513
all 3514
all 3515
spec 116 82 362
spec 3516 17 3517
spec 3504 5 3518
spec 3494 1 3519
spec 112 79 3520
spec 3481 81 3521
mp 86 3522 362
mp 3400 3471 3523
+ 156 660
+ 3404 3525
= 3526 1
+ 3394 3391
+ 649 3528
+ 967 3529
= 1 3408
= 3408 1
+ 967 3391
+ 3395 3533
+ 3391 612
+ 3402 3535
= 3536 1
+ 967 3528
+ 649 3538
+ 3391 1
+ 3401 3540
+ 3401 1
+ 3391 3542
= 3541 3543
+ 3412 8
+ 3412 1
+ 5 3546
= 3545 3547
all 3548
spec 34 649 362
spec 3549 967 3550
spec 3544 3528 3551
+ 3394 3533
+ 649 3553
+ 1053 3535
+ 3401 3555
= 3556 3542
+ 1053 3540
+ 1053 1
+ 3391 3559
= 3558 3560
+ 1055 8
+ 5 3243
= 3562 3563
all 3564
spec 34 3394 362
spec 3565 967 3566
spec 3561 3391 3567
refl 3554
law 3569
subst 3557 3553 3538 3568 3570
+ 3402 1
+ 3401 3559
= 3572 3573
+ 3412 5
+ 3575 1
= 3576 3545
all 3577
spec 23 649 362
spec 3578 3394 3579
spec 3574 3533 3580
subst 3537 3554 3539 3571 3581
subst 3537 3539 3530 3552 3582
= 3408 3572
= 3003 1
+ 612 1
+ 1 612
= 3586 3587
spec 15 3391 362
spec 3588 967 3589
+ 3391 99
+ 612 98
= 3592 3586
spec 650 1 651
refl 3591
law 3595
subst 3593 99 967 3594 3596
+ 1 98
= 3003 3598
spec 915 5 916
refl 100
law 3601
subst 3599 98 3391 3600 3602
subst 3585 3591 3392 3597 3603
subst 3585 3392 3533 3590 3604
refl 3396
law 3606
subst 3584 100 3533 3605 3607
subst 3532 3534 3530 3583 3608
subst 3531 3396 3530 3609 3607
+ 3533 3395
+ 3535 3402
= 3612 1
+ 3391 3395
+ 967 3614
+ 612 3402
+ 3391 3616
= 3617 3540
= 3616 1
+ 3391 3394
+ 649 3620
+ 612 1053
+ 3401 3622
= 3623 3542
spec 3588 3394 3589
refl 3621
law 3626
subst 3624 3620 3528 3625 3627
+ 612 3542
+ 3401 3586
= 3629 3630
+ 615 8
+ 615 1
+ 5 3633
= 3632 3634
all 3635
spec 34 3391 362
spec 3636 649 3637
spec 3631 3394 3638
subst 3619 3621 3529 3628 3639
refl 3615
law 3641
subst 3618 3614 3529 3640 3642
+ 3535 1
+ 3391 3586
= 3644 3645
+ 612 5
+ 3647 1
+ 612 8
= 3648 3649
all 3650
spec 23 967 362
spec 3651 3391 3652
spec 3646 3395 3653
subst 3613 3615 3530 3643 3654
+ 3533 106
+ 3535 3525
= 3657 3644
= 3525 1
+ 3394 649
+ 1 1053
= 3559 3661
spec 15 3394 362
spec 3662 649 3663
+ 3394 105
+ 1053 660
= 3666 3559
spec 915 1 916
refl 3665
law 3669
subst 3667 105 649 3668 3670
+ 1 660
= 3525 3672
spec 650 5 651
refl 106
law 3675
subst 3673 104 3394 3674 3676
subst 3659 3665 3660 3671 3677
subst 3659 3660 3395 3664 3678
refl 3656
law 3680
subst 3658 106 3395 3679 3681
+ 1 3525
= 3526 3683
refl 3393
law 3685
subst 3684 3392 3533 3590 3686
subst 3527 3656 3611 3682 3687
subst 3527 3611 3530 3655 3688
subst 3527 3530 3396 3610 3689
mp 3397 3524 3690
mp 3159 3390 3691
mp 2989 3154 3692
intro 3693
intro 3694
gen 3695
gen 3696
gen 3697
gen 3698
gen 3699
gen 3700
gen 3701
gen 3702
mp 141 2984 3703
intro 3704
+ 236 104
+ 3003 3706
= 3707 1
* 80 5
* 83 1
+ 3709 3710
* 3496 17
* 3483 5
+ 3712 3713
= 3714 1
* 83 5
+ 3716 3710
* 3483 17
+ 3718 3713
= 3719 1
* 80 1
+ 3716 3721
* 3496 5
+ 3718 3723
= 3724 1
* 5 82
+ 3726 3394
+ 649 3727
+ 2578 3728
+ 152 107
+ 3525 3730
= 1 3731
= 3731 1
+ 2578 3726
+ 3395 3734
+ 3726 632
+ 3402 3736
= 3737 1
+ 2578 3727
+ 649 3739
+ 3726 1
+ 3401 3741
+ 3726 3542
= 3742 3743
spec 3549 2578 3550
spec 3744 3727 3745
+ 3394 3734
+ 649 3747
+ 1053 3736
+ 3401 3749
= 3750 3542
= 3749 1
+ 3394 3726
+ 2578 3753
+ 1053 632
+ 3726 3755
= 3756 3741
spec 3662 3726 3663
refl 3754
law 3759
subst 3757 3753 3727 3758 3760
+ 1053 3741
+ 3726 3559
= 3762 3763
spec 3565 2578 3566
spec 3764 3726 3765
subst 3752 3754 3739 3761 3766
refl 3748
law 3768
subst 3751 3747 3739 3767 3769
spec 3574 3734 3580
subst 3738 3748 3740 3770 3771
subst 3738 3740 3729 3746 3772
+ 3395 108
+ 3402 3730
= 3775 3572
= 3730 1
+ 3726 2578
+ 632 1
+ 1 632
= 3779 3780
spec 15 3726 362
spec 3781 2578 3782
+ 3726 61
+ 632 107
= 3785 3779
= 101 836
spec 57 17 362
spec 3787 1 3788
refl 3784
law 3790
subst 3786 61 2578 3789 3791
+ 1 107
= 3730 3793
spec 1128 5 1129
refl 108
law 3796
subst 3794 107 3726 3795 3797
subst 3777 3784 3778 3792 3798
subst 3777 3778 3734 3783 3799
refl 3774
law 3801
subst 3776 108 3734 3800 3802
+ 1 3730
= 3731 3804
refl 109
law 3806
subst 3805 106 3395 3679 3807
subst 3733 3774 3735 3803 3808
subst 3733 3735 3729 3773 3809
subst 3732 109 3729 3810 3807
+ 2578 649
+ 3727 3812
+ 632 1053
+ 3726 3401
+ 3814 3815
= 3816 1
+ 2578 3395
+ 3726 3818
+ 3726 3402
+ 632 3820
= 3821 1
+ 3726 3395
+ 2578 3823
+ 632 3402
+ 3726 3825
= 3826 3741
+ 632 3542
+ 3401 3779
= 3828 3829
+ 634 8
+ 5 3241
= 3831 3832
all 3833
spec 34 3726 362
spec 3834 649 3835
spec 3830 3394 3836
refl 3824
law 3838
subst 3827 3823 3728 3837 3839
+ 632 3741
+ 3726 3779
= 3841 3842
spec 3834 2578 3835
spec 3843 3395 3844
subst 3822 3824 3729 3840 3845
+ 3394 3812
+ 3726 3847
+ 1053 3815
+ 632 3849
= 3850 3779
= 3849 1
+ 2578 3660
+ 1053 3401
+ 3726 3854
= 3855 3741
refl 3853
law 3857
subst 3856 3660 3395 3664 3858
spec 3764 649 3765
subst 3852 3853 3818 3859 3860
refl 3848
law 3862
subst 3851 3847 3818 3861 3863
+ 3814 1
+ 632 3559
= 3865 3866
+ 634 5
+ 3868 1
= 3869 3831
all 3870
spec 23 3726 362
spec 3871 3394 3872
spec 3867 3812 3873
subst 3817 3848 3819 3864 3874
subst 3817 3819 3729 3846 3875
+ 3727 3721
+ 3814 3723
= 3878 3865
= 3723 1
+ 17 79
* 3881 1
+ 82 120
* 3883 5
= 3884 1
+ 61 105
+ 107 660
= 3887 1
+ 2578 105
+ 3726 660
= 3890 3741
refl 3889
law 3892
subst 3891 105 649 3668 3893
= 3887 3672
refl 3886
law 3896
subst 3895 61 2578 3789 3897
subst 3888 3889 3812 3894 3898
* 3883 1
+ 101 901
= 3900 3901
* 88 1
+ 99 50
= 3903 3904
all 3905
spec 71 17 362
spec 3906 79 3907
spec 3902 1 3908
subst 3885 3886 3812 3899 3909
= 3723 55
+ 120 1
+ 1 120
= 3912 3913
spec 15 79 362
spec 3914 17 3915
refl 3721
law 3917
subst 3911 80 3881 3916 3918
subst 3880 3882 3812 3910 3919
refl 3877
law 3921
subst 3879 3721 3812 3920 3922
+ 1 3723
= 3724 3924
= 3718 1
+ 82 81
* 3927 5
+ 81 79
* 3929 17
= 3930 1
+ 107 104
+ 152 156
= 3933 1
+ 3726 104
+ 632 156
= 3936 3779
refl 3935
law 3938
subst 3937 104 3394 3674 3939
+ 1 156
= 3933 3941
refl 3932
law 3943
subst 3942 107 3726 3795 3944
subst 3934 3935 3727 3940 3945
* 3929 1
+ 99 105
= 3947 3948
+ 79 5
* 3950 1
+ 105 50
= 3951 3952
all 3953
spec 71 82 362
spec 3954 81 3955
spec 3949 5 3956
subst 3931 3932 3727 3946 3957
= 3718 2578
+ 1 79
= 87 3960
spec 15 81 362
spec 3961 82 3962
refl 3716
law 3964
subst 3959 83 3927 3963 3965
subst 3926 3928 3727 3958 3966
refl 3722
law 3968
subst 3925 3716 3727 3967 3969
subst 3725 3877 3813 3923 3970
subst 3725 3813 3729 3876 3971
subst 3725 3729 109 3811 3972
+ 3718 55
= 3719 3974
= 1 3496
refl 80
law 3977
subst 3976 80 83 362 3978
refl 3717
law 3980
subst 3975 83 80 3979 3981
subst 3720 3722 109 3973 3982
+ 2578 3713
= 3714 3984
refl 3711
law 3986
subst 3985 80 83 362 3987
subst 3715 3717 109 3983 3988
+ 194 3391
+ 967 3990
+ 836 3991
= 1 3714
+ 836 967
+ 3990 3994
+ 235 612
+ 3996 3528
= 3997 1
+ 836 3533
+ 194 3999
+ 3394 3535
+ 235 4001
= 4002 1
+ 194 3533
+ 836 4004
+ 235 3535
+ 3394 4006
+ 3394 1
= 4007 4008
+ 235 3540
+ 3391 2514
= 4010 4011
+ 158 8
+ 158 1
+ 5 4014
= 4013 4015
all 4016
spec 34 194 362
spec 4017 967 4018
spec 4012 3391 4019
refl 4005
law 4021
subst 4009 4004 3991 4020 4022
+ 235 4008
+ 3394 2514
= 4024 4025
spec 4017 836 4018
spec 4026 3533 4027
subst 4003 4005 3992 4023 4028
+ 3391 3994
+ 194 4030
+ 612 3528
+ 235 4032
= 4033 2514
= 4032 1
+ 836 3392
+ 3394 3404
= 4037 4008
refl 4036
law 4039
subst 4038 3392 3533 3590 4040
+ 612 4008
+ 3394 3586
= 4042 4043
spec 3636 836 3637
spec 4044 967 4045
subst 4035 4036 3999 4041 4046
refl 4031
law 4048
subst 4034 4030 3999 4047 4049
+ 3996 1
+ 235 3586
= 4051 4052
+ 158 5
+ 4054 1
= 4055 4013
all 4056
spec 23 194 362
spec 4057 3391 4058
spec 4053 3994 4059
subst 3998 4031 4000 4050 4060
subst 3998 4000 3992 4029 4061
+ 3990 3710
+ 3996 3713
= 4064 4051
= 3713 1
* 3927 1
* 3929 5
= 4068 1
+ 101 99
+ 104 98
= 4071 1
+ 836 99
+ 3394 98
= 4074 4008
refl 4073
law 4076
subst 4075 99 967 3594 4077
= 4071 3598
spec 1128 1 1129
refl 4070
law 4081
subst 4079 101 836 4080 4082
subst 4072 4073 3994 4078 4083
spec 3949 1 3956
subst 4069 4070 3994 4084 4085
= 3713 55
refl 3710
law 4088
subst 4087 83 3927 3963 4089
subst 4066 4067 3994 4086 4090
refl 4063
law 4092
subst 4065 3710 3994 4091 4093
+ 1 3713
= 3714 4095
= 3712 1
* 3881 5
* 3883 17
= 4099 1
+ 60 98
+ 236 124
= 4102 1
+ 194 98
+ 235 124
= 4105 2514
refl 4104
law 4107
subst 4106 98 3391 3600 4108
+ 1 124
= 4102 4110
spec 3787 5 3788
refl 4101
law 4113
subst 4111 60 194 4112 4114
subst 4103 4104 3990 4109 4115
spec 3902 5 3908
subst 4100 4101 3990 4116 4117
= 3712 2578
refl 3709
law 4120
subst 4119 80 3881 3916 4121
subst 4097 4098 3990 4118 4122
subst 4096 3709 3990 4123 3987
subst 3715 4063 3995 4094 4124
subst 3715 3995 3992 4062 4125
subst 3993 3711 3992 4126 3987
+ 836 194
+ 3533 4128
+ 3394 235
+ 3535 4130
= 4131 1
+ 836 3990
+ 967 4133
+ 3391 4008
+ 3394 3540
= 4135 4136
+ 5 3586
= 3649 4138
all 4139
spec 34 967 362
spec 4140 836 4141
spec 4137 3990 4142
+ 3391 4128
+ 967 4144
+ 612 4130
+ 3391 4146
= 4147 3540
= 4146 1
+ 3391 194
+ 836 4150
+ 612 235
+ 3394 4152
= 4153 4008
spec 3588 194 3589
refl 4151
law 4156
subst 4154 4150 3990 4155 4157
spec 4044 194 4045
subst 4149 4151 4133 4158 4159
refl 4145
law 4161
subst 4148 4144 4133 4160 4162
spec 3646 4128 3653
subst 4132 4145 4134 4163 4164
subst 4132 4134 3992 4143 4165
+ 3533 102
+ 3535 3706
= 4168 3644
= 3706 1
+ 194 836
+ 1 235
= 2514 4172
spec 15 194 362
spec 4173 836 4174
+ 194 101
+ 235 104
= 4177 2514
refl 4176
law 4179
subst 4178 101 836 4080 4180
+ 1 104
= 3706 4182
refl 102
law 4184
subst 4183 60 194 4112 4185
subst 4170 4176 4171 4181 4186
subst 4170 4171 4128 4175 4187
refl 4167
law 4189
subst 4169 102 4128 4188 4190
+ 1 3706
= 3707 4192
refl 103
law 4194
subst 4193 100 3533 3605 4195
subst 3708 4167 4129 4191 4196
subst 3708 4129 3992 4166 4197
subst 3708 3992 3711 4127 4198
subst 3708 3711 109 3989 4199
intro 4200
gen 4201
gen 4202
gen 4203
gen 4204
gen 4205
gen 4206
mp 117 3705 4207
intro 4208
+ 87 3472
+ 88 3472
= 4210 4211
+ 120 5
+ 4213 1
+ 80 1
= 4214 4215
= 4213 80
imp 4216 4217
+ 3495 1
= 4219 8
= 3495 5
imp 4220 4221
all 4222
spec 40 87 362
spec 4223 88 4224
spec 4218 3472 4225
mp 4212 4226 362
intro 4227
+ 4213 83
= 4229 1
+ 80 85
+ 3496 88
= 4232 1
+ 83 18
+ 3483 3472
= 4235 1
+ 17 3927
+ 5 4237
+ 80 83
= 1 4239
= 4239 1
+ 5 81
+ 17 82
+ 4242 4243
+ 3881 3927
= 4245 1
+ 81 4243
+ 5 4247
+ 79 3927
+ 17 4249
= 4250 25
= 4249 1
+ 17 83
+ 82 3483
= 4254 85
refl 4253
law 4256
subst 4255 83 3927 3963 4257
+ 79 85
+ 82 87
= 4259 4260
+ 120 8
+ 5 3912
= 4262 4263
all 4264
spec 34 81 362
spec 4265 17 4266
spec 4261 82 4267
subst 4252 4253 4237 4258 4268
refl 4248
law 4270
subst 4251 4247 4237 4269 4271
+ 3881 1
+ 17 87
= 4273 4274
+ 82 5
+ 4276 1
+ 82 8
= 4277 4278
all 4279
spec 23 5 362
spec 4280 81 4281
spec 4275 4243 4282
subst 4246 4248 4238 4272 4283
+ 4242 3472
+ 3881 83
= 4286 4273
+ 81 1
+ 1 81
= 4288 4289
spec 15 82 362
spec 4290 17 4291
refl 4285
law 4293
subst 4287 3472 4243 4292 4294
+ 1 83
= 4239 4296
spec 3961 5 3962
refl 4211
law 4299
subst 4297 88 4242 4298 4300
subst 4241 4285 4244 4295 4301
subst 4241 4244 4238 4284 4302
subst 4240 4211 4238 4303 4300
+ 3927 2547
+ 3929 4243
= 4306 1
+ 17 81
+ 5 4308
+ 82 4309
+ 82 79
+ 17 4311
+ 81 4312
= 4313 1
+ 82 4308
+ 5 4315
+ 81 4311
+ 17 4317
= 4318 25
+ 81 85
+ 82 4288
= 4320 4321
+ 79 8
+ 5 87
= 4323 4324
all 4325
spec 34 82 362
spec 4326 17 4327
spec 4322 81 4328
refl 4316
law 4330
subst 4319 4315 4237 4329 4331
+ 81 25
+ 17 4288
= 4333 4334
spec 4326 5 4327
spec 4335 4308 4336
subst 4314 4316 4238 4332 4337
+ 81 2547
+ 82 4339
+ 79 4243
+ 81 4341
= 4342 4288
= 4341 1
+ 81 17
+ 5 4345
+ 79 82
+ 17 4347
= 4348 25
spec 3961 17 3962
refl 4346
law 4351
subst 4349 4345 4308 4350 4352
+ 79 25
= 4354 4274
spec 4265 5 4266
spec 4355 17 4356
subst 4344 4346 4309 4353 4357
refl 4340
law 4359
subst 4343 4339 4309 4358 4360
+ 3929 1
+ 81 87
= 4362 4363
+ 3950 1
= 4365 4323
all 4366
spec 23 82 362
spec 4367 81 4368
spec 4364 2547 4369
subst 4307 4340 4310 4361 4370
subst 4307 4310 4238 4338 4371
+ 3927 18
+ 3929 3472
= 4374 4362
+ 1 82
= 85 4376
spec 15 17 362
spec 4377 5 4378
refl 4373
law 4380
subst 4375 18 2547 4379 4381
+ 1 3472
= 4235 4383
refl 4234
law 4385
subst 4384 83 3927 3963 4386
subst 4236 4373 4305 4382 4387
subst 4236 4305 4238 4372 4388
subst 4236 4238 4211 4304 4389
+ 1 88
= 4391 4235
+ 3483 1
= 4393 4235
= 1 88
refl 85
law 4396
subst 4395 85 18 362 4397
subst 4394 18 85 4398 4386
subst 4392 83 80 3979 4399
subst 4233 4234 4211 4390 4400
+ 1 4312
= 1 4232
+ 3881 4376
+ 3883 4242
= 4405 1
+ 1 4311
+ 17 4407
+ 5 85
= 4278 4409
+ 81 8
+ 5 4288
= 4411 4412
all 4413
spec 34 17 362
spec 4414 1 4415
spec 4410 4311 4416
+ 79 4376
+ 17 4418
+ 120 4242
+ 82 4420
= 4421 85
= 4420 1
+ 1 4347
+ 120 81
+ 5 4425
= 4426 8
spec 3914 82 3915
refl 4424
law 4429
subst 4427 4347 4311 4428 4430
+ 118 8
+ 118 1
+ 5 4433
= 4432 4434
all 4435
spec 34 79 362
spec 4436 1 4437
spec 4264 82 4438
subst 4423 4424 4407 4431 4439
refl 4419
law 4441
subst 4422 4418 4407 4440 4442
+ 3883 1
+ 82 3912
= 4444 4445
+ 88 1
= 4447 4411
all 4448
spec 23 17 362
spec 4449 79 4450
spec 4446 4376 4451
subst 4406 4419 4408 4443 4452
subst 4406 4408 4402 4417 4453
+ 3881 85
+ 3883 88
= 4456 4444
spec 4290 1 4291
refl 4455
law 4459
subst 4457 85 4376 4458 4460
= 4232 4391
refl 4231
law 4463
subst 4462 80 3881 3916 4464
subst 4233 4455 4404 4461 4465
subst 4233 4404 4402 4454 4466
subst 4403 4231 4402 4467 4464
+ 3960 4243
+ 5 120
+ 4470 3927
= 4471 1
+ 1 4341
+ 120 3927
+ 5 4474
= 4475 8
= 4474 1
+ 82 4425
= 4478 85
refl 4348
law 4480
subst 4479 4347 4311 4428 4481
+ 120 85
= 4483 4445
spec 4436 17 4437
spec 4484 82 4485
subst 4477 4348 4312 4482 4486
refl 4473
law 4488
subst 4476 4341 4312 4487 4489
+ 4470 1
= 4491 4263
spec 23 1 362
spec 22 79 4493
spec 4492 4243 4494
subst 4472 4473 4402 4490 4495
+ 3960 3472
+ 4470 83
= 4498 4491
refl 4497
law 4500
subst 4499 3472 4243 4292 4501
= 4229 4296
spec 3914 1 3915
refl 4210
law 4505
subst 4503 87 3960 4504 4506
subst 4230 4497 4469 4502 4507
subst 4230 4469 4402 4496 4508
subst 4230 4402 4231 4468 4509
subst 4230 4231 4211 4401 4510
mp 4212 4228 4511
intro 4512
intro 4513
gen 4514
gen 4515
gen 4516
gen 4517
gen 4518
gen 4519
mp 97 4209 4520
intro 4521
* 60 2843
* 5 2843
* 17 4524
= 4523 4525
imp 75 4526
all 4527
* 50 0
* 5 2941
= 4529 4530
ind 75
* 60 0
= 4533 1
= 0 1
* 5 0
* 17 0
= 4537 61
= 1 4536
mul0 1
law 4540
refl 2941
law 4542
subst 4539 2941 0 4541 4543
refl 4536
law 4545
subst 4538 0 2941 4544 4546
= 1 4537
mul0 5
law 4549
subst 4548 4536 0 4550 4546
subst 4535 4536 4530 4547 4551
mul0 50
law 4553
subst 4534 0 4530 4552 4554
mp 4531 4532 4555
* 236 6
= 4557 1
+ 73 60
* 236 5
+ 4560 236
= 4561 1
+ 74 60
* 82 60
+ 4564 236
= 4565 1
+ 50 5
* 17 4567
+ 60 17
* 82 4569
= 4570 101
* 17 6
= 1 4572
mulS 5 1
law 4574
refl 4524
law 4576
subst 4573 4524 4567 4575 4577
refl 4568
law 4579
subst 4571 4567 4524 4578 4580
= 1 4570
+ 60 1
* 82 4583
+ 4564 101
= 4584 4585
* 81 8
+ 104 99
= 4587 4588
all 4589
spec 65 17 362
spec 4590 50 4591
spec 4586 5 4592
subst 4582 4568 4563 4593 4580
subst 4566 4568 4525 4581 4594
+ 1 236
= 4561 4596
refl 4559
law 4598
subst 4597 73 74 362 4599
subst 4562 4563 4525 4595 4600
mulS 60 1
law 4602
subst 4558 4559 4525 4601 4603
intro 4604
gen 4605
mp 4528 4556 4606
gen 4607
gen 4608
mp 78 4522 4609
intro 4610
* 3472 5
= 4612 1
* 5 3472
= 4614 1
+ 2578 55
+ 3726 194
= 4617 1
+ 61 55
+ 107 194
+ 107 1
= 4620 4621
spec 57 1 362
spec 56 5 4623
refl 4619
law 4625
subst 4622 55 50 4624 4626
+ 1 194
= 4617 4628
spec 56 17 4623
refl 4616
law 4631
subst 4629 2578 61 4630 4632
subst 4618 4619 68 4627 4633
* 5 85
+ 3726 50
= 4635 4636
spec 64 17 2601
spec 4637 5 4638
subst 4615 4616 68 4634 4639
* 3472 1
* 1 3472
= 4641 4642
spec 57 18 362
spec 4643 1 4644
subst 4613 2626 68 4640 4645
gen 4646
gen 4647
gen 4648
mp 72 4611 4649
intro 4650
+ 5 2843
* 17 4652
* 17 2843
+ 60 4654
= 4653 4655
imp 63 4656
all 4657
* 5 2965
+ 50 4536
= 4659 4660
ind 63
+ 5 0
* 17 4663
= 4664 1
= 60 1
+ 50 0
+ 60 0
= 4668 4583
refl 4667
law 4670
subst 4669 0 4536 4551 4671
= 1 4668
add0 50
law 4674
subst 4673 4667 50 4675 4671
subst 4666 4667 4660 4672 4676
= 4664 61
add0 1
law 4679
refl 4659
law 4681
subst 4678 2965 1 4680 4682
subst 4665 50 4660 4677 4683
mp 4661 4662 4684
+ 17 6
* 82 4686
= 4687 1
* 17 9
s 18
* 82 4690
= 4691 1
+ 59 17
* 82 18
+ 4694 82
= 4695 1
+ 62 17
+ 236 107
+ 4698 82
= 4699 1
+ 61 17
+ 60 4701
+ 107 82
+ 236 4703
+ 236 1
= 4704 4705
* 82 6
= 1 4707
mulS 17 1
law 4709
refl 4654
law 4711
subst 4708 4654 4701 4710 4712
refl 4702
law 4714
subst 4706 4701 4654 4713 4715
+ 4698 1
+ 236 4621
= 4717 4718
+ 1124 5
+ 4720 1
+ 1124 8
= 4721 4722
all 4723
spec 23 60 362
spec 4724 61 4725
spec 4719 17 4726
subst 4700 4702 4655 4716 4727
= 4695 4376
refl 4693
law 4730
subst 4729 59 62 362 4731
subst 4696 4697 4655 4728 4732
mulS 17 8
law 4734
subst 4692 4693 4655 4733 4735
= 4687 101
addS 5 1
law 4738
refl 4653
law 4740
subst 4737 4652 9 4739 4741
subst 4688 4689 4655 4736 4742
intro 4743
gen 4744
mp 4658 4685 4745
gen 4746
gen 4747
mp 66 4651 4748
intro 4749
* 2843 5
= 4524 4751
imp 56 4752
all 4753
= 2941 42
ind 56
= 4536 1
* 0 5
= 1 4758
spec 43 1 362
refl 42
law 4761
subst 4759 42 0 4760 4762
subst 4757 0 42 4763 4541
mp 4755 4756 4764
= 4572 1
= 4569 1
+ 55 5
* 6 17
= 1 4769
spec 53 1 362
spec 52 5 4771
refl 4751
law 4773
subst 4770 4751 4768 4772 4774
= 4569 2619
refl 4567
law 4777
subst 4776 50 55 362 4778
subst 4767 4768 4751 4775 4779
subst 4766 4567 4751 4780 4575
intro 4781
gen 4782
mp 4754 4765 4783
gen 4784
mp 58 4750 4785
intro 4786
* 6 2843
+ 4524 2843
= 4788 4789
imp 52 4790
all 4791
* 2843 0
+ 2941 0
= 4793 4794
ind 52
* 6 0
= 4797 1
+ 4536 0
= 1 4799
add0 2941
law 4801
refl 4794
law 4803
subst 4800 4794 2941 4802 4804
subst 4535 2941 4794 4805 4544
mul0 2843
law 4807
subst 4798 0 4794 4806 4808
mp 4795 4796 4809
s 17
* 4811 6
= 4812 1
+ 49 6
* 4811 5
+ 4815 4811
= 4816 1
+ 51 6
+ 60 5
+ 4819 4811
= 4820 1
+ 51 5
s 4822
+ 4819 17
s 4824
= 4825 1
+ 4567 1
s 4827
+ 4569 5
s 4829
= 4830 1
+ 4567 2843
+ 4569 6
+ 1 6
= 4833 4834
refl 4832
law 4836
subst 4835 4567 4524 4578 4837
= 1 4833
addS 4567 1
law 4840
subst 4839 4832 4828 4841 4837
subst 4831 4832 4789 4838 4842
= 4825 2843
+ 4819 1
+ 4583 5
= 4845 4846
+ 236 5
+ 4848 1
+ 4705 5
= 4849 4850
all 4851
spec 29 50 362
spec 4852 1 4853
spec 4847 5 4854
refl 4823
law 4856
subst 4844 4822 4827 4855 4857
subst 4826 4828 4789 4843 4858
addS 51 5
law 4860
subst 4821 4823 4789 4859 4861
+ 1 4811
= 4816 4863
refl 4814
law 4865
subst 4864 49 51 362 4866
subst 4817 4818 4789 4862 4867
mulS 6 1
law 4869
subst 4813 4814 4789 4868 4870
intro 4871
gen 4872
mp 4792 4810 4873
gen 4874
mp 54 4787 4875
intro 4876
* 45 2843
= 4878 2843
imp 47 4879
all 4880
* 45 0
= 4882 0
ind 47
mul0 45
law 4885
mp 4883 4884 4886
* 45 6
= 4888 1
+ 46 45
* 45 5
+ 4891 45
= 4892 1
+ 46 0
s 4894
+ 4891 0
s 4896
= 4897 1
s 46
s 4891
= 4900 2843
refl 4899
law 4902
subst 4901 46 1 362 4903
= 4897 2843
add0 46
law 4906
refl 4895
law 4908
subst 4905 4894 46 4907 4909
subst 4898 4899 2843 4904 4910
addS 46 0
law 4912
subst 4893 4895 2843 4911 4913
mulS 45 1
law 4915
subst 4889 4890 2843 4914 4916
intro 4917
gen 4918
mp 4881 4887 4919
mp 48 4877 4920
intro 4921
* 0 2843
= 4923 0
imp 43 4924
all 4925
* 0 0
= 4927 0
ind 43
mul0 0
law 4930
mp 4928 4929 4931
* 0 6
= 4933 1
+ 42 0
+ 4758 0
= 4936 1
add0 42
law 4938
subst 4937 42 0 362 4939
mulS 0 1
law 4941
subst 4934 4935 0 4940 4942
intro 4943
gen 4944
mp 4926 4932 4945
mp 44 4922 4946
intro 4947
+ 17 2843
= 4949 4652
imp 4950 37
imp 38 4951
all 4952
= 4663 2965
= 5 1
imp 4954 4955
ind 38
= 17 1
+ 17 0
= 4959 1
subst 4960 2965 1 4680 362
= 1 4959
add0 5
law 4963
refl 4663
law 4965
subst 4962 4663 5 4964 4966
subst 4958 4663 1 4961 4967
intro 4968
mp 4956 4957 4969
s 25
= 4971 9
inj 25 8
law 4973
s 4276
= 4975 1
+ 82 6
= 4977 1
subst 4978 4652 9 4739 362
= 1 4977
addS 17 1
law 4981
refl 4949
law 4983
subst 4980 4949 4971 4982 4984
subst 4976 4949 9 4979 4985
mp 4972 4974 4986
mp 36 362 4987
intro 4988
intro 4989
gen 4990
mp 4953 4970 4991
gen 4992
gen 4993
mp 41 4948 4994
intro 4995
+ 82 18
= 4997 1
+ 3472 5
= 4999 1
+ 2547 1
+ 4243 1
+ 17 85
= 5002 5003
spec 4280 17 4281
spec 5004 1 5005
= 4999 13
refl 19
law 5008
subst 5007 18 2547 4379 5009
subst 5000 5001 31 5006 5010
= 1 4999
+ 3472 1
+ 82 25
= 5013 5014
spec 4449 5 4450
spec 5015 1 5016
subst 5012 19 20 5017 5009
subst 4998 19 31 5011 5018
gen 5019
gen 5020
gen 5021
mp 35 4996 5022
intro 5023
+ 17 13
+ 4276 17
= 1 5026
spec 4449 1 4450
spec 4279 5 5028
refl 26
law 5030
subst 5027 26 5025 5029 5031
= 4997 85
refl 20
law 5034
subst 5033 8 13 2622 5035
subst 4998 5025 26 5032 5036
subst 5000 20 26 5037 5017
gen 5038
gen 5039
gen 5040
mp 30 5024 5041
intro 5042
+ 18 2843
+ 17 4652
= 5044 5045
imp 21 5046
all 5047
+ 8 0
+ 5 2965
= 5049 5050
ind 21
+ 18 0
= 5053 1
= 18 25
= 1 4663
refl 2965
law 5057
subst 5056 2965 1 4680 5058
refl 8
law 5060
subst 5055 1 2965 5059 5061
add0 8
law 5063
subst 5054 8 5050 5062 5064
mp 5051 5052 5065
+ 3472 6
= 5067 1
s 19
s 4999
= 5070 1
s 20
s 4997
= 5073 1
+ 17 9
+ 82 4690
= 5076 85
= 1 4686
refl 4652
law 5079
subst 5078 4652 9 4739 5080
refl 5075
law 5082
subst 5077 9 4652 5081 5083
= 1 5076
addS 17 8
law 5086
subst 5085 5075 5072 5087 5083
subst 5074 5075 5045 5084 5088
= 5070 2843
refl 5069
law 5091
subst 5090 19 20 362 5092
subst 5071 5072 5045 5089 5093
addS 18 1
law 5095
subst 5068 5069 5045 5094 5096
intro 5097
gen 5098
mp 5048 5066 5099
gen 5100
gen 5101
mp 24 5043 5102
intro 5103
+ 2843 5
= 4652 5105
imp 14 5106
all 5107
= 2965 2
ind 14
= 4663 1
+ 0 5
= 1 5112
spec 3 1 362
refl 2
law 5115
subst 5113 2 1 5114 5116
subst 5111 1 2 5117 4680
mp 5109 5110 5118
= 4686 1
= 4690 1
s 13
+ 6 17
= 1 5123
spec 11 1 362
spec 10 5 5125
refl 5105
law 5127
subst 5124 5105 5122 5126 5128
= 4690 2843
refl 9
law 5131
subst 5130 8 13 362 5132
subst 5121 5122 5105 5129 5133
subst 5120 9 5105 5134 4739
intro 5135
gen 5136
mp 5108 5119 5137
gen 5138
mp 16 5104 5139
intro 5140
+ 6 2843
s 4652
= 5142 5143
imp 10 5144
all 5145
+ 2843 0
s 2965
= 5147 5148
ind 10
+ 6 0
= 5151 1
= 6 2843
refl 2843
law 5154
subst 5153 1 2965 5059 5155
add0 2843
law 5157
subst 5152 2843 5148 5156 5158
mp 5149 5150 5159
+ 4811 6
= 5161 1
s 7
+ 4811 5
s 5164
= 5165 1
s 9
s 4690
= 5168 2843
refl 5167
law 5170
subst 5169 9 4652 5081 5171
= 5165 2843
refl 5163
law 5174
subst 5173 7 9 362 5175
subst 5166 5167 5143 5172 5176
addS 6 1
law 5178
subst 5162 5163 5143 5177 5179
intro 5180
gen 5181
mp 5146 5160 5182
gen 5183
mp 12 5141 5184
intro 5185
+ 0 2843
= 5187 2843
imp 3 5188
all 5189
+ 0 0
= 5191 0
ind 3
add0 0
law 5194
mp 5192 5193 5195
+ 0 6
= 5197 1
s 2
s 5112
= 5200 2843
refl 5199
law 5202
subst 5201 2 1 362 5203
addS 0 1
law 5205
subst 5198 5199 2843 5204 5206
intro 5207
gen 5208
mp 5190 5196 5209
mp 4 5186 5210"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n5 * n6) = 0) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → ((((((n1 * n3) * (n1 * n3)) + ((n0 * (n2 * n4)) * (n0 * (n2 * n4)))) + ((0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (n0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + 0) = (((((n0 * (n2 * n4)) * (n1 * n3)) + ((n1 * n3) * (n0 * (n2 * n4)))) + ((n0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + ((n5 + n6) * (n5 + n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n5 * n6) = 0) → ((((n1 * n1) + n6) = ((n0 * (n2 * n2)) + n5)) → ((((n3 * n3) + n6) = ((n0 * (n4 * n4)) + n5)) → ((((((n1 * n3) * (n1 * n3)) + ((n0 * (n2 * n4)) * (n0 * (n2 * n4)))) + ((0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (n0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + 0) = (((((n0 * (n2 * n4)) * (n1 * n3)) + ((n1 * n3) * (n0 * (n2 * n4)))) + ((n0 * (((n1 * n4) * (n1 * n4)) + ((n3 * n2) * (n3 * n2)))) + (0 * (((n3 * n2) * (n1 * n4)) + ((n1 * n4) * (n3 * n2)))))) + ((n5 + n6) * (n5 + n6)))))))))))))) :=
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
